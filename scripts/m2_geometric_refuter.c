/* Streaming M2 Geometric Refutation Cascade for Tammes N=17 (M6e Pilot).
 *
 * Reads `>>planar_code<<` records from stdin (intended to be piped from:
 *   build/plantri_m6 -p -f7 ... | build/independent_class_filter_m6_fast --mode production --emit-survivors -
 * ) and classifies EVERY input graph into exactly one of 5 disjoint outcome buckets:
 *   1. certified_refutation          (S1_angle_lp, S2_interval_prop, S3_rigid_3d_ia, S3_bnb_3d_ia)
 *   2. uncertified_numerical_rejection (S4_numopt_rejected)
 *   3. unresolved                    (S3_capped_no_s4, S4_unresolved)
 *   4. feasible_candidate            (S4_feasible_active)
 *   5. error                         (parse / invariant anomaly)
 *
 * Soundness Boundary:
 * - Stages 1, 2, and 3 use ONLY mathematically sound spherical-geometry constraints
 *   (M5/M6 Lean-proved angle/rhombus/interval bounds + exact 3D spherical equations)
 *   evaluated with outward-rounded IEEE-754 interval arithmetic.
 * - Stage 4 (numerical optimization on S^2) is STRICTLY UNCERTIFIED and NEVER produces
 *   a `certified_refutation`.
 * - Timeouts / B&B node caps are NEVER counted as `certified_refutation`.
 * - Interval split by M6 Theorem B1 (`tammes17_interval_split_two_pi_div_seven`):
 *     - max_face <= 6 (f7 == 0): u in [0.6, uD_hi] = [0.6 - 1e-12, 0.628094415072]
 *     - max_face == 7 (f7 >= 1): u in [cos(2*pi/7)_lo, uD_hi] = [0.623489801857, 0.628094415072]
 */
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

#define MAXN 32
#define MAXDEG 5
#define MAXF 64
#define MAXCORNERS 160
#define IOBUF_SIZE (1 << 20)

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* Outward-enclosed exact Tammes N=17 inner-product bounds from M3/M5/M6 Lean theorems */
static const double U_MIN_F6 = 0.599999999999;        /* < 3/5 (Attainment.lean) */
static const double U_MIN_F7 = 0.623489801857;        /* < cos(2*pi/7) (M6IntervalAndEuler.lean B1) */
static const double U_MAX_D  = 0.628094415072;        /* > u_D upper bound 628094415071/10^12 (Root.lean) */
static const double ULP_PAD  = 8.0 * DBL_EPSILON;     /* ~1.78e-15 rigorous outward pad */
static const double MIN_PAD  = 1e-300;

/* ---------------- Outward-Rounded Interval Arithmetic ---------------- */
typedef struct {
    double lo;
    double hi;
} Ival;

static inline Ival iv_make(double lo, double hi) {
    Ival r = {lo, hi};
    return r;
}

static inline Ival iv_point(double x) {
    Ival r = {x, x};
    return r;
}

static inline Ival iv_pad(double lo, double hi) {
    double pl = fabs(lo) * ULP_PAD + MIN_PAD;
    double ph = fabs(hi) * ULP_PAD + MIN_PAD;
    return iv_make(lo - pl, hi + ph);
}

static inline int iv_empty(Ival a) {
    return (a.lo > a.hi) || isnan(a.lo) || isnan(a.hi);
}

static inline Ival iv_inter(Ival a, Ival b) {
    return iv_make(a.lo > b.lo ? a.lo : b.lo, a.hi < b.hi ? a.hi : b.hi);
}

static inline Ival iv_add(Ival a, Ival b) {
    return iv_pad(a.lo + b.lo, a.hi + b.hi);
}

static inline Ival iv_sub(Ival a, Ival b) {
    return iv_pad(a.lo - b.hi, a.hi - b.lo);
}

static inline Ival iv_mul(Ival a, Ival b) {
    double p1 = a.lo * b.lo;
    double p2 = a.lo * b.hi;
    double p3 = a.hi * b.lo;
    double p4 = a.hi * b.hi;
    double lo = p1 < p2 ? p1 : p2;
    if (p3 < lo) lo = p3;
    if (p4 < lo) lo = p4;
    double hi = p1 > p2 ? p1 : p2;
    if (p3 > hi) hi = p3;
    if (p4 > hi) hi = p4;
    return iv_pad(lo, hi);
}

static inline Ival iv_sqr(Ival a) {
    if (a.lo >= 0.0) return iv_pad(a.lo * a.lo, a.hi * a.hi);
    if (a.hi <= 0.0) return iv_pad(a.hi * a.hi, a.lo * a.lo);
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_pad(0.0, m * m);
}

static inline int iv_div(Ival a, Ival b, Ival *out) {
    if (b.lo <= 0.0 && b.hi >= 0.0) return 0; /* straddles zero */
    Ival inv = iv_pad(1.0 / b.hi, 1.0 / b.lo);
    *out = iv_mul(a, inv);
    return 1;
}

static inline int iv_sqrt(Ival a, Ival *out) {
    if (a.hi < 0.0) return 0;
    double lo = (a.lo <= 0.0) ? 0.0 : sqrt(a.lo);
    double hi = sqrt(a.hi);
    double pl = lo * ULP_PAD + MIN_PAD;
    double ph = hi * ULP_PAD + MIN_PAD;
    *out = iv_make(lo - pl < 0.0 ? 0.0 : lo - pl, hi + ph);
    return 1;
}

static inline int iv_acos(Ival a, Ival *out) {
    if (a.hi < -1.0 || a.lo > 1.0) return 0;
    double clo = a.lo < -1.0 ? -1.0 : a.lo;
    double chi = a.hi > 1.0 ? 1.0 : a.hi;
    /* acos is strictly decreasing */
    double lo = acos(chi);
    double hi = acos(clo);
    Ival r = iv_pad(lo, hi);
    if (r.lo < 0.0) r.lo = 0.0;
    if (r.hi > M_PI + 1e-12) r.hi = M_PI + 1e-12;
    *out = r;
    return 1;
}

/* cos on [0, pi] (decreasing) */
static inline Ival iv_cos_0_pi(Ival th) {
    double a = th.lo < 0.0 ? 0.0 : (th.lo > M_PI ? M_PI : th.lo);
    double b = th.hi < 0.0 ? 0.0 : (th.hi > M_PI ? M_PI : th.hi);
    Ival r = iv_pad(cos(b), cos(a));
    if (r.lo < -1.0) r.lo = -1.0;
    if (r.hi > 1.0) r.hi = 1.0;
    return r;
}

/* sin on [0, pi] (peaks at pi/2) */
static inline Ival iv_sin_0_pi(Ival th) {
    double a = th.lo < 0.0 ? 0.0 : (th.lo > M_PI ? M_PI : th.lo);
    double b = th.hi < 0.0 ? 0.0 : (th.hi > M_PI ? M_PI : th.hi);
    double sa = sin(a), sb = sin(b);
    double lo = sa < sb ? sa : sb;
    double hi = sa > sb ? sa : sb;
    if (a <= M_PI * 0.5 && b >= M_PI * 0.5) hi = 1.0;
    Ival r = iv_pad(lo, hi);
    if (r.lo < 0.0) r.lo = 0.0;
    if (r.hi > 1.0) r.hi = 1.0;
    return r;
}

/* Triangle angle alpha(u) = acos(u / (1 + u)), decreasing in u */
static inline Ival iv_alpha(Ival u) {
    Ival den = iv_add(iv_point(1.0), u);
    Ival ratio;
    iv_div(u, den, &ratio);
    Ival res;
    iv_acos(ratio, &res);
    return res;
}

/* Square angle theta_sq(u) = acos(-(1 - u) / (1 + u)), decreasing in u */
static inline Ival iv_theta_sq(Ival u) {
    Ival num = iv_sub(u, iv_point(1.0));
    Ival den = iv_add(iv_point(1.0), u);
    Ival ratio;
    iv_div(num, den, &ratio);
    Ival res;
    iv_acos(ratio, &res);
    return res;
}

/* Exact spherical rhombus coupling (M6 A3(a)):
 * (1 + c1)(1 + c2) = 4 u^2, where c = u^2 + (1 - u^2) cos(theta). */
static inline int iv_rhombus_partner(Ival u, Ival th1, Ival *th2_out) {
    Ival u2 = iv_sqr(u);
    Ival one_m_u2 = iv_sub(iv_point(1.0), u2);
    Ival cth1 = iv_cos_0_pi(th1);
    Ival c1 = iv_add(u2, iv_mul(one_m_u2, cth1));
    Ival denom = iv_add(iv_point(1.0), c1);
    Ival four_u2 = iv_mul(iv_point(4.0), u2);
    Ival one_p_c2;
    if (!iv_div(four_u2, denom, &one_p_c2)) return 0;
    Ival c2 = iv_sub(one_p_c2, iv_point(1.0));
    Ival num = iv_sub(c2, u2);
    Ival cth2;
    if (!iv_div(num, one_m_u2, &cth2)) return 0;
    return iv_acos(cth2, th2_out);
}

typedef struct {
    Ival x, y, z;
} IVec3;

static inline IVec3 ivec_add(IVec3 a, IVec3 b) {
    IVec3 r = {iv_add(a.x, b.x), iv_add(a.y, b.y), iv_add(a.z, b.z)};
    return r;
}

static inline IVec3 ivec_sub(IVec3 a, IVec3 b) {
    IVec3 r = {iv_sub(a.x, b.x), iv_sub(a.y, b.y), iv_sub(a.z, b.z)};
    return r;
}

static inline IVec3 ivec_scale(Ival s, IVec3 a) {
    IVec3 r = {iv_mul(s, a.x), iv_mul(s, a.y), iv_mul(s, a.z)};
    return r;
}

static inline Ival ivec_dot(IVec3 a, IVec3 b) {
    return iv_add(iv_add(iv_mul(a.x, b.x), iv_mul(a.y, b.y)), iv_mul(a.z, b.z));
}

static inline IVec3 ivec_cross(IVec3 a, IVec3 b) {
    IVec3 r = {
        iv_sub(iv_mul(a.y, b.z), iv_mul(a.z, b.y)),
        iv_sub(iv_mul(a.z, b.x), iv_mul(a.x, b.z)),
        iv_sub(iv_mul(a.x, b.y), iv_mul(a.y, b.x))
    };
    return r;
}

static inline Ival ivec_norm2(IVec3 a) {
    return iv_add(iv_add(iv_sqr(a.x), iv_sqr(a.y)), iv_sqr(a.z));
}

/* ---------------- Graph & Combinatorial Map Representation ---------------- */
typedef struct {
    int n;
    int e;
    int f_total;
    int max_f;
    int f_cnt[8];
    int deg[MAXN];
    int nbr[MAXN][MAXDEG];
    uint32_t adj_mask[MAXN];
    /* Faces */
    int flen[MAXF];
    int fverts[MAXF][8];
    /* Corners: each directed dart (u, idx) has a face on its left; corner at u between
     * incoming dart (prev -> u) and outgoing dart (u -> nbr[u][idx]). */
    int n_vars;                     /* number of independent angle variables (excluding 3-gons) */
    int face_var_idx[MAXF][8];      /* -1 for 3-gon, else [0..n_vars-1]; 4-gon shares opposite */
    int v_inc_count[MAXN];
    int v_inc_var[MAXN][MAXDEG];    /* -1 for 3-gon, else var index */
    int v_inc_face[MAXN][MAXDEG];
    int v_inc_fpos[MAXN][MAXDEG];
    int v_tri_count[MAXN];
    /* Raw planar_code bytes for saving unresolved/feasible/cert records */
    unsigned char raw[1 + MAXN * (MAXN + 1)];
    size_t raw_len;
} Graph;

/* Fast buffered reader over stdin */
typedef struct {
    unsigned char buf[IOBUF_SIZE];
    size_t pos;
    size_t len;
} FastReader;

static inline int fr_getc(FastReader *fr) {
    if (fr->pos >= fr->len) {
        fr->len = fread(fr->buf, 1, IOBUF_SIZE, stdin);
        fr->pos = 0;
        if (fr->len == 0) return EOF;
    }
    return (int)fr->buf[fr->pos++];
}

static int fr_read_exact(FastReader *fr, void *dst, size_t n) {
    unsigned char *p = (unsigned char *)dst;
    for (size_t i = 0; i < n; ++i) {
        int c = fr_getc(fr);
        if (c == EOF) return 0;
        p[i] = (unsigned char)c;
    }
    return 1;
}

static int parse_graph(FastReader *fr, Graph *g) {
    int ch = fr_getc(fr);
    if (ch == EOF) return 0; /* clean EOF */
    int n = ch;
    if (n < 4 || n >= MAXN) return -1;

    memset(g, 0, sizeof(*g));
    g->n = n;
    g->raw[g->raw_len++] = (unsigned char)n;

    int sum_deg = 0;
    for (int i = 0; i < n; ++i) {
        int d = 0, x;
        uint32_t mask = 0;
        while ((x = fr_getc(fr)) != EOF && x != 0) {
            if (x > n) return -1;
            if (g->raw_len < sizeof(g->raw)) g->raw[g->raw_len++] = (unsigned char)x;
            int v = x - 1;
            if (v == i || (mask & (1U << v)) || d >= MAXDEG) return -1;
            mask |= (1U << v);
            g->nbr[i][d++] = v;
        }
        if (x == EOF) return -1;
        if (g->raw_len < sizeof(g->raw)) g->raw[g->raw_len++] = 0;
        if (d < 3 || d > MAXDEG) return -1;
        g->deg[i] = d;
        g->adj_mask[i] = mask;
        sum_deg += d;
    }
    if (sum_deg & 1) return -1;
    g->e = sum_deg >> 1;

    /* Walk faces from rotation system */
    uint8_t used[MAXN][MAXDEG];
    memset(used, 0, sizeof(used));
    for (int u = 0; u < n; ++u) {
        for (int idx = 0; idx < g->deg[u]; ++idx) {
            if (used[u][idx]) continue;
            if (g->f_total >= MAXF) return -1;
            int fid = g->f_total++;
            int cur_u = u, cur_idx = idx, flen = 0;
            while (!used[cur_u][cur_idx]) {
                used[cur_u][cur_idx] = 1;
                if (flen >= 7) return -1;
                g->fverts[fid][flen] = cur_u;
                int v = g->nbr[cur_u][cur_idx];
                int dv = g->deg[v];
                int pos = -1;
                for (int t = 0; t < dv; ++t) {
                    if (g->nbr[v][t] == cur_u) { pos = t; break; }
                }
                if (pos < 0) return -1;
                cur_idx = (pos == 0) ? (dv - 1) : (pos - 1);
                cur_u = v;
                flen++;
            }
            if (flen < 3 || flen > 7 || cur_u != u || cur_idx != idx) return -1;
            g->flen[fid] = flen;
            g->f_cnt[flen]++;
            if (flen > g->max_f) g->max_f = flen;
        }
    }
    if (g->n - g->e + g->f_total != 2) return -1;

    /* Assign angle variable indices (3-gon -> -1; 4-gon -> 2 vars shared by opposite; 5/6/7 -> L vars) */
    g->n_vars = 0;
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 3) {
            for (int t = 0; t < 3; ++t) g->face_var_idx[fid][t] = -1;
        } else if (L == 4) {
            int v0 = g->n_vars++;
            int v1 = g->n_vars++;
            g->face_var_idx[fid][0] = v0;
            g->face_var_idx[fid][1] = v1;
            g->face_var_idx[fid][2] = v0;
            g->face_var_idx[fid][3] = v1;
        } else {
            for (int t = 0; t < L; ++t) {
                g->face_var_idx[fid][t] = g->n_vars++;
            }
        }
        for (int t = 0; t < L; ++t) {
            int v = g->fverts[fid][t];
            int k = g->v_inc_count[v]++;
            if (k >= MAXDEG) return -1;
            g->v_inc_var[v][k] = g->face_var_idx[fid][t];
            g->v_inc_face[v][k] = fid;
            g->v_inc_fpos[v][k] = t;
            if (L == 3) g->v_tri_count[v]++;
        }
    }
    return 1;
}

/* ---------------- Stage 1: Linear Angle System + Certified Farkas Dual ---------------- */
/* Variables: x[0] = alpha, x[1..n_vars] = angle vars.
 * All constraints in form: sum_j A[i][j] * x[j] <= b[i].
 * Box bounds: x[0] in [a_lo, a_hi]; 4-gon x[j] in [a_lo, 2*a_hi]; >=5-gon x[j] in [a_lo, pi].
 *
 * We solve Phase-I LP using Simplex on shifted nonnegative vars z[j] = x[j] - l[j] >= 0,
 * so constraints become A z <= b - A l = rhs, plus z[j] <= u[j] - l[j].
 * If infeasible, we extract the non-negative Farkas dual vector y >= 0 over the ORIGINAL
 * inequalities A x <= b and certify in outward-rounded interval arithmetic (Neumaier-Shcherbina):
 *   lo( sum_j iv_mul(r_j, [l_j, u_j]) ) > hi( y^T b )  where r = y^T A.
 */
#define MAX_LP_VARS 128
#define MAX_LP_ROWS 220

typedef struct {
    int nvars;
    int nrows;
    double A[MAX_LP_ROWS][MAX_LP_VARS];
    double b[MAX_LP_ROWS];
    double lb[MAX_LP_VARS];
    double ub[MAX_LP_VARS];
    double y_cert[MAX_LP_ROWS];
    double cert_margin;
} Stage1LP;

static void lp_add_row(Stage1LP *lp, const double *row, double rhs) {
    if (lp->nrows >= MAX_LP_ROWS) return;
    int r = lp->nrows++;
    memcpy(lp->A[r], row, (size_t)lp->nvars * sizeof(double));
    lp->b[r] = rhs;
}

/* Verify Farkas dual y >= 0 in outward-rounded interval arithmetic */
static int verify_farkas_ia(const Stage1LP *lp, const double *y, double *margin_out) {
    Ival yb = iv_point(0.0);
    for (int i = 0; i < lp->nrows; ++i) {
        if (y[i] < 0.0) return 0;
        if (y[i] == 0.0) continue;
        yb = iv_add(yb, iv_mul(iv_point(y[i]), iv_point(lp->b[i])));
    }
    Ival lhs_bound = iv_point(0.0);
    for (int j = 0; j < lp->nvars; ++j) {
        Ival rj = iv_point(0.0);
        for (int i = 0; i < lp->nrows; ++i) {
            if (y[i] == 0.0 || lp->A[i][j] == 0.0) continue;
            rj = iv_add(rj, iv_mul(iv_point(y[i]), iv_point(lp->A[i][j])));
        }
        Ival box = iv_make(lp->lb[j], lp->ub[j]);
        lhs_bound = iv_add(lhs_bound, iv_mul(rj, box));
    }
    double margin = lhs_bound.lo - yb.hi;
    if (margin > 1e-12) {
        *margin_out = margin;
        return 1;
    }
    return 0;
}

/* Phase-I Simplex for A z <= rhs, z >= 0.
 * Returns 1 if infeasible AND Farkas dual verified in IA, else 0. */
static int solve_stage1_lp(const Graph *g, Ival u_iv, Stage1LP *lp) {
    Ival a_iv = iv_alpha(u_iv);
    Ival tsq_iv = iv_theta_sq(u_iv);
    double a_lo = a_iv.lo;
    double a_hi = a_iv.hi;
    double two_tsq_hi = 2.0 * tsq_iv.hi + 1e-13;
    double pi_hi = M_PI + 1e-13;

    memset(lp, 0, sizeof(*lp));
    lp->nvars = 1 + g->n_vars;
    if (lp->nvars > MAX_LP_VARS) return 0;

    lp->lb[0] = a_lo;
    lp->ub[0] = a_hi;

    /* Determine variable upper bounds */
    int is_quad_var[MAX_LP_VARS];
    memset(is_quad_var, 0, sizeof(is_quad_var));
    for (int fid = 0; fid < g->f_total; ++fid) {
        if (g->flen[fid] == 4) {
            is_quad_var[1 + g->face_var_idx[fid][0]] = 1;
            is_quad_var[1 + g->face_var_idx[fid][1]] = 1;
        }
    }
    for (int j = 1; j < lp->nvars; ++j) {
        lp->lb[j] = a_lo;
        lp->ub[j] = is_quad_var[j] ? (2.0 * a_hi + 1e-13) : pi_hi;
    }

    double row[MAX_LP_VARS];

    /* 1. Vertex angle sums: sum_{non-3} x + t_v * alpha == 2*pi */
    for (int v = 0; v < g->n; ++v) {
        memset(row, 0, (size_t)lp->nvars * sizeof(double));
        row[0] = (double)g->v_tri_count[v];
        for (int k = 0; k < g->v_inc_count[v]; ++k) {
            int vi = g->v_inc_var[v][k];
            if (vi >= 0) row[1 + vi] += 1.0;
        }
        lp_add_row(lp, row, 2.0 * M_PI + 1e-13);
        for (int j = 0; j < lp->nvars; ++j) row[j] = -row[j];
        lp_add_row(lp, row, -2.0 * M_PI + 1e-13);
    }

    /* 2. Variable-to-alpha couplings & face constraints */
    for (int j = 1; j < lp->nvars; ++j) {
        /* x_j >= alpha  <=>  alpha - x_j <= 0 */
        memset(row, 0, (size_t)lp->nvars * sizeof(double));
        row[0] = 1.0;
        row[j] = -1.0;
        lp_add_row(lp, row, 0.0);
        if (is_quad_var[j]) {
            /* x_j <= 2*alpha  <=>  x_j - 2*alpha <= 0 */
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[0] = -2.0;
            row[j] = 1.0;
            lp_add_row(lp, row, 0.0);
        }
    }

    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 4) {
            int j0 = 1 + g->face_var_idx[fid][0];
            int j1 = 1 + g->face_var_idx[fid][1];
            /* x0 + x1 >= 3*alpha <=> 3*alpha - x0 - x1 <= 0 */
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[0] = 3.0;
            row[j0] = -1.0;
            row[j1] = -1.0;
            lp_add_row(lp, row, 0.0);
            /* x0 + x1 <= 2*theta_sq(u_lo) */
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[j0] = 1.0;
            row[j1] = 1.0;
            lp_add_row(lp, row, two_tsq_hi);
        } else if (L >= 5) {
            /* Girard: sum_{c in F} x_c >= (L - 2)*pi <=> -sum x_c <= -(L-2)*pi */
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            for (int t = 0; t < L; ++t) {
                row[1 + g->face_var_idx[fid][t]] -= 1.0;
            }
            lp_add_row(lp, row, -((double)(L - 2) * M_PI) + 1e-13);
        }
    }

    /* Quick Farkas check via Phase-I Dual-Simplex / Tableau:
     * Shift z_j = x_j - lb_j >= 0, add upper bounds z_j <= ub_j - lb_j.
     * Total constraints M = lp->nrows + lp->nvars.
     * Actually, standard two-phase Simplex with auxiliary variable s >= 0:
     *   min s  s.t.  A z - s*1 <= rhs,  z_j <= ub_j - lb_j,  z >= 0, s >= 0.
     * Even cleaner: use a compact Dual-Simplex tableau on (M rows, N cols) where
     * M = lp->nrows + lp->nvars, N = lp->nvars.
     * Wait: M <= 320, N <= 100. Dual simplex starts with z = 0 (all dual-feasible since c = 0!),
     * and pivots on the most violated row (rhs < 0). If no entering column has negative entry
     * in the pivot row, the problem is INFEASIBLE and the pivot row's dual multipliers give
     * the exact Farkas certificate!
     * Let's verify: in standard dictionary form
     *   w_i = rhs_i - sum_j T[i][j] * nb_j   (basic vars w_i >= 0, nonbasic nb_j >= 0)
     * Initially w_i = slack_i for i=0..M-1, nb_j = z_j for j=0..N-1, T[i][j] = A_ext[i][j].
     * With objective 0, every dictionary is dual-feasible!
     * If all rhs_i >= -1e-10: feasible (return 0).
     * Pick leaving row r with minimum rhs_r < -1e-9.
     * Look for entering col c with T[r][c] < -1e-11 (Bland's rule tie-breaking if needed).
     * If NO col c has T[r][c] < -1e-11:
     *   Since w_r = rhs_r - sum_j T[r][j] * nb_j with rhs_r < 0 and T[r][j] >= 0 and nb_j >= 0,
     *   w_r < 0 is FORCED! And because w_r is a non-negative combination of original constraints,
     *   Wait: w_r = sum_k alpha_k * orig_slack_k where we track the Farkas multipliers directly
     *   in the non-basic columns? YES!
     *   Specifically, any nonbasic variable nb_j is either an original z_k or an original slack s_i.
     *   The equation w_r + sum_j T[r][j] * nb_j = rhs_r < 0 means:
     *     (coeff of s_r is 1 if w_r is orig slack s_r) + sum_{nb_j = s_i} T[r][j] * s_i
     *     + sum_{nb_j = z_k} T[r][j] * z_k = rhs_r < 0!
     *   Since T[r][j] >= 0 for ALL j, the coefficients on original slacks s_i are ALL >= 0!
     *   Wait: what if w_r is an original variable z_k? Then z_k + sum T[r][j] nb_j = rhs_r < 0
     *   also gives a valid Farkas certificate (with coeff 0 on w_r, coeff T[r][j] >= 0 on s_i)!
     *   Let's check! Substitute s_i = rhs0_i - (A_ext z)_i:
     *     (sum_{i} y_i (rhs0_i - (A_ext z)_i)) + (nonneg combo of z_k) = rhs_r < 0
     *     => sum_i y_i rhs0_i - sum_k ( (y^T A_ext)_k - c_k ) z_k = rhs_r < 0
     *     where c_k >= 0! Hence (y^T A_ext)_k = c_k >= 0 and y^T rhs0 = rhs_r < 0!
     *   AND the upper-bound rows z_k <= ub_k - lb_k have multiplier y_{nrows + k} >= 0,
     *   which only adds +y_{nrows+k} to the upper bound of x_k, so when we drop y_{nrows+k}
     *   and plug y[0..nrows-1] into verify_farkas_ia(lp, y), WAIT:
     *   y[0..nrows-1] alone works in Neumaier-Shcherbina verify_farkas_ia because box bounds
     *   [lb_k, ub_k] are ALREADY handled directly by verify_farkas_ia!!
     */
    int N = lp->nvars;
    int M = lp->nrows + N; /* original rows + upper bound rows z_j <= ub_j - lb_j */
    if (M > MAX_LP_ROWS + MAX_LP_VARS) return 0;

    static double T[MAX_LP_ROWS + MAX_LP_VARS][MAX_LP_VARS];
    static double rhs[MAX_LP_ROWS + MAX_LP_VARS];
    int basis[MAX_LP_ROWS + MAX_LP_VARS]; /* >=0: orig z_k; <0: orig slack -(i+1) */
    int nonbasis[MAX_LP_VARS];

    for (int j = 0; j < N; ++j) nonbasis[j] = j;
    for (int i = 0; i < lp->nrows; ++i) {
        basis[i] = -(i + 1);
        double shift = 0.0;
        for (int j = 0; j < N; ++j) {
            T[i][j] = lp->A[i][j];
            shift += lp->A[i][j] * lp->lb[j];
        }
        rhs[i] = lp->b[i] - shift;
    }
    for (int j = 0; j < N; ++j) {
        int r = lp->nrows + j;
        basis[r] = -(r + 1);
        memset(T[r], 0, (size_t)N * sizeof(double));
        T[r][j] = 1.0;
        rhs[r] = lp->ub[j] - lp->lb[j];
    }

    /* Pivot loop (Phase-I feasibility via primal-dual / Criss-Cross Bland's rule!
     * Criss-Cross is finite, anti-cycling, and needs ZERO objective row!) */
    int max_pivots = 400;
    for (int iter = 0; iter < max_pivots; ++iter) {
        /* Pick leaving row: first (or most negative) with rhs[r] < -1e-9 */
        int leave = -1;
        double min_rhs = -1e-9;
        for (int i = 0; i < M; ++i) {
            if (rhs[i] < min_rhs) {
                min_rhs = rhs[i];
                leave = i;
                if (iter > 120) break; /* switch to Bland's rule after 120 pivots to prevent cycling */
            }
        }
        if (leave < 0) return 0; /* feasible! */

        /* Pick entering col with T[leave][c] < -1e-11 */
        int enter = -1;
        double best_t = -1e-11;
        for (int j = 0; j < N; ++j) {
            if (T[leave][j] < best_t) {
                best_t = T[leave][j];
                enter = j;
                if (iter > 120) break; /* Bland's rule */
            }
        }
        if (enter < 0) {
            /* Infeasible! Extract Farkas dual y[0..lp->nrows-1] >= 0 */
            memset(lp->y_cert, 0, (size_t)lp->nrows * sizeof(double));
            if (basis[leave] < 0) {
                int orig_i = -basis[leave] - 1;
                if (orig_i < lp->nrows) lp->y_cert[orig_i] += 1.0;
            }
            for (int j = 0; j < N; ++j) {
                if (nonbasis[j] < 0 && T[leave][j] > 0.0) {
                    int orig_i = -nonbasis[j] - 1;
                    if (orig_i < lp->nrows) lp->y_cert[orig_i] += T[leave][j];
                }
            }
            double margin = 0.0;
            if (verify_farkas_ia(lp, lp->y_cert, &margin)) {
                lp->cert_margin = margin;
                return 1; /* 100% CERTIFIED REFUTATION! */
            }
            return 0; /* numerical borderline -> pass to Stage 2 */
        }

        /* Pivot (leave, enter) */
        double piv = T[leave][enter];
        double inv_piv = 1.0 / piv;
        rhs[leave] *= inv_piv;
        for (int j = 0; j < N; ++j) {
            if (j == enter) T[leave][j] = inv_piv;
            else T[leave][j] *= inv_piv;
        }
        for (int i = 0; i < M; ++i) {
            if (i == leave) continue;
            double f = T[i][enter];
            if (fabs(f) < 1e-15) continue;
            rhs[i] -= f * rhs[leave];
            for (int j = 0; j < N; ++j) {
                if (j == enter) T[i][j] = -f * inv_piv;
                else T[i][j] -= f * T[leave][j];
            }
        }
        int tmp = basis[leave];
        basis[leave] = nonbasis[enter];
        nonbasis[enter] = tmp;
    }
    return 0; /* max pivots reached -> pass to Stage 2 */
}

/* ---------------- Stage 2: Exact Nonlinear Rhombus + Vertex-Sum Interval Propagation ---------------- */
typedef struct {
    Ival var[MAXCORNERS];
} AngleBox;

static void init_angle_box(const Graph *g, Ival u_iv, AngleBox *box) {
    Ival a_iv = iv_alpha(u_iv);
    Ival two_a = iv_make(a_iv.lo, 2.0 * a_iv.hi + 1e-13);
    Ival gen = iv_make(a_iv.lo, M_PI + 1e-13);
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 4) {
            box->var[g->face_var_idx[fid][0]] = two_a;
            box->var[g->face_var_idx[fid][1]] = two_a;
        } else if (L >= 5) {
            for (int t = 0; t < L; ++t) box->var[g->face_var_idx[fid][t]] = gen;
        }
    }
}

/* Returns 0 if certified contradiction (empty interval), 1 if still feasible */
static int propagate_angles(const Graph *g, Ival u_iv, AngleBox *box) {
    Ival a_iv = iv_alpha(u_iv);
    Ival two_pi = iv_pad(2.0 * M_PI, 2.0 * M_PI);

    for (int sweep = 0; sweep < 48; ++sweep) {
        int changed = 0;

        /* 1. Vertex angle sums == 2*pi */
        for (int v = 0; v < g->n; ++v) {
            int cnt = g->v_inc_count[v];
            Ival sum = iv_point(0.0);
            for (int k = 0; k < cnt; ++k) {
                int vi = g->v_inc_var[v][k];
                Ival cur = (vi < 0) ? a_iv : box->var[vi];
                sum = iv_add(sum, cur);
            }
            if (sum.hi < two_pi.lo || sum.lo > two_pi.hi) return 0;

            for (int k = 0; k < cnt; ++k) {
                int vi = g->v_inc_var[v][k];
                if (vi < 0) continue;
                Ival rest = iv_point(0.0);
                for (int j = 0; j < cnt; ++j) {
                    if (j == k) continue;
                    int vj = g->v_inc_var[v][j];
                    rest = iv_add(rest, (vj < 0) ? a_iv : box->var[vj]);
                }
                Ival req = iv_sub(two_pi, rest);
                Ival nv = iv_inter(box->var[vi], req);
                if (iv_empty(nv)) return 0;
                if (nv.lo > box->var[vi].lo + 1e-12 || nv.hi < box->var[vi].hi - 1e-12) {
                    box->var[vi] = nv;
                    changed = 1;
                }
            }
        }

        /* 2. Exact nonlinear spherical rhombus coupling */
        for (int fid = 0; fid < g->f_total; ++fid) {
            if (g->flen[fid] != 4) continue;
            int v0 = g->face_var_idx[fid][0];
            int v1 = g->face_var_idx[fid][1];
            Ival p1, p0;
            if (!iv_rhombus_partner(u_iv, box->var[v0], &p1)) return 0;
            Ival nv1 = iv_inter(box->var[v1], p1);
            if (iv_empty(nv1)) return 0;
            if (nv1.lo > box->var[v1].lo + 1e-12 || nv1.hi < box->var[v1].hi - 1e-12) {
                box->var[v1] = nv1;
                changed = 1;
            }
            if (!iv_rhombus_partner(u_iv, box->var[v1], &p0)) return 0;
            Ival nv0 = iv_inter(box->var[v0], p0);
            if (iv_empty(nv0)) return 0;
            if (nv0.lo > box->var[v0].lo + 1e-12 || nv0.hi < box->var[v0].hi - 1e-12) {
                box->var[v0] = nv0;
                changed = 1;
            }
        }

        /* 3. Girard face sum >= (L - 2)*pi for L >= 5 */
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 5) continue;
            double min_sum = (double)(L - 2) * M_PI - 1e-13;
            double hi_sum = 0.0;
            for (int t = 0; t < L; ++t) hi_sum += box->var[g->face_var_idx[fid][t]].hi;
            if (hi_sum < min_sum) return 0;
            for (int t = 0; t < L; ++t) {
                int vi = g->face_var_idx[fid][t];
                double rest_hi = hi_sum - box->var[vi].hi;
                double req_lo = min_sum - rest_hi;
                if (req_lo > box->var[vi].lo + 1e-12) {
                    if (req_lo > box->var[vi].hi) return 0;
                    box->var[vi].lo = req_lo;
                    changed = 1;
                }
            }
        }

        if (!changed) break;
    }
    return 1;
}

/* Stage 2 driver: subdivide u up to 2^4 = 16 subintervals.
 * Returns 1 if ALL subintervals refuted (certified), else 0 (and fills out_box with hull). */
static int run_stage2_prop(const Graph *g, Ival u_iv, int max_u_splits, int *sub_tested) {
    int n_sub = 1 << max_u_splits;
    double step = (u_iv.hi - u_iv.lo) / (double)n_sub;
    *sub_tested = 0;
    for (int s = 0; s < n_sub; ++s) {
        (*sub_tested)++;
        double lo = u_iv.lo + s * step;
        double hi = (s == n_sub - 1) ? u_iv.hi : (u_iv.lo + (s + 1) * step);
        Ival sub_u = iv_make(lo, hi);
        AngleBox box;
        init_angle_box(g, sub_u, &box);
        if (propagate_angles(g, sub_u, &box)) {
            return 0; /* at least one subinterval survived */
        }
    }
    return 1; /* ALL subintervals certified infeasible! */
}

/* ---------------- Stage 3: 3D Spherical Interval Propagation & Bounded B&B ---------------- */
typedef struct {
    Ival u;
    AngleBox abox;
    uint32_t placed;
    IVec3 pos[MAXN];
    int depth;
} BnBNode;

/* Choose seed edge (a, b) maximizing rigid propagation count (R1 triangle + R2 rhombus) */
static void choose_seed_edge(const Graph *g, int *seed_a, int *seed_b, int *rigid_count_out) {
    int best_a = 0, best_b = g->nbr[0][0], best_cnt = -1;
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        for (int t = 0; t < L; ++t) {
            int a = g->fverts[fid][t];
            int b = g->fverts[fid][(t + 1) % L];
            uint32_t pl = (1U << a) | (1U << b);
            int cnt = 2;
            int prog = 1;
            while (prog) {
                prog = 0;
                for (int f2 = 0; f2 < g->f_total; ++f2) {
                    int L2 = g->flen[f2];
                    if (L2 == 3) {
                        int v0 = g->fverts[f2][0], v1 = g->fverts[f2][1], v2 = g->fverts[f2][2];
                        int m0 = (pl >> v0) & 1, m1 = (pl >> v1) & 1, m2 = (pl >> v2) & 1;
                        if (m0 + m1 + m2 == 2) {
                            int w = !m0 ? v0 : (!m1 ? v1 : v2);
                            pl |= (1U << w);
                            cnt++;
                            prog = 1;
                        }
                    } else if (L2 == 4) {
                        int c = 0, un = -1;
                        for (int k = 0; k < 4; ++k) {
                            int vk = g->fverts[f2][k];
                            if ((pl >> vk) & 1) c++;
                            else un = vk;
                        }
                        if (c == 3) {
                            pl |= (1U << un);
                            cnt++;
                            prog = 1;
                        }
                    }
                }
            }
            if (cnt > best_cnt) {
                best_cnt = cnt;
                best_a = a;
                best_b = b;
            }
        }
    }
    *seed_a = best_a;
    *seed_b = best_b;
    *rigid_count_out = best_cnt;
}

/* Check all placed pairs against edge/non-edge constraints. Returns 0 on certified contradiction. */
static int check_placed_3d(const Graph *g, const BnBNode *nd) {
    for (int i = 0; i < g->n; ++i) {
        if (!((nd->placed >> i) & 1U)) continue;
        /* Sanity: norm^2 must contain 1 */
        Ival n2 = ivec_norm2(nd->pos[i]);
        if (n2.hi < 1.0 - 1e-9 || n2.lo > 1.0 + 1e-9) return 0;
        for (int j = i + 1; j < g->n; ++j) {
            if (!((nd->placed >> j) & 1U)) continue;
            Ival dot = ivec_dot(nd->pos[i], nd->pos[j]);
            if ((g->adj_mask[i] >> j) & 1U) {
                /* Edge: dot must intersect u */
                if (dot.hi < nd->u.lo || dot.lo > nd->u.hi) return 0;
            } else {
                /* Non-edge: dot <= u, so dot.lo > u.hi is certified contradiction */
                if (dot.lo > nd->u.hi) return 0;
            }
        }
    }
    return 1;
}

/* Place 3rd vertex c of oriented 3-gon (a, b, c) where c is CCW from a around b
 * (matching walk_faces CW neighbor list -> pos-1 step): along (pb x pa). */
static int place_triangle_3d(Ival u, IVec3 pa, IVec3 pb, IVec3 *pc_out) {
    Ival one_p_u = iv_add(iv_point(1.0), u);
    Ival c1;
    if (!iv_div(u, one_p_u, &c1)) return 0;
    Ival one_p_2u = iv_add(iv_point(1.0), iv_mul(iv_point(2.0), u));
    Ival sq;
    if (!iv_sqrt(one_p_2u, &sq)) return 0;
    Ival c2;
    if (!iv_div(sq, one_p_u, &c2)) return 0;
    IVec3 sum = ivec_add(pa, pb);
    IVec3 crs = ivec_cross(pb, pa);
    *pc_out = ivec_add(ivec_scale(c1, sum), ivec_scale(c2, crs));
    return 1;
}

/* Place 4th vertex e of 4-gon (a, b, c, e) where a, b, c are placed (a, c opposite) */
static int place_rhombus_3d(IVec3 pa, IVec3 pb, IVec3 pc, IVec3 *pe_out) {
    IVec3 n = ivec_cross(pa, pc);
    Ival n2 = ivec_norm2(n);
    if (n2.lo <= 1e-12) return 0; /* too wide/degenerate to apply safely */
    Ival bn = ivec_dot(pb, n);
    Ival two_bn = iv_mul(iv_point(2.0), bn);
    Ival coef;
    if (!iv_div(two_bn, n2, &coef)) return 0;
    *pe_out = ivec_sub(pb, ivec_scale(coef, n));
    return 1;
}

/* Place w adjacent to a on face (..., w, a, b, ...) given placed pa, pb and corner angle th at a.
 * In CW neighbor order (walk_faces steps pos-1 = CCW from incoming w to outgoing b),
 * w is CW from b around outward normal pa: pw = u*pa + sqrt(1-u^2)*(cos(th)*e1 - sin(th)*e2),
 * where e1 = (pb - u*pa)/sqrt(1-u^2), e2 = pa x e1. */
static int place_hinge_3d(Ival u, IVec3 pa, IVec3 pb, Ival th, IVec3 *pw_out) {
    Ival one_m_u2 = iv_sub(iv_point(1.0), iv_sqr(u));
    Ival s;
    if (!iv_sqrt(one_m_u2, &s) || s.lo <= 1e-12) return 0;
    IVec3 raw_e1 = ivec_sub(pb, ivec_scale(u, pa));
    Ival inv_s;
    if (!iv_div(iv_point(1.0), s, &inv_s)) return 0;
    IVec3 e1 = ivec_scale(inv_s, raw_e1);
    IVec3 e2 = ivec_cross(pa, e1);
    Ival cth = iv_cos_0_pi(th);
    Ival sth = iv_sin_0_pi(th);
    IVec3 tang = ivec_sub(ivec_scale(cth, e1), ivec_scale(sth, e2));
    *pw_out = ivec_add(ivec_scale(u, pa), ivec_scale(s, tang));
    return 1;
}

/* Rigid 3D propagation (R1 triangles + R2 rhombi + pairwise checks). Returns 0 on certified contradiction. */
static int propagate_3d(const Graph *g, BnBNode *nd) {
    if (!check_placed_3d(g, nd)) return 0;
    int prog = 1;
    while (prog) {
        prog = 0;
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L == 3) {
                for (int t = 0; t < 3; ++t) {
                    int a = g->fverts[fid][t];
                    int b = g->fverts[fid][(t + 1) % 3];
                    int c = g->fverts[fid][(t + 2) % 3];
                    if (((nd->placed >> a) & 1U) && ((nd->placed >> b) & 1U) && !((nd->placed >> c) & 1U)) {
                        IVec3 pc;
                        if (!place_triangle_3d(nd->u, nd->pos[a], nd->pos[b], &pc)) return 0;
                        nd->pos[c] = pc;
                        nd->placed |= (1U << c);
                        if (!check_placed_3d(g, nd)) return 0;
                        prog = 1;
                    }
                }
            } else if (L == 4) {
                for (int t = 0; t < 4; ++t) {
                    int a = g->fverts[fid][t];
                    int b = g->fverts[fid][(t + 1) & 3];
                    int c = g->fverts[fid][(t + 2) & 3];
                    int e = g->fverts[fid][(t + 3) & 3];
                    if (((nd->placed >> a) & 1U) && ((nd->placed >> b) & 1U) &&
                        ((nd->placed >> c) & 1U) && !((nd->placed >> e) & 1U)) {
                        IVec3 pe;
                        if (place_rhombus_3d(nd->pos[a], nd->pos[b], nd->pos[c], &pe)) {
                            nd->pos[e] = pe;
                            nd->placed |= (1U << e);
                            if (!check_placed_3d(g, nd)) return 0;
                            prog = 1;
                        }
                    }
                }
            }
        }
    }
    return 1;
}

static inline double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

/* Stage 3 B&B return codes:
 *   1 = certified refutation (rigid, 0 angle splits)
 *   2 = certified refutation (B&B with splits)
 *   0 = unresolved / hit node or time cap */
static int run_stage3_3d(
    const Graph *g,
    Ival u_root,
    int max_nodes,
    double max_ms,
    int *nodes_used,
    int *seed_a_out,
    int *seed_b_out,
    int *rigid_cnt_out,
    BnBNode *best_surviving_out)
{
    int sa, sb, rcnt;
    choose_seed_edge(g, &sa, &sb, &rcnt);
    *seed_a_out = sa;
    *seed_b_out = sb;
    *rigid_cnt_out = rcnt;

    double t0 = now_ms();
    static BnBNode stack[64];
    int sp = 0;

    BnBNode root;
    memset(&root, 0, sizeof(root));
    root.u = u_root;
    init_angle_box(g, u_root, &root.abox);
    root.depth = 0;
    stack[sp++] = root;

    int used = 0;
    int did_angle_split = 0;
    int hit_cap = 0;
    int best_placed_cnt = -1;
    if (best_surviving_out) memset(best_surviving_out, 0, sizeof(*best_surviving_out));

    while (sp > 0) {
        if (used >= max_nodes || (used > 0 && (used & 7) == 0 && (now_ms() - t0) >= max_ms)) {
            hit_cap = 1;
            break;
        }
        BnBNode nd = stack[--sp];
        used++;

        /* 1. Propagate angles */
        if (!propagate_angles(g, nd.u, &nd.abox)) continue;

        /* 2. Seed v0, v1 from scratch for tightest intervals on current u */
        nd.placed = (1U << sa) | (1U << sb);
        nd.pos[sa].x = iv_point(0.0);
        nd.pos[sa].y = iv_point(0.0);
        nd.pos[sa].z = iv_point(1.0);
        Ival one_m_u2 = iv_sub(iv_point(1.0), iv_sqr(nd.u));
        Ival s_u;
        if (!iv_sqrt(one_m_u2, &s_u)) continue;
        nd.pos[sb].x = s_u;
        nd.pos[sb].y = iv_point(0.0);
        nd.pos[sb].z = nd.u;

        /* 3. Rigid 3D propagation */
        if (!propagate_3d(g, &nd)) continue;

        /* 4. Multi-hinge placement loop: commit narrow hinges (<= 0.15 rad) and re-propagate! */
        uint32_t all_mask = (1U << g->n) - 1U;
        int refuted_here = 0;
        int best_fid = -1, best_t = -1, best_var = -1;
        while (nd.placed != all_mask) {
            best_fid = -1; best_t = -1; best_var = -1;
            double best_score = 1e9;
            for (int fid = 0; fid < g->f_total; ++fid) {
                int L = g->flen[fid];
                if (L < 4) continue;
                for (int t = 0; t < L; ++t) {
                    int w = g->fverts[fid][(t + L - 1) % L];
                    int a = g->fverts[fid][t];
                    int b = g->fverts[fid][(t + 1) % L];
                    if (((nd.placed >> a) & 1U) && ((nd.placed >> b) & 1U) && !((nd.placed >> w) & 1U)) {
                        int vi = g->face_var_idx[fid][t];
                        double wid = nd.abox.var[vi].hi - nd.abox.var[vi].lo;
                        double score = wid + (L == 4 ? 0.0 : 2.0);
                        if (score < best_score) {
                            best_score = score;
                            best_fid = fid;
                            best_t = t;
                            best_var = vi;
                        }
                    }
                }
            }
            if (best_fid < 0) break;

            int L = g->flen[best_fid];
            int w = g->fverts[best_fid][(best_t + L - 1) % L];
            int a = g->fverts[best_fid][best_t];
            int b = g->fverts[best_fid][(best_t + 1) % L];
            double var_w = nd.abox.var[best_var].hi - nd.abox.var[best_var].lo;

            IVec3 pw;
            if (place_hinge_3d(nd.u, nd.pos[a], nd.pos[b], nd.abox.var[best_var], &pw)) {
                BnBNode probe = nd;
                probe.pos[w] = pw;
                probe.placed |= (1U << w);
                if (!propagate_3d(g, &probe)) {
                    refuted_here = 1;
                    break;
                }
                if (var_w <= 0.15) {
                    nd = probe; /* commit narrow hinge and keep placing! */
                    continue;
                }
            }
            break; /* wide hinge -> split below */
        }
        if (refuted_here) continue;

        /* Record best surviving placement for Stage 4 warm-start */
        int pcnt = __builtin_popcount(nd.placed);
        if (best_surviving_out && pcnt > best_placed_cnt) {
            best_placed_cnt = pcnt;
            *best_surviving_out = nd;
        }

        /* 5. If all vertices placed and not yet refuted: try splitting u if wide */
        if (nd.placed == all_mask) {
            if (nd.u.hi - nd.u.lo > 1e-4 && sp + 2 <= 64 && nd.depth < 14) {
                double mid = 0.5 * (nd.u.lo + nd.u.hi);
                BnBNode c1 = nd, c2 = nd;
                c1.u = iv_make(nd.u.lo, mid);
                c2.u = iv_make(mid, nd.u.hi);
                c1.depth = c2.depth = nd.depth + 1;
                stack[sp++] = c1;
                stack[sp++] = c2;
                continue;
            }
            hit_cap = 1;
            break;
        }

        if (best_fid < 0 || sp + 2 > 64 || nd.depth >= 14) {
            hit_cap = 1;
            break;
        }

        double var_w = nd.abox.var[best_var].hi - nd.abox.var[best_var].lo;
        double u_w = nd.u.hi - nd.u.lo;
        if (var_w > 1e-4 && var_w >= 4.0 * u_w) {
            did_angle_split = 1;
            double mid = 0.5 * (nd.abox.var[best_var].lo + nd.abox.var[best_var].hi);
            BnBNode c1 = nd, c2 = nd;
            c1.abox.var[best_var] = iv_make(nd.abox.var[best_var].lo, mid);
            c2.abox.var[best_var] = iv_make(mid, nd.abox.var[best_var].hi);
            c1.depth = c2.depth = nd.depth + 1;
            stack[sp++] = c1;
            stack[sp++] = c2;
        } else if (u_w > 1e-5) {
            double mid = 0.5 * (nd.u.lo + nd.u.hi);
            BnBNode c1 = nd, c2 = nd;
            c1.u = iv_make(nd.u.lo, mid);
            c2.u = iv_make(mid, nd.u.hi);
            c1.depth = c2.depth = nd.depth + 1;
            stack[sp++] = c1;
            stack[sp++] = c2;
        } else {
            hit_cap = 1;
            break;
        }
    }

    *nodes_used = used;
    if (hit_cap) return 0;
    return did_angle_split ? 2 : 1;
}

/* ---------------- Stage 4: Uncertified Numerical Optimization Screening ---------------- */
/* Projected gradient descent on S^2 x [u_lo, u_hi] to minimize:
 *   E(p, u) = sum_{e=(i,j)} (dot(i,j) - u)^2 + sum_{non-edge (i,j)} max(0, dot(i,j) - u)^2
 * STRICTLY UNCERTIFIED: NEVER produces certified_refutation! */
static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static inline double rng_uniform(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return (double)((x * 0x2545F4914F6CDD1DULL) >> 11) * (1.0 / 9007199254740992.0);
}

static double eval_and_grad(
    const Graph *g,
    const double P[MAXN][3],
    double u,
    double Gp[MAXN][3],
    double *Gu,
    double *max_edge_err,
    double *max_nonedge_viol)
{
    int n = g->n;
    for (int i = 0; i < n; ++i) Gp[i][0] = Gp[i][1] = Gp[i][2] = 0.0;
    double gu = 0.0;
    double E = 0.0;
    double me = 0.0, mne = 0.0;

    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            double dot = P[i][0]*P[j][0] + P[i][1]*P[j][1] + P[i][2]*P[j][2];
            double diff = dot - u;
            if ((g->adj_mask[i] >> j) & 1U) {
                double ae = fabs(diff);
                if (ae > me) me = ae;
                E += diff * diff;
                double w = 2.0 * diff;
                for (int c = 0; c < 3; ++c) {
                    Gp[i][c] += w * P[j][c];
                    Gp[j][c] += w * P[i][c];
                }
                gu -= w;
            } else if (diff > 0.0) {
                if (diff > mne) mne = diff;
                E += diff * diff;
                double w = 2.0 * diff;
                for (int c = 0; c < 3; ++c) {
                    Gp[i][c] += w * P[j][c];
                    Gp[j][c] += w * P[i][c];
                }
                gu -= w;
            }
        }
    }
    /* Project gradients onto tangent spaces */
    for (int i = 0; i < n; ++i) {
        double dg = Gp[i][0]*P[i][0] + Gp[i][1]*P[i][1] + Gp[i][2]*P[i][2];
        for (int c = 0; c < 3; ++c) Gp[i][c] -= dg * P[i][c];
    }
    *Gu = gu;
    *max_edge_err = me;
    *max_nonedge_viol = mne;
    return E;
}

/* Returns:
 *   1 = feasible_candidate (max_err < 1e-4, max_nonedge < 1e-4)
 *   2 = uncertified_numerical_rejection (best_E > 1e-3 across starts)
 *   0 = unresolved (borderline residual) */
static int run_stage4_numopt(
    const Graph *g,
    Ival u_iv,
    const BnBNode *warm,
    int n_starts,
    int max_iters,
    double *best_E_out,
    double *best_u_out,
    double *best_me_out,
    double *best_mne_out)
{
    int n = g->n;
    double best_E = 1e9;
    double best_u = 0.5 * (u_iv.lo + u_iv.hi);
    double best_me = 1e9, best_mne = 1e9;

    for (int st = 0; st < n_starts; ++st) {
        double P[MAXN][3], Pnew[MAXN][3], Gp[MAXN][3];
        if (st == 0 && warm && warm->placed) {
            uint32_t init_mask = warm->placed;
            for (int i = 0; i < n; ++i) {
                if ((init_mask >> i) & 1U) {
                    double x = 0.5 * (warm->pos[i].x.lo + warm->pos[i].x.hi);
                    double y = 0.5 * (warm->pos[i].y.lo + warm->pos[i].y.hi);
                    double z = 0.5 * (warm->pos[i].z.lo + warm->pos[i].z.hi);
                    double nr = sqrt(x*x + y*y + z*z) + 1e-12;
                    P[i][0] = x / nr; P[i][1] = y / nr; P[i][2] = z / nr;
                }
            }
            /* Iteratively initialize unplaced vertices from average of placed neighbors */
            for (int pass = 0; pass < n; ++pass) {
                int added = 0;
                for (int i = 0; i < n; ++i) {
                    if ((init_mask >> i) & 1U) continue;
                    double sx = 0, sy = 0, sz = 0;
                    int cnt = 0;
                    for (int k = 0; k < g->deg[i]; ++k) {
                        int nb = g->nbr[i][k];
                        if ((init_mask >> nb) & 1U) {
                            sx += P[nb][0]; sy += P[nb][1]; sz += P[nb][2];
                            cnt++;
                        }
                    }
                    if (cnt > 0) {
                        sx += 0.05 * (rng_uniform() * 2.0 - 1.0);
                        sy += 0.05 * (rng_uniform() * 2.0 - 1.0);
                        sz += 0.05 * (rng_uniform() * 2.0 - 1.0);
                        double nr = sqrt(sx*sx + sy*sy + sz*sz) + 1e-12;
                        P[i][0] = sx / nr; P[i][1] = sy / nr; P[i][2] = sz / nr;
                        init_mask |= (1U << i);
                        added = 1;
                    }
                }
                if (!added) break;
            }
            for (int i = 0; i < n; ++i) {
                if (!((init_mask >> i) & 1U)) {
                    double x = rng_uniform() * 2.0 - 1.0;
                    double y = rng_uniform() * 2.0 - 1.0;
                    double z = rng_uniform() * 2.0 - 1.0;
                    double nr = sqrt(x*x + y*y + z*z) + 1e-12;
                    P[i][0] = x / nr; P[i][1] = y / nr; P[i][2] = z / nr;
                }
            }
        } else {
            for (int i = 0; i < n; ++i) {
                double x = rng_uniform() * 2.0 - 1.0;
                double y = rng_uniform() * 2.0 - 1.0;
                double z = rng_uniform() * 2.0 - 1.0;
                double nr = sqrt(x*x + y*y + z*z) + 1e-12;
                P[i][0] = x / nr; P[i][1] = y / nr; P[i][2] = z / nr;
            }
        }
        double u = (st == 0 && warm && warm->placed) ? (0.5 * (warm->u.lo + warm->u.hi))
                 : ((st == 1) ? u_iv.hi : (u_iv.lo + rng_uniform() * (u_iv.hi - u_iv.lo)));
        double gu = 0.0, me = 0.0, mne = 0.0;
        double E = eval_and_grad(g, P, u, Gp, &gu, &me, &mne);
        double lr = 0.15;

        for (int it = 0; it < max_iters; ++it) {
            if (E < 1e-12) break;
            /* Backtracking line search */
            int accepted = 0;
            for (int ls = 0; ls < 8; ++ls) {
                for (int i = 0; i < n; ++i) {
                    double nx = P[i][0] - lr * Gp[i][0];
                    double ny = P[i][1] - lr * Gp[i][1];
                    double nz = P[i][2] - lr * Gp[i][2];
                    double nr = sqrt(nx*nx + ny*ny + nz*nz);
                    Pnew[i][0] = nx / nr; Pnew[i][1] = ny / nr; Pnew[i][2] = nz / nr;
                }
                double unew = u - lr * 0.05 * gu;
                if (unew < u_iv.lo) unew = u_iv.lo;
                if (unew > u_iv.hi) unew = u_iv.hi;
                double Gp2[MAXN][3], gu2, me2, mne2;
                double Enew = eval_and_grad(g, Pnew, unew, Gp2, &gu2, &me2, &mne2);
                if (Enew < E) {
                    memcpy(P, Pnew, sizeof(P));
                    memcpy(Gp, Gp2, sizeof(Gp));
                    u = unew; gu = gu2; E = Enew; me = me2; mne = mne2;
                    lr *= 1.15;
                    if (lr > 0.5) lr = 0.5;
                    accepted = 1;
                    break;
                }
                lr *= 0.5;
            }
            if (!accepted || lr < 1e-9) break;
        }
        if (E < best_E) {
            best_E = E; best_u = u; best_me = me; best_mne = mne;
        }
        if (best_me < 1e-4 && best_mne < 1e-4) break;
    }

    *best_E_out = best_E;
    *best_u_out = best_u;
    *best_me_out = best_me;
    *best_mne_out = best_mne;

    if (best_me < 1e-4 && best_mne < 1e-4) return 1;
    if (best_E > 1e-3) return 2;
    return 0;
}

/* ---------------- Hex encoding & Stats Helpers ---------------- */
static void write_hex(FILE *fp, const unsigned char *buf, size_t len) {
    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < len; ++i) {
        fputc(hex[buf[i] >> 4], fp);
        fputc(hex[buf[i] & 15], fp);
    }
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double pct(const double *arr, size_t n, double p) {
    if (n == 0) return 0.0;
    double idx = p * (double)(n - 1);
    size_t i = (size_t)idx;
    if (i >= n - 1) return arr[n - 1];
    return arr[i] + (idx - (double)i) * (arr[i + 1] - arr[i]);
}

/* Dynamic array for per-graph timing quantiles */
typedef struct {
    double *data;
    size_t len;
    size_t cap;
    double sum;
} TimeArr;

static void ta_push(TimeArr *ta, double v) {
    if (ta->len >= ta->cap) {
        ta->cap = ta->cap ? ta->cap * 2 : 1024;
        ta->data = (double *)realloc(ta->data, ta->cap * sizeof(double));
    }
    ta->data[ta->len++] = v;
    ta->sum += v;
}

/* Feature stratum buckets: by max_face (<=6 vs 7) and by whether f5+f6+f7 == 0 (triquad only) */
typedef struct {
    uint64_t total;
    uint64_t cert_s1;
    uint64_t cert_s2;
    uint64_t cert_s3_rigid;
    uint64_t cert_s3_bnb;
    uint64_t uncert_num;
    uint64_t unresolved;
    uint64_t feasible;
    uint64_t s3_capped;
    double total_ms;
} BucketStats;

int main(int argc, char **argv) {
    int max_bnb_nodes = 128;
    double max_graph_ms = 20.0;
    int s2_u_splits = 3;         /* 2^3 = 8 subintervals */
    int s4_starts = 4;
    int s4_iters = 250;
    int enable_s4 = 1;
    int max_graphs = 0;          /* 0 = unlimited */
    int cert_sample_every = 0;   /* 0 = write all certs if --certs-out given, else every Nth */
    const char *certs_path = NULL;
    const char *unresolved_path = NULL;
    const char *feasible_path = NULL;
    const char *uncert_path = NULL;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--max-bnb-nodes") == 0 && i + 1 < argc) max_bnb_nodes = atoi(argv[++i]);
        else if (strcmp(argv[i], "--max-graph-ms") == 0 && i + 1 < argc) max_graph_ms = atof(argv[++i]);
        else if (strcmp(argv[i], "--s2-u-splits") == 0 && i + 1 < argc) s2_u_splits = atoi(argv[++i]);
        else if (strcmp(argv[i], "--s4-starts") == 0 && i + 1 < argc) s4_starts = atoi(argv[++i]);
        else if (strcmp(argv[i], "--s4-iters") == 0 && i + 1 < argc) s4_iters = atoi(argv[++i]);
        else if (strcmp(argv[i], "--no-s4") == 0) enable_s4 = 0;
        else if (strcmp(argv[i], "--max-graphs") == 0 && i + 1 < argc) max_graphs = atoi(argv[++i]);
        else if (strcmp(argv[i], "--cert-sample-every") == 0 && i + 1 < argc) cert_sample_every = atoi(argv[++i]);
        else if (strcmp(argv[i], "--certs-out") == 0 && i + 1 < argc) certs_path = argv[++i];
        else if (strcmp(argv[i], "--unresolved-out") == 0 && i + 1 < argc) unresolved_path = argv[++i];
        else if (strcmp(argv[i], "--feasible-out") == 0 && i + 1 < argc) feasible_path = argv[++i];
        else if (strcmp(argv[i], "--uncert-out") == 0 && i + 1 < argc) uncert_path = argv[++i];
        else {
            fprintf(stderr, "unknown argument: %s\n", argv[i]);
            return 2;
        }
    }

    FastReader *fr = (FastReader *)malloc(sizeof(FastReader));
    if (!fr) return 2;
    fr->pos = 0; fr->len = 0;

    char hdr[15];
    if (!fr_read_exact(fr, hdr, 15) || memcmp(hdr, ">>planar_code<<", 15) != 0) {
        fprintf(stderr, "invalid planar_code header\n");
        free(fr);
        return 2;
    }

    FILE *fp_certs = certs_path ? fopen(certs_path, "w") : NULL;
    FILE *fp_unres = unresolved_path ? fopen(unresolved_path, "w") : NULL;
    FILE *fp_feas  = feasible_path ? fopen(feasible_path, "w") : NULL;
    FILE *fp_unc   = uncert_path ? fopen(uncert_path, "w") : NULL;

    uint64_t total_input = 0;
    uint64_t cnt_cert_s1 = 0, cnt_cert_s2 = 0, cnt_cert_s3_rigid = 0, cnt_cert_s3_bnb = 0;
    uint64_t cnt_uncert_num = 0, cnt_unresolved = 0, cnt_feasible = 0, cnt_error = 0;
    uint64_t cnt_s3_capped = 0, cnt_certs_written = 0;

    double cpu_s1_ms = 0.0, cpu_s2_ms = 0.0, cpu_s3_ms = 0.0, cpu_s4_ms = 0.0, cert_gen_ms = 0.0;
    uint64_t app_s1 = 0, app_s2 = 0, app_s3 = 0, app_s4 = 0;
    uint64_t total_bnb_nodes = 0;

    TimeArr ta_total = {0};
    BucketStats by_maxf[2] = {{0}}; /* 0: max_face<=6, 1: max_face==7 */
    BucketStats by_f567[2] = {{0}}; /* 0: f5+f6+f7==0, 1: f5+f6+f7>0 */

    int seen_n = -1, mixed_n = 0;
    Graph g;
    static Stage1LP lp;

    while (1) {
        if (max_graphs > 0 && (int)total_input >= max_graphs) break;
        int pr = parse_graph(fr, &g);
        if (pr == 0) break;
        total_input++;
        if (pr < 0) {
            cnt_error++;
            break;
        }
        if (seen_n < 0) seen_n = g.n;
        else if (seen_n != g.n) mixed_n = 1;

        double gt0 = now_ms();
        Ival u_iv = (g.f_cnt[7] > 0) ? iv_make(U_MIN_F7, U_MAX_D) : iv_make(U_MIN_F6, U_MAX_D);
        int mf_idx = (g.f_cnt[7] > 0) ? 1 : 0;
        int f567_idx = (g.f_cnt[5] + g.f_cnt[6] + g.f_cnt[7] > 0) ? 1 : 0;
        by_maxf[mf_idx].total++;
        by_f567[f567_idx].total++;

        /* Stage 1: Linear Angle System + Certified Farkas Dual */
        app_s1++;
        double t1 = now_ms();
        int s1_ref = solve_stage1_lp(&g, u_iv, &lp);
        cpu_s1_ms += (now_ms() - t1);

        if (s1_ref) {
            cnt_cert_s1++;
            by_maxf[mf_idx].cert_s1++;
            by_f567[f567_idx].cert_s1++;
            if (fp_certs && (cert_sample_every == 0 || (cnt_cert_s1 % (uint64_t)cert_sample_every == 1))) {
                double tc0 = now_ms();
                fprintf(fp_certs, "{\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"stage\":\"S1_angle_lp\",\"u\":[%.12f,%.12f],\"margin\":%.6e,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, u_iv.lo, u_iv.hi, lp.cert_margin);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\",\"y\":[");
                int first = 1;
                for (int r = 0; r < lp.nrows; ++r) {
                    if (lp.y_cert[r] > 0.0) {
                        fprintf(fp_certs, "%s[%d,%.17g]", first ? "" : ",", r, lp.y_cert[r]);
                        first = 0;
                    }
                }
                fprintf(fp_certs, "]}\n");
                cert_gen_ms += (now_ms() - tc0);
                cnt_certs_written++;
            }
            double gdt = now_ms() - gt0;
            ta_push(&ta_total, gdt);
            by_maxf[mf_idx].total_ms += gdt;
            by_f567[f567_idx].total_ms += gdt;
            continue;
        }

        /* Stage 2: Exact Nonlinear Rhombus + Vertex-Sum Interval Propagation */
        app_s2++;
        double t2 = now_ms();
        int sub_tested = 0;
        int s2_ref = run_stage2_prop(&g, u_iv, s2_u_splits, &sub_tested);
        cpu_s2_ms += (now_ms() - t2);

        if (s2_ref) {
            cnt_cert_s2++;
            by_maxf[mf_idx].cert_s2++;
            by_f567[f567_idx].cert_s2++;
            if (fp_certs && (cert_sample_every == 0 || (cnt_cert_s2 % (uint64_t)cert_sample_every == 1))) {
                double tc0 = now_ms();
                fprintf(fp_certs, "{\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"stage\":\"S2_interval_prop\",\"u\":[%.12f,%.12f],\"u_splits\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, u_iv.lo, u_iv.hi, s2_u_splits);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\"}\n");
                cert_gen_ms += (now_ms() - tc0);
                cnt_certs_written++;
            }
            double gdt = now_ms() - gt0;
            ta_push(&ta_total, gdt);
            by_maxf[mf_idx].total_ms += gdt;
            by_f567[f567_idx].total_ms += gdt;
            continue;
        }

        /* Stage 3: 3D Spherical Interval Propagation & Bounded B&B */
        app_s3++;
        double t3 = now_ms();
        int nodes_used = 0, sa = 0, sb = 0, rcnt = 0;
        BnBNode warm_node;
        int s3_res = run_stage3_3d(&g, u_iv, max_bnb_nodes, max_graph_ms, &nodes_used, &sa, &sb, &rcnt, &warm_node);
        cpu_s3_ms += (now_ms() - t3);
        total_bnb_nodes += (uint64_t)nodes_used;

        if (s3_res == 1 || s3_res == 2) {
            if (s3_res == 1) {
                cnt_cert_s3_rigid++;
                by_maxf[mf_idx].cert_s3_rigid++;
                by_f567[f567_idx].cert_s3_rigid++;
            } else {
                cnt_cert_s3_bnb++;
                by_maxf[mf_idx].cert_s3_bnb++;
                by_f567[f567_idx].cert_s3_bnb++;
            }
            uint64_t s3_tot = cnt_cert_s3_rigid + cnt_cert_s3_bnb;
            if (fp_certs && (cert_sample_every == 0 || (s3_tot % (uint64_t)cert_sample_every == 1))) {
                double tc0 = now_ms();
                fprintf(fp_certs, "{\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"stage\":\"%s\",\"u\":[%.12f,%.12f],\"seed\":[%d,%d],\"rigid_cnt\":%d,\"nodes\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f,
                        (s3_res == 1) ? "S3_rigid_3d_ia" : "S3_bnb_3d_ia",
                        u_iv.lo, u_iv.hi, sa, sb, rcnt, nodes_used);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\"}\n");
                cert_gen_ms += (now_ms() - tc0);
                cnt_certs_written++;
            }
            double gdt = now_ms() - gt0;
            ta_push(&ta_total, gdt);
            by_maxf[mf_idx].total_ms += gdt;
            by_f567[f567_idx].total_ms += gdt;
            continue;
        }

        /* Stage 3 hit node/time cap */
        cnt_s3_capped++;
        by_maxf[mf_idx].s3_capped++;
        by_f567[f567_idx].s3_capped++;

        /* Stage 4: Uncertified Numerical Screening */
        if (!enable_s4) {
            cnt_unresolved++;
            by_maxf[mf_idx].unresolved++;
            by_f567[f567_idx].unresolved++;
            if (fp_unres) {
                fprintf(fp_unres, "{\"idx\":%llu,\"n\":%d,\"e\":%d,\"max_f\":%d,\"f\":[%d,%d,%d,%d,%d],\"rigid_cnt\":%d,\"bnb_nodes\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.e, g.max_f,
                        g.f_cnt[3], g.f_cnt[4], g.f_cnt[5], g.f_cnt[6], g.f_cnt[7], rcnt, nodes_used);
                write_hex(fp_unres, g.raw, g.raw_len);
                fprintf(fp_unres, "\"}\n");
            }
        } else {
            app_s4++;
            double t4 = now_ms();
            double best_E = 0, best_u = 0, best_me = 0, best_mne = 0;
            int s4_res = run_stage4_numopt(&g, u_iv, &warm_node, s4_starts, s4_iters, &best_E, &best_u, &best_me, &best_mne);
            cpu_s4_ms += (now_ms() - t4);

            if (s4_res == 1) {
                cnt_feasible++;
                by_maxf[mf_idx].feasible++;
                by_f567[f567_idx].feasible++;
                if (fp_feas) {
                    fprintf(fp_feas, "{\"idx\":%llu,\"n\":%d,\"e\":%d,\"max_f\":%d,\"f\":[%d,%d,%d,%d,%d],\"u_est\":%.10f,\"best_E\":%.3e,\"max_edge_err\":%.3e,\"max_nonedge_viol\":%.3e,\"pc_hex\":\"",
                            (unsigned long long)(total_input - 1), g.n, g.e, g.max_f,
                            g.f_cnt[3], g.f_cnt[4], g.f_cnt[5], g.f_cnt[6], g.f_cnt[7],
                            best_u, best_E, best_me, best_mne);
                    write_hex(fp_feas, g.raw, g.raw_len);
                    fprintf(fp_feas, "\"}\n");
                }
            } else if (s4_res == 2) {
                cnt_uncert_num++;
                by_maxf[mf_idx].uncert_num++;
                by_f567[f567_idx].uncert_num++;
                if (fp_unc) {
                    fprintf(fp_unc, "{\"idx\":%llu,\"n\":%d,\"e\":%d,\"max_f\":%d,\"f\":[%d,%d,%d,%d,%d],\"best_E\":%.3e,\"pc_hex\":\"",
                            (unsigned long long)(total_input - 1), g.n, g.e, g.max_f,
                            g.f_cnt[3], g.f_cnt[4], g.f_cnt[5], g.f_cnt[6], g.f_cnt[7], best_E);
                    write_hex(fp_unc, g.raw, g.raw_len);
                    fprintf(fp_unc, "\"}\n");
                }
            } else {
                cnt_unresolved++;
                by_maxf[mf_idx].unresolved++;
                by_f567[f567_idx].unresolved++;
                if (fp_unres) {
                    fprintf(fp_unres, "{\"idx\":%llu,\"n\":%d,\"e\":%d,\"max_f\":%d,\"f\":[%d,%d,%d,%d,%d],\"best_E\":%.3e,\"pc_hex\":\"",
                            (unsigned long long)(total_input - 1), g.n, g.e, g.max_f,
                            g.f_cnt[3], g.f_cnt[4], g.f_cnt[5], g.f_cnt[6], g.f_cnt[7], best_E);
                    write_hex(fp_unres, g.raw, g.raw_len);
                    fprintf(fp_unres, "\"}\n");
                }
            }
        }

        double gdt = now_ms() - gt0;
        ta_push(&ta_total, gdt);
        by_maxf[mf_idx].total_ms += gdt;
        by_f567[f567_idx].total_ms += gdt;
    }

    if (fp_certs) fclose(fp_certs);
    if (fp_unres) fclose(fp_unres);
    if (fp_feas) fclose(fp_feas);
    if (fp_unc) fclose(fp_unc);
    free(fr);

    uint64_t total_certified = cnt_cert_s1 + cnt_cert_s2 + cnt_cert_s3_rigid + cnt_cert_s3_bnb;
    uint64_t total_accounted = total_certified + cnt_uncert_num + cnt_unresolved + cnt_feasible + cnt_error;
    int conservation_ok = (total_accounted == total_input);

    if (ta_total.len > 0) {
        qsort(ta_total.data, ta_total.len, sizeof(double), cmp_double);
    }
    double mean_ms = ta_total.len ? (ta_total.sum / (double)ta_total.len) : 0.0;

    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    double cpu_sec = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6
                   + (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;

    printf("{\n");
    printf("  \"n\": %d,\n", mixed_n ? -1 : seen_n);
    printf("  \"k\": %d,\n", (seen_n >= 0 && seen_n <= 17 && !mixed_n) ? (17 - seen_n) : -1);
    printf("  \"total_input\": %llu,\n", (unsigned long long)total_input);
    printf("  \"total_accounted\": %llu,\n", (unsigned long long)total_accounted);
    printf("  \"conservation_ok\": %s,\n", conservation_ok ? "true" : "false");
    printf("  \"outcomes\": {\n");
    printf("    \"certified_refutation\": %llu,\n", (unsigned long long)total_certified);
    printf("    \"uncertified_numerical_rejection\": %llu,\n", (unsigned long long)cnt_uncert_num);
    printf("    \"unresolved\": %llu,\n", (unsigned long long)cnt_unresolved);
    printf("    \"feasible_candidate\": %llu,\n", (unsigned long long)cnt_feasible);
    printf("    \"error\": %llu\n", (unsigned long long)cnt_error);
    printf("  },\n");
    printf("  \"stages\": {\n");
    printf("    \"S1_angle_lp\": {\"applied\": %llu, \"certified\": %llu, \"time_ms\": %.3f},\n",
           (unsigned long long)app_s1, (unsigned long long)cnt_cert_s1, cpu_s1_ms);
    printf("    \"S2_interval_prop\": {\"applied\": %llu, \"certified\": %llu, \"time_ms\": %.3f},\n",
           (unsigned long long)app_s2, (unsigned long long)cnt_cert_s2, cpu_s2_ms);
    printf("    \"S3_3d_ia_bnb\": {\"applied\": %llu, \"certified_rigid\": %llu, \"certified_bnb\": %llu, \"capped\": %llu, \"total_bnb_nodes\": %llu, \"time_ms\": %.3f},\n",
           (unsigned long long)app_s3, (unsigned long long)cnt_cert_s3_rigid,
           (unsigned long long)cnt_cert_s3_bnb, (unsigned long long)cnt_s3_capped,
           (unsigned long long)total_bnb_nodes, cpu_s3_ms);
    printf("    \"S4_numopt_screen\": {\"applied\": %llu, \"feasible\": %llu, \"uncertified_rejected\": %llu, \"unresolved\": %llu, \"time_ms\": %.3f}\n",
           (unsigned long long)app_s4, (unsigned long long)cnt_feasible,
           (unsigned long long)cnt_uncert_num, (unsigned long long)cnt_unresolved, cpu_s4_ms);
    printf("  },\n");
    printf("  \"timing_ms\": {\n");
    printf("    \"mean\": %.6f,\n", mean_ms);
    printf("    \"median\": %.6f,\n", pct(ta_total.data, ta_total.len, 0.50));
    printf("    \"p90\": %.6f,\n", pct(ta_total.data, ta_total.len, 0.90));
    printf("    \"p95\": %.6f,\n", pct(ta_total.data, ta_total.len, 0.95));
    printf("    \"p99\": %.6f,\n", pct(ta_total.data, ta_total.len, 0.99));
    printf("    \"max\": %.6f\n", ta_total.len ? ta_total.data[ta_total.len - 1] : 0.0);
    printf("  },\n");
    printf("  \"stratified_by_max_face\": {\n");
    for (int i = 0; i < 2; ++i) {
        const BucketStats *b = &by_maxf[i];
        uint64_t cert = b->cert_s1 + b->cert_s2 + b->cert_s3_rigid + b->cert_s3_bnb;
        printf("    \"%s\": {\"total\": %llu, \"certified\": %llu, \"s1\": %llu, \"s2\": %llu, \"s3_rigid\": %llu, \"s3_bnb\": %llu, \"s3_capped\": %llu, \"uncert_num\": %llu, \"unresolved\": %llu, \"feasible\": %llu, \"total_ms\": %.3f}%s\n",
               i == 0 ? "max_face_le_6" : "max_face_eq_7",
               (unsigned long long)b->total, (unsigned long long)cert,
               (unsigned long long)b->cert_s1, (unsigned long long)b->cert_s2,
               (unsigned long long)b->cert_s3_rigid, (unsigned long long)b->cert_s3_bnb,
               (unsigned long long)b->s3_capped, (unsigned long long)b->uncert_num,
               (unsigned long long)b->unresolved, (unsigned long long)b->feasible,
               b->total_ms, i == 0 ? "," : "");
    }
    printf("  },\n");
    printf("  \"stratified_by_large_faces\": {\n");
    for (int i = 0; i < 2; ++i) {
        const BucketStats *b = &by_f567[i];
        uint64_t cert = b->cert_s1 + b->cert_s2 + b->cert_s3_rigid + b->cert_s3_bnb;
        printf("    \"%s\": {\"total\": %llu, \"certified\": %llu, \"s1\": %llu, \"s2\": %llu, \"s3_rigid\": %llu, \"s3_bnb\": %llu, \"s3_capped\": %llu, \"uncert_num\": %llu, \"unresolved\": %llu, \"feasible\": %llu, \"total_ms\": %.3f}%s\n",
               i == 0 ? "triquad_only" : "has_567_gon",
               (unsigned long long)b->total, (unsigned long long)cert,
               (unsigned long long)b->cert_s1, (unsigned long long)b->cert_s2,
               (unsigned long long)b->cert_s3_rigid, (unsigned long long)b->cert_s3_bnb,
               (unsigned long long)b->s3_capped, (unsigned long long)b->uncert_num,
               (unsigned long long)b->unresolved, (unsigned long long)b->feasible,
               b->total_ms, i == 0 ? "," : "");
    }
    printf("  },\n");
    printf("  \"certs_written\": %llu,\n", (unsigned long long)cnt_certs_written);
    printf("  \"cert_gen_ms\": %.3f,\n", cert_gen_ms);
    printf("  \"cpu_sec\": %.6f,\n", cpu_sec);
    printf("  \"peak_rss_raw\": %ld\n", ru.ru_maxrss);
    printf("}\n");

    free(ta_total.data);
    return (conservation_ok && cnt_error == 0) ? 0 : 3;
}
