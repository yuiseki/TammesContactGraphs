/* M7b Certified Low-Dimensional Residual Solver (Certificate Schema: m2-v3.0).
 *
 * Extends M6f/M7a m2_geometric_refuter_v2.c with:
 *   - Track B1: Optimal R1+R2+R3 seed selection minimizing remaining hinge dimension
 *   - Track B2: 3D-to-angle feedback contraction (placed consecutive face vertices
 *               tighten angle intervals and re-trigger Stage 2 nonlinear propagation)
 *   - Track B3: Root LP-OBBT (Farkas-sound variable tightening) & node-level LP Farkas
 *               leaves (`TNODE_LP_LEAF`) verified in exact GMP mpq_t
 *   - Track B4: Deeper adaptive hinge/u/R3 split-tree search (`MAX_TREE_NODES = 16384`)
 *               emitting zero-search `m2-v3.0` split-tree certificates
 *   - Track C4: Certified Danzer N=17 Gram-ball closure leaf (`TNODE_DANZER_BALL`)
 *               connecting to Lean 4 theorem `danzer17_gram_bridge_local_optimality`
 *               (deltaGramDanzer = 1/2000000)
 *   - Track D:  Certified rattler capacity refutation (`S0_rattler_cap` when k=17-n>0,
 *               f7==0, f6<k) and forced-rattler disjoint-cap angle-sum lower bound
 *               (`PF_RATTLER_OCC`, bit 8 = 256)
 *
 * Build with strict IEEE-754 flags:
 *   cc -O3 -ffp-contract=off -fno-fast-math -Wall -Wextra -o build/m7b_residual_solver scripts/m7b_residual_solver.c -lm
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
#define MAX_TREE_NODES 16384

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define ST_OK       0
#define ST_CONTRA   1
#define ST_NUM_FAIL (-1)

/* Poly-flag bits */
#define PF_P1A_CAP_UB    (1 << 0)
#define PF_P1B_REG_UB    (1 << 1)
#define PF_P2A_5GON_LB   (1 << 2)
#define PF_P2B_5GON_ADJ  (1 << 3)
#define PF_P3_R3_CLOSE   (1 << 4)
#define PF_P4_CHAIN_ADJ  (1 << 5)
#define PF_P5_4CHAIN_LB  (1 << 6)
#define PF_P6_6GON_CERT  (1 << 7)
#define PF_RATTLER_OCC   (1 << 8)
#define PF_M7A_ALL       255
#define PF_M7B_ALL       511

static const double U_MIN_F6 = 0.599999999999;
static const double U_MIN_F7 = 0.623489801857;
static const double U_MAX_D  = 0.628094415072;

static const double FIVE_GON_SUM_LB   = 10.71;
static const double FIVE_GON_ADJ_LB   = 3.59;
static const double FIVE_GON_ADJ_UB   = 4.84;
static const double FOUR_CHAIN_SUM_LB = 5.87;
static const double SIX_GON_SUM_LB    = 14.20;
static const double SIX_GON_ADJ_LB    = 3.95;
static const double SIX_GON_ADJ_UB    = 6.05;
static const double SIX_GON_TRI_LB    = 6.80;
static const double SIX_GON_TRI_UB    = 8.30;
static const double SIX_GON_ALT_LB    = 5.50;

/* Lean 4 M4 Danzer17/LocalOpt.lean: deltaGramDanzer = 1/2000000 = 5e-7; conservative margin for 128-bit MPFR */
static const double DELTA_GRAM_SAFE   = 4.8e-7;

/* ---------------- Strict Outward-Rounded Interval Arithmetic ---------------- */
typedef struct {
    double lo;
    double hi;
} Ival;

static inline double rd_down(double x) { return isfinite(x) ? nextafter(x, -INFINITY) : x; }
static inline double rd_up(double x)   { return isfinite(x) ? nextafter(x, INFINITY)  : x; }

static inline double rd_down_trans(double x) {
    if (!isfinite(x)) return x;
    double y = x;
    for (int i = 0; i < 4; ++i) y = nextafter(y, -INFINITY);
    return y;
}
static inline double rd_up_trans(double x) {
    if (!isfinite(x)) return x;
    double y = x;
    for (int i = 0; i < 4; ++i) y = nextafter(y, INFINITY);
    return y;
}

static inline Ival iv_make(double lo, double hi) { Ival r = {lo, hi}; return r; }
static inline Ival iv_point(double x)            { Ival r = {x, x}; return r; }
static inline int  iv_finite(Ival a)             { return isfinite(a.lo) && isfinite(a.hi); }
static inline int  iv_empty(Ival a)              { return isfinite(a.lo) && isfinite(a.hi) && (a.lo > a.hi); }
static inline Ival iv_inter(Ival a, Ival b)      { return iv_make(a.lo > b.lo ? a.lo : b.lo, a.hi < b.hi ? a.hi : b.hi); }
static inline Ival iv_add(Ival a, Ival b)        { return iv_make(rd_down(a.lo + b.lo), rd_up(a.hi + b.hi)); }
static inline Ival iv_sub(Ival a, Ival b)        { return iv_make(rd_down(a.lo - b.hi), rd_up(a.hi - b.lo)); }

static inline Ival iv_mul(Ival a, Ival b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double lo = p1 < p2 ? p1 : p2; if (p3 < lo) lo = p3; if (p4 < lo) lo = p4;
    double hi = p1 > p2 ? p1 : p2; if (p3 > hi) hi = p3; if (p4 > hi) hi = p4;
    return iv_make(rd_down(lo), rd_up(hi));
}

static inline Ival iv_sqr(Ival a) {
    if (!iv_finite(a)) return iv_make(NAN, NAN);
    if (a.lo >= 0.0) return iv_make(rd_down(a.lo * a.lo), rd_up(a.hi * a.hi));
    if (a.hi <= 0.0) return iv_make(rd_down(a.hi * a.hi), rd_up(a.lo * a.lo));
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_make(0.0, rd_up(m * m));
}

static inline int iv_div_safe(Ival a, Ival b, Ival *out) {
    if (!iv_finite(a) || !iv_finite(b)) return ST_NUM_FAIL;
    if (b.lo <= 0.0 && b.hi >= 0.0) return ST_NUM_FAIL;
    Ival inv = iv_make(rd_down(1.0 / b.hi), rd_up(1.0 / b.lo));
    Ival r = iv_mul(a, inv);
    if (!iv_finite(r)) return ST_NUM_FAIL;
    *out = r;
    return ST_OK;
}

static inline int iv_sqrt_safe(Ival a, Ival *out) {
    if (!iv_finite(a)) return ST_NUM_FAIL;
    if (a.hi < 0.0) return ST_CONTRA;
    double lo = (a.lo <= 0.0) ? 0.0 : rd_down_trans(sqrt(a.lo));
    if (lo < 0.0) lo = 0.0;
    double hi = rd_up_trans(sqrt(a.hi));
    if (!isfinite(lo) || !isfinite(hi)) return ST_NUM_FAIL;
    *out = iv_make(lo, hi);
    return ST_OK;
}

static inline int iv_acos_safe(Ival a, Ival *out) {
    if (!iv_finite(a)) return ST_NUM_FAIL;
    if (a.hi < -1.0 || a.lo > 1.0) return ST_CONTRA;
    double clo = a.lo < -1.0 ? -1.0 : a.lo;
    double chi = a.hi > 1.0 ? 1.0 : a.hi;
    double lo = rd_down_trans(acos(chi));
    double hi = rd_up_trans(acos(clo));
    if (lo < 0.0) lo = 0.0;
    double pi_hi = rd_up_trans(M_PI);
    if (hi > pi_hi) hi = pi_hi;
    if (!isfinite(lo) || !isfinite(hi)) return ST_NUM_FAIL;
    *out = iv_make(lo, hi);
    return ST_OK;
}

static inline int iv_asin_safe(Ival a, Ival *out) {
    if (!iv_finite(a)) return ST_NUM_FAIL;
    if (a.hi < -1.0 || a.lo > 1.0) return ST_CONTRA;
    double clo = a.lo < -1.0 ? -1.0 : a.lo;
    double chi = a.hi > 1.0 ? 1.0 : a.hi;
    double lo = rd_down_trans(asin(clo));
    double hi = rd_up_trans(asin(chi));
    if (!isfinite(lo) || !isfinite(hi)) return ST_NUM_FAIL;
    *out = iv_make(lo, hi);
    return ST_OK;
}

static inline Ival iv_cos_0_pi(Ival th) {
    if (!iv_finite(th)) return iv_make(NAN, NAN);
    double pi_hi = rd_up_trans(M_PI);
    double a = th.lo < 0.0 ? 0.0 : (th.lo > pi_hi ? pi_hi : th.lo);
    double b = th.hi < 0.0 ? 0.0 : (th.hi > pi_hi ? pi_hi : th.hi);
    double lo = rd_down_trans(cos(b));
    double hi = rd_up_trans(cos(a));
    if (lo < -1.0) lo = -1.0;
    if (hi > 1.0) hi = 1.0;
    return iv_make(lo, hi);
}

static inline Ival iv_sin_0_pi(Ival th) {
    if (!iv_finite(th)) return iv_make(NAN, NAN);
    double pi_hi = rd_up_trans(M_PI);
    double a = th.lo < 0.0 ? 0.0 : (th.lo > pi_hi ? pi_hi : th.lo);
    double b = th.hi < 0.0 ? 0.0 : (th.hi > pi_hi ? pi_hi : th.hi);
    double sa = sin(a), sb = sin(b);
    double lo = rd_down_trans(sa < sb ? sa : sb);
    double hi = rd_up_trans(sa > sb ? sa : sb);
    if (a <= M_PI * 0.5 && b >= M_PI * 0.5) hi = 1.0;
    if (lo < 0.0) lo = 0.0;
    if (hi > 1.0) hi = 1.0;
    return iv_make(lo, hi);
}

static inline int iv_alpha_safe(Ival u, Ival *out) {
    Ival ratio;
    if (iv_div_safe(u, iv_add(iv_point(1.0), u), &ratio) != ST_OK) return ST_NUM_FAIL;
    return iv_acos_safe(ratio, out);
}

static inline int iv_theta_sq_safe(Ival u, Ival *out) {
    Ival ratio;
    if (iv_div_safe(iv_sub(u, iv_point(1.0)), iv_add(iv_point(1.0), u), &ratio) != ST_OK) return ST_NUM_FAIL;
    return iv_acos_safe(ratio, out);
}

static double compute_cap_sum_ub(int L, double u_lo) {
    Ival t_iv;
    if (iv_acos_safe(iv_point(u_lo), &t_iv) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival two_pi = iv_make(rd_down_trans(2.0 * M_PI), rd_up_trans(2.0 * M_PI));
    Ival p = iv_mul(iv_point((double)L), t_iv);
    if (p.hi >= two_pi.lo) return rd_up_trans((double)L * M_PI);
    Ival r;
    if (iv_div_safe(p, two_pi, &r) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival one_m_r2 = iv_sub(iv_point(1.0), iv_sqr(r));
    if (one_m_r2.lo <= 0.0) return rd_up_trans((double)L * M_PI);
    Ival sq;
    if (iv_sqrt_safe(one_m_r2, &sq) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival area = iv_mul(two_pi, iv_sub(iv_point(1.0), sq));
    Ival base = iv_mul(iv_point((double)(L - 2)), iv_make(rd_down_trans(M_PI), rd_up_trans(M_PI)));
    Ival tot = iv_add(base, area);
    return rd_up(tot.hi + 1e-12);
}

static double compute_reg_poly_sum_ub(int L, double u_lo) {
    Ival t_iv;
    if (iv_acos_safe(iv_point(u_lo), &t_iv) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival cos_ht = iv_cos_0_pi(iv_mul(iv_point(0.5), t_iv));
    Ival pi_iv = iv_make(rd_down_trans(M_PI), rd_up_trans(M_PI));
    Ival pi_over_L;
    if (iv_div_safe(pi_iv, iv_point((double)L), &pi_over_L) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival ratio;
    if (iv_div_safe(iv_cos_0_pi(pi_over_L), cos_ht, &ratio) != ST_OK) return rd_up_trans((double)L * M_PI);
    if (ratio.hi >= 1.0) return rd_up_trans((double)L * M_PI);
    Ival ang;
    if (iv_asin_safe(ratio, &ang) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival tot = iv_mul(iv_point(2.0 * (double)L), ang);
    return rd_up(tot.hi + 1e-12);
}

/* Track D: Disjoint-cap angle-sum lower bound for an L-gon forced to contain >= r_min rattlers:
 *   Area(F) = S - (L-2)*pi >= (S + 2*pi*r_min)*(1 - cos(t/2))
 *   => S >= ((L - 2 + 2*r_min)*pi) / cos(t/2) - 2*pi*r_min,
 * where cos(t/2) = sqrt((1+u)/2). Strictly decreasing in u, so evaluate at u_hi! */
static double compute_rattler_face_sum_lb(int L, int r_min, double u_hi) {
    if (r_min <= 0) return 0.0;
    Ival u_iv = iv_point(u_hi);
    Ival half_1pu = iv_mul(iv_point(0.5), iv_add(iv_point(1.0), u_iv));
    Ival cos_ht;
    if (iv_sqrt_safe(half_1pu, &cos_ht) != ST_OK) return 0.0;
    Ival pi_iv = iv_make(rd_down_trans(M_PI), rd_up_trans(M_PI));
    Ival num = iv_mul(iv_point((double)(L - 2 + 2 * r_min)), pi_iv);
    Ival q;
    if (iv_div_safe(num, cos_ht, &q) != ST_OK) return 0.0;
    Ival sub_term = iv_mul(iv_point((double)(2 * r_min)), pi_iv);
    Ival lb_iv = iv_sub(q, sub_term);
    if (!iv_finite(lb_iv)) return 0.0;
    return rd_down(lb_iv.lo - 1e-12);
}

static inline int iv_rhombus_partner_safe(Ival u, Ival th1, Ival *th2_out) {
    Ival u2 = iv_sqr(u);
    Ival one_m_u2 = iv_sub(iv_point(1.0), u2);
    Ival c1 = iv_add(u2, iv_mul(one_m_u2, iv_cos_0_pi(th1)));
    Ival one_p_c2;
    if (iv_div_safe(iv_mul(iv_point(4.0), u2), iv_add(iv_point(1.0), c1), &one_p_c2) != ST_OK) return ST_NUM_FAIL;
    Ival c2 = iv_sub(one_p_c2, iv_point(1.0));
    Ival cth2;
    if (iv_div_safe(iv_sub(c2, u2), one_m_u2, &cth2) != ST_OK) return ST_NUM_FAIL;
    return iv_acos_safe(cth2, th2_out);
}

typedef struct { Ival x, y, z; } IVec3;

static inline int ivec_finite(IVec3 a)         { return iv_finite(a.x) && iv_finite(a.y) && iv_finite(a.z); }
static inline IVec3 ivec_add(IVec3 a, IVec3 b) { IVec3 r = {iv_add(a.x,b.x), iv_add(a.y,b.y), iv_add(a.z,b.z)}; return r; }
static inline IVec3 ivec_sub(IVec3 a, IVec3 b) { IVec3 r = {iv_sub(a.x,b.x), iv_sub(a.y,b.y), iv_sub(a.z,b.z)}; return r; }
static inline IVec3 ivec_scale(Ival s, IVec3 a){ IVec3 r = {iv_mul(s,a.x), iv_mul(s,a.y), iv_mul(s,a.z)}; return r; }
static inline Ival  ivec_dot(IVec3 a, IVec3 b) { return iv_add(iv_add(iv_mul(a.x,b.x), iv_mul(a.y,b.y)), iv_mul(a.z,b.z)); }
static inline IVec3 ivec_cross(IVec3 a, IVec3 b) {
    IVec3 r = {
        iv_sub(iv_mul(a.y,b.z), iv_mul(a.z,b.y)),
        iv_sub(iv_mul(a.z,b.x), iv_mul(a.x,b.z)),
        iv_sub(iv_mul(a.x,b.y), iv_mul(a.y,b.x))
    };
    return r;
}
static inline Ival ivec_norm2(IVec3 a) { return iv_add(iv_add(iv_sqr(a.x), iv_sqr(a.y)), iv_sqr(a.z)); }

/* ---------------- Exact Danzer N=17 Gram Matrix (for Track C4 TNODE_DANZER_BALL) ---------------- */
static int g_danzer_init = 0;
static double g_danzer_gram[17][17];
static uint32_t g_danzer_adj[17];

static double eval_poly_d(const double *c, int deg, double x) {
    double acc = 0.0;
    for (int i = deg; i >= 0; --i) acc = acc * x + c[i];
    return acc;
}

static void init_danzer_gram(void) {
    if (g_danzer_init) return;
    static const double P17[11]   = {-1,-6,-4,32,35,-78,-58,128,24,-92,4};
    static const double ZC[10]    = {-3517,-12779,15965,74477,-51528,-151734,150272,96912,-140872,6012};
    static const double ZE[10]    = {-2437,-8643,11597,49653,-37656,-97894,101888,60368,-92008,3932};
    static const double ZF[10]    = {7059,25481,-32699,-147775,106064,297074,-299952,-187040,277000,-11828};
    static const double ZG[10]    = {-1712,-6341,7704,37029,-25158,-75502,74124,48444,-69844,2980};
    double lo = 0.628, hi = 0.629;
    for (int it = 0; it < 80; ++it) {
        double mid = 0.5 * (lo + hi);
        if (eval_poly_d(P17, 10, mid) < 0.0) lo = mid; else hi = mid;
    }
    double u = 0.5 * (lo + hi);
    double zC = eval_poly_d(ZC, 9, u) / 8.0;
    double zE = eval_poly_d(ZE, 9, u) / 8.0;
    double zF = eval_poly_d(ZF, 9, u) / 8.0;
    double zG = eval_poly_d(ZG, 9, u) / 4.0;
    double zD = ((3.0*u*u - 1.0) + (u*u - 1.0)*zC) / ((1.0 - u*u) + (1.0 + u*u)*zC);
    double sx = sqrt(1.0 - zC*zC), sy = sqrt(1.0 - zD*zD);
    double rxB = u / (1.0 + zC), rxE = (u - zC*zE) / (1.0 - zC*zC), rxF = (u - zC*zF) / (1.0 - zC*zC);
    double ryB = u / (1.0 + zD), ryE = (u - zD*zE) / (1.0 - zD*zD), ryG = (u - zE*zG) / (u - zD*zE);
    double pts[17][3] = {
        {0.0, 0.0, 1.0},
        { rxB*sx,  ryB*sy, u}, { rxB*sx, -ryB*sy, u}, {-rxB*sx,  ryB*sy, u}, {-rxB*sx, -ryB*sy, u},
        { sx, 0.0, zC}, {-sx, 0.0, zC}, {0.0,  sy, zD}, {0.0, -sy, zD},
        { rxE*sx,  ryE*sy, zE}, { rxE*sx, -ryE*sy, zE}, {-rxE*sx,  ryE*sy, zE}, {-rxE*sx, -ryE*sy, zE},
        { rxF*sx, 0.0, zF}, {-rxF*sx, 0.0, zF}, {0.0,  ryG*sy, zG}, {0.0, -ryG*sy, zG}
    };
    memset(g_danzer_adj, 0, sizeof(g_danzer_adj));
    for (int i = 0; i < 17; ++i) {
        for (int j = 0; j < 17; ++j) {
            double d = pts[i][0]*pts[j][0] + pts[i][1]*pts[j][1] + pts[i][2]*pts[j][2];
            g_danzer_gram[i][j] = d;
            if (i != j && fabs(d - u) < 1e-8) g_danzer_adj[i] |= (1U << j);
        }
    }
    g_danzer_init = 1;
}

/* ---------------- Graph Representation ---------------- */
typedef struct {
    int n, e, f_total, max_f;
    int f_cnt[8];
    int deg[MAXN];
    int nbr[MAXN][MAXDEG];
    uint32_t adj_mask[MAXN];
    int flen[MAXF];
    int fverts[MAXF][8];
    int n_vars;
    int face_var_idx[MAXF][8];
    int v_inc_count[MAXN];
    int v_inc_var[MAXN][MAXDEG];
    int v_inc_face[MAXN][MAXDEG];
    int v_inc_fpos[MAXN][MAXDEG];
    int v_tri_count[MAXN];
    int face_min_rattlers[MAXF]; /* Track D: forced minimum rattlers in each face */
    unsigned char raw[1 + MAXN * (MAXN + 1)];
    size_t raw_len;
} Graph;

typedef struct {
    unsigned char buf[IOBUF_SIZE];
    size_t pos, len;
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
    if (ch == EOF) return 0;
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

    g->n_vars = 0;
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 3) {
            for (int t = 0; t < 3; ++t) g->face_var_idx[fid][t] = -1;
        } else if (L == 4) {
            int v0 = g->n_vars++, v1 = g->n_vars++;
            g->face_var_idx[fid][0] = v0; g->face_var_idx[fid][1] = v1;
            g->face_var_idx[fid][2] = v0; g->face_var_idx[fid][3] = v1;
        } else {
            for (int t = 0; t < L; ++t) g->face_var_idx[fid][t] = g->n_vars++;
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

    /* Track D: Compute 100% sound forced minimum rattler count per face
     * Uses ONLY: cap(3)=cap(4)=cap(5)=0 (Lean RattlerFaces.lean) and cap(6)<=1 (MPFR). */
    int k_rat = (g->n < 17) ? (17 - g->n) : 0;
    if (k_rat > 0) {
        if (g->f_cnt[6] + g->f_cnt[7] == 1) {
            for (int fid = 0; fid < g->f_total; ++fid) {
                if (g->flen[fid] == 6 || g->flen[fid] == 7) g->face_min_rattlers[fid] = k_rat;
            }
        } else if (g->f_cnt[7] == 0 && g->f_cnt[6] == k_rat) {
            for (int fid = 0; fid < g->f_total; ++fid) {
                if (g->flen[fid] == 6) g->face_min_rattlers[fid] = 1;
            }
        }
    }
    return 1;
}

/* ---------------- AngleBox ---------------- */
typedef struct {
    Ival var[MAXCORNERS];
} AngleBox;

/* ---------------- Stage 1 LP + Node-Level Farkas Dual ---------------- */
#define MAX_LP_VARS 128
#define MAX_LP_ROWS 1024

typedef struct {
    int nvars, nrows;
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

static int verify_farkas_ia(const Stage1LP *lp, const double *y, double *margin_out) {
    Ival yb = iv_point(0.0);
    for (int i = 0; i < lp->nrows; ++i) {
        if (!isfinite(y[i]) || y[i] < 0.0) return 0;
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
        lhs_bound = iv_add(lhs_bound, iv_mul(rj, iv_make(lp->lb[j], lp->ub[j])));
    }
    if (!iv_finite(yb) || !iv_finite(lhs_bound)) return 0;
    double margin = rd_down(lhs_bound.lo - yb.hi);
    if (isfinite(margin) && margin > 1e-9) {
        *margin_out = margin;
        return 1;
    }
    return 0;
}

/* Build Stage 1 LP optionally intersected with an existing AngleBox `opt_box`! */
static int build_and_solve_lp(const Graph *g, Ival u_iv, int poly_flags, const AngleBox *opt_box, Stage1LP *lp) {
    Ival a_iv, tsq_iv;
    if (iv_alpha_safe(u_iv, &a_iv) != ST_OK) return 0;
    if (iv_theta_sq_safe(u_iv, &tsq_iv) != ST_OK) return 0;
    double a_lo = rd_down(a_iv.lo - 1e-12);
    double a_hi = rd_up(a_iv.hi + 1e-12);
    double two_tsq_hi = rd_up(2.0 * tsq_iv.hi + 1e-12);
    double pi_lo = rd_down_trans(M_PI);
    double pi_hi = rd_up_trans(M_PI) + 1e-12;
    double two_pi_hi = rd_up_trans(2.0 * M_PI) + 1e-12;
    double two_pi_lo = rd_down_trans(2.0 * M_PI) - 1e-12;

    memset(lp, 0, sizeof(*lp));
    lp->nvars = 1 + g->n_vars;
    if (lp->nvars > MAX_LP_VARS) return 0;

    lp->lb[0] = a_lo;
    lp->ub[0] = a_hi;

    int is_quad_var[MAX_LP_VARS];
    memset(is_quad_var, 0, sizeof(is_quad_var));
    for (int fid = 0; fid < g->f_total; ++fid) {
        if (g->flen[fid] == 4) {
            is_quad_var[1 + g->face_var_idx[fid][0]] = 1;
            is_quad_var[1 + g->face_var_idx[fid][1]] = 1;
        }
    }
    for (int j = 1; j < lp->nvars; ++j) {
        double lo = a_lo;
        double hi = is_quad_var[j] ? rd_up(2.0 * a_hi + 1e-12) : pi_hi;
        if (opt_box) {
            double blo = rd_down(opt_box->var[j - 1].lo - 1e-12);
            double bhi = rd_up(opt_box->var[j - 1].hi + 1e-12);
            if (blo > lo) lo = blo;
            if (bhi < hi) hi = bhi;
            if (lo > hi) return 0;
        }
        lp->lb[j] = lo;
        lp->ub[j] = hi;
    }

    double row[MAX_LP_VARS];

    for (int v = 0; v < g->n; ++v) {
        memset(row, 0, (size_t)lp->nvars * sizeof(double));
        row[0] = (double)g->v_tri_count[v];
        for (int k = 0; k < g->v_inc_count[v]; ++k) {
            int vi = g->v_inc_var[v][k];
            if (vi >= 0) row[1 + vi] += 1.0;
        }
        lp_add_row(lp, row, two_pi_hi);
        for (int j = 0; j < lp->nvars; ++j) row[j] = -row[j];
        lp_add_row(lp, row, -two_pi_lo);
    }

    for (int j = 1; j < lp->nvars; ++j) {
        memset(row, 0, (size_t)lp->nvars * sizeof(double));
        row[0] = 1.0; row[j] = -1.0;
        lp_add_row(lp, row, 0.0);
        if (is_quad_var[j]) {
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[0] = -2.0; row[j] = 1.0;
            lp_add_row(lp, row, 0.0);
        }
    }

    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 4) {
            int j0 = 1 + g->face_var_idx[fid][0], j1 = 1 + g->face_var_idx[fid][1];
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[0] = 3.0; row[j0] = -1.0; row[j1] = -1.0;
            lp_add_row(lp, row, 0.0);
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[j0] = 1.0; row[j1] = 1.0;
            lp_add_row(lp, row, two_tsq_hi);
        } else if (L >= 5) {
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            for (int t = 0; t < L; ++t) row[1 + g->face_var_idx[fid][t]] -= 1.0;
            lp_add_row(lp, row, -((double)(L - 2) * pi_lo) + 1e-12);

            if ((poly_flags & PF_P1A_CAP_UB) && (L == 5 || L == 6)) {
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < L; ++t) row[1 + g->face_var_idx[fid][t]] += 1.0;
                lp_add_row(lp, row, compute_cap_sum_ub(L, u_iv.lo));
            }
            if ((poly_flags & PF_P1B_REG_UB) && (L == 5 || L == 6 || L == 7)) {
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < L; ++t) row[1 + g->face_var_idx[fid][t]] += 1.0;
                lp_add_row(lp, row, compute_reg_poly_sum_ub(L, u_iv.lo));
            }
            if ((poly_flags & PF_P2A_5GON_LB) && L == 5) {
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < 5; ++t) row[1 + g->face_var_idx[fid][t]] -= 1.0;
                lp_add_row(lp, row, -FIVE_GON_SUM_LB + 1e-12);
            }
            if ((poly_flags & PF_P2B_5GON_ADJ) && L == 5) {
                for (int t = 0; t < 5; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t], j1 = 1 + g->face_var_idx[fid][(t + 1) % 5];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0;
                    lp_add_row(lp, row, -FIVE_GON_ADJ_LB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = 1.0; row[j1] = 1.0;
                    lp_add_row(lp, row, FIVE_GON_ADJ_UB + 1e-12);
                }
            }
            if (poly_flags & PF_P4_CHAIN_ADJ) {
                for (int t = 0; t < L; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t], j1 = 1 + g->face_var_idx[fid][(t + 1) % L];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[0] = 3.0; row[j0] = -1.0; row[j1] = -1.0;
                    lp_add_row(lp, row, 0.0);
                }
            }
            if (poly_flags & PF_P5_4CHAIN_LB) {
                for (int t = 0; t < L; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t], j1 = 1 + g->face_var_idx[fid][(t + 1) % L], j2 = 1 + g->face_var_idx[fid][(t + 2) % L];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0; row[j2] = -1.0;
                    lp_add_row(lp, row, -FOUR_CHAIN_SUM_LB + 1e-12);
                }
            }
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6) {
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < 6; ++t) row[1 + g->face_var_idx[fid][t]] -= 1.0;
                lp_add_row(lp, row, -SIX_GON_SUM_LB + 1e-12);
                for (int t = 0; t < 6; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t], j1 = 1 + g->face_var_idx[fid][(t + 1) % 6], j2 = 1 + g->face_var_idx[fid][(t + 2) % 6];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0; lp_add_row(lp, row, -SIX_GON_ADJ_LB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = 1.0; row[j1] = 1.0; lp_add_row(lp, row, SIX_GON_ADJ_UB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0; row[j2] = -1.0; lp_add_row(lp, row, -SIX_GON_TRI_LB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = 1.0; row[j1] = 1.0; row[j2] = 1.0; lp_add_row(lp, row, SIX_GON_TRI_UB + 1e-12);
                }
                for (int p = 0; p < 2; ++p) {
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[1 + g->face_var_idx[fid][p]] = -1.0;
                    row[1 + g->face_var_idx[fid][p + 2]] = -1.0;
                    row[1 + g->face_var_idx[fid][p + 4]] = -1.0;
                    lp_add_row(lp, row, -SIX_GON_ALT_LB + 1e-12);
                }
            }
            /* Track D: Forced-rattler face angle-sum lower bound */
            if ((poly_flags & PF_RATTLER_OCC) && g->face_min_rattlers[fid] > 0) {
                double rat_lb = compute_rattler_face_sum_lb(L, g->face_min_rattlers[fid], u_iv.hi);
                if (rat_lb > 0.0) {
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    for (int t = 0; t < L; ++t) row[1 + g->face_var_idx[fid][t]] -= 1.0;
                    lp_add_row(lp, row, -rat_lb + 1e-12);
                }
            }
        }
    }

    int N = lp->nvars, M = lp->nrows + N;
    if (M > MAX_LP_ROWS + MAX_LP_VARS) return 0;

    static double T[MAX_LP_ROWS + MAX_LP_VARS][MAX_LP_VARS];
    static double rhs[MAX_LP_ROWS + MAX_LP_VARS];
    int basis[MAX_LP_ROWS + MAX_LP_VARS], nonbasis[MAX_LP_VARS];

    for (int j = 0; j < N; ++j) nonbasis[j] = j;
    for (int i = 0; i < lp->nrows; ++i) {
        basis[i] = -(i + 1);
        double shift = 0.0;
        for (int j = 0; j < N; ++j) { T[i][j] = lp->A[i][j]; shift += lp->A[i][j] * lp->lb[j]; }
        rhs[i] = lp->b[i] - shift;
    }
    for (int j = 0; j < N; ++j) {
        int r = lp->nrows + j;
        basis[r] = -(r + 1);
        memset(T[r], 0, (size_t)N * sizeof(double));
        T[r][j] = 1.0;
        rhs[r] = lp->ub[j] - lp->lb[j];
    }

    int max_pivots = 500;
    for (int iter = 0; iter < max_pivots; ++iter) {
        int leave = -1; double min_rhs = -1e-9;
        for (int i = 0; i < M; ++i) {
            if (rhs[i] < min_rhs) { min_rhs = rhs[i]; leave = i; if (iter > 160) break; }
        }
        if (leave < 0) return 0;
        int enter = -1; double best_t = -1e-11;
        for (int j = 0; j < N; ++j) {
            if (T[leave][j] < best_t) { best_t = T[leave][j]; enter = j; if (iter > 160) break; }
        }
        if (enter < 0) {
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
                return 1;
            }
            return 0;
        }
        double piv = T[leave][enter], inv_piv = 1.0 / piv;
        rhs[leave] *= inv_piv;
        for (int j = 0; j < N; ++j) T[leave][j] = (j == enter) ? inv_piv : (T[leave][j] * inv_piv);
        for (int i = 0; i < M; ++i) {
            if (i == leave) continue;
            double f = T[i][enter];
            if (fabs(f) < 1e-15) continue;
            rhs[i] -= f * rhs[leave];
            for (int j = 0; j < N; ++j) T[i][j] = (j == enter) ? (-f * inv_piv) : (T[i][j] - f * T[leave][j]);
        }
        int tmp = basis[leave]; basis[leave] = nonbasis[enter]; nonbasis[enter] = tmp;
    }
    return 0;
}

/* ---------------- Stage 2: Sound Nonlinear Angle Propagation ---------------- */
static int init_angle_box(const Graph *g, Ival u_iv, AngleBox *box) {
    Ival a_iv;
    if (iv_alpha_safe(u_iv, &a_iv) != ST_OK) return ST_NUM_FAIL;
    Ival two_a = iv_make(a_iv.lo, rd_up(2.0 * a_iv.hi + 1e-12));
    Ival gen = iv_make(a_iv.lo, rd_up_trans(M_PI) + 1e-12);
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 4) {
            box->var[g->face_var_idx[fid][0]] = two_a;
            box->var[g->face_var_idx[fid][1]] = two_a;
        } else if (L >= 5) {
            for (int t = 0; t < L; ++t) box->var[g->face_var_idx[fid][t]] = gen;
        }
    }
    return ST_OK;
}

static int propagate_angles(const Graph *g, Ival u_iv, int poly_flags, AngleBox *box) {
    Ival a_iv;
    int st = iv_alpha_safe(u_iv, &a_iv);
    if (st != ST_OK) return st;
    Ival two_pi = iv_make(rd_down_trans(2.0 * M_PI), rd_up_trans(2.0 * M_PI));
    Ival pi_iv  = iv_make(rd_down_trans(M_PI), rd_up_trans(M_PI));

    double cap_ub[8] = {0}, reg_ub[8] = {0};
    if (poly_flags & PF_P1A_CAP_UB) {
        cap_ub[5] = compute_cap_sum_ub(5, u_iv.lo);
        cap_ub[6] = compute_cap_sum_ub(6, u_iv.lo);
    }
    if (poly_flags & PF_P1B_REG_UB) {
        reg_ub[5] = compute_reg_poly_sum_ub(5, u_iv.lo);
        reg_ub[6] = compute_reg_poly_sum_ub(6, u_iv.lo);
        reg_ub[7] = compute_reg_poly_sum_ub(7, u_iv.lo);
    }

    for (int sweep = 0; sweep < 48; ++sweep) {
        int changed = 0;
        for (int v = 0; v < g->n; ++v) {
            int cnt = g->v_inc_count[v];
            Ival sum = iv_point(0.0);
            for (int k = 0; k < cnt; ++k) {
                int vi = g->v_inc_var[v][k];
                sum = iv_add(sum, (vi < 0) ? a_iv : box->var[vi]);
            }
            if (!iv_finite(sum)) return ST_NUM_FAIL;
            if (sum.hi < two_pi.lo || sum.lo > two_pi.hi) return ST_CONTRA;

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
                if (!iv_finite(req)) return ST_NUM_FAIL;
                Ival nv = iv_inter(box->var[vi], req);
                if (iv_empty(nv)) return ST_CONTRA;
                if (nv.lo > box->var[vi].lo + 1e-12 || nv.hi < box->var[vi].hi - 1e-12) {
                    box->var[vi] = nv; changed = 1;
                }
            }
        }

        for (int fid = 0; fid < g->f_total; ++fid) {
            if (g->flen[fid] != 4) continue;
            int v0 = g->face_var_idx[fid][0], v1 = g->face_var_idx[fid][1];
            Ival p1, p0;
            st = iv_rhombus_partner_safe(u_iv, box->var[v0], &p1);
            if (st != ST_OK) return st;
            Ival nv1 = iv_inter(box->var[v1], p1);
            if (iv_empty(nv1)) return ST_CONTRA;
            if (nv1.lo > box->var[v1].lo + 1e-12 || nv1.hi < box->var[v1].hi - 1e-12) { box->var[v1] = nv1; changed = 1; }
            st = iv_rhombus_partner_safe(u_iv, box->var[v1], &p0);
            if (st != ST_OK) return st;
            Ival nv0 = iv_inter(box->var[v0], p0);
            if (iv_empty(nv0)) return ST_CONTRA;
            if (nv0.lo > box->var[v0].lo + 1e-12 || nv0.hi < box->var[v0].hi - 1e-12) { box->var[v0] = nv0; changed = 1; }
        }

        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 5) continue;
            Ival min_sum = iv_mul(iv_point((double)(L - 2)), pi_iv);
            if ((poly_flags & PF_P2A_5GON_LB) && L == 5 && FIVE_GON_SUM_LB > min_sum.lo) min_sum = iv_point(FIVE_GON_SUM_LB);
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6 && SIX_GON_SUM_LB > min_sum.lo) min_sum = iv_point(SIX_GON_SUM_LB);
            if ((poly_flags & PF_RATTLER_OCC) && g->face_min_rattlers[fid] > 0) {
                double rat_lb = compute_rattler_face_sum_lb(L, g->face_min_rattlers[fid], u_iv.hi);
                if (rat_lb > min_sum.lo) min_sum = iv_point(rat_lb);
            }
            double ub_val = rd_up_trans((double)L * M_PI);
            if ((poly_flags & PF_P1A_CAP_UB) && (L == 5 || L == 6) && cap_ub[L] < ub_val) ub_val = cap_ub[L];
            if ((poly_flags & PF_P1B_REG_UB) && (L == 5 || L == 6 || L == 7) && reg_ub[L] < ub_val) ub_val = reg_ub[L];
            Ival sum_target = iv_make(min_sum.lo, ub_val);

            Ival sum = iv_point(0.0);
            for (int t = 0; t < L; ++t) sum = iv_add(sum, box->var[g->face_var_idx[fid][t]]);
            if (!iv_finite(sum)) return ST_NUM_FAIL;
            if (sum.hi < sum_target.lo || sum.lo > sum_target.hi) return ST_CONTRA;

            for (int t = 0; t < L; ++t) {
                int vi = g->face_var_idx[fid][t];
                Ival rest = iv_point(0.0);
                for (int j = 0; j < L; ++j) if (j != t) rest = iv_add(rest, box->var[g->face_var_idx[fid][j]]);
                Ival req = iv_sub(sum_target, rest);
                if (!iv_finite(req)) return ST_NUM_FAIL;
                Ival nv = iv_inter(box->var[vi], req);
                if (iv_empty(nv)) return ST_CONTRA;
                if (nv.lo > box->var[vi].lo + 1e-12 || nv.hi < box->var[vi].hi - 1e-12) { box->var[vi] = nv; changed = 1; }
            }

            if ((poly_flags & PF_P2B_5GON_ADJ) && L == 5) {
                Ival adj_target = iv_make(FIVE_GON_ADJ_LB, FIVE_GON_ADJ_UB);
                for (int t = 0; t < 5; ++t) {
                    int v0 = g->face_var_idx[fid][t], v1 = g->face_var_idx[fid][(t + 1) % 5];
                    Ival psum = iv_add(box->var[v0], box->var[v1]);
                    if (!iv_finite(psum)) return ST_NUM_FAIL;
                    if (psum.hi < adj_target.lo || psum.lo > adj_target.hi) return ST_CONTRA;
                    Ival nv1 = iv_inter(box->var[v1], iv_sub(adj_target, box->var[v0]));
                    if (iv_empty(nv1)) return ST_CONTRA;
                    if (nv1.lo > box->var[v1].lo + 1e-12 || nv1.hi < box->var[v1].hi - 1e-12) { box->var[v1] = nv1; changed = 1; }
                    Ival nv0 = iv_inter(box->var[v0], iv_sub(adj_target, box->var[v1]));
                    if (iv_empty(nv0)) return ST_CONTRA;
                    if (nv0.lo > box->var[v0].lo + 1e-12 || nv0.hi < box->var[v0].hi - 1e-12) { box->var[v0] = nv0; changed = 1; }
                }
            }

            if (poly_flags & PF_P4_CHAIN_ADJ) {
                for (int t = 0; t < L; ++t) {
                    int pairs[2][2] = {
                        { g->face_var_idx[fid][t], g->face_var_idx[fid][(t + 1) % L] },
                        { g->face_var_idx[fid][(t + 1) % L], g->face_var_idx[fid][t] }
                    };
                    for (int dir = 0; dir < 2; ++dir) {
                        int va = pairs[dir][0], vb = pairs[dir][1];
                        double th_hi = box->var[va].hi;
                        if (th_hi > 0.0 && th_hi < M_PI - 1e-9) {
                            double half_hi = rd_up(0.5 * th_hi);
                            double c_lo = rd_down_trans(cos(half_hi)), s_hi = rd_up_trans(sin(half_hi));
                            if (c_lo > 0.0 && s_hi > 0.0) {
                                double cot_lo = rd_down(c_lo / s_hi);
                                double req_lo = rd_down(2.0 * rd_down_trans(atan(rd_down(cot_lo / u_iv.hi))));
                                if (isfinite(req_lo) && req_lo > box->var[vb].lo + 1e-12) {
                                    if (req_lo > box->var[vb].hi) return ST_CONTRA;
                                    box->var[vb].lo = req_lo; changed = 1;
                                }
                            }
                        }
                    }
                }
            }

            if (poly_flags & PF_P5_4CHAIN_LB) {
                Ival p5_target = iv_make(FOUR_CHAIN_SUM_LB, rd_up_trans(3.0 * M_PI));
                for (int t = 0; t < L; ++t) {
                    int vs[3] = { g->face_var_idx[fid][t], g->face_var_idx[fid][(t + 1) % L], g->face_var_idx[fid][(t + 2) % L] };
                    Ival tsum = iv_add(iv_add(box->var[vs[0]], box->var[vs[1]]), box->var[vs[2]]);
                    if (!iv_finite(tsum)) return ST_NUM_FAIL;
                    if (tsum.hi < p5_target.lo) return ST_CONTRA;
                    for (int k = 0; k < 3; ++k) {
                        Ival nv = iv_inter(box->var[vs[k]], iv_sub(p5_target, iv_add(box->var[vs[(k+1)%3]], box->var[vs[(k+2)%3]])));
                        if (iv_empty(nv)) return ST_CONTRA;
                        if (nv.lo > box->var[vs[k]].lo + 1e-12 || nv.hi < box->var[vs[k]].hi - 1e-12) { box->var[vs[k]] = nv; changed = 1; }
                    }
                }
            }

            if ((poly_flags & PF_P6_6GON_CERT) && L == 6) {
                Ival adj6_t = iv_make(SIX_GON_ADJ_LB, SIX_GON_ADJ_UB);
                Ival tri6_t = iv_make(SIX_GON_TRI_LB, SIX_GON_TRI_UB);
                Ival alt6_t = iv_make(SIX_GON_ALT_LB, rd_up_trans(3.0 * M_PI));
                for (int t = 0; t < 6; ++t) {
                    int v0 = g->face_var_idx[fid][t], v1 = g->face_var_idx[fid][(t + 1) % 6], v2 = g->face_var_idx[fid][(t + 2) % 6];
                    Ival psum = iv_add(box->var[v0], box->var[v1]);
                    if (!iv_finite(psum)) return ST_NUM_FAIL;
                    if (psum.hi < adj6_t.lo || psum.lo > adj6_t.hi) return ST_CONTRA;
                    Ival nv1 = iv_inter(box->var[v1], iv_sub(adj6_t, box->var[v0]));
                    if (iv_empty(nv1)) return ST_CONTRA;
                    if (nv1.lo > box->var[v1].lo + 1e-12 || nv1.hi < box->var[v1].hi - 1e-12) { box->var[v1] = nv1; changed = 1; }
                    Ival nv0 = iv_inter(box->var[v0], iv_sub(adj6_t, box->var[v1]));
                    if (iv_empty(nv0)) return ST_CONTRA;
                    if (nv0.lo > box->var[v0].lo + 1e-12 || nv0.hi < box->var[v0].hi - 1e-12) { box->var[v0] = nv0; changed = 1; }

                    int vs[3] = {v0, v1, v2};
                    Ival tsum = iv_add(iv_add(box->var[v0], box->var[v1]), box->var[v2]);
                    if (!iv_finite(tsum)) return ST_NUM_FAIL;
                    if (tsum.hi < tri6_t.lo || tsum.lo > tri6_t.hi) return ST_CONTRA;
                    for (int k = 0; k < 3; ++k) {
                        Ival nv = iv_inter(box->var[vs[k]], iv_sub(tri6_t, iv_add(box->var[vs[(k+1)%3]], box->var[vs[(k+2)%3]])));
                        if (iv_empty(nv)) return ST_CONTRA;
                        if (nv.lo > box->var[vs[k]].lo + 1e-12 || nv.hi < box->var[vs[k]].hi - 1e-12) { box->var[vs[k]] = nv; changed = 1; }
                    }
                }
                for (int p = 0; p < 2; ++p) {
                    int vs[3] = { g->face_var_idx[fid][p], g->face_var_idx[fid][p + 2], g->face_var_idx[fid][p + 4] };
                    Ival asum = iv_add(iv_add(box->var[vs[0]], box->var[vs[1]]), box->var[vs[2]]);
                    if (!iv_finite(asum)) return ST_NUM_FAIL;
                    if (asum.hi < alt6_t.lo) return ST_CONTRA;
                    for (int k = 0; k < 3; ++k) {
                        Ival nv = iv_inter(box->var[vs[k]], iv_sub(alt6_t, iv_add(box->var[vs[(k+1)%3]], box->var[vs[(k+2)%3]])));
                        if (iv_empty(nv)) return ST_CONTRA;
                        if (nv.lo > box->var[vs[k]].lo + 1e-12 || nv.hi < box->var[vs[k]].hi - 1e-12) { box->var[vs[k]] = nv; changed = 1; }
                    }
                }
            }
        }
        if (!changed) break;
    }
    return ST_OK;
}

static int run_stage2_prop(const Graph *g, Ival u_iv, int poly_flags, int max_u_splits) {
    int n_sub = 1 << max_u_splits;
    double step = (u_iv.hi - u_iv.lo) / (double)n_sub;
    for (int s = 0; s < n_sub; ++s) {
        double lo = (s == 0) ? u_iv.lo : (u_iv.lo + s * step);
        double hi = (s == n_sub - 1) ? u_iv.hi : (u_iv.lo + (s + 1) * step);
        Ival sub_u = iv_make(lo, hi);
        AngleBox box;
        if (init_angle_box(g, sub_u, &box) != ST_OK) return 0;
        if (propagate_angles(g, sub_u, poly_flags, &box) != ST_CONTRA) return 0;
    }
    return 1;
}

/* ---------------- Stage 3: Enhanced Low-Dimensional Solver + m2-v3.0 Split Tree ---------------- */
typedef struct {
    Ival u;
    AngleBox abox;
    uint32_t placed;
    IVec3 pos[MAXN];
    int used_hinges[MAXN];
    int n_used_hinges;
    int depth;
} BnBNode;

enum {
    TNODE_LEAF = 0,
    TNODE_SPLIT_U = 1,
    TNODE_SPLIT_ANG = 2,
    TNODE_SPLIT_R3 = 3,
    TNODE_PLACE_HINGE = 4,
    TNODE_LP_LEAF = 5,
    TNODE_DANZER_BALL = 6
};

/* Compact storage for Farkas duals on TNODE_LP_LEAF nodes */
#define MAX_LP_LEAF_DUALS 32768
typedef struct {
    int row;
    double val;
} DualEntry;

typedef struct {
    int kind;
    int var;        /* ang var idx, or R3 target w, or hinge fid */
    int arg1;       /* R3 a, or hinge pos t, or dual_start */
    int arg2;       /* R3 b, or dual_count */
    double mid;     /* split midpoint for U or ANG */
    int left;
    int right;
    uint8_t sigma[17]; /* for TNODE_DANZER_BALL */
} TreeNode;

typedef struct {
    TreeNode nodes[MAX_TREE_NODES];
    int count;
    int root;
    int overflow;
    DualEntry duals[MAX_LP_LEAF_DUALS];
    int dual_len;
} SplitTree;

static int stree_alloc(SplitTree *tr, int kind) {
    if (tr->count >= MAX_TREE_NODES) { tr->overflow = 1; return -1; }
    int idx = tr->count++;
    memset(&tr->nodes[idx], 0, sizeof(TreeNode));
    tr->nodes[idx].kind = kind;
    tr->nodes[idx].left = -1;
    tr->nodes[idx].right = -1;
    return idx;
}

static void stree_write_json(FILE *fp, const SplitTree *tr, int idx) {
    const TreeNode *tn = &tr->nodes[idx];
    if (tn->kind == TNODE_LEAF) {
        fprintf(fp, "{\"t\":\"L\"}");
    } else if (tn->kind == TNODE_LP_LEAF) {
        fprintf(fp, "{\"t\":\"F\",\"y\":[");
        for (int i = 0; i < tn->arg2; ++i) {
            const DualEntry *de = &tr->duals[tn->arg1 + i];
            fprintf(fp, "%s[%d,%.17g]", i ? "," : "", de->row, de->val);
        }
        fprintf(fp, "]}");
    } else if (tn->kind == TNODE_DANZER_BALL) {
        fprintf(fp, "{\"t\":\"D\",\"s\":[");
        for (int i = 0; i < 17; ++i) fprintf(fp, "%s%d", i ? "," : "", (int)tn->sigma[i]);
        fprintf(fp, "]}");
    } else if (tn->kind == TNODE_SPLIT_U) {
        fprintf(fp, "{\"t\":\"U\",\"m\":%.17g,\"l\":", tn->mid);
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, ",\"r\":");
        stree_write_json(fp, tr, tn->right);
        fprintf(fp, "}");
    } else if (tn->kind == TNODE_SPLIT_ANG) {
        if (tn->arg1) {
            fprintf(fp, "{\"t\":\"A\",\"v\":%d,\"m\":%.17g,\"z\":1,\"l\":", tn->var, tn->mid);
        } else {
            fprintf(fp, "{\"t\":\"A\",\"v\":%d,\"m\":%.17g,\"l\":", tn->var, tn->mid);
        }
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, ",\"r\":");
        stree_write_json(fp, tr, tn->right);
        fprintf(fp, "}");
    } else if (tn->kind == TNODE_SPLIT_R3) {
        fprintf(fp, "{\"t\":\"R\",\"w\":%d,\"a\":%d,\"b\":%d,\"l\":", tn->var, tn->arg1, tn->arg2);
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, ",\"r\":");
        stree_write_json(fp, tr, tn->right);
        fprintf(fp, "}");
    } else if (tn->kind == TNODE_PLACE_HINGE) {
        fprintf(fp, "{\"t\":\"H\",\"f\":%d,\"p\":%d,\"c\":", tn->var, tn->arg1);
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, "}");
    }
}

/* Track B1: Optimal seed edge selection.
 * If opt_seed == 0: M7a baseline (R1+R2 only).
 * If opt_seed == 1: Maximize R1+R2+R3 closure count, breaking ties by R1+R2 rigid count
 *                   and minimizing remaining hinges needed to reach all n vertices. */
static void choose_seed_edge(const Graph *g, int opt_seed, int *seed_a, int *seed_b, int *rigid_count_out) {
    int best_a = 0, best_b = g->nbr[0][0], best_score = -1, best_r12 = -1;
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        for (int t = 0; t < L; ++t) {
            int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) % L];
            uint32_t pl = (1U << a) | (1U << b);
            int r12 = 2;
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
                            pl |= (1U << w); r12++; prog = 1;
                        }
                    } else if (L2 == 4) {
                        int c = 0, un = -1;
                        for (int k = 0; k < 4; ++k) {
                            int vk = g->fverts[f2][k];
                            if ((pl >> vk) & 1) c++; else un = vk;
                        }
                        if (c == 3) { pl |= (1U << un); r12++; prog = 1; }
                    }
                }
            }
            int score = r12;
            if (opt_seed) {
                uint32_t pl3 = pl;
                int r123 = r12;
                int p3 = 1;
                while (p3) {
                    p3 = 0;
                    for (int w = 0; w < g->n; ++w) {
                        if ((pl3 >> w) & 1U) continue;
                        if (__builtin_popcount(g->adj_mask[w] & pl3) >= 2) {
                            pl3 |= (1U << w); r123++; p3 = 1;
                        }
                    }
                }
                /* Also check 1-hinge reachability */
                int best_1h = r123;
                for (int f2 = 0; f2 < g->f_total; ++f2) {
                    int L2 = g->flen[f2];
                    if (L2 < 4) continue;
                    for (int k = 0; k < L2; ++k) {
                        int w = g->fverts[f2][(k + L2 - 1) % L2];
                        int va = g->fverts[f2][k], vb = g->fverts[f2][(k + 1) % L2];
                        if (((pl3 >> va) & 1U) && ((pl3 >> vb) & 1U) && !((pl3 >> w) & 1U)) {
                            uint32_t q = pl3 | (1U << w);
                            int qcnt = r123 + 1, qp = 1;
                            while (qp) {
                                qp = 0;
                                for (int z = 0; z < g->n; ++z) {
                                    if (!((q >> z) & 1U) && __builtin_popcount(g->adj_mask[z] & q) >= 2) {
                                        q |= (1U << z); qcnt++; qp = 1;
                                    }
                                }
                            }
                            if (qcnt > best_1h) best_1h = qcnt;
                        }
                    }
                }
                score = r123 * 10000 + best_1h * 100 + r12;
            }
            if (score > best_score) {
                best_score = score;
                best_r12 = r12;
                best_a = a;
                best_b = b;
            }
        }
    }
    *seed_a = best_a;
    *seed_b = best_b;
    *rigid_count_out = best_r12;
}

static int check_placed_3d(const Graph *g, const BnBNode *nd) {
    for (int i = 0; i < g->n; ++i) {
        if (!((nd->placed >> i) & 1U)) continue;
        if (!ivec_finite(nd->pos[i])) return ST_NUM_FAIL;
        Ival n2 = ivec_norm2(nd->pos[i]);
        if (!iv_finite(n2)) return ST_NUM_FAIL;
        if (n2.hi < 1.0 - 1e-9 || n2.lo > 1.0 + 1e-9) return ST_CONTRA;
        for (int j = i + 1; j < g->n; ++j) {
            if (!((nd->placed >> j) & 1U)) continue;
            Ival dot = ivec_dot(nd->pos[i], nd->pos[j]);
            if (!iv_finite(dot)) return ST_NUM_FAIL;
            if ((g->adj_mask[i] >> j) & 1U) {
                if (dot.hi < nd->u.lo || dot.lo > nd->u.hi) return ST_CONTRA;
            } else {
                if (dot.lo > nd->u.hi) return ST_CONTRA;
            }
        }
    }
    return ST_OK;
}

static int place_triangle_3d(Ival u, IVec3 pa, IVec3 pb, IVec3 *pc_out) {
    Ival one_p_u = iv_add(iv_point(1.0), u);
    Ival c1;
    if (iv_div_safe(u, one_p_u, &c1) != ST_OK) return ST_NUM_FAIL;
    Ival sq;
    int st = iv_sqrt_safe(iv_add(iv_point(1.0), iv_mul(iv_point(2.0), u)), &sq);
    if (st != ST_OK) return st;
    Ival c2;
    if (iv_div_safe(sq, one_p_u, &c2) != ST_OK) return ST_NUM_FAIL;
    IVec3 res = ivec_add(ivec_scale(c1, ivec_add(pa, pb)), ivec_scale(c2, ivec_cross(pb, pa)));
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pc_out = res;
    return ST_OK;
}

static int place_rhombus_3d(IVec3 pa, IVec3 pb, IVec3 pc, IVec3 *pe_out) {
    IVec3 n = ivec_cross(pa, pc);
    Ival n2 = ivec_norm2(n);
    if (!iv_finite(n2) || n2.lo <= 1e-12) return ST_NUM_FAIL;
    Ival coef;
    if (iv_div_safe(iv_mul(iv_point(2.0), ivec_dot(pb, n)), n2, &coef) != ST_OK) return ST_NUM_FAIL;
    IVec3 res = ivec_sub(pb, ivec_scale(coef, n));
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pe_out = res;
    return ST_OK;
}

static int place_hinge_3d(Ival u, IVec3 pa, IVec3 pb, Ival th, IVec3 *pw_out) {
    Ival s;
    int st = iv_sqrt_safe(iv_sub(iv_point(1.0), iv_sqr(u)), &s);
    if (st != ST_OK || s.lo <= 1e-12) return ST_NUM_FAIL;
    Ival inv_s;
    if (iv_div_safe(iv_point(1.0), s, &inv_s) != ST_OK) return ST_NUM_FAIL;
    IVec3 e1 = ivec_scale(inv_s, ivec_sub(pb, ivec_scale(u, pa)));
    IVec3 e2 = ivec_cross(pa, e1);
    IVec3 tang = ivec_sub(ivec_scale(iv_cos_0_pi(th), e1), ivec_scale(iv_sin_0_pi(th), e2));
    IVec3 res = ivec_add(ivec_scale(u, pa), ivec_scale(s, tang));
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pw_out = res;
    return ST_OK;
}

static int place_two_circle_3d(Ival u, IVec3 pa, IVec3 pb, int sign, IVec3 *pw_out) {
    Ival c = ivec_dot(pa, pb);
    if (!iv_finite(c)) return ST_NUM_FAIL;
    Ival one_p_c = iv_add(iv_point(1.0), c);
    Ival rad_num = iv_sub(one_p_c, iv_mul(iv_point(2.0), iv_sqr(u)));
    if (!iv_finite(rad_num)) return ST_NUM_FAIL;
    if (rad_num.hi < 0.0) return ST_CONTRA;

    Ival one_m_c2 = iv_sub(iv_point(1.0), iv_sqr(c));
    if (!iv_finite(one_p_c) || one_p_c.lo <= 1e-10 || !iv_finite(one_m_c2) || one_m_c2.lo <= 1e-10) return ST_NUM_FAIL;
    Ival rad_den = iv_mul(one_p_c, one_m_c2);
    if (!iv_finite(rad_den) || rad_den.lo <= 1e-12) return ST_NUM_FAIL;

    Ival c1, ratio, c2;
    if (iv_div_safe(u, one_p_c, &c1) != ST_OK) return ST_NUM_FAIL;
    if (iv_div_safe(rad_num, rad_den, &ratio) != ST_OK) return ST_NUM_FAIL;
    int st = iv_sqrt_safe(ratio, &c2);
    if (st != ST_OK) return st;

    IVec3 base = ivec_scale(c1, ivec_add(pa, pb));
    IVec3 perp = ivec_scale(c2, ivec_cross(pa, pb));
    IVec3 res = (sign >= 0) ? ivec_add(base, perp) : ivec_sub(base, perp);
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pw_out = res;
    return ST_OK;
}

/* Track B2: 3D-to-angle feedback contraction!
 * For every face corner (v_{t-1}, v_t, v_{t+1}) with all 3 vertices placed in 3D:
 *   cos(theta_t) = (dot(v_{t-1}, v_{t+1}) - u^2) / (1 - u^2)
 *   AND strict convexity orientation: dot(v_{t-1}, v_{t+1} x v_t) > 0 (since face cycle is CW
 *   matching place_triangle_3d/place_hinge_3d convention: pw . (pb x pa) > 0).
 * Intersects theta_t with nd->abox.var[vi] and returns ST_CONTRA if empty or orientation violated. */
static int feedback_3d_to_angles(const Graph *g, int poly_flags, BnBNode *nd) {
    Ival u2 = iv_sqr(nd->u);
    Ival one_m_u2 = iv_sub(iv_point(1.0), u2);
    if (!iv_finite(one_m_u2) || one_m_u2.lo <= 1e-9) return ST_NUM_FAIL;
    int tightened = 0;

    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L < 4) continue;
        for (int t = 0; t < L; ++t) {
            int w = g->fverts[fid][(t + L - 1) % L];
            int a = g->fverts[fid][t];
            int b = g->fverts[fid][(t + 1) % L];
            if (!(((nd->placed >> w) & 1U) && ((nd->placed >> a) & 1U) && ((nd->placed >> b) & 1U))) continue;

            /* Orientation check: pw . (pb x pa) >= 0 (strictly convex corner <= pi) */
            Ival orient = ivec_dot(nd->pos[w], ivec_cross(nd->pos[b], nd->pos[a]));
            if (!iv_finite(orient)) return ST_NUM_FAIL;
            if (orient.hi < 0.0) return ST_CONTRA;

            /* Exact spherical law of cosines for corner angle theta_t */
            Ival d_wb = ivec_dot(nd->pos[w], nd->pos[b]);
            Ival cth;
            if (iv_div_safe(iv_sub(d_wb, u2), one_m_u2, &cth) != ST_OK) return ST_NUM_FAIL;
            Ival th;
            int st = iv_acos_safe(cth, &th);
            if (st == ST_CONTRA) return ST_CONTRA;
            if (st != ST_OK) continue;

            int vi = g->face_var_idx[fid][t];
            Ival nv = iv_inter(nd->abox.var[vi], th);
            if (iv_empty(nv)) return ST_CONTRA;
            if (nv.lo > nd->abox.var[vi].lo + 1e-10 || nv.hi < nd->abox.var[vi].hi - 1e-10) {
                nd->abox.var[vi] = nv;
                tightened = 1;
            }
        }
    }
    if (tightened) {
        return propagate_angles(g, nd->u, poly_flags, &nd->abox);
    }
    return ST_OK;
}

static int propagate_3d(const Graph *g, int poly_flags, int enable_feedback, BnBNode *nd) {
    int st = check_placed_3d(g, nd);
    if (st != ST_OK) return st;
    int prog = 1;
    while (prog) {
        prog = 0;
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L == 3) {
                for (int t = 0; t < 3; ++t) {
                    int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) % 3], c = g->fverts[fid][(t + 2) % 3];
                    if (((nd->placed >> a) & 1U) && ((nd->placed >> b) & 1U) && !((nd->placed >> c) & 1U)) {
                        IVec3 pc;
                        st = place_triangle_3d(nd->u, nd->pos[a], nd->pos[b], &pc);
                        if (st != ST_OK) return st;
                        nd->pos[c] = pc; nd->placed |= (1U << c);
                        st = check_placed_3d(g, nd);
                        if (st != ST_OK) return st;
                        prog = 1;
                    }
                }
            } else if (L == 4) {
                for (int t = 0; t < 4; ++t) {
                    int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) & 3], c = g->fverts[fid][(t + 2) & 3], e = g->fverts[fid][(t + 3) & 3];
                    if (((nd->placed >> a) & 1U) && ((nd->placed >> b) & 1U) && ((nd->placed >> c) & 1U) && !((nd->placed >> e) & 1U)) {
                        IVec3 pe;
                        if (place_rhombus_3d(nd->pos[a], nd->pos[b], nd->pos[c], &pe) == ST_OK) {
                            nd->pos[e] = pe; nd->placed |= (1U << e);
                            st = check_placed_3d(g, nd);
                            if (st != ST_OK) return st;
                            prog = 1;
                        }
                    }
                }
            }
        }
        if (poly_flags & PF_P3_R3_CLOSE) {
            Ival two_u2_m1 = iv_sub(iv_mul(iv_point(2.0), iv_sqr(nd->u)), iv_point(1.0));
            for (int w = 0; w < g->n; ++w) {
                if ((nd->placed >> w) & 1U) continue;
                int p_nbrs[MAXDEG], pn = 0;
                for (int k = 0; k < g->deg[w]; ++k) {
                    int nb = g->nbr[w][k];
                    if ((nd->placed >> nb) & 1U) p_nbrs[pn++] = nb;
                }
                for (int i = 0; i < pn; ++i) {
                    for (int j = i + 1; j < pn; ++j) {
                        Ival c = ivec_dot(nd->pos[p_nbrs[i]], nd->pos[p_nbrs[j]]);
                        if (!iv_finite(c)) return ST_NUM_FAIL;
                        if (c.hi < two_u2_m1.lo) return ST_CONTRA;
                    }
                }
            }
        }
    }
    if (enable_feedback) {
        st = feedback_3d_to_angles(g, poly_flags, nd);
        if (st != ST_OK) return st;
    }
    return ST_OK;
}

/* Track C4: Check if all 17 placed vertices lie strictly inside Danzer's Gram ball
 * (deltaGramDanzer = 1/2000000) under some bijection sigma: {0..16} -> {0..16}! */
static int check_danzer_gram_ball(const Graph *g, const BnBNode *nd, uint8_t sigma_out[17]) {
    if (g->n != 17 || nd->placed != ((1U << 17) - 1U)) return 0;
    init_danzer_gram();
    Ival G[17][17];
    double Gmid[17][17];
    for (int i = 0; i < 17; ++i) {
        for (int j = i + 1; j < 17; ++j) {
            Ival d = ivec_dot(nd->pos[i], nd->pos[j]);
            if (!iv_finite(d)) return 0;
            /* Quick width check: if interval width > 2*DELTA_GRAM_SAFE, cannot fit in Gram ball */
            if (d.hi - d.lo > 2.0 * DELTA_GRAM_SAFE) return 0;
            G[i][j] = G[j][i] = d;
            Gmid[i][j] = Gmid[j][i] = 0.5 * (d.lo + d.hi);
        }
    }
    /* Match vertex 0 -> candidate Danzer vertex d0, then backtrack using degree + Gram distance */
    int perm[17];
    int used[17];
    memset(perm, -1, sizeof(perm));
    memset(used, 0, sizeof(used));

    /* Backtracking search with immediate pruning by |G[i][j] - G_D[p_i][p_j]| <= DELTA_GRAM_SAFE */
    int stack_v = 0;
    int cand[17];
    memset(cand, 0, sizeof(cand));
    while (stack_v >= 0) {
        if (stack_v == 17) {
            for (int i = 0; i < 17; ++i) sigma_out[i] = (uint8_t)perm[i];
            return 1;
        }
        int found = 0;
        for (int d = cand[stack_v]; d < 17; ++d) {
            if (used[d]) continue;
            /* Subgraph edge check: every graph edge (stack_v, prev) must be a Danzer edge (d, perm[prev]) */
            int ok = 1;
            for (int prev = 0; prev < stack_v; ++prev) {
                int dp = perm[prev];
                double gd = g_danzer_gram[d][dp];
                if (fabs(G[stack_v][prev].lo - gd) > DELTA_GRAM_SAFE ||
                    fabs(G[stack_v][prev].hi - gd) > DELTA_GRAM_SAFE) {
                    ok = 0; break;
                }
            }
            if (ok) {
                perm[stack_v] = d;
                used[d] = 1;
                cand[stack_v] = d + 1;
                stack_v++;
                if (stack_v < 17) cand[stack_v] = 0;
                found = 1;
                break;
            }
        }
        if (!found) {
            stack_v--;
            if (stack_v >= 0) {
                used[perm[stack_v]] = 0;
                perm[stack_v] = -1;
            }
        }
    }
    return 0;
}

static inline double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

typedef struct {
    const Graph *g;
    int poly_flags;
    int enable_feedback;
    int enable_lp_leaf;
    int enable_danzer_ball;
    int sa, sb;
    int max_nodes;
    int max_depth;
    double t0_ms;
    double max_ms;
    int nodes_used;
    int did_split;
    int danzer_ball_leaves;
    int lp_leaves;
    int best_placed_cnt;
    BnBNode *best_surviving;
    SplitTree *tree;
    Stage1LP *scratch_lp;
} S3Ctx;

static int s3_dfs(S3Ctx *ctx, BnBNode nd, int r3_placed_w, int r3_a, int r3_b, int r3_sign);

static int s3_split_refine(S3Ctx *ctx, const BnBNode *nd) {
    if (nd->depth >= ctx->max_depth) return -1;
    const Graph *g = ctx->g;
    double min_ang = ctx->enable_danzer_ball ? 1e-7 : 1e-4;
    double min_u   = ctx->enable_danzer_ball ? 1e-8 : 1e-5;

    int wv = -1; double ww = min_ang;
    for (int i = 0; i < nd->n_used_hinges; ++i) {
        int v = nd->used_hinges[i];
        if (v < 0 || v >= g->n_vars) continue;
        double w = nd->abox.var[v].hi - nd->abox.var[v].lo;
        if (w > ww) { ww = w; wv = v; }
    }
    if (wv < 0 && ctx->enable_danzer_ball) {
        for (int v = 0; v < g->n_vars; ++v) {
            double w = nd->abox.var[v].hi - nd->abox.var[v].lo;
            if (w > ww) { ww = w; wv = v; }
        }
    }
    double uw = nd->u.hi - nd->u.lo;
    if (wv >= 0 && (ww >= 4.0 * uw || uw <= min_u)) {
        ctx->did_split = 1;
        double mid = 0.5 * (nd->abox.var[wv].lo + nd->abox.var[wv].hi);
        BnBNode c1 = *nd, c2 = *nd;
        c1.abox.var[wv] = iv_make(nd->abox.var[wv].lo, mid); c1.placed = 0; c1.n_used_hinges = 0; c1.depth = nd->depth + 1;
        c2.abox.var[wv] = iv_make(mid, nd->abox.var[wv].hi); c2.placed = 0; c2.n_used_hinges = 0; c2.depth = nd->depth + 1;
        int li = s3_dfs(ctx, c1, -1, -1, -1, 0);
        if (li < 0) return -1;
        int ri = s3_dfs(ctx, c2, -1, -1, -1, 0);
        if (ri < 0) return -1;
        int me = stree_alloc(ctx->tree, TNODE_SPLIT_ANG);
        if (me < 0) return -1;
        ctx->tree->nodes[me].var = wv; ctx->tree->nodes[me].arg1 = 1; ctx->tree->nodes[me].mid = mid;
        ctx->tree->nodes[me].left = li; ctx->tree->nodes[me].right = ri;
        return me;
    }
    if (uw > min_u) {
        ctx->did_split = 1;
        double mid = 0.5 * (nd->u.lo + nd->u.hi);
        BnBNode c1 = *nd, c2 = *nd;
        c1.u = iv_make(nd->u.lo, mid); c1.placed = 0; c1.n_used_hinges = 0; c1.depth = nd->depth + 1;
        c2.u = iv_make(mid, nd->u.hi); c2.placed = 0; c2.n_used_hinges = 0; c2.depth = nd->depth + 1;
        int li = s3_dfs(ctx, c1, -1, -1, -1, 0);
        if (li < 0) return -1;
        int ri = s3_dfs(ctx, c2, -1, -1, -1, 0);
        if (ri < 0) return -1;
        int me = stree_alloc(ctx->tree, TNODE_SPLIT_U);
        if (me < 0) return -1;
        ctx->tree->nodes[me].mid = mid; ctx->tree->nodes[me].left = li; ctx->tree->nodes[me].right = ri;
        return me;
    }
    return -1;
}

static int s3_dfs(S3Ctx *ctx, BnBNode nd, int r3_placed_w, int r3_a, int r3_b, int r3_sign) {
    if (ctx->tree->overflow) return -1;
    if (ctx->nodes_used >= ctx->max_nodes) return -1;
    if (ctx->nodes_used > 0 && (ctx->nodes_used & 7) == 0 && (now_ms() - ctx->t0_ms) >= ctx->max_ms) return -1;
    ctx->nodes_used++;

    const Graph *g = ctx->g;

    int st = propagate_angles(g, nd.u, ctx->poly_flags, &nd.abox);
    if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
    if (st == ST_NUM_FAIL) return -1;

    if (nd.placed == 0) {
        nd.placed = (1U << ctx->sa) | (1U << ctx->sb);
        nd.n_used_hinges = 0;
        nd.pos[ctx->sa].x = iv_point(0.0); nd.pos[ctx->sa].y = iv_point(0.0); nd.pos[ctx->sa].z = iv_point(1.0);
        Ival s_u;
        st = iv_sqrt_safe(iv_sub(iv_point(1.0), iv_sqr(nd.u)), &s_u);
        if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
        if (st != ST_OK) return -1;
        nd.pos[ctx->sb].x = s_u; nd.pos[ctx->sb].y = iv_point(0.0); nd.pos[ctx->sb].z = nd.u;
    }

    if (r3_placed_w >= 0) {
        IVec3 pw;
        st = place_two_circle_3d(nd.u, nd.pos[r3_a], nd.pos[r3_b], r3_sign, &pw);
        if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
        if (st != ST_OK) return s3_split_refine(ctx, &nd);
        nd.pos[r3_placed_w] = pw;
        nd.placed |= (1U << r3_placed_w);
    }

    st = propagate_3d(g, ctx->poly_flags, ctx->enable_feedback, &nd);
    if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
    if (st == ST_NUM_FAIL) return s3_split_refine(ctx, &nd);

    /* Track B3: Node-level Stage-1 LP Farkas leaf when feedback or splits tightened abox! */
    if (ctx->enable_lp_leaf && nd.depth >= 1 && (nd.depth <= 6 || (nd.depth & 1) == 0)) {
        if (build_and_solve_lp(g, nd.u, ctx->poly_flags, &nd.abox, ctx->scratch_lp)) {
            int nz = 0;
            for (int r = 0; r < ctx->scratch_lp->nrows; ++r) if (ctx->scratch_lp->y_cert[r] > 0.0) nz++;
            if (ctx->tree->dual_len + nz <= MAX_LP_LEAF_DUALS) {
                int me = stree_alloc(ctx->tree, TNODE_LP_LEAF);
                if (me < 0) return -1;
                ctx->tree->nodes[me].arg1 = ctx->tree->dual_len;
                ctx->tree->nodes[me].arg2 = nz;
                for (int r = 0; r < ctx->scratch_lp->nrows; ++r) {
                    if (ctx->scratch_lp->y_cert[r] > 0.0) {
                        ctx->tree->duals[ctx->tree->dual_len].row = r;
                        ctx->tree->duals[ctx->tree->dual_len].val = ctx->scratch_lp->y_cert[r];
                        ctx->tree->dual_len++;
                    }
                }
                ctx->lp_leaves++;
                return me;
            }
        }
    }

    uint32_t all_mask = (1U << g->n) - 1U;

    /* Track C4: Certified Danzer Gram-ball leaf when all 17 vertices are placed */
    if (ctx->enable_danzer_ball && g->n == 17 && nd.placed == all_mask) {
        uint8_t sigma[17];
        if (check_danzer_gram_ball(g, &nd, sigma)) {
            int me = stree_alloc(ctx->tree, TNODE_DANZER_BALL);
            if (me < 0) return -1;
            memcpy(ctx->tree->nodes[me].sigma, sigma, 17);
            ctx->danzer_ball_leaves++;
            return me;
        }
    }

    int pcnt = __builtin_popcount(nd.placed);
    if (ctx->best_surviving && pcnt > ctx->best_placed_cnt) {
        ctx->best_placed_cnt = pcnt;
        *ctx->best_surviving = nd;
    }

    /* R3 two-neighbor circle intersection */
    if ((ctx->poly_flags & PF_P3_R3_CLOSE) && nd.placed != all_mask && nd.depth < ctx->max_depth) {
        int best_w = -1, best_a = -1, best_b = -1;
        double best_sin2 = 0.0;
        for (int w = 0; w < g->n; ++w) {
            if ((nd.placed >> w) & 1U) continue;
            int pn[MAXDEG], pcnt_w = 0;
            for (int k = 0; k < g->deg[w]; ++k) {
                int nb = g->nbr[w][k];
                if ((nd.placed >> nb) & 1U) pn[pcnt_w++] = nb;
            }
            if (pcnt_w < 2) continue;
            for (int i = 0; i < pcnt_w; ++i) {
                for (int j = i + 1; j < pcnt_w; ++j) {
                    Ival c = ivec_dot(nd.pos[pn[i]], nd.pos[pn[j]]);
                    if (!iv_finite(c)) continue;
                    Ival s2 = iv_sub(iv_point(1.0), iv_sqr(c));
                    if (s2.lo > 1e-4 && s2.lo > best_sin2) {
                        best_sin2 = s2.lo; best_w = w; best_a = pn[i]; best_b = pn[j];
                    }
                }
            }
        }
        if (best_w >= 0) {
            ctx->did_split = 1;
            BnBNode c_pos = nd, c_neg = nd;
            c_pos.depth = c_neg.depth = nd.depth + 1;
            int li = s3_dfs(ctx, c_pos, best_w, best_a, best_b, +1);
            if (li < 0) return -1;
            int ri = s3_dfs(ctx, c_neg, best_w, best_a, best_b, -1);
            if (ri < 0) return -1;
            int me = stree_alloc(ctx->tree, TNODE_SPLIT_R3);
            if (me < 0) return -1;
            ctx->tree->nodes[me].var = best_w;
            ctx->tree->nodes[me].arg1 = best_a;
            ctx->tree->nodes[me].arg2 = best_b;
            ctx->tree->nodes[me].left = li;
            ctx->tree->nodes[me].right = ri;
            return me;
        }
    }

    /* Best unplaced hinge */
    int best_fid = -1, best_t = -1, best_var = -1;
    double best_score = 1e9;
    if (nd.placed != all_mask) {
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 4) continue;
            for (int t = 0; t < L; ++t) {
                int w = g->fverts[fid][(t + L - 1) % L];
                int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) % L];
                if (((nd.placed >> a) & 1U) && ((nd.placed >> b) & 1U) && !((nd.placed >> w) & 1U)) {
                    int vi = g->face_var_idx[fid][t];
                    double wid = nd.abox.var[vi].hi - nd.abox.var[vi].lo;
                    /* Bonus for hinges whose placement unlocks R3 vertices! */
                    uint32_t next_pl = nd.placed | (1U << w);
                    int r3_unlock = 0;
                    for (int z = 0; z < g->n; ++z) {
                        if (!((next_pl >> z) & 1U) && __builtin_popcount(g->adj_mask[z] & next_pl) >= 2) r3_unlock++;
                    }
                    double bonus = (L == 4) ? 0.0 : ((L == 5) ? 0.4 : 1.5);
                    double score = wid + bonus - 0.15 * (double)r3_unlock;
                    if (score < best_score) {
                        best_score = score; best_fid = fid; best_t = t; best_var = vi;
                    }
                }
            }
        }
    }

    if (best_fid >= 0) {
        int L = g->flen[best_fid];
        int w = g->fverts[best_fid][(best_t + L - 1) % L];
        int a = g->fverts[best_fid][best_t], b = g->fverts[best_fid][(best_t + 1) % L];
        double var_w = nd.abox.var[best_var].hi - nd.abox.var[best_var].lo;

        IVec3 pw;
        if (place_hinge_3d(nd.u, nd.pos[a], nd.pos[b], nd.abox.var[best_var], &pw) == ST_OK) {
            BnBNode probe = nd;
            probe.pos[w] = pw;
            probe.placed |= (1U << w);
            int pst = propagate_3d(g, ctx->poly_flags, ctx->enable_feedback, &probe);
            if (pst == ST_CONTRA) {
                int leaf = stree_alloc(ctx->tree, TNODE_LEAF);
                if (leaf < 0) return -1;
                int me = stree_alloc(ctx->tree, TNODE_PLACE_HINGE);
                if (me < 0) return -1;
                ctx->tree->nodes[me].var = best_fid; ctx->tree->nodes[me].arg1 = best_t; ctx->tree->nodes[me].left = leaf;
                return me;
            }
            if (pst == ST_OK && var_w <= 0.04 && nd.depth < ctx->max_depth) {
                int already = 0;
                for (int i = 0; i < probe.n_used_hinges; ++i) if (probe.used_hinges[i] == best_var) { already = 1; break; }
                if (!already && probe.n_used_hinges < MAXN) probe.used_hinges[probe.n_used_hinges++] = best_var;
                probe.depth = nd.depth + 1;
                int saved_cnt = ctx->tree->count, saved_duals = ctx->tree->dual_len;
                int ch = s3_dfs(ctx, probe, -1, -1, -1, 0);
                if (ch >= 0) {
                    int me = stree_alloc(ctx->tree, TNODE_PLACE_HINGE);
                    if (me < 0) return -1;
                    ctx->tree->nodes[me].var = best_fid; ctx->tree->nodes[me].arg1 = best_t; ctx->tree->nodes[me].left = ch;
                    return me;
                }
                /* Roll back failed eager probe tree nodes and fall through to splitting! */
                ctx->tree->count = saved_cnt; ctx->tree->dual_len = saved_duals;
            }
        }
    }

    if (nd.depth >= ctx->max_depth) return -1;

    /* If all vertices placed, refine widest used hinge (with reset) or u */
    if (nd.placed == all_mask) {
        return s3_split_refine(ctx, &nd);
    }

    if (best_fid < 0) return -1;

    double var_w = nd.abox.var[best_var].hi - nd.abox.var[best_var].lo;
    double u_w = nd.u.hi - nd.u.lo;
    if (var_w > 1e-4 && var_w >= 4.0 * u_w) {
        ctx->did_split = 1;
        double mid = 0.5 * (nd.abox.var[best_var].lo + nd.abox.var[best_var].hi);
        BnBNode c1 = nd, c2 = nd;
        c1.abox.var[best_var] = iv_make(nd.abox.var[best_var].lo, mid);
        c2.abox.var[best_var] = iv_make(mid, nd.abox.var[best_var].hi);
        c1.depth = c2.depth = nd.depth + 1;
        int li = s3_dfs(ctx, c1, -1, -1, -1, 0);
        if (li < 0) return -1;
        int ri = s3_dfs(ctx, c2, -1, -1, -1, 0);
        if (ri < 0) return -1;
        int me = stree_alloc(ctx->tree, TNODE_SPLIT_ANG);
        if (me < 0) return -1;
        ctx->tree->nodes[me].var = best_var; ctx->tree->nodes[me].mid = mid; ctx->tree->nodes[me].left = li; ctx->tree->nodes[me].right = ri;
        return me;
    } else if (u_w > 1e-5) {
        ctx->did_split = 1;
        double mid = 0.5 * (nd.u.lo + nd.u.hi);
        BnBNode c1 = nd, c2 = nd;
        c1.u = iv_make(nd.u.lo, mid); c1.placed = 0; c1.depth = nd.depth + 1;
        c2.u = iv_make(mid, nd.u.hi); c2.placed = 0; c2.depth = nd.depth + 1;
        int li = s3_dfs(ctx, c1, -1, -1, -1, 0);
        if (li < 0) return -1;
        int ri = s3_dfs(ctx, c2, -1, -1, -1, 0);
        if (ri < 0) return -1;
        int me = stree_alloc(ctx->tree, TNODE_SPLIT_U);
        if (me < 0) return -1;
        ctx->tree->nodes[me].mid = mid; ctx->tree->nodes[me].left = li; ctx->tree->nodes[me].right = ri;
        return me;
    }
    return -1;
}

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

int main(int argc, char **argv) {
    int max_bnb_nodes = 512;
    int max_depth = 20;
    double max_graph_ms = 50.0;
    int s2_u_splits = 3;
    int poly_flags = PF_M7B_ALL;
    int opt_seed = 1;
    int enable_feedback = 1;
    int enable_lp_leaf = 1;
    int enable_danzer_ball = 0;
    int enable_rattler_cap = 1;
    int max_graphs = 0;
    const char *certs_path = NULL;
    const char *unresolved_pc_path = NULL;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--max-bnb-nodes") == 0 && i + 1 < argc) max_bnb_nodes = atoi(argv[++i]);
        else if (strcmp(argv[i], "--max-depth") == 0 && i + 1 < argc) max_depth = atoi(argv[++i]);
        else if (strcmp(argv[i], "--max-graph-ms") == 0 && i + 1 < argc) max_graph_ms = atof(argv[++i]);
        else if (strcmp(argv[i], "--s2-u-splits") == 0 && i + 1 < argc) s2_u_splits = atoi(argv[++i]);
        else if (strcmp(argv[i], "--poly-flags") == 0 && i + 1 < argc) poly_flags = atoi(argv[++i]);
        else if (strcmp(argv[i], "--no-opt-seed") == 0) opt_seed = 0;
        else if (strcmp(argv[i], "--no-feedback") == 0) enable_feedback = 0;
        else if (strcmp(argv[i], "--no-lp-leaf") == 0) enable_lp_leaf = 0;
        else if (strcmp(argv[i], "--danzer-ball") == 0) enable_danzer_ball = 1;
        else if (strcmp(argv[i], "--no-rattler-cap") == 0) enable_rattler_cap = 0;
        else if (strcmp(argv[i], "--max-graphs") == 0 && i + 1 < argc) max_graphs = atoi(argv[++i]);
        else if (strcmp(argv[i], "--certs-out") == 0 && i + 1 < argc) certs_path = argv[++i];
        else if (strcmp(argv[i], "--unresolved-pc-out") == 0 && i + 1 < argc) unresolved_pc_path = argv[++i];
        else { fprintf(stderr, "unknown arg: %s\n", argv[i]); return 2; }
    }

    FastReader *fr = (FastReader *)malloc(sizeof(FastReader));
    if (!fr) return 2;
    fr->pos = 0; fr->len = 0;
    char hdr[15];
    if (!fr_read_exact(fr, hdr, 15) || memcmp(hdr, ">>planar_code<<", 15) != 0) {
        fprintf(stderr, "invalid planar_code header\n"); free(fr); return 2;
    }

    FILE *fp_certs = certs_path ? fopen(certs_path, "w") : NULL;
    FILE *fp_unres_pc = unresolved_pc_path ? fopen(unresolved_pc_path, "wb") : NULL;
    if (fp_unres_pc) fwrite(">>planar_code<<", 1, 15, fp_unres_pc);

    uint64_t total_input = 0, cnt_s0_rat = 0, cnt_s1 = 0, cnt_s2 = 0, cnt_s3_rigid = 0, cnt_s3_tree = 0;
    uint64_t cnt_danzer_closed = 0, cnt_unresolved = 0, cnt_error = 0, total_bnb_nodes = 0;
    uint64_t total_lp_leaves = 0, total_danzer_leaves = 0;
    double *times = NULL; size_t tlen = 0, tcap = 0; double tsum = 0.0;

    Graph g;
    static Stage1LP lp;
    static Stage1LP scratch_lp;
    static SplitTree stree;

    while (1) {
        if (max_graphs > 0 && (int)total_input >= max_graphs) break;
        int pr = parse_graph(fr, &g);
        if (pr == 0) break;
        total_input++;
        if (pr < 0) { cnt_error++; break; }

        double gt0 = now_ms();
        Ival u_iv = (g.f_cnt[7] > 0) ? iv_make(U_MIN_F7, U_MAX_D) : iv_make(U_MIN_F6, U_MAX_D);
        int k_rat = (g.n < 17) ? (17 - g.n) : 0;

        /* Track D Stage 0: Sound rattler capacity refutation (f7 == 0 and f6 < k) */
        if (enable_rattler_cap && k_rat > 0 && g.f_cnt[7] == 0 && g.f_cnt[6] < k_rat) {
            cnt_s0_rat++;
            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v3.0\",\"idx\":%llu,\"n\":%d,\"k\":%d,\"f6\":%d,\"f7\":%d,\"stage\":\"S0_rattler_cap\",\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, k_rat, g.f_cnt[6], g.f_cnt[7]);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\"}\n");
            }
            double dt = now_ms() - gt0;
            if (tlen >= tcap) { tcap = tcap ? tcap * 2 : 1024; times = (double *)realloc(times, tcap * sizeof(double)); }
            times[tlen++] = dt; tsum += dt;
            continue;
        }

        /* Stage 1 LP */
        if (build_and_solve_lp(&g, u_iv, poly_flags, NULL, &lp)) {
            cnt_s1++;
            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v3.0\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"stage\":\"S1_angle_lp\",\"u\":[%.12f,%.12f],\"margin\":%.6e,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags, u_iv.lo, u_iv.hi, lp.cert_margin);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\",\"y\":[");
                int first = 1;
                for (int r = 0; r < lp.nrows; ++r) {
                    if (lp.y_cert[r] > 0.0) { fprintf(fp_certs, "%s[%d,%.17g]", first ? "" : ",", r, lp.y_cert[r]); first = 0; }
                }
                fprintf(fp_certs, "]}\n");
            }
            double dt = now_ms() - gt0;
            if (tlen >= tcap) { tcap = tcap ? tcap * 2 : 1024; times = (double *)realloc(times, tcap * sizeof(double)); }
            times[tlen++] = dt; tsum += dt;
            continue;
        }

        /* Stage 2 Interval Prop */
        if (run_stage2_prop(&g, u_iv, poly_flags, s2_u_splits)) {
            cnt_s2++;
            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v3.0\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"stage\":\"S2_interval_prop\",\"u\":[%.12f,%.12f],\"u_splits\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags, u_iv.lo, u_iv.hi, s2_u_splits);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\"}\n");
            }
            double dt = now_ms() - gt0;
            if (tlen >= tcap) { tcap = tcap ? tcap * 2 : 1024; times = (double *)realloc(times, tcap * sizeof(double)); }
            times[tlen++] = dt; tsum += dt;
            continue;
        }

        /* Stage 3 Enhanced Low-Dim Split-Tree */
        int sa = 0, sb = 0, rcnt = 0;
        choose_seed_edge(&g, opt_seed, &sa, &sb, &rcnt);
        stree.count = 0; stree.root = -1; stree.overflow = 0; stree.dual_len = 0;

        BnBNode root;
        memset(&root, 0, sizeof(root));
        root.u = u_iv;
        int ok_init = (init_angle_box(&g, u_iv, &root.abox) == ST_OK);

        S3Ctx ctx;
        ctx.g = &g; ctx.poly_flags = poly_flags;
        ctx.enable_feedback = enable_feedback;
        ctx.enable_lp_leaf = enable_lp_leaf;
        ctx.enable_danzer_ball = enable_danzer_ball;
        ctx.sa = sa; ctx.sb = sb;
        ctx.max_nodes = max_bnb_nodes; ctx.max_depth = max_depth;
        ctx.t0_ms = now_ms(); ctx.max_ms = max_graph_ms;
        ctx.nodes_used = 0; ctx.did_split = 0;
        ctx.danzer_ball_leaves = 0; ctx.lp_leaves = 0;
        ctx.best_placed_cnt = -1; ctx.best_surviving = NULL;
        ctx.tree = &stree; ctx.scratch_lp = &scratch_lp;

        int ridx = ok_init ? s3_dfs(&ctx, root, -1, -1, -1, 0) : -1;
        total_bnb_nodes += (uint64_t)ctx.nodes_used;

        if (ridx >= 0) {
            stree.root = ridx;
            total_lp_leaves += (uint64_t)ctx.lp_leaves;
            total_danzer_leaves += (uint64_t)ctx.danzer_ball_leaves;
            const char *stage_name;
            if (ctx.danzer_ball_leaves > 0) { cnt_danzer_closed++; stage_name = "S3_danzer_ball_tree"; }
            else if (ctx.did_split)         { cnt_s3_tree++;       stage_name = "S3_tree_3d_ia"; }
            else                            { cnt_s3_rigid++;      stage_name = "S3_rigid_3d_ia"; }

            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v3.0\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"feedback\":%d,\"stage\":\"%s\",\"u\":[%.12f,%.12f],\"seed\":[%d,%d],\"rigid_cnt\":%d,\"nodes\":%d,\"lp_leaves\":%d,\"danzer_leaves\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags, enable_feedback,
                        stage_name, u_iv.lo, u_iv.hi, sa, sb, rcnt, ctx.nodes_used,
                        ctx.lp_leaves, ctx.danzer_ball_leaves);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\",\"tree\":");
                stree_write_json(fp_certs, &stree, stree.root);
                fprintf(fp_certs, "}\n");
            }
        } else {
            cnt_unresolved++;
            if (fp_unres_pc) fwrite(g.raw, 1, g.raw_len, fp_unres_pc);
        }

        double dt = now_ms() - gt0;
        if (tlen >= tcap) { tcap = tcap ? tcap * 2 : 1024; times = (double *)realloc(times, tcap * sizeof(double)); }
        times[tlen++] = dt; tsum += dt;
    }

    if (fp_certs) fclose(fp_certs);
    if (fp_unres_pc) fclose(fp_unres_pc);
    free(fr);

    if (tlen > 0) qsort(times, tlen, sizeof(double), cmp_double);
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    double cpu_sec = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6
                   + (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;
    uint64_t total_closed = cnt_s0_rat + cnt_s1 + cnt_s2 + cnt_s3_rigid + cnt_s3_tree + cnt_danzer_closed;

    printf("{\n");
    printf("  \"version\": \"m2-v3.0\",\n");
    printf("  \"poly_flags\": %d,\n", poly_flags);
    printf("  \"opt_seed\": %s,\n", opt_seed ? "true" : "false");
    printf("  \"feedback_3d\": %s,\n", enable_feedback ? "true" : "false");
    printf("  \"lp_leaf\": %s,\n", enable_lp_leaf ? "true" : "false");
    printf("  \"danzer_ball\": %s,\n", enable_danzer_ball ? "true" : "false");
    printf("  \"rattler_cap\": %s,\n", enable_rattler_cap ? "true" : "false");
    printf("  \"max_bnb_nodes\": %d,\n", max_bnb_nodes);
    printf("  \"max_depth\": %d,\n", max_depth);
    printf("  \"total_input\": %llu,\n", (unsigned long long)total_input);
    printf("  \"certified_closed\": %llu,\n", (unsigned long long)total_closed);
    printf("  \"unresolved\": %llu,\n", (unsigned long long)cnt_unresolved);
    printf("  \"error\": %llu,\n", (unsigned long long)cnt_error);
    printf("  \"stages\": {\n");
    printf("    \"S0_rattler_cap\": %llu,\n", (unsigned long long)cnt_s0_rat);
    printf("    \"S1_angle_lp\": %llu,\n", (unsigned long long)cnt_s1);
    printf("    \"S2_interval_prop\": %llu,\n", (unsigned long long)cnt_s2);
    printf("    \"S3_rigid_3d_ia\": %llu,\n", (unsigned long long)cnt_s3_rigid);
    printf("    \"S3_tree_3d_ia\": %llu,\n", (unsigned long long)cnt_s3_tree);
    printf("    \"S3_danzer_ball_tree\": %llu\n", (unsigned long long)cnt_danzer_closed);
    printf("  },\n");
    printf("  \"total_bnb_nodes\": %llu,\n", (unsigned long long)total_bnb_nodes);
    printf("  \"total_lp_leaves\": %llu,\n", (unsigned long long)total_lp_leaves);
    printf("  \"total_danzer_leaves\": %llu,\n", (unsigned long long)total_danzer_leaves);
    printf("  \"timing_ms\": {\"mean\": %.4f, \"median\": %.4f, \"p95\": %.4f, \"max\": %.4f},\n",
           tlen ? tsum / (double)tlen : 0.0, pct(times, tlen, 0.50), pct(times, tlen, 0.95), tlen ? times[tlen - 1] : 0.0);
    printf("  \"cpu_sec\": %.6f\n", cpu_sec);
    printf("}\n");

    free(times);
    return (cnt_error == 0) ? 0 : 3;
}
