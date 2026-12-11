/* Streaming M2-v2 Rigorous Geometric Refutation Cascade for Tammes N=17 (M6f).
 *
 * Implements all Track A soundness fixes, Track B mathematically proved 5/6/7-gon
 * constraints (individually toggleable via --poly-flags), and Track C explicit
 * split-tree certificates (`S3_tree_3d_ia`) verified with zero search by
 * `scripts/verify_m2_strict_mpfr.c` (128-bit MPFR + exact GMP rational).
 *
 * Track A Soundness Fixes over M2-v1:
 *   A1-1: Strict IEEE-754 build (-ffp-contract=off -fno-fast-math) + outward
 *         rounding via nextafter(..., -INF/+INF) with conservative 4-ULP pad
 *         for libm transcendentals (acos/cos/sin/sqrt/asin).
 *   A1-2: Stage 2 Girard propagation uses outward-rounded Ival (zero raw double).
 *   A1-3: iv_empty(a) returns 1 ONLY for finite a.lo > a.hi; NaN/Inf NEVER
 *         trigger a certified contradiction.
 *   A1-4: Strict 3-way status (ST_OK=0, ST_CONTRA=1, ST_NUM_FAIL=-1); singular
 *         divisions, non-finite intermediates, or degenerate cross products
 *         return ST_NUM_FAIL (unresolved/uncertified), NEVER ST_CONTRA.
 *   A1-5: Stage 1 LP uses conservative outer enclosures + 1e-9 Farkas margin,
 *         independently re-verified in exact GMP mpq_t by verify_m2_strict_mpfr.
 *
 * Track B Proved 5/6/7-gon Constraints (--poly-flags bitmask):
 *   bit 0 (1):  P1a — Spherical isoperimetric cap area upper bound (L=5,6)
 *   bit 1 (2):  P1b — Regular spherical L-gon isoperimetric upper bound (L=5,6,7)
 *   bit 2 (4):  P2a — MPFR-certified 5-gon angle sum lower bound (>= 1071/100)
 *   bit 3 (8):  P2b — MPFR-certified 5-gon adjacent-angle pair bounds ([359/100, 484/100])
 *   bit 4 (16): P3  — Stage 3 two-neighbor circle intersection (R3) + 5/6/7-gon closure
 *
 * Certificate Schema Version: "m2-v2.0"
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
#define MAX_TREE_NODES 4096

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* 3-way status codes (A1-4: strictly separate mathematical contradiction from numerical failure) */
#define ST_OK       0
#define ST_CONTRA   1
#define ST_NUM_FAIL (-1)

/* Poly-flag bits (M6f Track B + M7a Track E) */
#define PF_P1A_CAP_UB    (1 << 0)
#define PF_P1B_REG_UB    (1 << 1)
#define PF_P2A_5GON_LB   (1 << 2)
#define PF_P2B_5GON_ADJ  (1 << 3)
#define PF_P3_R3_CLOSE   (1 << 4)
#define PF_P4_CHAIN_ADJ  (1 << 5)
#define PF_P5_4CHAIN_LB  (1 << 6)
#define PF_P6_6GON_CERT  (1 << 7)
#define PF_ALL           (PF_P1A_CAP_UB | PF_P1B_REG_UB | PF_P2A_5GON_LB | PF_P2B_5GON_ADJ | PF_P3_R3_CLOSE | PF_P4_CHAIN_ADJ)
#define PF_M7A_ALL       (PF_ALL | PF_P5_4CHAIN_LB | PF_P6_6GON_CERT)

/* Outward-enclosed exact Tammes N=17 inner-product bounds from M3/M5/M6 Lean theorems */
static const double U_MIN_F6 = 0.599999999999;        /* < 3/5 (Attainment.lean) */
static const double U_MIN_F7 = 0.623489801857;        /* < cos(2*pi/7) (M6 B1) */
static const double U_MAX_D  = 0.628094415072;        /* > 628094415071/10^12 (Root.lean) */

/* MPFR-certified exact rational 5-gon constants for u in [U_MIN_F6, U_MAX_D] */
static const double FIVE_GON_SUM_LB = 10.71;          /* exact 1071/100 */
static const double FIVE_GON_ADJ_LB = 3.59;           /* exact 359/100 */
static const double FIVE_GON_ADJ_UB = 4.84;           /* exact 484/100 */

/* M7a Track E MPFR-certified exact rational 4-chain (L>=5) and closed 6-gon constants */
static const double FOUR_CHAIN_SUM_LB = 5.87;         /* exact 587/100 for u in [3/5, U_MAX_D] */
static const double SIX_GON_SUM_LB    = 14.20;        /* exact 1420/100 for u in [3/5, U_MAX_D] */
static const double SIX_GON_ADJ_LB    = 3.95;         /* exact 395/100 for u in [3/5, U_MAX_D] */
static const double SIX_GON_ADJ_UB    = 6.05;         /* exact 605/100 for u in [3/5, U_MAX_D] */
static const double SIX_GON_TRI_LB    = 6.80;         /* exact 680/100 for u in [3/5, U_MAX_D] */
static const double SIX_GON_TRI_UB    = 8.30;         /* exact 830/100 for u in [3/5, U_MAX_D] */
static const double SIX_GON_ALT_LB    = 5.50;         /* exact 550/100 for u in [3/5, U_MAX_D] */

/* ---------------- Strict Outward-Rounded Interval Arithmetic (A1-1, A1-3, A1-4) ---------------- */
typedef struct {
    double lo;
    double hi;
} Ival;

static inline double rd_down(double x) {
    if (!isfinite(x)) return x;
    return nextafter(x, -INFINITY);
}

static inline double rd_up(double x) {
    if (!isfinite(x)) return x;
    return nextafter(x, INFINITY);
}

/* 4-ULP outward pad for libm transcendentals (acos, asin, cos, sin, sqrt) */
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

static inline Ival iv_make(double lo, double hi) {
    Ival r = {lo, hi};
    return r;
}

static inline Ival iv_point(double x) {
    Ival r = {x, x};
    return r;
}

static inline int iv_finite(Ival a) {
    return isfinite(a.lo) && isfinite(a.hi);
}

/* A1-3 FIX: NaN/Inf is NEVER treated as an empty interval (contradiction)! */
static inline int iv_empty(Ival a) {
    return isfinite(a.lo) && isfinite(a.hi) && (a.lo > a.hi);
}

static inline Ival iv_inter(Ival a, Ival b) {
    return iv_make(a.lo > b.lo ? a.lo : b.lo, a.hi < b.hi ? a.hi : b.hi);
}

static inline Ival iv_add(Ival a, Ival b) {
    return iv_make(rd_down(a.lo + b.lo), rd_up(a.hi + b.hi));
}

static inline Ival iv_sub(Ival a, Ival b) {
    return iv_make(rd_down(a.lo - b.hi), rd_up(a.hi - b.lo));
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
    return iv_make(rd_down(lo), rd_up(hi));
}

static inline Ival iv_sqr(Ival a) {
    if (!iv_finite(a)) return iv_make(NAN, NAN);
    if (a.lo >= 0.0) return iv_make(rd_down(a.lo * a.lo), rd_up(a.hi * a.hi));
    if (a.hi <= 0.0) return iv_make(rd_down(a.hi * a.hi), rd_up(a.lo * a.lo));
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_make(0.0, rd_up(m * m));
}

/* Returns ST_OK or ST_NUM_FAIL (never ST_CONTRA on singular division!) */
static inline int iv_div_safe(Ival a, Ival b, Ival *out) {
    if (!iv_finite(a) || !iv_finite(b)) return ST_NUM_FAIL;
    if (b.lo <= 0.0 && b.hi >= 0.0) return ST_NUM_FAIL;
    Ival inv = iv_make(rd_down(1.0 / b.hi), rd_up(1.0 / b.lo));
    Ival r = iv_mul(a, inv);
    if (!iv_finite(r)) return ST_NUM_FAIL;
    *out = r;
    return ST_OK;
}

/* Returns ST_OK, ST_CONTRA (if a.hi < 0 strictly), or ST_NUM_FAIL */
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

/* Returns ST_OK, ST_CONTRA (if domain [-1,1] disjoint), or ST_NUM_FAIL */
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
    Ival den = iv_add(iv_point(1.0), u);
    Ival ratio;
    if (iv_div_safe(u, den, &ratio) != ST_OK) return ST_NUM_FAIL;
    return iv_acos_safe(ratio, out);
}

static inline int iv_theta_sq_safe(Ival u, Ival *out) {
    Ival num = iv_sub(u, iv_point(1.0));
    Ival den = iv_add(iv_point(1.0), u);
    Ival ratio;
    if (iv_div_safe(num, den, &ratio) != ST_OK) return ST_NUM_FAIL;
    return iv_acos_safe(ratio, out);
}

/* Track B P1a: Spherical cap isoperimetric angle-sum upper bound for L-gon at u_lo */
static double compute_cap_sum_ub(int L, double u_lo) {
    Ival u_iv = iv_point(u_lo);
    Ival t_iv;
    if (iv_acos_safe(u_iv, &t_iv) != ST_OK) return rd_up_trans((double)L * M_PI);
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

/* Track B P1b: Regular spherical L-gon isoperimetric angle-sum upper bound at u_lo */
static double compute_reg_poly_sum_ub(int L, double u_lo) {
    Ival t_iv;
    if (iv_acos_safe(iv_point(u_lo), &t_iv) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival half_t = iv_mul(iv_point(0.5), t_iv);
    Ival cos_ht = iv_cos_0_pi(half_t);
    Ival pi_iv = iv_make(rd_down_trans(M_PI), rd_up_trans(M_PI));
    Ival pi_over_L;
    if (iv_div_safe(pi_iv, iv_point((double)L), &pi_over_L) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival cos_piL = iv_cos_0_pi(pi_over_L);
    Ival ratio;
    if (iv_div_safe(cos_piL, cos_ht, &ratio) != ST_OK) return rd_up_trans((double)L * M_PI);
    if (ratio.hi >= 1.0) return rd_up_trans((double)L * M_PI);
    Ival ang;
    if (iv_asin_safe(ratio, &ang) != ST_OK) return rd_up_trans((double)L * M_PI);
    Ival tot = iv_mul(iv_point(2.0 * (double)L), ang);
    return rd_up(tot.hi + 1e-12);
}

/* Exact spherical rhombus coupling (M6 A3(a)):
 * (1 + c1)(1 + c2) = 4 u^2, c = u^2 + (1 - u^2) cos(theta).
 * Returns ST_OK, ST_CONTRA, or ST_NUM_FAIL. */
static inline int iv_rhombus_partner_safe(Ival u, Ival th1, Ival *th2_out) {
    Ival u2 = iv_sqr(u);
    Ival one_m_u2 = iv_sub(iv_point(1.0), u2);
    Ival cth1 = iv_cos_0_pi(th1);
    Ival c1 = iv_add(u2, iv_mul(one_m_u2, cth1));
    Ival denom = iv_add(iv_point(1.0), c1);
    Ival four_u2 = iv_mul(iv_point(4.0), u2);
    Ival one_p_c2;
    if (iv_div_safe(four_u2, denom, &one_p_c2) != ST_OK) return ST_NUM_FAIL;
    Ival c2 = iv_sub(one_p_c2, iv_point(1.0));
    Ival num = iv_sub(c2, u2);
    Ival cth2;
    if (iv_div_safe(num, one_m_u2, &cth2) != ST_OK) return ST_NUM_FAIL;
    return iv_acos_safe(cth2, th2_out);
}

typedef struct {
    Ival x, y, z;
} IVec3;

static inline int ivec_finite(IVec3 a) {
    return iv_finite(a.x) && iv_finite(a.y) && iv_finite(a.z);
}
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
    int flen[MAXF];
    int fverts[MAXF][8];
    int n_vars;
    int face_var_idx[MAXF][8];
    int v_inc_count[MAXN];
    int v_inc_var[MAXN][MAXDEG];
    int v_inc_face[MAXN][MAXDEG];
    int v_inc_fpos[MAXN][MAXDEG];
    int v_tri_count[MAXN];
    unsigned char raw[1 + MAXN * (MAXN + 1)];
    size_t raw_len;
} Graph;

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
#define MAX_LP_VARS 128
#define MAX_LP_ROWS 1024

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
        Ival box = iv_make(lp->lb[j], lp->ub[j]);
        lhs_bound = iv_add(lhs_bound, iv_mul(rj, box));
    }
    if (!iv_finite(yb) || !iv_finite(lhs_bound)) return 0;
    double margin = rd_down(lhs_bound.lo - yb.hi);
    /* A1-5: Require generous 1e-9 margin so exact GMP mpq_t verifier always agrees */
    if (isfinite(margin) && margin > 1e-9) {
        *margin_out = margin;
        return 1;
    }
    return 0;
}

static int solve_stage1_lp(const Graph *g, Ival u_iv, int poly_flags, Stage1LP *lp) {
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
        lp->lb[j] = a_lo;
        lp->ub[j] = is_quad_var[j] ? rd_up(2.0 * a_hi + 1e-12) : pi_hi;
    }

    double row[MAX_LP_VARS];

    /* 1. Vertex angle sums == 2*pi */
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

    /* 2. Variable-to-alpha couplings */
    for (int j = 1; j < lp->nvars; ++j) {
        memset(row, 0, (size_t)lp->nvars * sizeof(double));
        row[0] = 1.0;
        row[j] = -1.0;
        lp_add_row(lp, row, 0.0);
        if (is_quad_var[j]) {
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[0] = -2.0;
            row[j] = 1.0;
            lp_add_row(lp, row, 0.0);
        }
    }

    /* 3. Face constraints (including Track B polygon constraints) */
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 4) {
            int j0 = 1 + g->face_var_idx[fid][0];
            int j1 = 1 + g->face_var_idx[fid][1];
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[0] = 3.0; row[j0] = -1.0; row[j1] = -1.0;
            lp_add_row(lp, row, 0.0);

            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            row[j0] = 1.0; row[j1] = 1.0;
            lp_add_row(lp, row, two_tsq_hi);
        } else if (L >= 5) {
            /* Girard lower bound: sum >= (L-2)*pi (always present, matches v1 row order) */
            memset(row, 0, (size_t)lp->nvars * sizeof(double));
            for (int t = 0; t < L; ++t) row[1 + g->face_var_idx[fid][t]] -= 1.0;
            lp_add_row(lp, row, -((double)(L - 2) * pi_lo) + 1e-12);

            /* Track B P1a: Spherical cap area upper bound for L=5,6 */
            if ((poly_flags & PF_P1A_CAP_UB) && (L == 5 || L == 6)) {
                double cap_ub = compute_cap_sum_ub(L, u_iv.lo);
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < L; ++t) row[1 + g->face_var_idx[fid][t]] += 1.0;
                lp_add_row(lp, row, cap_ub);
            }

            /* Track B P1b: Regular spherical L-gon area upper bound for L=5,6,7 */
            if ((poly_flags & PF_P1B_REG_UB) && (L == 5 || L == 6 || L == 7)) {
                double reg_ub = compute_reg_poly_sum_ub(L, u_iv.lo);
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < L; ++t) row[1 + g->face_var_idx[fid][t]] += 1.0;
                lp_add_row(lp, row, reg_ub);
            }

            /* Track B P2a: MPFR-certified 5-gon angle sum lower bound */
            if ((poly_flags & PF_P2A_5GON_LB) && L == 5) {
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < 5; ++t) row[1 + g->face_var_idx[fid][t]] -= 1.0;
                lp_add_row(lp, row, -FIVE_GON_SUM_LB + 1e-12);
            }

            /* Track B P2b: MPFR-certified 5-gon adjacent-angle pair bounds */
            if ((poly_flags & PF_P2B_5GON_ADJ) && L == 5) {
                for (int t = 0; t < 5; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % 5];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0;
                    lp_add_row(lp, row, -FIVE_GON_ADJ_LB + 1e-12);

                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = 1.0; row[j1] = 1.0;
                    lp_add_row(lp, row, FIVE_GON_ADJ_UB + 1e-12);
                }
            }

            /* Track B P4: Universal 3-edge chain adjacent-angle lower bound (all L >= 5):
             * cot(th_i/2)*cot(th_{i+1}/2) <= u  ==>  th_i + th_{i+1} >= 3*alpha(u) */
            if (poly_flags & PF_P4_CHAIN_ADJ) {
                for (int t = 0; t < L; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % L];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[0] = 3.0; row[j0] = -1.0; row[j1] = -1.0;
                    lp_add_row(lp, row, 0.0);
                }
            }

            /* M7a Track E P5: MPFR-certified universal 4-edge chain 3-angle lower bound (all L >= 5) */
            if (poly_flags & PF_P5_4CHAIN_LB) {
                for (int t = 0; t < L; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % L];
                    int j2 = 1 + g->face_var_idx[fid][(t + 2) % L];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0; row[j2] = -1.0;
                    lp_add_row(lp, row, -FOUR_CHAIN_SUM_LB + 1e-12);
                }
            }

            /* M7a Track E P6: MPFR-certified closed 6-gon bounds (sum, adj pair LB/UB, 3-consec LB/UB, alt-3 LB) */
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6) {
                memset(row, 0, (size_t)lp->nvars * sizeof(double));
                for (int t = 0; t < 6; ++t) row[1 + g->face_var_idx[fid][t]] -= 1.0;
                lp_add_row(lp, row, -SIX_GON_SUM_LB + 1e-12);
                for (int t = 0; t < 6; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % 6];
                    int j2 = 1 + g->face_var_idx[fid][(t + 2) % 6];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0;
                    lp_add_row(lp, row, -SIX_GON_ADJ_LB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = 1.0; row[j1] = 1.0;
                    lp_add_row(lp, row, SIX_GON_ADJ_UB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0; row[j2] = -1.0;
                    lp_add_row(lp, row, -SIX_GON_TRI_LB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = 1.0; row[j1] = 1.0; row[j2] = 1.0;
                    lp_add_row(lp, row, SIX_GON_TRI_UB + 1e-12);
                }
                for (int p = 0; p < 2; ++p) {
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[1 + g->face_var_idx[fid][p]] = -1.0;
                    row[1 + g->face_var_idx[fid][p + 2]] = -1.0;
                    row[1 + g->face_var_idx[fid][p + 4]] = -1.0;
                    lp_add_row(lp, row, -SIX_GON_ALT_LB + 1e-12);
                }
            }
        }
    }

    int N = lp->nvars;
    int M = lp->nrows + N;
    if (M > MAX_LP_ROWS + MAX_LP_VARS) return 0;

    static double T[MAX_LP_ROWS + MAX_LP_VARS][MAX_LP_VARS];
    static double rhs[MAX_LP_ROWS + MAX_LP_VARS];
    int basis[MAX_LP_ROWS + MAX_LP_VARS];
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

    int max_pivots = 500;
    for (int iter = 0; iter < max_pivots; ++iter) {
        int leave = -1;
        double min_rhs = -1e-9;
        for (int i = 0; i < M; ++i) {
            if (rhs[i] < min_rhs) {
                min_rhs = rhs[i];
                leave = i;
                if (iter > 160) break;
            }
        }
        if (leave < 0) return 0;

        int enter = -1;
        double best_t = -1e-11;
        for (int j = 0; j < N; ++j) {
            if (T[leave][j] < best_t) {
                best_t = T[leave][j];
                enter = j;
                if (iter > 160) break;
            }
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
    return 0;
}

/* ---------------- Stage 2: Sound Outward-Rounded Nonlinear Angle Propagation ---------------- */
typedef struct {
    Ival var[MAXCORNERS];
} AngleBox;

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

/* A1-2 & A1-4 FIX: Strictly outward-rounded propagation returning ST_OK, ST_CONTRA, or ST_NUM_FAIL */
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

        /* 1. Vertex angle sums == 2*pi */
        for (int v = 0; v < g->n; ++v) {
            int cnt = g->v_inc_count[v];
            Ival sum = iv_point(0.0);
            for (int k = 0; k < cnt; ++k) {
                int vi = g->v_inc_var[v][k];
                Ival cur = (vi < 0) ? a_iv : box->var[vi];
                sum = iv_add(sum, cur);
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
            st = iv_rhombus_partner_safe(u_iv, box->var[v0], &p1);
            if (st != ST_OK) return st;
            Ival nv1 = iv_inter(box->var[v1], p1);
            if (iv_empty(nv1)) return ST_CONTRA;
            if (nv1.lo > box->var[v1].lo + 1e-12 || nv1.hi < box->var[v1].hi - 1e-12) {
                box->var[v1] = nv1;
                changed = 1;
            }
            st = iv_rhombus_partner_safe(u_iv, box->var[v1], &p0);
            if (st != ST_OK) return st;
            Ival nv0 = iv_inter(box->var[v0], p0);
            if (iv_empty(nv0)) return ST_CONTRA;
            if (nv0.lo > box->var[v0].lo + 1e-12 || nv0.hi < box->var[v0].hi - 1e-12) {
                box->var[v0] = nv0;
                changed = 1;
            }
        }

        /* 3. Girard & Track B face-sum bounds (strictly outward-rounded Ival! Fix A1-2) */
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 5) continue;

            /* Lower bound on sum */
            Ival min_sum = iv_mul(iv_point((double)(L - 2)), pi_iv);
            if ((poly_flags & PF_P2A_5GON_LB) && L == 5 && FIVE_GON_SUM_LB > min_sum.lo) {
                min_sum = iv_point(FIVE_GON_SUM_LB);
            }
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6 && SIX_GON_SUM_LB > min_sum.lo) {
                min_sum = iv_point(SIX_GON_SUM_LB);
            }
            /* Upper bound on sum */
            double ub_val = rd_up_trans((double)L * M_PI);
            if ((poly_flags & PF_P1A_CAP_UB) && (L == 5 || L == 6) && cap_ub[L] < ub_val) {
                ub_val = cap_ub[L];
            }
            if ((poly_flags & PF_P1B_REG_UB) && (L == 5 || L == 6 || L == 7) && reg_ub[L] < ub_val) {
                ub_val = reg_ub[L];
            }
            Ival sum_target = iv_make(min_sum.lo, ub_val);

            Ival sum = iv_point(0.0);
            for (int t = 0; t < L; ++t) sum = iv_add(sum, box->var[g->face_var_idx[fid][t]]);
            if (!iv_finite(sum)) return ST_NUM_FAIL;
            if (sum.hi < sum_target.lo || sum.lo > sum_target.hi) return ST_CONTRA;

            for (int t = 0; t < L; ++t) {
                int vi = g->face_var_idx[fid][t];
                Ival rest = iv_point(0.0);
                for (int j = 0; j < L; ++j) {
                    if (j == t) continue;
                    rest = iv_add(rest, box->var[g->face_var_idx[fid][j]]);
                }
                Ival req = iv_sub(sum_target, rest);
                if (!iv_finite(req)) return ST_NUM_FAIL;
                Ival nv = iv_inter(box->var[vi], req);
                if (iv_empty(nv)) return ST_CONTRA;
                if (nv.lo > box->var[vi].lo + 1e-12 || nv.hi < box->var[vi].hi - 1e-12) {
                    box->var[vi] = nv;
                    changed = 1;
                }
            }

            /* Track B P2b: 5-gon adjacent pair propagation */
            if ((poly_flags & PF_P2B_5GON_ADJ) && L == 5) {
                Ival adj_target = iv_make(FIVE_GON_ADJ_LB, FIVE_GON_ADJ_UB);
                for (int t = 0; t < 5; ++t) {
                    int v0 = g->face_var_idx[fid][t];
                    int v1 = g->face_var_idx[fid][(t + 1) % 5];
                    Ival psum = iv_add(box->var[v0], box->var[v1]);
                    if (!iv_finite(psum)) return ST_NUM_FAIL;
                    if (psum.hi < adj_target.lo || psum.lo > adj_target.hi) return ST_CONTRA;

                    Ival req1 = iv_sub(adj_target, box->var[v0]);
                    Ival nv1 = iv_inter(box->var[v1], req1);
                    if (iv_empty(nv1)) return ST_CONTRA;
                    if (nv1.lo > box->var[v1].lo + 1e-12 || nv1.hi < box->var[v1].hi - 1e-12) {
                        box->var[v1] = nv1;
                        changed = 1;
                    }
                    Ival req0 = iv_sub(adj_target, box->var[v1]);
                    Ival nv0 = iv_inter(box->var[v0], req0);
                    if (iv_empty(nv0)) return ST_CONTRA;
                    if (nv0.lo > box->var[v0].lo + 1e-12 || nv0.hi < box->var[v0].hi - 1e-12) {
                        box->var[v0] = nv0;
                        changed = 1;
                    }
                }
            }

            /* Track B P4: Exact nonlinear 3-edge chain coupling for ALL L >= 5:
             * cot(th0/2) * cot(th1/2) <= u  ==>  th1 >= 2*atan(cot(th0_hi/2) / u_hi) */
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
                            double c_lo = rd_down_trans(cos(half_hi));
                            double s_hi = rd_up_trans(sin(half_hi));
                            if (c_lo > 0.0 && s_hi > 0.0) {
                                double cot_lo = rd_down(c_lo / s_hi);
                                double ratio_lo = rd_down(cot_lo / u_iv.hi);
                                double req_lo = rd_down(2.0 * rd_down_trans(atan(ratio_lo)));
                                if (isfinite(req_lo) && req_lo > box->var[vb].lo + 1e-12) {
                                    if (req_lo > box->var[vb].hi) return ST_CONTRA;
                                    box->var[vb].lo = req_lo;
                                    changed = 1;
                                }
                            }
                        }
                    }
                }
            }

            /* M7a Track E P5: 4-edge chain 3-angle lower bound propagation (all L >= 5) */
            if (poly_flags & PF_P5_4CHAIN_LB) {
                Ival p5_target = iv_make(FOUR_CHAIN_SUM_LB, rd_up_trans(3.0 * M_PI));
                for (int t = 0; t < L; ++t) {
                    int vs[3] = { g->face_var_idx[fid][t], g->face_var_idx[fid][(t + 1) % L], g->face_var_idx[fid][(t + 2) % L] };
                    Ival tsum = iv_add(iv_add(box->var[vs[0]], box->var[vs[1]]), box->var[vs[2]]);
                    if (!iv_finite(tsum)) return ST_NUM_FAIL;
                    if (tsum.hi < p5_target.lo) return ST_CONTRA;
                    for (int k = 0; k < 3; ++k) {
                        Ival rest = iv_add(box->var[vs[(k + 1) % 3]], box->var[vs[(k + 2) % 3]]);
                        Ival req = iv_sub(p5_target, rest);
                        Ival nv = iv_inter(box->var[vs[k]], req);
                        if (iv_empty(nv)) return ST_CONTRA;
                        if (nv.lo > box->var[vs[k]].lo + 1e-12 || nv.hi < box->var[vs[k]].hi - 1e-12) {
                            box->var[vs[k]] = nv;
                            changed = 1;
                        }
                    }
                }
            }

            /* M7a Track E P6: Closed 6-gon adjacent-pair, 3-consec, and alt-3 propagation */
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6) {
                Ival adj6_t = iv_make(SIX_GON_ADJ_LB, SIX_GON_ADJ_UB);
                Ival tri6_t = iv_make(SIX_GON_TRI_LB, SIX_GON_TRI_UB);
                Ival alt6_t = iv_make(SIX_GON_ALT_LB, rd_up_trans(3.0 * M_PI));
                for (int t = 0; t < 6; ++t) {
                    int v0 = g->face_var_idx[fid][t];
                    int v1 = g->face_var_idx[fid][(t + 1) % 6];
                    int v2 = g->face_var_idx[fid][(t + 2) % 6];
                    Ival psum = iv_add(box->var[v0], box->var[v1]);
                    if (!iv_finite(psum)) return ST_NUM_FAIL;
                    if (psum.hi < adj6_t.lo || psum.lo > adj6_t.hi) return ST_CONTRA;
                    Ival nv1 = iv_inter(box->var[v1], iv_sub(adj6_t, box->var[v0]));
                    if (iv_empty(nv1)) return ST_CONTRA;
                    if (nv1.lo > box->var[v1].lo + 1e-12 || nv1.hi < box->var[v1].hi - 1e-12) { box->var[v1] = nv1; changed = 1; }
                    Ival nv0 = iv_inter(box->var[v0], iv_sub(adj6_t, box->var[v1]));
                    if (iv_empty(nv0)) return ST_CONTRA;
                    if (nv0.lo > box->var[v0].lo + 1e-12 || nv0.hi < box->var[v0].hi - 1e-12) { box->var[v0] = nv0; changed = 1; }

                    int vs[3] = { v0, v1, v2 };
                    Ival tsum = iv_add(iv_add(box->var[v0], box->var[v1]), box->var[v2]);
                    if (!iv_finite(tsum)) return ST_NUM_FAIL;
                    if (tsum.hi < tri6_t.lo || tsum.lo > tri6_t.hi) return ST_CONTRA;
                    for (int k = 0; k < 3; ++k) {
                        Ival rest = iv_add(box->var[vs[(k + 1) % 3]], box->var[vs[(k + 2) % 3]]);
                        Ival nv = iv_inter(box->var[vs[k]], iv_sub(tri6_t, rest));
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
                        Ival rest = iv_add(box->var[vs[(k + 1) % 3]], box->var[vs[(k + 2) % 3]]);
                        Ival nv = iv_inter(box->var[vs[k]], iv_sub(alt6_t, rest));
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

static int run_stage2_prop(const Graph *g, Ival u_iv, int poly_flags, int max_u_splits, int *sub_tested) {
    int n_sub = 1 << max_u_splits;
    double step = (u_iv.hi - u_iv.lo) / (double)n_sub;
    *sub_tested = 0;
    for (int s = 0; s < n_sub; ++s) {
        (*sub_tested)++;
        double lo = (s == 0) ? u_iv.lo : (u_iv.lo + s * step);
        double hi = (s == n_sub - 1) ? u_iv.hi : (u_iv.lo + (s + 1) * step);
        Ival sub_u = iv_make(lo, hi);
        AngleBox box;
        if (init_angle_box(g, sub_u, &box) != ST_OK) return 0;
        int st = propagate_angles(g, sub_u, poly_flags, &box);
        if (st != ST_CONTRA) return 0; /* ST_OK or ST_NUM_FAIL -> NOT refuted */
    }
    return 1;
}

/* ---------------- Stage 3: 3D Spherical IA + Explicit Split-Tree Certificates (Track C) ---------------- */
typedef struct {
    Ival u;
    AngleBox abox;
    uint32_t placed;
    IVec3 pos[MAXN];
    int depth;
} BnBNode;

/* Explicit split-tree node (Track C): zero-search independent verification! */
enum {
    TNODE_LEAF = 0,
    TNODE_SPLIT_U = 1,
    TNODE_SPLIT_ANG = 2,
    TNODE_SPLIT_R3 = 3,
    TNODE_PLACE_HINGE = 4
};

typedef struct {
    int kind;
    int var;      /* ang var idx, or R3 target w, or hinge fid */
    int arg1;     /* R3 placed neighbor a, or hinge pos t */
    int arg2;     /* R3 placed neighbor b */
    double mid;   /* split midpoint for U or ANG */
    int left;     /* child index (or sole child for PLACE_HINGE) */
    int right;    /* second child index (R or N) */
} TreeNode;

typedef struct {
    TreeNode nodes[MAX_TREE_NODES];
    int count;
    int root;
    int overflow;
} SplitTree;

static int stree_alloc(SplitTree *tr, int kind) {
    if (tr->count >= MAX_TREE_NODES) {
        tr->overflow = 1;
        return -1;
    }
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
    } else if (tn->kind == TNODE_SPLIT_U) {
        fprintf(fp, "{\"t\":\"U\",\"m\":%.17g,\"l\":", tn->mid);
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, ",\"r\":");
        stree_write_json(fp, tr, tn->right);
        fprintf(fp, "}");
    } else if (tn->kind == TNODE_SPLIT_ANG) {
        fprintf(fp, "{\"t\":\"A\",\"v\":%d,\"m\":%.17g,\"l\":", tn->var, tn->mid);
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

/* Returns ST_OK, ST_CONTRA, or ST_NUM_FAIL (Fix A1-4) */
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
    Ival one_p_2u = iv_add(iv_point(1.0), iv_mul(iv_point(2.0), u));
    Ival sq;
    int st = iv_sqrt_safe(one_p_2u, &sq);
    if (st != ST_OK) return st;
    Ival c2;
    if (iv_div_safe(sq, one_p_u, &c2) != ST_OK) return ST_NUM_FAIL;
    IVec3 sum = ivec_add(pa, pb);
    IVec3 crs = ivec_cross(pb, pa);
    IVec3 res = ivec_add(ivec_scale(c1, sum), ivec_scale(c2, crs));
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pc_out = res;
    return ST_OK;
}

static int place_rhombus_3d(IVec3 pa, IVec3 pb, IVec3 pc, IVec3 *pe_out) {
    IVec3 n = ivec_cross(pa, pc);
    Ival n2 = ivec_norm2(n);
    if (!iv_finite(n2) || n2.lo <= 1e-12) return ST_NUM_FAIL;
    Ival bn = ivec_dot(pb, n);
    Ival two_bn = iv_mul(iv_point(2.0), bn);
    Ival coef;
    if (iv_div_safe(two_bn, n2, &coef) != ST_OK) return ST_NUM_FAIL;
    IVec3 res = ivec_sub(pb, ivec_scale(coef, n));
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pe_out = res;
    return ST_OK;
}

static int place_hinge_3d(Ival u, IVec3 pa, IVec3 pb, Ival th, IVec3 *pw_out) {
    Ival one_m_u2 = iv_sub(iv_point(1.0), iv_sqr(u));
    Ival s;
    int st = iv_sqrt_safe(one_m_u2, &s);
    if (st != ST_OK || s.lo <= 1e-12) return ST_NUM_FAIL;
    IVec3 raw_e1 = ivec_sub(pb, ivec_scale(u, pa));
    Ival inv_s;
    if (iv_div_safe(iv_point(1.0), s, &inv_s) != ST_OK) return ST_NUM_FAIL;
    IVec3 e1 = ivec_scale(inv_s, raw_e1);
    IVec3 e2 = ivec_cross(pa, e1);
    Ival cth = iv_cos_0_pi(th);
    Ival sth = iv_sin_0_pi(th);
    IVec3 tang = ivec_sub(ivec_scale(cth, e1), ivec_scale(sth, e2));
    IVec3 res = ivec_add(ivec_scale(u, pa), ivec_scale(s, tang));
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pw_out = res;
    return ST_OK;
}

/* Track B P3: Exact 3D two-neighbor circle intersection on S^2.
 * Given placed unit vectors pa, pb and edge cosine u, any unit vector w with
 *   w.pa = u  AND  w.pb = u
 * satisfies (with c = pa.pb):
 *   1 + c - 2*u^2 >= 0  (2-edge triangle inequality: d(a,b) <= 2t)
 *   w = (u/(1+c))*(pa + pb) + sign * sqrt((1 + c - 2*u^2)/((1 + c)*(1 - c^2))) * (pa x pb)
 * Returns ST_CONTRA if 1 + c - 2*u^2 < 0 strictly, ST_NUM_FAIL if degenerate/non-finite,
 * else ST_OK with *pw_out populated for sign in {+1, -1}. */
static int place_two_circle_3d(Ival u, IVec3 pa, IVec3 pb, int sign, IVec3 *pw_out) {
    Ival c = ivec_dot(pa, pb);
    if (!iv_finite(c)) return ST_NUM_FAIL;
    Ival one_p_c = iv_add(iv_point(1.0), c);
    Ival u2 = iv_sqr(u);
    Ival two_u2 = iv_mul(iv_point(2.0), u2);
    Ival rad_num = iv_sub(one_p_c, two_u2);
    if (!iv_finite(rad_num)) return ST_NUM_FAIL;
    if (rad_num.hi < 0.0) return ST_CONTRA; /* exact 2-edge triangle inequality contradiction! */

    Ival one_m_c2 = iv_sub(iv_point(1.0), iv_sqr(c));
    if (!iv_finite(one_p_c) || one_p_c.lo <= 1e-10) return ST_NUM_FAIL;
    if (!iv_finite(one_m_c2) || one_m_c2.lo <= 1e-10) return ST_NUM_FAIL;
    Ival rad_den = iv_mul(one_p_c, one_m_c2);
    if (!iv_finite(rad_den) || rad_den.lo <= 1e-12) return ST_NUM_FAIL;

    Ival c1;
    if (iv_div_safe(u, one_p_c, &c1) != ST_OK) return ST_NUM_FAIL;
    Ival ratio;
    if (iv_div_safe(rad_num, rad_den, &ratio) != ST_OK) return ST_NUM_FAIL;
    Ival c2;
    int st = iv_sqrt_safe(ratio, &c2);
    if (st != ST_OK) return st;

    IVec3 sum = ivec_add(pa, pb);
    IVec3 crs = ivec_cross(pa, pb);
    IVec3 base = ivec_scale(c1, sum);
    IVec3 perp = ivec_scale(c2, crs);
    IVec3 res = (sign >= 0) ? ivec_add(base, perp) : ivec_sub(base, perp);
    if (!ivec_finite(res)) return ST_NUM_FAIL;
    *pw_out = res;
    return ST_OK;
}

/* Rigid 3D propagation (R1 triangles + R2 rhombi + pairwise checks + optional P3 2-edge reachability check).
 * Returns ST_OK, ST_CONTRA, or ST_NUM_FAIL. */
static int propagate_3d(const Graph *g, int poly_flags, BnBNode *nd) {
    int st = check_placed_3d(g, nd);
    if (st != ST_OK) return st;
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
                        st = place_triangle_3d(nd->u, nd->pos[a], nd->pos[b], &pc);
                        if (st != ST_OK) return st;
                        nd->pos[c] = pc;
                        nd->placed |= (1U << c);
                        st = check_placed_3d(g, nd);
                        if (st != ST_OK) return st;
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
                        if (place_rhombus_3d(nd->pos[a], nd->pos[b], nd->pos[c], &pe) == ST_OK) {
                            nd->pos[e] = pe;
                            nd->placed |= (1U << e);
                            st = check_placed_3d(g, nd);
                            if (st != ST_OK) return st;
                            prog = 1;
                        }
                    }
                }
            }
        }
        /* Track B P3: Check 2-edge triangle inequality for any unplaced vertex with >= 2 placed neighbors */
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
                        if (c.hi < two_u2_m1.lo) return ST_CONTRA; /* 2-edge reachability contradiction! */
                    }
                }
            }
        }
    }
    return ST_OK;
}

static inline double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

/* Recursive DFS building an EXPLICIT split-tree certificate (Track C).
 * Returns tree node index >= 0 if subtree is 100% CERTIFIED refuted, else -1 (capped/unresolved). */
typedef struct {
    const Graph *g;
    int poly_flags;
    int sa, sb;
    int max_nodes;
    double t0_ms;
    double max_ms;
    int nodes_used;
    int did_split;
    int best_placed_cnt;
    BnBNode *best_surviving;
    SplitTree *tree;
} S3Ctx;

static int s3_dfs(S3Ctx *ctx, BnBNode nd, int r3_placed_w, int r3_a, int r3_b, int r3_sign) {
    if (ctx->tree->overflow) return -1;
    if (ctx->nodes_used >= ctx->max_nodes) return -1;
    if (ctx->nodes_used > 0 && (ctx->nodes_used & 7) == 0 && (now_ms() - ctx->t0_ms) >= ctx->max_ms) {
        return -1;
    }
    ctx->nodes_used++;

    const Graph *g = ctx->g;

    /* 1. Propagate angles */
    int st = propagate_angles(g, nd.u, ctx->poly_flags, &nd.abox);
    if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
    if (st == ST_NUM_FAIL) return -1;

    /* 2. Seed v0, v1 if not yet placed (root or after u/angle split) */
    if (nd.placed == 0) {
        nd.placed = (1U << ctx->sa) | (1U << ctx->sb);
        nd.pos[ctx->sa].x = iv_point(0.0);
        nd.pos[ctx->sa].y = iv_point(0.0);
        nd.pos[ctx->sa].z = iv_point(1.0);
        Ival one_m_u2 = iv_sub(iv_point(1.0), iv_sqr(nd.u));
        Ival s_u;
        st = iv_sqrt_safe(one_m_u2, &s_u);
        if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
        if (st != ST_OK) return -1;
        nd.pos[ctx->sb].x = s_u;
        nd.pos[ctx->sb].y = iv_point(0.0);
        nd.pos[ctx->sb].z = nd.u;
    }

    /* If arriving from an R3 split branch, apply exact two-circle placement now */
    if (r3_placed_w >= 0) {
        IVec3 pw;
        st = place_two_circle_3d(nd.u, nd.pos[r3_a], nd.pos[r3_b], r3_sign, &pw);
        if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
        if (st != ST_OK) return -1;
        nd.pos[r3_placed_w] = pw;
        nd.placed |= (1U << r3_placed_w);
    }

    /* 3. Rigid 3D propagation */
    st = propagate_3d(g, ctx->poly_flags, &nd);
    if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
    if (st == ST_NUM_FAIL) return -1;

    uint32_t all_mask = (1U << g->n) - 1U;

    /* Record best surviving placement for Stage 4 warm-start */
    int pcnt = __builtin_popcount(nd.placed);
    if (ctx->best_surviving && pcnt > ctx->best_placed_cnt) {
        ctx->best_placed_cnt = pcnt;
        *ctx->best_surviving = nd;
    }

    /* 4. Track B P3: Check if an unplaced vertex has >= 2 placed neighbors (R3 circle intersection!) */
    if ((ctx->poly_flags & PF_P3_R3_CLOSE) && nd.placed != all_mask && nd.depth < 14) {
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
                        best_sin2 = s2.lo;
                        best_w = w; best_a = pn[i]; best_b = pn[j];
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

    /* 5. Find best unplaced hinge (fid, t) adjacent to two placed vertices (a, b) */
    int best_fid = -1, best_t = -1, best_var = -1;
    double best_score = 1e9;
    if (nd.placed != all_mask) {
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
                    /* Prefer 4-gons first, then 5-gons (especially if P3 enabled), then 6/7-gons */
                    double bonus = (L == 4) ? 0.0 : ((L == 5 && (ctx->poly_flags & PF_P3_R3_CLOSE)) ? 0.5 : 2.0);
                    double score = wid + bonus;
                    if (score < best_score) {
                        best_score = score;
                        best_fid = fid;
                        best_t = t;
                        best_var = vi;
                    }
                }
            }
        }
    }

    /* Try placing narrow hinge explicitly (recorded as TNODE_PLACE_HINGE in tree!) */
    if (best_fid >= 0) {
        int L = g->flen[best_fid];
        int w = g->fverts[best_fid][(best_t + L - 1) % L];
        int a = g->fverts[best_fid][best_t];
        int b = g->fverts[best_fid][(best_t + 1) % L];
        double var_w = nd.abox.var[best_var].hi - nd.abox.var[best_var].lo;

        IVec3 pw;
        if (place_hinge_3d(nd.u, nd.pos[a], nd.pos[b], nd.abox.var[best_var], &pw) == ST_OK) {
            BnBNode probe = nd;
            probe.pos[w] = pw;
            probe.placed |= (1U << w);
            int pst = propagate_3d(g, ctx->poly_flags, &probe);
            if (pst == ST_CONTRA) {
                int leaf = stree_alloc(ctx->tree, TNODE_LEAF);
                if (leaf < 0) return -1;
                int me = stree_alloc(ctx->tree, TNODE_PLACE_HINGE);
                if (me < 0) return -1;
                ctx->tree->nodes[me].var = best_fid;
                ctx->tree->nodes[me].arg1 = best_t;
                ctx->tree->nodes[me].left = leaf;
                return me;
            }
            if (pst == ST_OK && var_w <= 0.15 && nd.depth < 14) {
                probe.depth = nd.depth + 1;
                int ch = s3_dfs(ctx, probe, -1, -1, -1, 0);
                if (ch < 0) return -1;
                int me = stree_alloc(ctx->tree, TNODE_PLACE_HINGE);
                if (me < 0) return -1;
                ctx->tree->nodes[me].var = best_fid;
                ctx->tree->nodes[me].arg1 = best_t;
                ctx->tree->nodes[me].left = ch;
                return me;
            }
        }
    }

    if (nd.depth >= 14) return -1;

    /* 6. If all vertices placed, split u */
    if (nd.placed == all_mask) {
        if (nd.u.hi - nd.u.lo > 1e-4) {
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
            ctx->tree->nodes[me].mid = mid;
            ctx->tree->nodes[me].left = li;
            ctx->tree->nodes[me].right = ri;
            return me;
        }
        return -1;
    }

    if (best_fid < 0) return -1;

    /* 7. Split best hinge angle variable or u */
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
        ctx->tree->nodes[me].var = best_var;
        ctx->tree->nodes[me].mid = mid;
        ctx->tree->nodes[me].left = li;
        ctx->tree->nodes[me].right = ri;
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
        ctx->tree->nodes[me].mid = mid;
        ctx->tree->nodes[me].left = li;
        ctx->tree->nodes[me].right = ri;
        return me;
    }
    return -1;
}

static int run_stage3_3d(
    const Graph *g,
    Ival u_root,
    int poly_flags,
    int max_nodes,
    double max_ms,
    int *nodes_used,
    int *seed_a_out,
    int *seed_b_out,
    int *rigid_cnt_out,
    BnBNode *best_surviving_out,
    SplitTree *tree_out)
{
    int sa, sb, rcnt;
    choose_seed_edge(g, &sa, &sb, &rcnt);
    *seed_a_out = sa;
    *seed_b_out = sb;
    *rigid_cnt_out = rcnt;

    tree_out->count = 0;
    tree_out->root = -1;
    tree_out->overflow = 0;

    BnBNode root;
    memset(&root, 0, sizeof(root));
    root.u = u_root;
    if (init_angle_box(g, u_root, &root.abox) != ST_OK) {
        *nodes_used = 0;
        return 0;
    }
    root.placed = 0;
    root.depth = 0;

    if (best_surviving_out) memset(best_surviving_out, 0, sizeof(*best_surviving_out));

    S3Ctx ctx;
    ctx.g = g;
    ctx.poly_flags = poly_flags;
    ctx.sa = sa;
    ctx.sb = sb;
    ctx.max_nodes = max_nodes;
    ctx.t0_ms = now_ms();
    ctx.max_ms = max_ms;
    ctx.nodes_used = 0;
    ctx.did_split = 0;
    ctx.best_placed_cnt = -1;
    ctx.best_surviving = best_surviving_out;
    ctx.tree = tree_out;

    int ridx = s3_dfs(&ctx, root, -1, -1, -1, 0);
    *nodes_used = ctx.nodes_used;
    if (ridx < 0) return 0;
    tree_out->root = ridx;
    return ctx.did_split ? 2 : 1;
}

/* ---------------- Stage 4: Uncertified Numerical Optimization Screening ---------------- */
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
    double gu = 0.0, E = 0.0, me = 0.0, mne = 0.0;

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
    for (int i = 0; i < n; ++i) {
        double dg = Gp[i][0]*P[i][0] + Gp[i][1]*P[i][1] + Gp[i][2]*P[i][2];
        for (int c = 0; c < 3; ++c) Gp[i][c] -= dg * P[i][c];
    }
    *Gu = gu;
    *max_edge_err = me;
    *max_nonedge_viol = mne;
    return E;
}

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
    double best_E = 1e9, best_u = 0.5 * (u_iv.lo + u_iv.hi), best_me = 1e9, best_mne = 1e9;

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
        if (E < best_E) { best_E = E; best_u = u; best_me = me; best_mne = mne; }
        if (best_me < 1e-4 && best_mne < 1e-4) break;
    }

    *best_E_out = best_E; *best_u_out = best_u; *best_me_out = best_me; *best_mne_out = best_mne;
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

typedef struct {
    uint64_t total;
    uint64_t cert_s1;
    uint64_t cert_s2;
    uint64_t cert_s3_rigid;
    uint64_t cert_s3_tree;
    uint64_t uncert_num;
    uint64_t unresolved;
    uint64_t feasible;
    uint64_t s3_capped;
    double total_ms;
} BucketStats;

int main(int argc, char **argv) {
    int max_bnb_nodes = 128;
    double max_graph_ms = 20.0;
    int s2_u_splits = 3;
    int s4_starts = 4;
    int s4_iters = 250;
    int enable_s4 = 1;
    int max_graphs = 0;
    int cert_sample_every = 0;
    int poly_flags = PF_ALL;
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
        else if (strcmp(argv[i], "--poly-flags") == 0 && i + 1 < argc) poly_flags = atoi(argv[++i]);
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
    uint64_t cnt_cert_s1 = 0, cnt_cert_s2 = 0, cnt_cert_s3_rigid = 0, cnt_cert_s3_tree = 0;
    uint64_t cnt_uncert_num = 0, cnt_unresolved = 0, cnt_feasible = 0, cnt_error = 0;
    uint64_t cnt_s3_capped = 0, cnt_certs_written = 0;

    double cpu_s1_ms = 0.0, cpu_s2_ms = 0.0, cpu_s3_ms = 0.0, cpu_s4_ms = 0.0, cert_gen_ms = 0.0;
    uint64_t app_s1 = 0, app_s2 = 0, app_s3 = 0, app_s4 = 0;
    uint64_t total_bnb_nodes = 0;

    TimeArr ta_total = {0};
    BucketStats by_maxf[2] = {{0}};
    BucketStats by_f567[2] = {{0}};

    int seen_n = -1, mixed_n = 0;
    Graph g;
    static Stage1LP lp;
    static SplitTree stree;

    while (1) {
        if (max_graphs > 0 && (int)total_input >= max_graphs) break;
        int pr = parse_graph(fr, &g);
        if (pr == 0) break;
        total_input++;
        if (pr < 0) { cnt_error++; break; }
        if (seen_n < 0) seen_n = g.n;
        else if (seen_n != g.n) mixed_n = 1;

        double gt0 = now_ms();
        Ival u_iv = (g.f_cnt[7] > 0) ? iv_make(U_MIN_F7, U_MAX_D) : iv_make(U_MIN_F6, U_MAX_D);
        int mf_idx = (g.f_cnt[7] > 0) ? 1 : 0;
        int f567_idx = (g.f_cnt[5] + g.f_cnt[6] + g.f_cnt[7] > 0) ? 1 : 0;
        by_maxf[mf_idx].total++;
        by_f567[f567_idx].total++;

        /* Stage 1 */
        app_s1++;
        double t1 = now_ms();
        int s1_ref = solve_stage1_lp(&g, u_iv, poly_flags, &lp);
        cpu_s1_ms += (now_ms() - t1);

        if (s1_ref) {
            cnt_cert_s1++;
            by_maxf[mf_idx].cert_s1++;
            by_f567[f567_idx].cert_s1++;
            if (fp_certs && (cert_sample_every == 0 || (cnt_cert_s1 % (uint64_t)cert_sample_every == 1))) {
                double tc0 = now_ms();
                fprintf(fp_certs, "{\"ver\":\"m2-v2.0\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"stage\":\"S1_angle_lp\",\"u\":[%.12f,%.12f],\"margin\":%.6e,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags, u_iv.lo, u_iv.hi, lp.cert_margin);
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

        /* Stage 2 */
        app_s2++;
        double t2 = now_ms();
        int sub_tested = 0;
        int s2_ref = run_stage2_prop(&g, u_iv, poly_flags, s2_u_splits, &sub_tested);
        cpu_s2_ms += (now_ms() - t2);

        if (s2_ref) {
            cnt_cert_s2++;
            by_maxf[mf_idx].cert_s2++;
            by_f567[f567_idx].cert_s2++;
            if (fp_certs && (cert_sample_every == 0 || (cnt_cert_s2 % (uint64_t)cert_sample_every == 1))) {
                double tc0 = now_ms();
                fprintf(fp_certs, "{\"ver\":\"m2-v2.0\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"stage\":\"S2_interval_prop\",\"u\":[%.12f,%.12f],\"u_splits\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags, u_iv.lo, u_iv.hi, s2_u_splits);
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

        /* Stage 3 */
        app_s3++;
        double t3 = now_ms();
        int nodes_used = 0, sa = 0, sb = 0, rcnt = 0;
        BnBNode warm_node;
        int s3_res = run_stage3_3d(&g, u_iv, poly_flags, max_bnb_nodes, max_graph_ms,
                                   &nodes_used, &sa, &sb, &rcnt, &warm_node, &stree);
        cpu_s3_ms += (now_ms() - t3);
        total_bnb_nodes += (uint64_t)nodes_used;

        if (s3_res == 1 || s3_res == 2) {
            if (s3_res == 1) {
                cnt_cert_s3_rigid++;
                by_maxf[mf_idx].cert_s3_rigid++;
                by_f567[f567_idx].cert_s3_rigid++;
            } else {
                cnt_cert_s3_tree++;
                by_maxf[mf_idx].cert_s3_tree++;
                by_f567[f567_idx].cert_s3_tree++;
            }
            uint64_t s3_tot = cnt_cert_s3_rigid + cnt_cert_s3_tree;
            if (fp_certs && (cert_sample_every == 0 || (s3_tot % (uint64_t)cert_sample_every == 1))) {
                double tc0 = now_ms();
                fprintf(fp_certs, "{\"ver\":\"m2-v2.0\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"stage\":\"%s\",\"u\":[%.12f,%.12f],\"seed\":[%d,%d],\"rigid_cnt\":%d,\"nodes\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags,
                        (s3_res == 1) ? "S3_rigid_3d_ia" : "S3_tree_3d_ia",
                        u_iv.lo, u_iv.hi, sa, sb, rcnt, nodes_used);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\",\"tree\":");
                stree_write_json(fp_certs, &stree, stree.root);
                fprintf(fp_certs, "}\n");
                cert_gen_ms += (now_ms() - tc0);
                cnt_certs_written++;
            }
            double gdt = now_ms() - gt0;
            ta_push(&ta_total, gdt);
            by_maxf[mf_idx].total_ms += gdt;
            by_f567[f567_idx].total_ms += gdt;
            continue;
        }

        cnt_s3_capped++;
        by_maxf[mf_idx].s3_capped++;
        by_f567[f567_idx].s3_capped++;

        /* Stage 4 */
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

    uint64_t total_certified = cnt_cert_s1 + cnt_cert_s2 + cnt_cert_s3_rigid + cnt_cert_s3_tree;
    uint64_t total_accounted = total_certified + cnt_uncert_num + cnt_unresolved + cnt_feasible + cnt_error;
    int conservation_ok = (total_accounted == total_input);

    if (ta_total.len > 0) qsort(ta_total.data, ta_total.len, sizeof(double), cmp_double);
    double mean_ms = ta_total.len ? (ta_total.sum / (double)ta_total.len) : 0.0;

    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    double cpu_sec = (double)ru.ru_utime.tv_sec + (double)ru.ru_utime.tv_usec * 1e-6
                   + (double)ru.ru_stime.tv_sec + (double)ru.ru_stime.tv_usec * 1e-6;

    printf("{\n");
    printf("  \"version\": \"m2-v2.0\",\n");
    printf("  \"poly_flags\": %d,\n", poly_flags);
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
    printf("    \"S3_3d_ia_tree\": {\"applied\": %llu, \"certified_rigid\": %llu, \"certified_tree\": %llu, \"capped\": %llu, \"total_bnb_nodes\": %llu, \"time_ms\": %.3f},\n",
           (unsigned long long)app_s3, (unsigned long long)cnt_cert_s3_rigid,
           (unsigned long long)cnt_cert_s3_tree, (unsigned long long)cnt_s3_capped,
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
        uint64_t cert = b->cert_s1 + b->cert_s2 + b->cert_s3_rigid + b->cert_s3_tree;
        printf("    \"%s\": {\"total\": %llu, \"certified\": %llu, \"s1\": %llu, \"s2\": %llu, \"s3_rigid\": %llu, \"s3_tree\": %llu, \"s3_capped\": %llu, \"uncert_num\": %llu, \"unresolved\": %llu, \"feasible\": %llu, \"total_ms\": %.3f}%s\n",
               i == 0 ? "max_face_le_6" : "max_face_eq_7",
               (unsigned long long)b->total, (unsigned long long)cert,
               (unsigned long long)b->cert_s1, (unsigned long long)b->cert_s2,
               (unsigned long long)b->cert_s3_rigid, (unsigned long long)b->cert_s3_tree,
               (unsigned long long)b->s3_capped, (unsigned long long)b->uncert_num,
               (unsigned long long)b->unresolved, (unsigned long long)b->feasible,
               b->total_ms, i == 0 ? "," : "");
    }
    printf("  },\n");
    printf("  \"stratified_by_large_faces\": {\n");
    for (int i = 0; i < 2; ++i) {
        const BucketStats *b = &by_f567[i];
        uint64_t cert = b->cert_s1 + b->cert_s2 + b->cert_s3_rigid + b->cert_s3_tree;
        printf("    \"%s\": {\"total\": %llu, \"certified\": %llu, \"s1\": %llu, \"s2\": %llu, \"s3_rigid\": %llu, \"s3_tree\": %llu, \"s3_capped\": %llu, \"uncert_num\": %llu, \"unresolved\": %llu, \"feasible\": %llu, \"total_ms\": %.3f}%s\n",
               i == 0 ? "triquad_only" : "has_567_gon",
               (unsigned long long)b->total, (unsigned long long)cert,
               (unsigned long long)b->cert_s1, (unsigned long long)b->cert_s2,
               (unsigned long long)b->cert_s3_rigid, (unsigned long long)b->cert_s3_tree,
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
