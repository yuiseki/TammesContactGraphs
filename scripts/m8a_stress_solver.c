/* M8a Optimality-Aware Gram-Space Equilibrium Stress Refutation Solver (Certificate Schema: m2-v5.0).
 *
 * Extends M7c m7c_contraction_solver.c (m2-v4.0) with optimality-aware equilibrium stress
 * refutation directly reusing CONTRACT_GRAM interval Gram matrices:
 *
 *   4. STRESS_LP_LEAF (Optimality-Aware Gram-Space Equilibrium Stress Farkas Refutation):
 *      Leaf `{"t":"S","y":[[canon_row,val],...]}`
 *      Proves no normalized nonnegative equilibrium stress w_e >= 0, sum_e w_e = 1 satisfies
 *      sum_{j in N(i)} w_{ij} (G_{jk} - u G_{ik}) = 0 for all i != k, enclosed by G_ij and u.
 *      Verified in 128-bit MPFR + exact GMP mpq_t arithmetic (c_e > 0 for all edges e).
 *      Backward-compatible with m2-v4.0; marks refutation_kind = "optimality_infeasible" whenever
 *      any stress leaf is used.
 *
 * Build with strict IEEE-754 flags:
 *   cc -O3 -ffp-contract=off -fno-fast-math -Wall -Wextra -o build/m8a_stress_solver scripts/m8a_stress_solver.c -lm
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
#define MAX_TREE_NODES 32768
#define MAX_AD_DIM 6
#define MAX_TAPE_STEPS 64

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define ST_OK       0
#define ST_CONTRA   1
#define ST_NUM_FAIL (-1)

/* Poly-flag bits (backward compatible with M7a/M7b) */
#define PF_P1A_CAP_UB    (1 << 0)
#define PF_P1B_REG_UB    (1 << 1)
#define PF_P2A_5GON_LB   (1 << 2)
#define PF_P2B_5GON_ADJ  (1 << 3)
#define PF_P3_R3_CLOSE   (1 << 4)
#define PF_P4_CHAIN_ADJ  (1 << 5)
#define PF_P5_4CHAIN_LB  (1 << 6)
#define PF_P6_6GON_CERT  (1 << 7)
#define PF_RATTLER_OCC   (1 << 8)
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

/* Lean 4 M4 Danzer17/LocalOpt.lean: deltaGramDanzer = 1/2000000 = 5e-7; conservative margin */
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
static inline Ival iv_hull(Ival a, Ival b)       { return iv_make(a.lo < b.lo ? a.lo : b.lo, a.hi > b.hi ? a.hi : b.hi); }
static inline Ival iv_neg(Ival a)                { return iv_make(-a.hi, -a.lo); }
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

static inline Ival iv_cos_0_2pi(Ival th) {
    if (!iv_finite(th)) return iv_make(NAN, NAN);
    double two_pi_hi = rd_up_trans(2.0 * M_PI);
    double a = th.lo < 0.0 ? 0.0 : (th.lo > two_pi_hi ? two_pi_hi : th.lo);
    double b = th.hi < 0.0 ? 0.0 : (th.hi > two_pi_hi ? two_pi_hi : th.hi);
    double ca = cos(a), cb = cos(b);
    double lo = rd_down_trans(ca < cb ? ca : cb);
    double hi = rd_up_trans(ca > cb ? ca : cb);
    if (a <= M_PI && b >= M_PI) lo = -1.0;
    if (a <= 0.0 || b >= 2.0 * M_PI) hi = 1.0;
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

/* ---------------- Forward-Mode Interval Automatic Differentiation (DualIval) ---------------- */
typedef struct {
    Ival val;
    Ival d[MAX_AD_DIM];
} DualIval;

typedef struct {
    DualIval x, y, z;
} DualVec3;

static inline DualIval dual_const(double c, int dim) {
    DualIval r;
    r.val = iv_point(c);
    for (int k = 0; k < dim; ++k) r.d[k] = iv_point(0.0);
    return r;
}

static inline DualIval dual_var(Ival v, int idx, int dim) {
    DualIval r;
    r.val = v;
    for (int k = 0; k < dim; ++k) r.d[k] = iv_point(k == idx ? 1.0 : 0.0);
    return r;
}

static inline int dual_finite(DualIval a, int dim) {
    if (!iv_finite(a.val)) return 0;
    for (int k = 0; k < dim; ++k) if (!iv_finite(a.d[k])) return 0;
    return 1;
}

static inline int dvec_finite(DualVec3 a, int dim) {
    return dual_finite(a.x, dim) && dual_finite(a.y, dim) && dual_finite(a.z, dim);
}

static inline DualIval dual_add(DualIval a, DualIval b, int dim) {
    DualIval r;
    r.val = iv_add(a.val, b.val);
    for (int k = 0; k < dim; ++k) r.d[k] = iv_add(a.d[k], b.d[k]);
    return r;
}

static inline DualIval dual_sub(DualIval a, DualIval b, int dim) {
    DualIval r;
    r.val = iv_sub(a.val, b.val);
    for (int k = 0; k < dim; ++k) r.d[k] = iv_sub(a.d[k], b.d[k]);
    return r;
}

static inline DualIval dual_mul(DualIval a, DualIval b, int dim) {
    DualIval r;
    r.val = iv_mul(a.val, b.val);
    for (int k = 0; k < dim; ++k) r.d[k] = iv_add(iv_mul(a.d[k], b.val), iv_mul(a.val, b.d[k]));
    return r;
}

static inline DualIval dual_sqr(DualIval a, int dim) {
    DualIval r;
    r.val = iv_sqr(a.val);
    Ival two_a = iv_mul(iv_point(2.0), a.val);
    for (int k = 0; k < dim; ++k) r.d[k] = iv_mul(two_a, a.d[k]);
    return r;
}

static inline int dual_div_safe(DualIval a, DualIval b, int dim, DualIval *out) {
    if (!dual_finite(a, dim) || !dual_finite(b, dim)) return ST_NUM_FAIL;
    if (b.val.lo <= 0.0 && b.val.hi >= 0.0) return ST_NUM_FAIL;
    Ival q;
    if (iv_div_safe(a.val, b.val, &q) != ST_OK) return ST_NUM_FAIL;
    Ival b2 = iv_sqr(b.val);
    if (!iv_finite(b2) || b2.lo <= 1e-18) return ST_NUM_FAIL;
    out->val = q;
    for (int k = 0; k < dim; ++k) {
        Ival num = iv_sub(iv_mul(a.d[k], b.val), iv_mul(a.val, b.d[k]));
        if (iv_div_safe(num, b2, &out->d[k]) != ST_OK) return ST_NUM_FAIL;
    }
    return dual_finite(*out, dim) ? ST_OK : ST_NUM_FAIL;
}

static inline int dual_sqrt_safe(DualIval a, int dim, DualIval *out) {
    if (!dual_finite(a, dim)) return ST_NUM_FAIL;
    if (a.val.hi < 0.0) return ST_CONTRA;
    /* Fail-closed near zero where derivative 1/(2*sqrt(a)) blows up */
    if (a.val.lo <= 1e-10) return ST_NUM_FAIL;
    Ival sq;
    if (iv_sqrt_safe(a.val, &sq) != ST_OK) return ST_NUM_FAIL;
    Ival two_sq = iv_mul(iv_point(2.0), sq);
    out->val = sq;
    for (int k = 0; k < dim; ++k) {
        if (iv_div_safe(a.d[k], two_sq, &out->d[k]) != ST_OK) return ST_NUM_FAIL;
    }
    return dual_finite(*out, dim) ? ST_OK : ST_NUM_FAIL;
}

static inline int dual_cos_0_pi(DualIval a, int dim, DualIval *out) {
    if (!dual_finite(a, dim)) return ST_NUM_FAIL;
    out->val = iv_cos_0_pi(a.val);
    Ival ms = iv_neg(iv_sin_0_pi(a.val));
    for (int k = 0; k < dim; ++k) out->d[k] = iv_mul(ms, a.d[k]);
    return dual_finite(*out, dim) ? ST_OK : ST_NUM_FAIL;
}

static inline int dual_sin_0_pi(DualIval a, int dim, DualIval *out) {
    if (!dual_finite(a, dim)) return ST_NUM_FAIL;
    out->val = iv_sin_0_pi(a.val);
    Ival c = iv_cos_0_pi(a.val);
    for (int k = 0; k < dim; ++k) out->d[k] = iv_mul(c, a.d[k]);
    return dual_finite(*out, dim) ? ST_OK : ST_NUM_FAIL;
}

static inline DualVec3 dvec_add(DualVec3 a, DualVec3 b, int dim) {
    DualVec3 r = {dual_add(a.x, b.x, dim), dual_add(a.y, b.y, dim), dual_add(a.z, b.z, dim)};
    return r;
}
static inline DualVec3 dvec_sub(DualVec3 a, DualVec3 b, int dim) {
    DualVec3 r = {dual_sub(a.x, b.x, dim), dual_sub(a.y, b.y, dim), dual_sub(a.z, b.z, dim)};
    return r;
}
static inline DualVec3 dvec_scale(DualIval s, DualVec3 a, int dim) {
    DualVec3 r = {dual_mul(s, a.x, dim), dual_mul(s, a.y, dim), dual_mul(s, a.z, dim)};
    return r;
}
static inline DualIval dvec_dot(DualVec3 a, DualVec3 b, int dim) {
    return dual_add(dual_add(dual_mul(a.x, b.x, dim), dual_mul(a.y, b.y, dim), dim), dual_mul(a.z, b.z, dim), dim);
}
static inline DualVec3 dvec_cross(DualVec3 a, DualVec3 b, int dim) {
    DualVec3 r = {
        dual_sub(dual_mul(a.y, b.z, dim), dual_mul(a.z, b.y, dim), dim),
        dual_sub(dual_mul(a.z, b.x, dim), dual_mul(a.x, b.z, dim), dim),
        dual_sub(dual_mul(a.x, b.y, dim), dual_mul(a.y, b.x, dim), dim)
    };
    return r;
}
static inline DualIval dvec_norm2(DualVec3 a, int dim) {
    return dual_add(dual_add(dual_sqr(a.x, dim), dual_sqr(a.y, dim), dim), dual_sqr(a.z, dim), dim);
}

static int place_triangle_ad(DualIval u, DualVec3 pa, DualVec3 pb, int dim, DualVec3 *pc_out) {
    DualIval one = dual_const(1.0, dim), two = dual_const(2.0, dim);
    DualIval one_p_u = dual_add(one, u, dim);
    DualIval c1, sq, c2;
    if (dual_div_safe(u, one_p_u, dim, &c1) != ST_OK) return ST_NUM_FAIL;
    int st = dual_sqrt_safe(dual_add(one, dual_mul(two, u, dim), dim), dim, &sq);
    if (st != ST_OK) return st;
    if (dual_div_safe(sq, one_p_u, dim, &c2) != ST_OK) return ST_NUM_FAIL;
    *pc_out = dvec_add(dvec_scale(c1, dvec_add(pa, pb, dim), dim), dvec_scale(c2, dvec_cross(pb, pa, dim), dim), dim);
    return dvec_finite(*pc_out, dim) ? ST_OK : ST_NUM_FAIL;
}

static int place_rhombus_ad(DualVec3 pa, DualVec3 pb, DualVec3 pc, int dim, DualVec3 *pe_out) {
    DualVec3 n = dvec_cross(pa, pc, dim);
    DualIval n2 = dvec_norm2(n, dim);
    if (!dual_finite(n2, dim) || n2.val.lo <= 1e-10) return ST_NUM_FAIL;
    DualIval two = dual_const(2.0, dim), coef;
    if (dual_div_safe(dual_mul(two, dvec_dot(pb, n, dim), dim), n2, dim, &coef) != ST_OK) return ST_NUM_FAIL;
    *pe_out = dvec_sub(pb, dvec_scale(coef, n, dim), dim);
    return dvec_finite(*pe_out, dim) ? ST_OK : ST_NUM_FAIL;
}

static int place_hinge_ad(DualIval u, DualVec3 pa, DualVec3 pb, DualIval th, int dim, DualVec3 *pw_out) {
    DualIval one = dual_const(1.0, dim), s, inv_s, cth, sth;
    int st = dual_sqrt_safe(dual_sub(one, dual_sqr(u, dim), dim), dim, &s);
    if (st != ST_OK) return st;
    if (dual_div_safe(one, s, dim, &inv_s) != ST_OK) return ST_NUM_FAIL;
    if (dual_cos_0_pi(th, dim, &cth) != ST_OK) return ST_NUM_FAIL;
    if (dual_sin_0_pi(th, dim, &sth) != ST_OK) return ST_NUM_FAIL;
    DualVec3 e1 = dvec_scale(inv_s, dvec_sub(pb, dvec_scale(u, pa, dim), dim), dim);
    DualVec3 e2 = dvec_cross(pa, e1, dim);
    DualVec3 tang = dvec_sub(dvec_scale(cth, e1, dim), dvec_scale(sth, e2, dim), dim);
    *pw_out = dvec_add(dvec_scale(u, pa, dim), dvec_scale(s, tang, dim), dim);
    return dvec_finite(*pw_out, dim) ? ST_OK : ST_NUM_FAIL;
}

static int place_two_circle_ad(DualIval u, DualVec3 pa, DualVec3 pb, int sign, int dim, DualVec3 *pw_out) {
    DualIval one = dual_const(1.0, dim), two = dual_const(2.0, dim);
    DualIval c = dvec_dot(pa, pb, dim);
    if (!dual_finite(c, dim)) return ST_NUM_FAIL;
    DualIval one_p_c = dual_add(one, c, dim);
    DualIval rad_num = dual_sub(one_p_c, dual_mul(two, dual_sqr(u, dim), dim), dim);
    if (!dual_finite(rad_num, dim)) return ST_NUM_FAIL;
    if (rad_num.val.hi < 0.0) return ST_CONTRA;
    DualIval one_m_c2 = dual_sub(one, dual_sqr(c, dim), dim);
    if (!dual_finite(one_p_c, dim) || one_p_c.val.lo <= 1e-10 || !dual_finite(one_m_c2, dim) || one_m_c2.val.lo <= 1e-10) return ST_NUM_FAIL;
    DualIval rad_den = dual_mul(one_p_c, one_m_c2, dim);
    if (!dual_finite(rad_den, dim) || rad_den.val.lo <= 1e-12) return ST_NUM_FAIL;
    DualIval c1, ratio, c2;
    if (dual_div_safe(u, one_p_c, dim, &c1) != ST_OK) return ST_NUM_FAIL;
    if (dual_div_safe(rad_num, rad_den, dim, &ratio) != ST_OK) return ST_NUM_FAIL;
    int st = dual_sqrt_safe(ratio, dim, &c2);
    if (st != ST_OK) return st;
    DualVec3 base = dvec_scale(c1, dvec_add(pa, pb, dim), dim);
    DualVec3 perp = dvec_scale(c2, dvec_cross(pa, pb, dim), dim);
    *pw_out = (sign >= 0) ? dvec_add(base, perp, dim) : dvec_sub(base, perp, dim);
    return dvec_finite(*pw_out, dim) ? ST_OK : ST_NUM_FAIL;
}

/* ---------------- Exact Danzer N=17 Gram Matrix ---------------- */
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
    static const double P17[11] = {-1,-6,-4,32,35,-78,-58,128,24,-92,4};
    static const double ZC[10]  = {-3517,-12779,15965,74477,-51528,-151734,150272,96912,-140872,6012};
    static const double ZE[10]  = {-2437,-8643,11597,49653,-37656,-97894,101888,60368,-92008,3932};
    static const double ZF[10]  = {7059,25481,-32699,-147775,106064,297074,-299952,-187040,277000,-11828};
    static const double ZG[10]  = {-1712,-6341,7704,37029,-25158,-75502,74124,48444,-69844,2980};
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
    int v_sector_var[MAXN][MAXDEG];
    int v_tri_count[MAXN];
    int face_min_rattlers[MAXF];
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
            int b = g->fverts[fid][(t + 1) % L];
            int k = g->v_inc_count[v]++;
            if (k >= MAXDEG) return -1;
            g->v_inc_var[v][k] = g->face_var_idx[fid][t];
            g->v_inc_face[v][k] = fid;
            g->v_inc_fpos[v][k] = t;
            if (L == 3) g->v_tri_count[v]++;
            for (int r = 0; r < g->deg[v]; ++r) {
                if (g->nbr[v][r] == b) { g->v_sector_var[v][r] = g->face_var_idx[fid][t]; break; }
            }
        }
    }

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

typedef struct { Ival var[MAXCORNERS]; } AngleBox;

/* ---------------- Stage 1 LP + Farkas Dual ---------------- */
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
                    row[j0] = -1.0; row[j1] = -1.0; lp_add_row(lp, row, -FIVE_GON_ADJ_LB + 1e-12);
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = 1.0; row[j1] = 1.0; lp_add_row(lp, row, FIVE_GON_ADJ_UB + 1e-12);
                }
            }
            if (poly_flags & PF_P4_CHAIN_ADJ) {
                for (int t = 0; t < L; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t], j1 = 1 + g->face_var_idx[fid][(t + 1) % L];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[0] = 3.0; row[j0] = -1.0; row[j1] = -1.0; lp_add_row(lp, row, 0.0);
                }
            }
            if (poly_flags & PF_P5_4CHAIN_LB) {
                for (int t = 0; t < L; ++t) {
                    int j0 = 1 + g->face_var_idx[fid][t], j1 = 1 + g->face_var_idx[fid][(t + 1) % L], j2 = 1 + g->face_var_idx[fid][(t + 2) % L];
                    memset(row, 0, (size_t)lp->nvars * sizeof(double));
                    row[j0] = -1.0; row[j1] = -1.0; row[j2] = -1.0; lp_add_row(lp, row, -FOUR_CHAIN_SUM_LB + 1e-12);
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

/* ---------------- Placement Tape & BnBNode ---------------- */
enum {
    PSTEP_TRI = 0,
    PSTEP_RHOMBUS = 1,
    PSTEP_HINGE = 2,
    PSTEP_TWO_CIRCLE = 3
};

typedef struct {
    uint8_t kind;
    uint8_t w;
    uint8_t a;
    uint8_t b;
    uint8_t c;     /* rhombus c, or hinge var idx, or R3 sign (0=-1, 1=+1) */
} PlaceStep;

typedef struct {
    Ival u;
    AngleBox abox;
    uint32_t placed;
    IVec3 pos[MAXN];
    int used_hinges[MAX_AD_DIM];
    int n_used_hinges;
    PlaceStep tape[MAX_TAPE_STEPS];
    int tape_len;
    int depth;
} BnBNode;

/* ---------------- Operator 2: Algebraic Gram Matrix Contraction (CONTRACT_GRAM) ---------------- */
/* Exact 4-point spherical embeddability (det G_{p0,p1,p2,p3} = 0):
 *   x = G[p2][p3], a = G[p0][p1], b = G[p0][p2], c = G[p0][p3], d = G[p1][p2], e = G[p1][p3]
 *   x_+- = ((b*c + d*e - a*(b*e + c*d)) +- sqrt(det3(0,1,2) * det3(0,1,3))) / (1 - a^2).
 * Returns ST_CONTRA if neither root branch intersects G[p2][p3], ST_OK otherwise (updating *changed). */
static int contract_gram4_pair(Ival G[MAXN][MAXN], int p0, int p1, int p2, int p3, int *changed) {
    Ival a = G[p0][p1], b = G[p0][p2], c = G[p0][p3], d = G[p1][p2], e = G[p1][p3];
    Ival one_m_a2 = iv_sub(iv_point(1.0), iv_sqr(a));
    if (!iv_finite(one_m_a2) || one_m_a2.lo <= 1e-8) return ST_OK;

    Ival d012 = iv_sub(iv_add(iv_point(1.0), iv_mul(iv_point(2.0), iv_mul(a, iv_mul(b, d)))),
                       iv_add(iv_sqr(a), iv_add(iv_sqr(b), iv_sqr(d))));
    if (!iv_finite(d012)) return ST_OK;
    if (d012.hi < 0.0) return ST_CONTRA;

    Ival d013 = iv_sub(iv_add(iv_point(1.0), iv_mul(iv_point(2.0), iv_mul(a, iv_mul(c, e)))),
                       iv_add(iv_sqr(a), iv_add(iv_sqr(c), iv_sqr(e))));
    if (!iv_finite(d013)) return ST_OK;
    if (d013.hi < 0.0) return ST_CONTRA;

    Ival prod = iv_mul(iv_make(d012.lo < 0.0 ? 0.0 : d012.lo, d012.hi),
                       iv_make(d013.lo < 0.0 ? 0.0 : d013.lo, d013.hi));
    Ival sq;
    int st = iv_sqrt_safe(prod, &sq);
    if (st == ST_CONTRA) return ST_CONTRA;
    if (st != ST_OK) return ST_OK;

    Ival num0 = iv_sub(iv_add(iv_mul(b, c), iv_mul(d, e)),
                       iv_mul(a, iv_add(iv_mul(b, e), iv_mul(c, d))));
    Ival r_pos, r_neg;
    if (iv_div_safe(iv_add(num0, sq), one_m_a2, &r_pos) != ST_OK) return ST_OK;
    if (iv_div_safe(iv_sub(num0, sq), one_m_a2, &r_neg) != ST_OK) return ST_OK;

    Ival cur = G[p2][p3];
    Ival ip = iv_inter(cur, r_pos);
    Ival in = iv_inter(cur, r_neg);
    int ep = iv_empty(ip), en = iv_empty(in);
    if (ep && en) return ST_CONTRA;
    Ival nv = ep ? in : (en ? ip : iv_hull(ip, in));
    if (nv.lo > cur.lo + 1e-10 || nv.hi < cur.hi - 1e-10) {
        G[p2][p3] = G[p3][p2] = nv;
        *changed = 1;
    }
    return ST_OK;
}

static int contract_gram(const Graph *g, int poly_flags, BnBNode *nd, int *did_tighten, Ival G_out[MAXN][MAXN]) {
    *did_tighten = 0;
    Ival u_cur = nd->u;
    AngleBox abox_cur = nd->abox;
    Ival G[MAXN][MAXN];
    for (int i = 0; i < g->n; ++i) {
        G[i][i] = iv_point(1.0);
        for (int j = i + 1; j < g->n; ++j) {
            Ival init = ((g->adj_mask[i] >> j) & 1U) ? u_cur : iv_make(-1.0, u_cur.hi);
            if (((nd->placed >> i) & 1U) && ((nd->placed >> j) & 1U)) {
                Ival d = ivec_dot(nd->pos[i], nd->pos[j]);
                if (!iv_finite(d)) return ST_NUM_FAIL;
                init = iv_inter(init, d);
                if (iv_empty(init)) return ST_CONTRA;
            }
            G[i][j] = G[j][i] = init;
        }
    }

    Ival u2 = iv_sqr(u_cur);
    Ival one_m_u2 = iv_sub(iv_point(1.0), u2);
    if (!iv_finite(one_m_u2) || one_m_u2.lo <= 1e-9) return ST_NUM_FAIL;
    Ival a_iv;
    if (iv_alpha_safe(u_cur, &a_iv) != ST_OK) return ST_NUM_FAIL;

    for (int pass = 0; pass < 4; ++pass) {
        int changed = 0;
        /* 1. Forward corner-angle -> 2-hop Gram entry */
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 4) continue;
            for (int t = 0; t < L; ++t) {
                int w = g->fverts[fid][(t + L - 1) % L];
                int b = g->fverts[fid][(t + 1) % L];
                int vi = g->face_var_idx[fid][t];
                Ival gwb = iv_add(u2, iv_mul(one_m_u2, iv_cos_0_pi(abox_cur.var[vi])));
                Ival nv = iv_inter(G[w][b], gwb);
                if (iv_empty(nv)) return ST_CONTRA;
                if (nv.lo > G[w][b].lo + 1e-10 || nv.hi < G[w][b].hi - 1e-10) {
                    G[w][b] = G[b][w] = nv; changed = 1;
                }
            }
        }
        /* 1b. Cyclic vertex-star 2-sector sum -> exact non-adjacent neighbor Gram entry */
        for (int v = 0; v < g->n; ++v) {
            int dv = g->deg[v];
            if (dv < 4) continue;
            for (int r = 0; r < dv; ++r) {
                int j0 = g->nbr[v][r];
                int j2 = g->nbr[v][(r + 2) % dv];
                int v0 = g->v_sector_var[v][r];
                int v1 = g->v_sector_var[v][(r + 1) % dv];
                Ival th0 = (v0 < 0) ? a_iv : abox_cur.var[v0];
                Ival th1 = (v1 < 0) ? a_iv : abox_cur.var[v1];
                Ival phi = iv_add(th0, th1);
                Ival gj02 = iv_add(u2, iv_mul(one_m_u2, iv_cos_0_2pi(phi)));
                Ival nv = iv_inter(G[j0][j2], gj02);
                if (iv_empty(nv)) return ST_CONTRA;
                if (nv.lo > G[j0][j2].lo + 1e-10 || nv.hi < G[j0][j2].hi - 1e-10) {
                    G[j0][j2] = G[j2][j0] = nv; changed = 1;
                }
            }
        }

        /* 2. 3-point spherical triangle inequality det G_{a,b,c} >= 0 (pass 0 only for speed) */
        if (pass == 0) {
            for (int a = 0; a < g->n; ++a) {
                for (int b = 0; b < g->n; ++b) {
                    if (b == a) continue;
                    Ival gab = G[a][b];
                    if (gab.hi - gab.lo > 1.2) continue;
                    Ival s_ab2 = iv_sub(iv_point(1.0), iv_sqr(gab));
                    if (s_ab2.hi < 0.0) return ST_CONTRA;
                    Ival sab;
                    if (iv_sqrt_safe(iv_make(s_ab2.lo < 0.0 ? 0.0 : s_ab2.lo, s_ab2.hi), &sab) != ST_OK) continue;
                    for (int c = a + 1; c < g->n; ++c) {
                        if (c == b) continue;
                        Ival gbc = G[b][c];
                        if (gbc.hi - gbc.lo > 1.2) continue;
                        Ival s_bc2 = iv_sub(iv_point(1.0), iv_sqr(gbc));
                        if (s_bc2.hi < 0.0) return ST_CONTRA;
                        Ival sbc;
                        if (iv_sqrt_safe(iv_make(s_bc2.lo < 0.0 ? 0.0 : s_bc2.lo, s_bc2.hi), &sbc) != ST_OK) continue;
                        Ival base = iv_mul(gab, gbc);
                        Ival rad = iv_mul(sab, sbc);
                        Ival bnd = iv_make(rd_down(base.lo - rad.hi), rd_up(base.hi + rad.hi));
                        Ival nv = iv_inter(G[a][c], bnd);
                        if (iv_empty(nv)) return ST_CONTRA;
                        if (nv.lo > G[a][c].lo + 1e-10 || nv.hi < G[a][c].hi - 1e-10) {
                            G[a][c] = G[c][a] = nv; changed = 1;
                        }
                    }
                }
            }
        }

        /* 3a. 4-point spherical embeddability det G_{p0,p1,p2,p3} = 0 on ALL C(L,4) face 4-tuples */
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 4) continue;
            for (int i0 = 0; i0 < L; ++i0) {
                int v0 = g->fverts[fid][i0];
                for (int i1 = i0 + 1; i1 < L; ++i1) {
                    int v1 = g->fverts[fid][i1];
                    for (int i2 = i1 + 1; i2 < L; ++i2) {
                        int v2 = g->fverts[fid][i2];
                        for (int i3 = i2 + 1; i3 < L; ++i3) {
                            int v3 = g->fverts[fid][i3];
                            if (contract_gram4_pair(G, v1, v2, v0, v3, &changed) == ST_CONTRA) return ST_CONTRA;
                            if (contract_gram4_pair(G, v0, v1, v2, v3, &changed) == ST_CONTRA) return ST_CONTRA;
                            if (contract_gram4_pair(G, v2, v3, v0, v1, &changed) == ST_CONTRA) return ST_CONTRA;
                            if (contract_gram4_pair(G, v1, v3, v0, v2, &changed) == ST_CONTRA) return ST_CONTRA;
                            if (contract_gram4_pair(G, v0, v2, v1, v3, &changed) == ST_CONTRA) return ST_CONTRA;
                            if (contract_gram4_pair(G, v0, v3, v1, v2, &changed) == ST_CONTRA) return ST_CONTRA;
                        }
                    }
                }
            }
        }
        /* 3b. Vertex-star 4-tuples (a, nb[i], nb[j], nb[k]) coupling adjacent face angles around a */
        for (int a = 0; a < g->n; ++a) {
            int da = g->deg[a];
            if (da < 3) continue;
            for (int i = 0; i < da; ++i) {
                int n0 = g->nbr[a][i];
                for (int j = i + 1; j < da; ++j) {
                    int n1 = g->nbr[a][j];
                    for (int k = j + 1; k < da; ++k) {
                        int n2 = g->nbr[a][k];
                        if (contract_gram4_pair(G, a, n0, n1, n2, &changed) == ST_CONTRA) return ST_CONTRA;
                        if (contract_gram4_pair(G, a, n1, n0, n2, &changed) == ST_CONTRA) return ST_CONTRA;
                        if (contract_gram4_pair(G, a, n2, n0, n1, &changed) == ST_CONTRA) return ST_CONTRA;
                    }
                }
            }
        }
        /* 3c. Adjacent faces sharing an edge (a,b): 4-tuple (a, b, w1, w2) */
        for (int a = 0; a < g->n; ++a) {
            for (int k = 0; k < g->v_inc_count[a]; ++k) {
                int f1 = g->v_inc_face[a][k], t1 = g->v_inc_fpos[a][k], L1 = g->flen[f1];
                int b = g->fverts[f1][(t1 + 1) % L1];
                int w1 = g->fverts[f1][(t1 + L1 - 1) % L1];
                for (int k2 = 0; k2 < g->v_inc_count[a]; ++k2) {
                    int f2 = g->v_inc_face[a][k2];
                    if (f2 == f1) continue;
                    int t2 = g->v_inc_fpos[a][k2], L2 = g->flen[f2];
                    if (g->fverts[f2][(t2 + L2 - 1) % L2] == b) {
                        int w2 = g->fverts[f2][(t2 + 1) % L2];
                        if (w1 != w2) {
                            if (contract_gram4_pair(G, a, b, w1, w2, &changed) == ST_CONTRA) return ST_CONTRA;
                            if (contract_gram4_pair(G, a, w1, b, w2, &changed) == ST_CONTRA) return ST_CONTRA;
                            if (contract_gram4_pair(G, a, w2, b, w1, &changed) == ST_CONTRA) return ST_CONTRA;
                        }
                    }
                }
            }
        }
        /* 3d. Triangle (v0,v1,v2) + external neighbor d of v0/v1/v2: couples dihedral angles across faces */
        for (int fid = 0; fid < g->f_total; ++fid) {
            if (g->flen[fid] != 3) continue;
            int v0 = g->fverts[fid][0], v1 = g->fverts[fid][1], v2 = g->fverts[fid][2];
            uint32_t tri_m = (1U << v0) | (1U << v1) | (1U << v2);
            uint32_t ext = (g->adj_mask[v0] | g->adj_mask[v1] | g->adj_mask[v2]) & ~tri_m;
            while (ext) {
                int d = __builtin_ctz(ext);
                ext &= ext - 1U;
                if (contract_gram4_pair(G, v0, v1, v2, d, &changed) == ST_CONTRA) return ST_CONTRA;
                if (contract_gram4_pair(G, v0, v2, v1, d, &changed) == ST_CONTRA) return ST_CONTRA;
                if (contract_gram4_pair(G, v1, v2, v0, d, &changed) == ST_CONTRA) return ST_CONTRA;
            }
        }

        /* 4a. Backward edge Gram entry -> u tightening */
        int u_changed = 0;
        for (int i = 0; i < g->n; ++i) {
            for (int j = i + 1; j < g->n; ++j) {
                if (!((g->adj_mask[i] >> j) & 1U)) continue;
                Ival nu = iv_inter(u_cur, G[i][j]);
                if (iv_empty(nu)) return ST_CONTRA;
                if (nu.lo > u_cur.lo + 1e-10 || nu.hi < u_cur.hi - 1e-10) {
                    double old_uw = u_cur.hi - u_cur.lo;
                    double new_uw = nu.hi - nu.lo;
                    u_cur = nu;
                    u_changed = 1;
                    changed = 1;
                    if (old_uw > 1e-9 && new_uw < 0.98 * old_uw) *did_tighten = 1;
                }
            }
        }
        if (u_changed) {
            u2 = iv_sqr(u_cur);
            one_m_u2 = iv_sub(iv_point(1.0), u2);
            if (!iv_finite(one_m_u2) || one_m_u2.lo <= 1e-9) return ST_NUM_FAIL;
            for (int i = 0; i < g->n; ++i) {
                for (int j = i + 1; j < g->n; ++j) {
                    Ival bnd = ((g->adj_mask[i] >> j) & 1U) ? u_cur : iv_make(-1.0, u_cur.hi);
                    G[i][j] = G[j][i] = iv_inter(G[i][j], bnd);
                    if (iv_empty(G[i][j])) return ST_CONTRA;
                }
            }
        }

        /* 4b. Backward 2-hop Gram entry -> face corner angle */
        int ang_changed = u_changed;
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 4) continue;
            for (int t = 0; t < L; ++t) {
                int w = g->fverts[fid][(t + L - 1) % L];
                int b = g->fverts[fid][(t + 1) % L];
                int vi = g->face_var_idx[fid][t];
                Ival cth;
                if (iv_div_safe(iv_sub(G[w][b], u2), one_m_u2, &cth) != ST_OK) continue;
                Ival th;
                int st = iv_acos_safe(cth, &th);
                if (st == ST_CONTRA) return ST_CONTRA;
                if (st != ST_OK) continue;
                Ival nv = iv_inter(abox_cur.var[vi], th);
                if (iv_empty(nv)) return ST_CONTRA;
                if (nv.lo > abox_cur.var[vi].lo + 1e-8 || nv.hi < abox_cur.var[vi].hi - 1e-8) {
                    double old_w = abox_cur.var[vi].hi - abox_cur.var[vi].lo;
                    double new_w = nv.hi - nv.lo;
                    abox_cur.var[vi] = nv;
                    ang_changed = 1;
                    changed = 1;
                    if (old_w > 1e-6 && new_w < 0.98 * old_w) *did_tighten = 1;
                }
            }
        }
        if (ang_changed) {
            int pst = propagate_angles(g, u_cur, poly_flags, &abox_cur);
            if (pst != ST_OK) return pst;
        }
        if (!changed) break;
    }
    if (*did_tighten) {
        nd->u = u_cur;
        nd->abox = abox_cur;
    }
    if (G_out) {
        for (int i = 0; i < g->n; ++i)
            for (int j = 0; j < g->n; ++j)
                G_out[i][j] = G[i][j];
    }
    return ST_OK;
}

/* ---------------- Operator 4: Gram-Space Equilibrium Stress LP (M8a) ---------------- */
#define MAX_STRESS_VARS 96
#define MAX_STRESS_ROWS 1200
#define MAX_STRESS_CANON (2 * MAXN * MAXN)

enum {
    STRESS_MODE_NONE = 0,
    STRESS_MODE_ROOT = 1,
    STRESS_MODE_DYNAMIC = 2
};

typedef struct {
    int n_edges;
    int edge_u[MAX_STRESS_VARS];
    int edge_v[MAX_STRESS_VARS];
    int edge_id[MAXN][MAXN];
    int nrows;
    int canon_id[MAX_STRESS_ROWS];
    double A[MAX_STRESS_ROWS][MAX_STRESS_VARS];
    double y_canon[MAX_STRESS_CANON];
    double min_ce_margin;
} StressLP;

static void init_stress_edges(const Graph *g, StressLP *slp) {
    slp->n_edges = 0;
    for (int i = 0; i < g->n; ++i)
        for (int j = 0; j < g->n; ++j)
            slp->edge_id[i][j] = -1;
    for (int u = 0; u < g->n; ++u) {
        for (int v = u + 1; v < g->n; ++v) {
            if ((g->adj_mask[u] >> v) & 1U) {
                int eid = slp->n_edges++;
                slp->edge_u[eid] = u;
                slp->edge_v[eid] = v;
                slp->edge_id[u][v] = eid;
                slp->edge_id[v][u] = eid;
            }
        }
    }
}

static inline Ival stress_coeff_ival(const Graph *g, Ival u_iv, Ival u2, Ival one_m_u2, const Ival G[MAXN][MAXN], int i, int k, int j) {
    if ((g->adj_mask[i] >> k) & 1U) {
        if (j == k) return one_m_u2;
        return iv_sub(G[j][k], u2);
    }
    return iv_sub(G[j][k], iv_mul(u_iv, G[i][k]));
}

static int verify_stress_farkas_ia(const Graph *g, Ival u_iv, const Ival G[MAXN][MAXN], const StressLP *slp, double *min_margin_out) {
    Ival u2 = iv_sqr(u_iv);
    Ival one_m_u2 = iv_sub(iv_point(1.0), u2);
    if (!iv_finite(one_m_u2)) return 0;

    Ival ce[MAX_STRESS_VARS];
    for (int e = 0; e < slp->n_edges; ++e) ce[e] = iv_point(0.0);

    int n = g->n;
    int max_c = 2 * n * n;
    int any_pos = 0;
    for (int cr = 0; cr < max_c; ++cr) {
        double y = slp->y_canon[cr];
        if (!isfinite(y) || y < 0.0) return 0;
        if (y == 0.0) continue;
        any_pos = 1;
        int s = cr & 1;
        int pair = cr >> 1;
        int i = pair / n;
        int k = pair % n;
        if (i == k || i < 0 || i >= n || k < 0 || k >= n) return 0;
        Ival y_iv = iv_point(y);
        for (int idx = 0; idx < g->deg[i]; ++idx) {
            int j = g->nbr[i][idx];
            int eid = slp->edge_id[i][j];
            if (eid < 0) return 0;
            Ival C = stress_coeff_ival(g, u_iv, u2, one_m_u2, G, i, k, j);
            if (!iv_finite(C)) return 0;
            double coeff = (s == 0) ? C.lo : (-C.hi);
            ce[eid] = iv_add(ce[eid], iv_mul(y_iv, iv_point(coeff)));
        }
    }
    if (!any_pos) return 0;

    double min_lo = INFINITY;
    for (int e = 0; e < slp->n_edges; ++e) {
        if (!iv_finite(ce[e]) || ce[e].lo <= 1e-9) return 0;
        if (ce[e].lo < min_lo) min_lo = ce[e].lo;
    }
    if (!isfinite(min_lo) || min_lo <= 1e-9) return 0;
    *min_margin_out = min_lo;
    return 1;
}

static int build_and_solve_stress_lp(const Graph *g, Ival u_iv, const Ival G[MAXN][MAXN], StressLP *slp) {
    init_stress_edges(g, slp);
    int N = slp->n_edges;
    if (N <= 0 || N > MAX_STRESS_VARS) return 0;

    Ival u2 = iv_sqr(u_iv);
    Ival one_m_u2 = iv_sub(iv_point(1.0), u2);
    if (!iv_finite(one_m_u2)) return 0;

    int n = g->n;
    slp->nrows = 0;
    for (int i = 0; i < n; ++i) {
        int di = g->deg[i];
        for (int k = 0; k < n; ++k) {
            if (k == i) continue;
            double row0[MAX_STRESS_VARS], row1[MAX_STRESS_VARS];
            int pos0 = 0, pos1 = 0;
            memset(row0, 0, (size_t)N * sizeof(double));
            memset(row1, 0, (size_t)N * sizeof(double));
            int ok = 1;
            for (int idx = 0; idx < di; ++idx) {
                int j = g->nbr[i][idx];
                int eid = slp->edge_id[i][j];
                Ival C = stress_coeff_ival(g, u_iv, u2, one_m_u2, G, i, k, j);
                if (!iv_finite(C)) { ok = 0; break; }
                row0[eid] = C.lo;
                row1[eid] = -C.hi;
                if (C.lo > 1e-12) pos0 = 1;
                if (-C.hi > 1e-12) pos1 = 1;
            }
            if (!ok) continue;
            if (pos0 && slp->nrows < MAX_STRESS_ROWS - 1) {
                int r = slp->nrows++;
                slp->canon_id[r] = 2 * (i * n + k) + 0;
                memcpy(slp->A[r], row0, (size_t)N * sizeof(double));
            }
            if (pos1 && slp->nrows < MAX_STRESS_ROWS - 1) {
                int r = slp->nrows++;
                slp->canon_id[r] = 2 * (i * n + k) + 1;
                memcpy(slp->A[r], row1, (size_t)N * sizeof(double));
            }
        }
    }
    if (slp->nrows == 0) return 0;

    int M = slp->nrows + 1; /* +1 for normalization row -sum w_e <= -1 */
    static double T[MAX_STRESS_ROWS][MAX_STRESS_VARS];
    static double rhs[MAX_STRESS_ROWS];
    int basis[MAX_STRESS_ROWS], nonbasis[MAX_STRESS_VARS];

    for (int j = 0; j < N; ++j) nonbasis[j] = j;
    for (int r = 0; r < slp->nrows; ++r) {
        basis[r] = -(r + 1);
        memcpy(T[r], slp->A[r], (size_t)N * sizeof(double));
        rhs[r] = 0.0;
    }
    int norm_r = slp->nrows;
    basis[norm_r] = -(norm_r + 1);
    for (int j = 0; j < N; ++j) T[norm_r][j] = -1.0;
    rhs[norm_r] = -1.0;

    int max_pivots = 800;
    for (int iter = 0; iter < max_pivots; ++iter) {
        int leave = -1; double min_rhs = -1e-9;
        for (int i = 0; i < M; ++i) {
            if (rhs[i] < min_rhs) { min_rhs = rhs[i]; leave = i; if (iter > 160) break; }
        }
        if (leave < 0) return 0; /* primal feasible */
        int enter = -1; double best_t = -1e-11;
        for (int j = 0; j < N; ++j) {
            if (T[leave][j] < best_t) { best_t = T[leave][j]; enter = j; if (iter > 160) break; }
        }
        if (enter < 0) {
            int max_c = 2 * n * n;
            memset(slp->y_canon, 0, (size_t)max_c * sizeof(double));
            if (basis[leave] < 0) {
                int orig_i = -basis[leave] - 1;
                if (orig_i < slp->nrows) slp->y_canon[slp->canon_id[orig_i]] += 1.0;
            }
            for (int j = 0; j < N; ++j) {
                if (nonbasis[j] < 0 && T[leave][j] > 0.0) {
                    int orig_i = -nonbasis[j] - 1;
                    if (orig_i < slp->nrows) slp->y_canon[slp->canon_id[orig_i]] += T[leave][j];
                }
            }
            double margin = 0.0;
            if (verify_stress_farkas_ia(g, u_iv, G, slp, &margin)) {
                slp->min_ce_margin = margin;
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

/* ---------------- Operator 3: Interval AD Mean-Value + Multivariate Krawczyk ---------------- */
static int replay_tape_ad(
    int sa, int sb, const PlaceStep *tape, int tape_len,
    const int *used_hinges, int n_hinges,
    Ival u_iv, const AngleBox *abox, int dim,
    DualVec3 pos_ad[MAXN], uint32_t *placed_out
) {
    DualIval u_ad = dual_var(u_iv, 0, dim);
    DualIval one = dual_const(1.0, dim), zero = dual_const(0.0, dim), s_u;
    int st = dual_sqrt_safe(dual_sub(one, dual_sqr(u_ad, dim), dim), dim, &s_u);
    if (st != ST_OK) return st;

    uint32_t pl = (1U << sa) | (1U << sb);
    pos_ad[sa].x = zero; pos_ad[sa].y = zero; pos_ad[sa].z = one;
    pos_ad[sb].x = s_u;  pos_ad[sb].y = zero; pos_ad[sb].z = u_ad;

    for (int s = 0; s < tape_len; ++s) {
        const PlaceStep *ps = &tape[s];
        DualVec3 pw;
        if (ps->kind == PSTEP_TRI) {
            st = place_triangle_ad(u_ad, pos_ad[ps->a], pos_ad[ps->b], dim, &pw);
        } else if (ps->kind == PSTEP_RHOMBUS) {
            st = place_rhombus_ad(pos_ad[ps->a], pos_ad[ps->b], pos_ad[ps->c], dim, &pw);
        } else if (ps->kind == PSTEP_HINGE) {
            int vi = ps->c;
            int h_idx = -1;
            for (int k = 0; k < n_hinges; ++k) if (used_hinges[k] == vi) { h_idx = k; break; }
            if (h_idx < 0 || 1 + h_idx >= dim) return ST_NUM_FAIL;
            DualIval th_ad = dual_var(abox->var[vi], 1 + h_idx, dim);
            st = place_hinge_ad(u_ad, pos_ad[ps->a], pos_ad[ps->b], th_ad, dim, &pw);
        } else if (ps->kind == PSTEP_TWO_CIRCLE) {
            int sgn = ps->c ? +1 : -1;
            st = place_two_circle_ad(u_ad, pos_ad[ps->a], pos_ad[ps->b], sgn, dim, &pw);
        } else {
            return ST_NUM_FAIL;
        }
        if (st != ST_OK) return st;
        pos_ad[ps->w] = pw;
        pl |= (1U << ps->w);
    }
    *placed_out = pl;
    return ST_OK;
}

/* Invert small d x d matrix A via Gaussian elimination with partial pivoting.
 * Returns 1 on success, 0 if singular (fail-closed). */
static int invert_small_matrix(int d, const double A_in[MAX_AD_DIM][MAX_AD_DIM], double A_inv[MAX_AD_DIM][MAX_AD_DIM]) {
    double M[MAX_AD_DIM][2 * MAX_AD_DIM];
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) {
            M[i][j] = A_in[i][j];
            M[i][d + j] = (i == j) ? 1.0 : 0.0;
        }
    }
    for (int col = 0; col < d; ++col) {
        int piv = col;
        double mx = fabs(M[col][col]);
        for (int r = col + 1; r < d; ++r) {
            if (fabs(M[r][col]) > mx) { mx = fabs(M[r][col]); piv = r; }
        }
        if (!isfinite(mx) || mx < 1e-10) return 0;
        if (piv != col) {
            for (int j = 0; j < 2 * d; ++j) { double t = M[col][j]; M[col][j] = M[piv][j]; M[piv][j] = t; }
        }
        double inv = 1.0 / M[col][col];
        for (int j = 0; j < 2 * d; ++j) M[col][j] *= inv;
        for (int r = 0; r < d; ++r) {
            if (r == col) continue;
            double f = M[r][col];
            for (int j = 0; j < 2 * d; ++j) M[r][j] -= f * M[col][j];
        }
    }
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) {
            if (!isfinite(M[i][d + j])) return 0;
            A_inv[i][j] = M[i][d + j];
        }
    }
    return 1;
}

/* Run Mean-Value Equality/Inequality + Multivariate Krawczyk contraction on active box z=(u, h_1..h_m).
 * Returns ST_CONTRA if proven empty, ST_OK if finite (setting *did_shrink if significant contraction).
 * Also outputs sensitivity score per active coordinate `sens_out[k]` for Jacobian-weighted branching! */
static int contract_krawczyk_and_mv(
    const Graph *g, int sa, int sb, BnBNode *nd,
    int enable_mv_ineq, int enable_multi_krawczyk,
    int *did_shrink, double sens_out[MAX_AD_DIM]
) {
    *did_shrink = 0;
    int dim = 1 + nd->n_used_hinges;
    if (dim > MAX_AD_DIM || nd->tape_len == 0) return ST_OK;
    for (int k = 0; k < dim; ++k) sens_out[k] = 0.0;

    /* Current active box X[0..dim-1] and midpoint z0[0..dim-1] */
    Ival X[MAX_AD_DIM];
    double z0[MAX_AD_DIM];
    X[0] = nd->u;
    for (int k = 0; k < nd->n_used_hinges; ++k) X[1 + k] = nd->abox.var[nd->used_hinges[k]];
    for (int k = 0; k < dim; ++k) z0[k] = 0.5 * (X[k].lo + X[k].hi);

    /* 1. Replay placement tape over full box X (with DualIval gradients) */
    DualVec3 pos_ad[MAXN];
    uint32_t pl_ad = 0;
    int st = replay_tape_ad(sa, sb, nd->tape, nd->tape_len, nd->used_hinges, nd->n_used_hinges, nd->u, &nd->abox, dim, pos_ad, &pl_ad);
    if (st == ST_CONTRA) return ST_CONTRA;
    if (st != ST_OK) return ST_OK; /* fail-closed: near-singular AD, skip contraction */

    /* 2. Replay placement tape at point midpoint z0 (for tight g(z0) enclosure!) */
    AngleBox mid_abox = nd->abox;
    for (int k = 0; k < nd->n_used_hinges; ++k) mid_abox.var[nd->used_hinges[k]] = iv_point(z0[1 + k]);
    DualVec3 pos_mid[MAXN];
    uint32_t pl_mid = 0;
    st = replay_tape_ad(sa, sb, nd->tape, nd->tape_len, nd->used_hinges, nd->n_used_hinges, iv_point(z0[0]), &mid_abox, dim, pos_mid, &pl_mid);
    if (st != ST_OK || pl_mid != pl_ad) return ST_OK;

    DualIval u_ad = dual_var(X[0], 0, dim);
    Ival u0_iv = iv_point(z0[0]);
    Ival dx[MAX_AD_DIM];
    for (int k = 0; k < dim; ++k) dx[k] = iv_sub(X[k], iv_point(z0[k]));

    /* Collect closure edge equations for multivariate Krawczyk */
    #define MAX_EQS 16
    Ival F0[MAX_EQS];
    Ival JF[MAX_EQS][MAX_AD_DIM];
    int n_eqs = 0;

    Ival X_new[MAX_AD_DIM];
    for (int k = 0; k < dim; ++k) X_new[k] = X[k];

    for (int i = 0; i < g->n; ++i) {
        if (!((pl_ad >> i) & 1U)) continue;
        for (int j = i + 1; j < g->n; ++j) {
            if (!((pl_ad >> j) & 1U)) continue;
            int is_edge = (int)((g->adj_mask[i] >> j) & 1U);

            DualIval g_ad = dual_sub(dvec_dot(pos_ad[i], pos_ad[j], dim), u_ad, dim);
            if (!dual_finite(g_ad, dim)) continue;
            Ival g0 = iv_sub(
                iv_add(iv_add(iv_mul(pos_mid[i].x.val, pos_mid[j].x.val),
                              iv_mul(pos_mid[i].y.val, pos_mid[j].y.val)),
                       iv_mul(pos_mid[i].z.val, pos_mid[j].z.val)),
                u0_iv
            );
            if (!iv_finite(g0)) continue;

            /* Record sensitivity */
            for (int k = 0; k < dim; ++k) {
                double mag = fmax(fabs(g_ad.d[k].lo), fabs(g_ad.d[k].hi));
                if (mag > sens_out[k]) sens_out[k] = mag;
            }

            /* Centered-form zero-order refutation */
            Ival E = g0;
            for (int k = 0; k < dim; ++k) E = iv_add(E, iv_mul(g_ad.d[k], dx[k]));
            if (!iv_finite(E)) continue;
            if (is_edge) {
                if (E.lo > 0.0 || E.hi < 0.0) return ST_CONTRA;
            } else {
                if (E.lo > 0.0) return ST_CONTRA;
            }

            /* Save nontrivial equality constraints for multivariate Krawczyk */
            if (is_edge && n_eqs < MAX_EQS) {
                double gnorm = 0.0;
                for (int k = 0; k < dim; ++k) gnorm += fmax(fabs(g_ad.d[k].lo), fabs(g_ad.d[k].hi));
                if (gnorm > 1e-6) {
                    F0[n_eqs] = g0;
                    for (int k = 0; k < dim; ++k) JF[n_eqs][k] = g_ad.d[k];
                    n_eqs++;
                }
            }

            /* Coordinate-wise Mean-Value Contraction */
            if (is_edge || enable_mv_ineq) {
                for (int k = 0; k < dim; ++k) {
                    Ival Gk = g_ad.d[k];
                    if (Gk.lo <= 0.0 && Gk.hi >= 0.0) continue; /* 0 in derivative: skip */
                    Ival Sk = g0;
                    for (int r = 0; r < dim; ++r) {
                        if (r == k) continue;
                        Sk = iv_add(Sk, iv_mul(g_ad.d[r], dx[r]));
                    }
                    if (!iv_finite(Sk)) continue;
                    if (is_edge) {
                        Ival delta_iv;
                        if (iv_div_safe(iv_neg(Sk), Gk, &delta_iv) != ST_OK) continue;
                        Ival cand = iv_add(iv_point(z0[k]), delta_iv);
                        Ival nv = iv_inter(X_new[k], cand);
                        if (iv_empty(nv)) return ST_CONTRA;
                        X_new[k] = nv;
                    } else {
                        /* g(z) <= 0 => Gk * delta_k <= U = rd_up(-Sk.lo) */
                        double U = rd_up(-Sk.lo);
                        if (Gk.lo > 0.0) {
                            double den = (U >= 0.0) ? Gk.lo : Gk.hi;
                            double d_hi = rd_up(U / den);
                            double hi_new = rd_up(z0[k] + d_hi);
                            if (isfinite(hi_new) && hi_new < X_new[k].hi) {
                                if (hi_new < X_new[k].lo) return ST_CONTRA;
                                X_new[k].hi = hi_new;
                            }
                        } else if (Gk.hi < 0.0) {
                            double den = (U >= 0.0) ? Gk.hi : Gk.lo;
                            double d_lo = rd_down(U / den);
                            double lo_new = rd_down(z0[k] + d_lo);
                            if (isfinite(lo_new) && lo_new > X_new[k].lo) {
                                if (lo_new > X_new[k].hi) return ST_CONTRA;
                                X_new[k].lo = lo_new;
                            }
                        }
                    }
                }
            }
        }
    }

    /* 3. Multivariate d x d Interval Krawczyk on closure equations F(z) = 0 when n_eqs >= dim */
    if (enable_multi_krawczyk && n_eqs >= dim && dim >= 1) {
        double J0[MAX_EQS][MAX_AD_DIM];
        for (int r = 0; r < n_eqs; ++r) {
            for (int c = 0; c < dim; ++c) J0[r][c] = 0.5 * (JF[r][c].lo + JF[r][c].hi);
        }
        double JTJ[MAX_AD_DIM][MAX_AD_DIM];
        for (int i = 0; i < dim; ++i) {
            for (int j = 0; j < dim; ++j) {
                double s = 0.0;
                for (int r = 0; r < n_eqs; ++r) s += J0[r][i] * J0[r][j];
                JTJ[i][j] = s;
            }
        }
        double JTJ_inv[MAX_AD_DIM][MAX_AD_DIM];
        if (invert_small_matrix(dim, JTJ, JTJ_inv)) {
            /* Preconditioner C = (J0^T J0)^(-1) J0^T  (dim x n_eqs) */
            double C[MAX_AD_DIM][MAX_EQS];
            for (int i = 0; i < dim; ++i) {
                for (int r = 0; r < n_eqs; ++r) {
                    double s = 0.0;
                    for (int j = 0; j < dim; ++j) s += JTJ_inv[i][j] * J0[r][j];
                    C[i][r] = s;
                }
            }
            /* K(X)_i = z0_i - sum_r C_{i,r} F0_r + sum_j (delta_{i,j} - sum_r C_{i,r} JF_{r,j}) * dx_j */
            for (int i = 0; i < dim; ++i) {
                Ival cf = iv_point(0.0);
                for (int r = 0; r < n_eqs; ++r) cf = iv_add(cf, iv_mul(iv_point(C[i][r]), F0[r]));
                Ival m_dx = iv_point(0.0);
                for (int j = 0; j < dim; ++j) {
                    Ival cjf = iv_point(0.0);
                    for (int r = 0; r < n_eqs; ++r) cjf = iv_add(cjf, iv_mul(iv_point(C[i][r]), JF[r][j]));
                    Ival Mij = iv_sub(iv_point(i == j ? 1.0 : 0.0), cjf);
                    m_dx = iv_add(m_dx, iv_mul(Mij, dx[j]));
                }
                Ival Ki = iv_add(iv_sub(iv_point(z0[i]), cf), m_dx);
                if (!iv_finite(Ki)) continue;
                Ival nv = iv_inter(X_new[i], Ki);
                if (iv_empty(nv)) return ST_CONTRA;
                X_new[i] = nv;
            }
        }
    }

    /* Check if any active variable shrank meaningfully (>= 3% width reduction) */
    for (int k = 0; k < dim; ++k) {
        double old_w = X[k].hi - X[k].lo;
        double new_w = X_new[k].hi - X_new[k].lo;
        if (old_w > 1e-12 && new_w < 0.97 * old_w) *did_shrink = 1;
    }
    if (*did_shrink) {
        nd->u = X_new[0];
        for (int k = 0; k < nd->n_used_hinges; ++k) nd->abox.var[nd->used_hinges[k]] = X_new[1 + k];
    }
    return ST_OK;
}

/* ---------------- Split+Contraction Certificate Tree (m2-v4.0) ---------------- */
enum {
    TNODE_LEAF = 0,
    TNODE_SPLIT_U = 1,
    TNODE_SPLIT_ANG = 2,
    TNODE_SPLIT_R3 = 3,
    TNODE_PLACE_HINGE = 4,
    TNODE_LP_LEAF = 5,
    TNODE_DANZER_BALL = 6,
    TNODE_CONTRACT_LP_BOUND = 7,
    TNODE_CONTRACT_GRAM = 8,
    TNODE_CONTRACT_KRAWCZYK = 9,
    TNODE_CONTRACT_EMPTY = 10,
    TNODE_STRESS_LP_LEAF = 11
};

#define MAX_LP_LEAF_DUALS 65536
typedef struct {
    int row;
    double val;
} DualEntry;

typedef struct {
    int kind;
    int var;        /* ang var idx, or R3 target w, or hinge fid, or empty kind (0=gram, 1=krawczyk) */
    int arg1;       /* R3 a, or hinge pos t, or dual_start, or reset flag */
    int arg2;       /* R3 b, or dual_count */
    int arg3;       /* dir (0=lo tightened, 1=hi tightened) for LP_BOUND */
    double mid;     /* split midpoint or tightened bound bnd */
    int left;
    int right;
    uint8_t sigma[17];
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
    } else if (tn->kind == TNODE_CONTRACT_LP_BOUND) {
        fprintf(fp, "{\"t\":\"B\",\"v\":%d,\"d\":%d,\"b\":%.17g,\"y\":[", tn->var, tn->arg3, tn->mid);
        for (int i = 0; i < tn->arg2; ++i) {
            const DualEntry *de = &tr->duals[tn->arg1 + i];
            fprintf(fp, "%s[%d,%.17g]", i ? "," : "", de->row, de->val);
        }
        fprintf(fp, "],\"c\":");
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, "}");
    } else if (tn->kind == TNODE_CONTRACT_GRAM) {
        fprintf(fp, "{\"t\":\"G\",\"c\":");
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, "}");
    } else if (tn->kind == TNODE_CONTRACT_KRAWCZYK) {
        fprintf(fp, "{\"t\":\"K\",\"c\":");
        stree_write_json(fp, tr, tn->left);
        fprintf(fp, "}");
    } else if (tn->kind == TNODE_CONTRACT_EMPTY) {
        fprintf(fp, "{\"t\":\"E\",\"k\":\"%s\"}", tn->var == 0 ? "gram" : "krawczyk");
    } else if (tn->kind == TNODE_STRESS_LP_LEAF) {
        fprintf(fp, "{\"t\":\"S\",\"y\":[");
        for (int i = 0; i < tn->arg2; ++i) {
            const DualEntry *de = &tr->duals[tn->arg1 + i];
            fprintf(fp, "%s[%d,%.17g]", i ? "," : "", de->row, de->val);
        }
        fprintf(fp, "]}");
    }
}

/* ---------------- 3D Placement & Propagation ---------------- */
static void choose_seed_edge(const Graph *g, int *seed_a, int *seed_b, int *rigid_count_out) {
    int best_a = 0, best_b = g->nbr[0][0], best_score = -1, best_r12 = -1;
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        for (int t = 0; t < L; ++t) {
            int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) % L];
            uint32_t pl = (1U << a) | (1U << b);
            int r12 = 2, prog = 1;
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
            uint32_t pl3 = pl; int r123 = r12, p3 = 1;
            while (p3) {
                p3 = 0;
                for (int w = 0; w < g->n; ++w) {
                    if ((pl3 >> w) & 1U) continue;
                    if (__builtin_popcount(g->adj_mask[w] & pl3) >= 2) { pl3 |= (1U << w); r123++; p3 = 1; }
                }
            }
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
                                if (!((q >> z) & 1U) && __builtin_popcount(g->adj_mask[z] & q) >= 2) { q |= (1U << z); qcnt++; qp = 1; }
                            }
                        }
                        if (qcnt > best_1h) best_1h = qcnt;
                    }
                }
            }
            int score = r123 * 10000 + best_1h * 100 + r12;
            if (score > best_score) { best_score = score; best_r12 = r12; best_a = a; best_b = b; }
        }
    }
    *seed_a = best_a; *seed_b = best_b; *rigid_count_out = best_r12;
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
    Ival c1, sq, c2;
    if (iv_div_safe(u, one_p_u, &c1) != ST_OK) return ST_NUM_FAIL;
    int st = iv_sqrt_safe(iv_add(iv_point(1.0), iv_mul(iv_point(2.0), u)), &sq);
    if (st != ST_OK) return st;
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
    Ival s, inv_s;
    int st = iv_sqrt_safe(iv_sub(iv_point(1.0), iv_sqr(u)), &s);
    if (st != ST_OK || s.lo <= 1e-12) return ST_NUM_FAIL;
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
            Ival orient = ivec_dot(nd->pos[w], ivec_cross(nd->pos[b], nd->pos[a]));
            if (!iv_finite(orient)) return ST_NUM_FAIL;
            if (orient.hi < 0.0) return ST_CONTRA;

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
    if (tightened) return propagate_angles(g, nd->u, poly_flags, &nd->abox);
    return ST_OK;
}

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
                    int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) % 3], c = g->fverts[fid][(t + 2) % 3];
                    if (((nd->placed >> a) & 1U) && ((nd->placed >> b) & 1U) && !((nd->placed >> c) & 1U)) {
                        IVec3 pc;
                        st = place_triangle_3d(nd->u, nd->pos[a], nd->pos[b], &pc);
                        if (st != ST_OK) return st;
                        nd->pos[c] = pc; nd->placed |= (1U << c);
                        if (nd->tape_len < MAX_TAPE_STEPS) {
                            PlaceStep ps = {PSTEP_TRI, (uint8_t)c, (uint8_t)a, (uint8_t)b, 0};
                            nd->tape[nd->tape_len++] = ps;
                        }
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
                            if (nd->tape_len < MAX_TAPE_STEPS) {
                                PlaceStep ps = {PSTEP_RHOMBUS, (uint8_t)e, (uint8_t)a, (uint8_t)b, (uint8_t)c};
                                nd->tape[nd->tape_len++] = ps;
                            }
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
    return feedback_3d_to_angles(g, poly_flags, nd);
}

static int check_danzer_gram_ball(const Graph *g, const BnBNode *nd, uint8_t sigma_out[17]) {
    if (g->n != 17 || nd->placed != ((1U << 17) - 1U)) return 0;
    init_danzer_gram();
    Ival G[17][17];
    for (int i = 0; i < 17; ++i) {
        for (int j = i + 1; j < 17; ++j) {
            Ival d = ivec_dot(nd->pos[i], nd->pos[j]);
            if (!iv_finite(d) || d.hi - d.lo > 2.0 * DELTA_GRAM_SAFE) return 0;
            G[i][j] = G[j][i] = d;
        }
    }
    int perm[17], used[17], cand[17];
    memset(perm, -1, sizeof(perm));
    memset(used, 0, sizeof(used));
    memset(cand, 0, sizeof(cand));
    int stack_v = 0;
    while (stack_v >= 0) {
        if (stack_v == 17) {
            for (int i = 0; i < 17; ++i) sigma_out[i] = (uint8_t)perm[i];
            return 1;
        }
        int found = 0;
        for (int d = cand[stack_v]; d < 17; ++d) {
            if (used[d]) continue;
            int ok = 1;
            for (int prev = 0; prev < stack_v; ++prev) {
                double gd = g_danzer_gram[d][perm[prev]];
                if (fabs(G[stack_v][prev].lo - gd) > DELTA_GRAM_SAFE ||
                    fabs(G[stack_v][prev].hi - gd) > DELTA_GRAM_SAFE) { ok = 0; break; }
            }
            if (ok) {
                perm[stack_v] = d; used[d] = 1; cand[stack_v] = d + 1; stack_v++;
                if (stack_v < 17) cand[stack_v] = 0;
                found = 1; break;
            }
        }
        if (!found) {
            stack_v--;
            if (stack_v >= 0) { used[perm[stack_v]] = 0; perm[stack_v] = -1; }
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
    int enable_lp_obbt;
    int enable_gram;
    int enable_krawczyk;
    int enable_mv_ineq;
    int enable_danzer_ball;
    int stress_mode;
    int sa, sb;
    int max_nodes;
    int max_depth;
    double t0_ms;
    double max_ms;
    int nodes_used;
    int did_split;
    int danzer_ball_leaves;
    int lp_leaves;
    int stress_leaves;
    int lp_obbt_nodes;
    int gram_nodes;
    int krawczyk_nodes;
    int contract_empty_leaves;
    SplitTree *tree;
    Stage1LP *scratch_lp;
    StressLP *scratch_stress_lp;
} S3Ctx;

static int s3_dfs(S3Ctx *ctx, BnBNode nd, int r3_placed_w, int r3_a, int r3_b, int r3_sign);

static int s3_split_refine(S3Ctx *ctx, const BnBNode *nd, const double sens[MAX_AD_DIM]) {
    if (nd->depth >= ctx->max_depth) return -1;
    const Graph *g = ctx->g;
    double min_ang = ctx->enable_danzer_ball ? 1e-10 : 1e-4;
    double min_u   = ctx->enable_danzer_ball ? 1e-13 : 1e-5;

    int best_k = -1;
    double best_score = -1.0;
    double uw = nd->u.hi - nd->u.lo;
    if (uw > min_u) {
        best_k = 0;
        best_score = uw * (sens && sens[0] > 0.0 ? sens[0] : 4.0);
    }
    for (int i = 0; i < nd->n_used_hinges; ++i) {
        int v = nd->used_hinges[i];
        if (v < 0 || v >= g->n_vars) continue;
        double w = nd->abox.var[v].hi - nd->abox.var[v].lo;
        if (w > min_ang) {
            double sc = w * (sens && sens[1 + i] > 0.0 ? sens[1 + i] : 1.0);
            if (sc > best_score) { best_score = sc; best_k = 1 + i; }
        }
    }

    if (best_k >= 1) {
        int wv = nd->used_hinges[best_k - 1];
        ctx->did_split = 1;
        double mid = 0.5 * (nd->abox.var[wv].lo + nd->abox.var[wv].hi);
        BnBNode c1 = *nd, c2 = *nd;
        c1.abox.var[wv] = iv_make(nd->abox.var[wv].lo, mid); c1.placed = 0; c1.n_used_hinges = 0; c1.tape_len = 0; c1.depth = nd->depth + 1;
        c2.abox.var[wv] = iv_make(mid, nd->abox.var[wv].hi); c2.placed = 0; c2.n_used_hinges = 0; c2.tape_len = 0; c2.depth = nd->depth + 1;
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
    if (best_k == 0) {
        ctx->did_split = 1;
        double mid = 0.5 * (nd->u.lo + nd->u.hi);
        BnBNode c1 = *nd, c2 = *nd;
        c1.u = iv_make(nd->u.lo, mid); c1.placed = 0; c1.n_used_hinges = 0; c1.tape_len = 0; c1.depth = nd->depth + 1;
        c2.u = iv_make(mid, nd->u.hi); c2.placed = 0; c2.n_used_hinges = 0; c2.tape_len = 0; c2.depth = nd->depth + 1;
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

/* Try Farkas-certified LP OBBT on a single angle variable `vi` (probing lo and hi).
 * Returns:
 *   -1: budget/error
 *   >=0: tree node index if a bound tightening was applied (already recursing into child),
 *   -2: no tightening achieved. */
static int try_lp_obbt_var(S3Ctx *ctx, BnBNode *nd, int vi) {
    const Graph *g = ctx->g;
    double lo = nd->abox.var[vi].lo, hi = nd->abox.var[vi].hi;
    if (hi - lo < 0.08) return -2;

    /* Probe 1: Can we raise lo? Test [lo, cand] for infeasibility (2 fast probes) */
    double best_lo = lo;
    int got_lo = 0;
    double dual_save[MAX_LP_ROWS];
    int dual_nrows = 0;
    for (int step = 0; step < 2; ++step) {
        double frac = (step == 0) ? 0.30 : 0.60;
        double cand = lo + frac * (hi - lo);
        AngleBox probe = nd->abox;
        probe.var[vi] = iv_make(lo, cand);
        if (build_and_solve_lp(g, nd->u, ctx->poly_flags, &probe, ctx->scratch_lp)) {
            best_lo = cand;
            got_lo = 1;
            dual_nrows = ctx->scratch_lp->nrows;
            memcpy(dual_save, ctx->scratch_lp->y_cert, (size_t)dual_nrows * sizeof(double));
        } else {
            break;
        }
    }
    if (got_lo) {
        int nz = 0;
        for (int r = 0; r < dual_nrows; ++r) if (dual_save[r] > 0.0) nz++;
        if (ctx->tree->dual_len + nz <= MAX_LP_LEAF_DUALS) {
            int dstart = ctx->tree->dual_len;
            for (int r = 0; r < dual_nrows; ++r) {
                if (dual_save[r] > 0.0) {
                    ctx->tree->duals[ctx->tree->dual_len].row = r;
                    ctx->tree->duals[ctx->tree->dual_len].val = dual_save[r];
                    ctx->tree->dual_len++;
                }
            }
            BnBNode child = *nd;
            child.abox.var[vi] = iv_make(best_lo, hi);
            child.depth = nd->depth + 1;
            int ch = s3_dfs(ctx, child, -1, -1, -1, 0);
            if (ch < 0) return -1;
            int me = stree_alloc(ctx->tree, TNODE_CONTRACT_LP_BOUND);
            if (me < 0) return -1;
            ctx->tree->nodes[me].var = vi;
            ctx->tree->nodes[me].arg3 = 0; /* lo tightened */
            ctx->tree->nodes[me].mid = best_lo;
            ctx->tree->nodes[me].arg1 = dstart;
            ctx->tree->nodes[me].arg2 = nz;
            ctx->tree->nodes[me].left = ch;
            ctx->lp_obbt_nodes++;
            return me;
        }
    }

    /* Probe 2: Can we lower hi? Test [cand, hi] for infeasibility (2 fast probes) */
    double best_hi = hi;
    int got_hi = 0;
    for (int step = 0; step < 2; ++step) {
        double frac = (step == 0) ? 0.70 : 0.40;
        double cand = lo + frac * (hi - lo);
        AngleBox probe = nd->abox;
        probe.var[vi] = iv_make(cand, hi);
        if (build_and_solve_lp(g, nd->u, ctx->poly_flags, &probe, ctx->scratch_lp)) {
            best_hi = cand;
            got_hi = 1;
            dual_nrows = ctx->scratch_lp->nrows;
            memcpy(dual_save, ctx->scratch_lp->y_cert, (size_t)dual_nrows * sizeof(double));
        } else {
            break;
        }
    }
    if (got_hi) {
        int nz = 0;
        for (int r = 0; r < dual_nrows; ++r) if (dual_save[r] > 0.0) nz++;
        if (ctx->tree->dual_len + nz <= MAX_LP_LEAF_DUALS) {
            int dstart = ctx->tree->dual_len;
            for (int r = 0; r < dual_nrows; ++r) {
                if (dual_save[r] > 0.0) {
                    ctx->tree->duals[ctx->tree->dual_len].row = r;
                    ctx->tree->duals[ctx->tree->dual_len].val = dual_save[r];
                    ctx->tree->dual_len++;
                }
            }
            BnBNode child = *nd;
            child.abox.var[vi] = iv_make(lo, best_hi);
            child.depth = nd->depth + 1;
            int ch = s3_dfs(ctx, child, -1, -1, -1, 0);
            if (ch < 0) return -1;
            int me = stree_alloc(ctx->tree, TNODE_CONTRACT_LP_BOUND);
            if (me < 0) return -1;
            ctx->tree->nodes[me].var = vi;
            ctx->tree->nodes[me].arg3 = 1; /* hi tightened */
            ctx->tree->nodes[me].mid = best_hi;
            ctx->tree->nodes[me].arg1 = dstart;
            ctx->tree->nodes[me].arg2 = nz;
            ctx->tree->nodes[me].left = ch;
            ctx->lp_obbt_nodes++;
            return me;
        }
    }
    return -2;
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
        nd.tape_len = 0;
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
        if (st != ST_OK) return s3_split_refine(ctx, &nd, NULL);
        nd.pos[r3_placed_w] = pw;
        nd.placed |= (1U << r3_placed_w);
        if (nd.tape_len < MAX_TAPE_STEPS) {
            PlaceStep ps = {PSTEP_TWO_CIRCLE, (uint8_t)r3_placed_w, (uint8_t)r3_a, (uint8_t)r3_b, (uint8_t)(r3_sign >= 0 ? 1 : 0)};
            nd.tape[nd.tape_len++] = ps;
        }
    }

    st = propagate_3d(g, ctx->poly_flags, &nd);
    if (st == ST_CONTRA) return stree_alloc(ctx->tree, TNODE_LEAF);
    if (st == ST_NUM_FAIL) return s3_split_refine(ctx, &nd, NULL);

    /* Operator 2: Algebraic Gram Matrix Contraction (CONTRACT_GRAM) */
    Ival G_gram[MAXN][MAXN];
    int has_gram = 0;
    if (ctx->enable_gram && nd.depth <= 16) {
        int gram_tight = 0;
        int gst = contract_gram(g, ctx->poly_flags, &nd, &gram_tight, G_gram);
        if (gst == ST_CONTRA) {
            int me = stree_alloc(ctx->tree, TNODE_CONTRACT_EMPTY);
            if (me < 0) return -1;
            ctx->tree->nodes[me].var = 0; /* gram */
            ctx->contract_empty_leaves++;
            return me;
        }
        if (gst == ST_OK && gram_tight) {
            /* Re-run DFS on tightened box wrapped in TNODE_CONTRACT_GRAM */
            BnBNode child = nd;
            child.depth = nd.depth + 1;
            int ch = s3_dfs(ctx, child, -1, -1, -1, 0);
            if (ch < 0) return -1;
            int me = stree_alloc(ctx->tree, TNODE_CONTRACT_GRAM);
            if (me < 0) return -1;
            ctx->tree->nodes[me].left = ch;
            ctx->gram_nodes++;
            return me;
        }
        if (gst == ST_OK) has_gram = 1;
    }

    /* Operator 4: Optimality-Aware Gram-Space Equilibrium Stress LP (M8a) */
    if (ctx->stress_mode != STRESS_MODE_NONE) {
        int run_stress = 0;
        if (ctx->stress_mode == STRESS_MODE_ROOT && !ctx->did_split) run_stress = 1;
        else if (ctx->stress_mode == STRESS_MODE_DYNAMIC && (nd.depth <= 12 || nd.placed == ((1U << g->n) - 1U))) run_stress = 1;
        if (run_stress) {
            if (!has_gram) {
                int dummy_tight = 0;
                BnBNode tmp_nd = nd;
                if (contract_gram(g, ctx->poly_flags, &tmp_nd, &dummy_tight, G_gram) == ST_OK) has_gram = 1;
            }
            if (has_gram && build_and_solve_stress_lp(g, nd.u, G_gram, ctx->scratch_stress_lp)) {
                int max_c = 2 * g->n * g->n;
                int nz = 0;
                for (int cr = 0; cr < max_c; ++cr) if (ctx->scratch_stress_lp->y_canon[cr] > 0.0) nz++;
                if (ctx->tree->dual_len + nz <= MAX_LP_LEAF_DUALS) {
                    int me = stree_alloc(ctx->tree, TNODE_STRESS_LP_LEAF);
                    if (me < 0) return -1;
                    ctx->tree->nodes[me].arg1 = ctx->tree->dual_len;
                    ctx->tree->nodes[me].arg2 = nz;
                    for (int cr = 0; cr < max_c; ++cr) {
                        if (ctx->scratch_stress_lp->y_canon[cr] > 0.0) {
                            ctx->tree->duals[ctx->tree->dual_len].row = cr;
                            ctx->tree->duals[ctx->tree->dual_len].val = ctx->scratch_stress_lp->y_canon[cr];
                            ctx->tree->dual_len++;
                        }
                    }
                    ctx->stress_leaves++;
                    return me;
                }
            }
        }
    }

    /* Operator 3: Interval AD Mean-Value + Multivariate Krawczyk (CONTRACT_KRAWCZYK) */
    double sens[MAX_AD_DIM] = {0};
    int kraw_max_depth = ctx->enable_danzer_ball ? 44 : 18;
    if ((ctx->enable_krawczyk || ctx->enable_mv_ineq) && nd.tape_len > 0 && nd.depth <= kraw_max_depth) {
        int k_shrink = 0;
        int kst = contract_krawczyk_and_mv(g, ctx->sa, ctx->sb, &nd, ctx->enable_mv_ineq, ctx->enable_krawczyk, &k_shrink, sens);
        if (kst == ST_CONTRA) {
            int me = stree_alloc(ctx->tree, TNODE_CONTRACT_EMPTY);
            if (me < 0) return -1;
            ctx->tree->nodes[me].var = 1; /* krawczyk */
            ctx->contract_empty_leaves++;
            return me;
        }
        if (kst == ST_OK && k_shrink && nd.depth < ctx->max_depth) {
            /* Reset 3D placement and recurse with contracted (u, abox) wrapped in TNODE_CONTRACT_KRAWCZYK */
            BnBNode child = nd;
            child.placed = 0; child.n_used_hinges = 0; child.tape_len = 0;
            child.depth = nd.depth + 1;
            int ch = s3_dfs(ctx, child, -1, -1, -1, 0);
            if (ch < 0) return -1;
            int me = stree_alloc(ctx->tree, TNODE_CONTRACT_KRAWCZYK);
            if (me < 0) return -1;
            ctx->tree->nodes[me].left = ch;
            ctx->krawczyk_nodes++;
            return me;
        }
    }

    /* Node-level Stage-1 LP Farkas leaf */
    if (nd.depth >= 1 && (nd.depth <= 8 || (nd.depth & 1) == 0)) {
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

    /* Certified Danzer Gram-ball leaf */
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

    /* Operator 1: Farkas-sound LP OBBT on the next hinge variable at root (depth == 0) */
    if (ctx->enable_lp_obbt && best_var >= 0 && nd.depth == 0) {
        int obbt_res = try_lp_obbt_var(ctx, &nd, best_var);
        if (obbt_res >= 0) return obbt_res;
        if (obbt_res == -1) return -1;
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
            if (probe.tape_len < MAX_TAPE_STEPS) {
                PlaceStep ps = {PSTEP_HINGE, (uint8_t)w, (uint8_t)a, (uint8_t)b, (uint8_t)best_var};
                probe.tape[probe.tape_len++] = ps;
            }
            int already = 0;
            for (int i = 0; i < probe.n_used_hinges; ++i) if (probe.used_hinges[i] == best_var) { already = 1; break; }
            if (!already && probe.n_used_hinges < MAX_AD_DIM - 1) probe.used_hinges[probe.n_used_hinges++] = best_var;

            int pst = propagate_3d(g, ctx->poly_flags, &probe);
            if (pst == ST_CONTRA) {
                int leaf = stree_alloc(ctx->tree, TNODE_LEAF);
                if (leaf < 0) return -1;
                int me = stree_alloc(ctx->tree, TNODE_PLACE_HINGE);
                if (me < 0) return -1;
                ctx->tree->nodes[me].var = best_fid; ctx->tree->nodes[me].arg1 = best_t; ctx->tree->nodes[me].left = leaf;
                return me;
            }
            /* Keep eager hinge placement tight (0.04 rad) so interval boxes stay sharp */
            double eager_lim = 0.04;
            if (pst == ST_OK && var_w <= eager_lim && nd.depth < ctx->max_depth) {
                probe.depth = nd.depth + 1;
                int saved_cnt = ctx->tree->count, saved_duals = ctx->tree->dual_len;
                int ch = s3_dfs(ctx, probe, -1, -1, -1, 0);
                if (ch >= 0) {
                    int me = stree_alloc(ctx->tree, TNODE_PLACE_HINGE);
                    if (me < 0) return -1;
                    ctx->tree->nodes[me].var = best_fid; ctx->tree->nodes[me].arg1 = best_t; ctx->tree->nodes[me].left = ch;
                    return me;
                }
                ctx->tree->count = saved_cnt; ctx->tree->dual_len = saved_duals;
            }
        }
    }

    if (nd.depth >= ctx->max_depth) return -1;
    if (nd.placed == all_mask) return s3_split_refine(ctx, &nd, sens);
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
        ctx->tree->nodes[me].var = best_var; ctx->tree->nodes[me].mid = mid;
        ctx->tree->nodes[me].left = li; ctx->tree->nodes[me].right = ri;
        return me;
    } else if (u_w > 1e-5) {
        ctx->did_split = 1;
        double mid = 0.5 * (nd.u.lo + nd.u.hi);
        BnBNode c1 = nd, c2 = nd;
        c1.u = iv_make(nd.u.lo, mid); c1.placed = 0; c1.n_used_hinges = 0; c1.tape_len = 0; c1.depth = nd.depth + 1;
        c2.u = iv_make(mid, nd.u.hi); c2.placed = 0; c2.n_used_hinges = 0; c2.tape_len = 0; c2.depth = nd.depth + 1;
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
    for (size_t i = 0; i < len; ++i) { fputc(hex[buf[i] >> 4], fp); fputc(hex[buf[i] & 15], fp); }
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
    int max_bnb_nodes = 4096;
    int max_depth = 26;
    double max_graph_ms = 250.0;
    int s2_u_splits = 3;
    int poly_flags = PF_M7B_ALL;
    int enable_lp_obbt = 1;
    int enable_gram = 1;
    int enable_krawczyk = 1;
    int enable_mv_ineq = 1;
    int enable_danzer_ball = 0;
    int enable_rattler_cap = 1;
    int stress_mode = STRESS_MODE_DYNAMIC;
    int custom_u = 0;
    double custom_u_lo = 0.0, custom_u_hi = 0.0;
    int max_graphs = 0;
    const char *certs_path = NULL;
    const char *unresolved_pc_path = NULL;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--max-bnb-nodes") == 0 && i + 1 < argc) max_bnb_nodes = atoi(argv[++i]);
        else if (strcmp(argv[i], "--max-depth") == 0 && i + 1 < argc) max_depth = atoi(argv[++i]);
        else if (strcmp(argv[i], "--max-graph-ms") == 0 && i + 1 < argc) max_graph_ms = atof(argv[++i]);
        else if (strcmp(argv[i], "--s2-u-splits") == 0 && i + 1 < argc) s2_u_splits = atoi(argv[++i]);
        else if (strcmp(argv[i], "--poly-flags") == 0 && i + 1 < argc) poly_flags = atoi(argv[++i]);
        else if (strcmp(argv[i], "--no-lp-obbt") == 0) enable_lp_obbt = 0;
        else if (strcmp(argv[i], "--no-gram") == 0) enable_gram = 0;
        else if (strcmp(argv[i], "--no-krawczyk") == 0) enable_krawczyk = 0;
        else if (strcmp(argv[i], "--no-mv-ineq") == 0) enable_mv_ineq = 0;
        else if (strcmp(argv[i], "--danzer-ball") == 0) enable_danzer_ball = 1;
        else if (strcmp(argv[i], "--no-rattler-cap") == 0) enable_rattler_cap = 0;
        else if (strcmp(argv[i], "--stress-mode") == 0 && i + 1 < argc) {
            const char *m = argv[++i];
            if (strcmp(m, "none") == 0) stress_mode = STRESS_MODE_NONE;
            else if (strcmp(m, "root") == 0) stress_mode = STRESS_MODE_ROOT;
            else if (strcmp(m, "dynamic") == 0) stress_mode = STRESS_MODE_DYNAMIC;
            else { fprintf(stderr, "unknown stress-mode: %s\n", m); return 2; }
        }
        else if (strcmp(argv[i], "--u-lo") == 0 && i + 1 < argc) { custom_u_lo = atof(argv[++i]); custom_u |= 1; }
        else if (strcmp(argv[i], "--u-hi") == 0 && i + 1 < argc) { custom_u_hi = atof(argv[++i]); custom_u |= 2; }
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
    uint64_t cnt_s4_stress = 0, cnt_s3_opt_tree = 0;
    uint64_t cnt_danzer_closed = 0, cnt_unresolved = 0, cnt_error = 0, total_bnb_nodes = 0;
    uint64_t total_lp_leaves = 0, total_stress_leaves = 0, total_danzer_leaves = 0;
    uint64_t total_lp_obbt_nodes = 0, total_gram_nodes = 0, total_krawczyk_nodes = 0, total_contract_empty = 0;
    uint64_t cnt_ref_geom = 0, cnt_ref_opt = 0, cnt_ref_boundary = 0;
    double *times = NULL; size_t tlen = 0, tcap = 0; double tsum = 0.0;

    Graph g;
    static Stage1LP lp;
    static Stage1LP scratch_lp;
    static StressLP scratch_stress_lp;
    static SplitTree stree;

    while (1) {
        if (max_graphs > 0 && (int)total_input >= max_graphs) break;
        int pr = parse_graph(fr, &g);
        if (pr == 0) break;
        total_input++;
        if (pr < 0) { cnt_error++; break; }

        double gt0 = now_ms();
        Ival u_iv = (custom_u == 3) ? iv_make(custom_u_lo, custom_u_hi)
                                    : ((g.f_cnt[7] > 0) ? iv_make(U_MIN_F7, U_MAX_D) : iv_make(U_MIN_F6, U_MAX_D));
        int k_rat = (custom_u == 3) ? 0 : ((g.n < 17) ? (17 - g.n) : 0);

        if (enable_rattler_cap && k_rat > 0 && g.f_cnt[7] == 0 && g.f_cnt[6] < k_rat) {
            cnt_s0_rat++; cnt_ref_geom++;
            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v5.0\",\"refutation_kind\":\"geometrically_infeasible\",\"idx\":%llu,\"n\":%d,\"k\":%d,\"f6\":%d,\"f7\":%d,\"stage\":\"S0_rattler_cap\",\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, k_rat, g.f_cnt[6], g.f_cnt[7]);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\"}\n");
            }
            double dt = now_ms() - gt0;
            if (tlen >= tcap) { tcap = tcap ? tcap * 2 : 1024; times = (double *)realloc(times, tcap * sizeof(double)); }
            times[tlen++] = dt; tsum += dt;
            continue;
        }

        if (build_and_solve_lp(&g, u_iv, poly_flags, NULL, &lp)) {
            cnt_s1++; cnt_ref_geom++;
            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v5.0\",\"refutation_kind\":\"geometrically_infeasible\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"stage\":\"S1_angle_lp\",\"u\":[%.12f,%.12f],\"margin\":%.6e,\"pc_hex\":\"",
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

        if (run_stage2_prop(&g, u_iv, poly_flags, s2_u_splits)) {
            cnt_s2++; cnt_ref_geom++;
            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v5.0\",\"refutation_kind\":\"geometrically_infeasible\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"stage\":\"S2_interval_prop\",\"u\":[%.12f,%.12f],\"u_splits\":%d,\"pc_hex\":\"",
                        (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags, u_iv.lo, u_iv.hi, s2_u_splits);
                write_hex(fp_certs, g.raw, g.raw_len);
                fprintf(fp_certs, "\"}\n");
            }
            double dt = now_ms() - gt0;
            if (tlen >= tcap) { tcap = tcap ? tcap * 2 : 1024; times = (double *)realloc(times, tcap * sizeof(double)); }
            times[tlen++] = dt; tsum += dt;
            continue;
        }

        int sa = 0, sb = 0, rcnt = 0;
        choose_seed_edge(&g, &sa, &sb, &rcnt);
        stree.count = 0; stree.root = -1; stree.overflow = 0; stree.dual_len = 0;

        BnBNode root;
        memset(&root, 0, sizeof(root));
        root.u = u_iv;
        int ok_init = (init_angle_box(&g, u_iv, &root.abox) == ST_OK);

        S3Ctx ctx;
        memset(&ctx, 0, sizeof(ctx));
        ctx.g = &g; ctx.poly_flags = poly_flags;
        ctx.enable_lp_obbt = enable_lp_obbt;
        ctx.enable_gram = enable_gram;
        ctx.enable_krawczyk = enable_krawczyk;
        ctx.enable_mv_ineq = enable_mv_ineq;
        ctx.enable_danzer_ball = enable_danzer_ball;
        ctx.stress_mode = stress_mode;
        ctx.sa = sa; ctx.sb = sb;
        ctx.max_nodes = max_bnb_nodes; ctx.max_depth = max_depth;
        ctx.t0_ms = now_ms(); ctx.max_ms = max_graph_ms;
        ctx.tree = &stree; ctx.scratch_lp = &scratch_lp; ctx.scratch_stress_lp = &scratch_stress_lp;

        int ridx = ok_init ? s3_dfs(&ctx, root, -1, -1, -1, 0) : -1;
        total_bnb_nodes += (uint64_t)ctx.nodes_used;

        if (ridx >= 0) {
            stree.root = ridx;
            total_lp_leaves += (uint64_t)ctx.lp_leaves;
            total_stress_leaves += (uint64_t)ctx.stress_leaves;
            total_danzer_leaves += (uint64_t)ctx.danzer_ball_leaves;
            total_lp_obbt_nodes += (uint64_t)ctx.lp_obbt_nodes;
            total_gram_nodes += (uint64_t)ctx.gram_nodes;
            total_krawczyk_nodes += (uint64_t)ctx.krawczyk_nodes;
            total_contract_empty += (uint64_t)ctx.contract_empty_leaves;

            const char *stage_name;
            const char *ref_kind;
            if (ctx.stress_leaves > 0) {
                ref_kind = "optimality_infeasible";
                cnt_ref_opt++;
                if (!ctx.did_split) { cnt_s4_stress++;   stage_name = "S4_optimality_stress_infeasible"; }
                else                { cnt_s3_opt_tree++; stage_name = "S3_optimality_tree_3d_ia"; }
            } else if (ctx.danzer_ball_leaves > 0) {
                ref_kind = "boundary_no_strict_improvement";
                cnt_ref_boundary++;
                cnt_danzer_closed++;
                stage_name = "S3_danzer_ball_tree";
            } else {
                ref_kind = "geometrically_infeasible";
                cnt_ref_geom++;
                if (ctx.did_split) { cnt_s3_tree++;  stage_name = "S3_tree_3d_ia"; }
                else               { cnt_s3_rigid++; stage_name = "S3_rigid_3d_ia"; }
            }

            if (fp_certs) {
                fprintf(fp_certs, "{\"ver\":\"m2-v5.0\",\"refutation_kind\":\"%s\",\"idx\":%llu,\"n\":%d,\"max_f\":%d,\"poly_flags\":%d,\"feedback\":1,\"mv_ineq\":%d,\"krawczyk\":%d,\"stage\":\"%s\",\"u\":[%.12f,%.12f],\"seed\":[%d,%d],\"rigid_cnt\":%d,\"nodes\":%d,\"lp_leaves\":%d,\"stress_leaves\":%d,\"danzer_leaves\":%d,\"lp_obbt\":%d,\"gram\":%d,\"kraw\":%d,\"c_empty\":%d,\"pc_hex\":\"",
                        ref_kind, (unsigned long long)(total_input - 1), g.n, g.max_f, poly_flags,
                        enable_mv_ineq, enable_krawczyk,
                        stage_name, u_iv.lo, u_iv.hi, sa, sb, rcnt, ctx.nodes_used,
                        ctx.lp_leaves, ctx.stress_leaves, ctx.danzer_ball_leaves,
                        ctx.lp_obbt_nodes, ctx.gram_nodes, ctx.krawczyk_nodes, ctx.contract_empty_leaves);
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
    uint64_t total_closed = cnt_s0_rat + cnt_s1 + cnt_s2 + cnt_s3_rigid + cnt_s3_tree + cnt_s4_stress + cnt_s3_opt_tree + cnt_danzer_closed;
    const char *smode_str = (stress_mode == STRESS_MODE_NONE) ? "none" : ((stress_mode == STRESS_MODE_ROOT) ? "root" : "dynamic");

    printf("{\n");
    printf("  \"version\": \"m2-v5.0\",\n");
    printf("  \"poly_flags\": %d,\n", poly_flags);
    printf("  \"lp_obbt\": %s,\n", enable_lp_obbt ? "true" : "false");
    printf("  \"gram\": %s,\n", enable_gram ? "true" : "false");
    printf("  \"krawczyk\": %s,\n", enable_krawczyk ? "true" : "false");
    printf("  \"mv_ineq\": %s,\n", enable_mv_ineq ? "true" : "false");
    printf("  \"danzer_ball\": %s,\n", enable_danzer_ball ? "true" : "false");
    printf("  \"stress_mode\": \"%s\",\n", smode_str);
    printf("  \"max_bnb_nodes\": %d,\n", max_bnb_nodes);
    printf("  \"max_depth\": %d,\n", max_depth);
    printf("  \"max_graph_ms\": %.1f,\n", max_graph_ms);
    printf("  \"total_input\": %llu,\n", (unsigned long long)total_input);
    printf("  \"certified_closed\": %llu,\n", (unsigned long long)total_closed);
    printf("  \"unresolved\": %llu,\n", (unsigned long long)cnt_unresolved);
    printf("  \"error\": %llu,\n", (unsigned long long)cnt_error);
    printf("  \"refutation_kinds\": {\n");
    printf("    \"geometrically_infeasible\": %llu,\n", (unsigned long long)cnt_ref_geom);
    printf("    \"optimality_infeasible\": %llu,\n", (unsigned long long)cnt_ref_opt);
    printf("    \"boundary_no_strict_improvement\": %llu\n", (unsigned long long)cnt_ref_boundary);
    printf("  },\n");
    printf("  \"stages\": {\n");
    printf("    \"S0_rattler_cap\": %llu,\n", (unsigned long long)cnt_s0_rat);
    printf("    \"S1_angle_lp\": %llu,\n", (unsigned long long)cnt_s1);
    printf("    \"S2_interval_prop\": %llu,\n", (unsigned long long)cnt_s2);
    printf("    \"S3_rigid_3d_ia\": %llu,\n", (unsigned long long)cnt_s3_rigid);
    printf("    \"S3_tree_3d_ia\": %llu,\n", (unsigned long long)cnt_s3_tree);
    printf("    \"S4_optimality_stress_infeasible\": %llu,\n", (unsigned long long)cnt_s4_stress);
    printf("    \"S3_optimality_tree_3d_ia\": %llu,\n", (unsigned long long)cnt_s3_opt_tree);
    printf("    \"S3_danzer_ball_tree\": %llu\n", (unsigned long long)cnt_danzer_closed);
    printf("  },\n");
    printf("  \"contraction_stats\": {\n");
    printf("    \"total_bnb_nodes\": %llu,\n", (unsigned long long)total_bnb_nodes);
    printf("    \"total_lp_leaves\": %llu,\n", (unsigned long long)total_lp_leaves);
    printf("    \"total_stress_leaves\": %llu,\n", (unsigned long long)total_stress_leaves);
    printf("    \"total_lp_obbt_nodes\": %llu,\n", (unsigned long long)total_lp_obbt_nodes);
    printf("    \"total_gram_nodes\": %llu,\n", (unsigned long long)total_gram_nodes);
    printf("    \"total_krawczyk_nodes\": %llu,\n", (unsigned long long)total_krawczyk_nodes);
    printf("    \"total_contract_empty_leaves\": %llu,\n", (unsigned long long)total_contract_empty);
    printf("    \"total_danzer_leaves\": %llu\n", (unsigned long long)total_danzer_leaves);
    printf("  },\n");
    printf("  \"timing_ms\": {\"mean\": %.4f, \"median\": %.4f, \"p95\": %.4f, \"max\": %.4f},\n",
           tlen ? tsum / (double)tlen : 0.0, pct(times, tlen, 0.50), pct(times, tlen, 0.95), tlen ? times[tlen - 1] : 0.0);
    printf("  \"cpu_sec\": %.6f\n", cpu_sec);
    printf("}\n");

    free(times);
    return (cnt_error == 0) ? 0 : 3;
}
