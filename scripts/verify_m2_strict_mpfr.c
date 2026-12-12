/* Strict Independent Reference Certificate Verifier for Tammes N=17 M2 (M6f).
 *
 * Guarantees:
 * - Compiled with `-ffp-contract=off -fno-fast-math -lmpfr -lgmp`.
 * - 128-bit MPFR (`MPFR_RNDD` / `MPFR_RNDU`) outward-rounded interval arithmetic for all
 *   constants (pi, cos(2*pi/7), 3/5, u_D), elementary operations, and Stage 2 / Stage 3 checks.
 * - 100% EXACT GMP rational (`mpq_t`) Farkas dual verification for Stage 1 (`S1_angle_lp`).
 * - Strictly separates numerical failure / NaN / Inf / zero-straddling division from
 *   mathematical contradiction: non-finite or singular operations NEVER trigger a refutation.
 * - Independently decodes `pc_hex` and derives required Lean-proved `u` bounds without trusting
 *   generator-supplied constraints.
 * - Supports both M2-v1 certificates (S1_angle_lp, S2_interval_prop, S3_rigid_3d_ia, S3_bnb_3d_ia)
 *   and M2-v2 certificate-first explicit split-tree certificates (S3_rigid_3d_ia / S3_tree_3d_ia
 *   with nested JSON `"tree":{"t":"L"|"U"|"A"|"R"|"H",...}`) verified with ZERO search,
 *   plus all proved Track B 5/6/7-gon constraints (`poly_flags` bits 0..5).
 * - Includes `--verify-5gon-lemmas` mode to independently prove P2a (`sum >= 1071/100`) and
 *   P2b (`359/100 <= th_i + th_{i+1} <= 484/100`) over all convex Tammes 5-gons in 128-bit MPFR.
 */
#include <ctype.h>
#include <gmp.h>
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define PREC 128
#define MAXN 32
#define MAXDEG 5
#define MAXF 64
#define MAXCORNERS 160
#define MAX_LP_VARS 128
#define MAX_LP_ROWS 1024

/* Track B + M7a Track E poly-flag bits (exact match to m2_geometric_refuter_v2.c) */
#define PF_P1A_CAP_UB   (1 << 0)
#define PF_P1B_REG_UB   (1 << 1)
#define PF_P2A_5GON_LB  (1 << 2)
#define PF_P2B_5GON_ADJ (1 << 3)
#define PF_P3_R3_CLOSE  (1 << 4)
#define PF_P4_CHAIN_ADJ (1 << 5)
#define PF_P5_4CHAIN_LB (1 << 6)
#define PF_P6_6GON_CERT (1 << 7)
#define PF_RATTLER_OCC  (1 << 8)

/* ---------------- 128-bit MPFR Outward-Rounded Interval ---------------- */
typedef struct {
    mpfr_t lo;
    mpfr_t hi;
} MIval;

static void miv_init(MIval *a) {
    mpfr_init2(a->lo, PREC);
    mpfr_init2(a->hi, PREC);
}

static void miv_clear(MIval *a) {
    mpfr_clear(a->lo);
    mpfr_clear(a->hi);
}

static void miv_set(MIval *dst, const MIval *src) {
    mpfr_set(dst->lo, src->lo, MPFR_RNDD);
    mpfr_set(dst->hi, src->hi, MPFR_RNDU);
}

static void miv_set_d(MIval *dst, double lo, double hi) {
    mpfr_set_d(dst->lo, lo, MPFR_RNDD);
    mpfr_set_d(dst->hi, hi, MPFR_RNDU);
}

static void miv_set_pt_d(MIval *dst, double x) {
    mpfr_set_d(dst->lo, x, MPFR_RNDD);
    mpfr_set_d(dst->hi, x, MPFR_RNDU);
}

static int miv_finite(const MIval *a) {
    return mpfr_number_p(a->lo) && mpfr_number_p(a->hi);
}

/* Returns 1 ONLY if genuinely mathematically empty (finite and lo > hi).
 * NEVER returns 1 on NaN or Inf! */
static int miv_empty(const MIval *a) {
    if (!miv_finite(a)) return 0;
    return mpfr_cmp(a->lo, a->hi) > 0;
}

static void miv_inter(MIval *out, const MIval *a, const MIval *b) {
    if (!miv_finite(a) || !miv_finite(b)) {
        mpfr_set_nan(out->lo);
        mpfr_set_nan(out->hi);
        return;
    }
    mpfr_max(out->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_min(out->hi, a->hi, b->hi, MPFR_RNDU);
}

static void miv_hull(MIval *out, const MIval *a, const MIval *b) {
    if (!miv_finite(a) || !miv_finite(b)) {
        mpfr_set_nan(out->lo);
        mpfr_set_nan(out->hi);
        return;
    }
    mpfr_min(out->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_max(out->hi, a->hi, b->hi, MPFR_RNDU);
}

static void miv_neg(MIval *out, const MIval *a) {
    mpfr_t tlo, thi;
    mpfr_init2(tlo, PREC); mpfr_init2(thi, PREC);
    mpfr_neg(tlo, a->hi, MPFR_RNDD);
    mpfr_neg(thi, a->lo, MPFR_RNDU);
    mpfr_set(out->lo, tlo, MPFR_RNDD);
    mpfr_set(out->hi, thi, MPFR_RNDU);
    mpfr_clear(tlo); mpfr_clear(thi);
}

static void miv_add(MIval *out, const MIval *a, const MIval *b) {
    mpfr_add(out->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(out->hi, a->hi, b->hi, MPFR_RNDU);
}

static void miv_sub(MIval *out, const MIval *a, const MIval *b) {
    mpfr_t tlo, thi;
    mpfr_init2(tlo, PREC);
    mpfr_init2(thi, PREC);
    mpfr_sub(tlo, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(thi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(out->lo, tlo, MPFR_RNDD);
    mpfr_set(out->hi, thi, MPFR_RNDU);
    mpfr_clear(tlo);
    mpfr_clear(thi);
}

static void miv_mul(MIval *out, const MIval *a, const MIval *b) {
    mpfr_t p[4], mn, mx;
    mpfr_init2(mn, PREC);
    mpfr_init2(mx, PREC);
    for (int i = 0; i < 4; ++i) mpfr_init2(p[i], PREC);
    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDD);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDD);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDD);
    mpfr_set(mn, p[0], MPFR_RNDD);
    for (int i = 1; i < 4; ++i) mpfr_min(mn, mn, p[i], MPFR_RNDD);

    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDU);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDU);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDU);
    mpfr_set(mx, p[0], MPFR_RNDU);
    for (int i = 1; i < 4; ++i) mpfr_max(mx, mx, p[i], MPFR_RNDU);

    mpfr_set(out->lo, mn, MPFR_RNDD);
    mpfr_set(out->hi, mx, MPFR_RNDU);
    for (int i = 0; i < 4; ++i) mpfr_clear(p[i]);
    mpfr_clear(mn);
    mpfr_clear(mx);
}

static void miv_sqr(MIval *out, const MIval *a) {
    mpfr_t tlo, thi;
    mpfr_init2(tlo, PREC);
    mpfr_init2(thi, PREC);
    if (mpfr_sgn(a->lo) >= 0) {
        mpfr_mul(tlo, a->lo, a->lo, MPFR_RNDD);
        mpfr_mul(thi, a->hi, a->hi, MPFR_RNDU);
    } else if (mpfr_sgn(a->hi) <= 0) {
        mpfr_mul(tlo, a->hi, a->hi, MPFR_RNDD);
        mpfr_mul(thi, a->lo, a->lo, MPFR_RNDU);
    } else {
        mpfr_t al, ah, m;
        mpfr_init2(al, PREC); mpfr_init2(ah, PREC); mpfr_init2(m, PREC);
        mpfr_abs(al, a->lo, MPFR_RNDU);
        mpfr_abs(ah, a->hi, MPFR_RNDU);
        mpfr_max(m, al, ah, MPFR_RNDU);
        mpfr_set_ui(tlo, 0, MPFR_RNDD);
        mpfr_mul(thi, m, m, MPFR_RNDU);
        mpfr_clear(al); mpfr_clear(ah); mpfr_clear(m);
    }
    mpfr_set(out->lo, tlo, MPFR_RNDD);
    mpfr_set(out->hi, thi, MPFR_RNDU);
    mpfr_clear(tlo);
    mpfr_clear(thi);
}

/* Returns 1 on valid finite division, 0 if denominator straddles 0 or non-finite (INCONCLUSIVE, never contradiction) */
static int miv_div(MIval *out, const MIval *a, const MIval *b) {
    if (!miv_finite(a) || !miv_finite(b)) return 0;
    if (mpfr_sgn(b->lo) <= 0 && mpfr_sgn(b->hi) >= 0) return 0;
    MIval inv;
    miv_init(&inv);
    mpfr_ui_div(inv.lo, 1, b->hi, MPFR_RNDD);
    mpfr_ui_div(inv.hi, 1, b->lo, MPFR_RNDU);
    miv_mul(out, a, &inv);
    miv_clear(&inv);
    return miv_finite(out);
}

/* Returns: 1 = ok, -1 = genuine mathematical contradiction (a.hi < 0), 0 = non-finite inconclusive */
static int miv_sqrt(MIval *out, const MIval *a) {
    if (!miv_finite(a)) return 0;
    if (mpfr_sgn(a->hi) < 0) return -1;
    if (mpfr_sgn(a->lo) <= 0) mpfr_set_ui(out->lo, 0, MPFR_RNDD);
    else mpfr_sqrt(out->lo, a->lo, MPFR_RNDD);
    mpfr_sqrt(out->hi, a->hi, MPFR_RNDU);
    return miv_finite(out) ? 1 : 0;
}

/* Returns: 1 = ok, -1 = genuine mathematical contradiction (a entirely outside [-1, 1]), 0 = non-finite */
static int miv_acos(MIval *out, const MIval *a) {
    if (!miv_finite(a)) return 0;
    if (mpfr_cmp_si(a->hi, -1) < 0 || mpfr_cmp_si(a->lo, 1) > 0) return -1;
    mpfr_t clo, chi, one, neg_one;
    mpfr_init2(clo, PREC); mpfr_init2(chi, PREC);
    mpfr_init2(one, PREC); mpfr_init2(neg_one, PREC);
    mpfr_set_si(one, 1, MPFR_RNDN);
    mpfr_set_si(neg_one, -1, MPFR_RNDN);
    mpfr_max(clo, a->lo, neg_one, MPFR_RNDD);
    mpfr_min(chi, a->hi, one, MPFR_RNDU);
    mpfr_acos(out->lo, chi, MPFR_RNDD);
    mpfr_acos(out->hi, clo, MPFR_RNDU);
    if (mpfr_sgn(out->lo) < 0) mpfr_set_ui(out->lo, 0, MPFR_RNDD);
    mpfr_clear(clo); mpfr_clear(chi); mpfr_clear(one); mpfr_clear(neg_one);
    return miv_finite(out) ? 1 : 0;
}

static int miv_asin(MIval *out, const MIval *a) {
    if (!miv_finite(a)) return 0;
    if (mpfr_cmp_si(a->hi, -1) < 0 || mpfr_cmp_si(a->lo, 1) > 0) return -1;
    mpfr_t clo, chi, one, neg_one;
    mpfr_init2(clo, PREC); mpfr_init2(chi, PREC);
    mpfr_init2(one, PREC); mpfr_init2(neg_one, PREC);
    mpfr_set_si(one, 1, MPFR_RNDN);
    mpfr_set_si(neg_one, -1, MPFR_RNDN);
    mpfr_max(clo, a->lo, neg_one, MPFR_RNDD);
    mpfr_min(chi, a->hi, one, MPFR_RNDU);
    mpfr_asin(out->lo, clo, MPFR_RNDD);
    mpfr_asin(out->hi, chi, MPFR_RNDU);
    mpfr_clear(clo); mpfr_clear(chi); mpfr_clear(one); mpfr_clear(neg_one);
    return miv_finite(out) ? 1 : 0;
}

/* Rigorous constants: pi, 2*pi, 3/5, cos(2*pi/7), u_D, and exact rational 5-gon / P5 / 6-gon bounds */
static MIval G_PI, G_TWO_PI, G_U_MIN_F6, G_U_MIN_F7, G_U_MAX_D;
static MIval G_5GON_SUM_LB, G_5GON_ADJ_LB, G_5GON_ADJ_UB;
static mpq_t Q_5GON_SUM_LB, Q_5GON_ADJ_LB, Q_5GON_ADJ_UB;
static MIval G_P5_CHAIN_LB, G_6GON_SUM_LB, G_6GON_ADJ_LB, G_6GON_ADJ_UB, G_6GON_TRI_LB, G_6GON_TRI_UB, G_6GON_ALT_LB;
static mpq_t Q_P5_CHAIN_LB, Q_6GON_SUM_LB, Q_6GON_ADJ_LB, Q_6GON_ADJ_UB, Q_6GON_TRI_LB, Q_6GON_TRI_UB, Q_6GON_ALT_LB;

static void init_global_constants(void) {
    miv_init(&G_PI);
    mpfr_const_pi(G_PI.lo, MPFR_RNDD);
    mpfr_const_pi(G_PI.hi, MPFR_RNDU);

    miv_init(&G_TWO_PI);
    mpfr_mul_ui(G_TWO_PI.lo, G_PI.lo, 2, MPFR_RNDD);
    mpfr_mul_ui(G_TWO_PI.hi, G_PI.hi, 2, MPFR_RNDU);

    mpq_t q;
    mpq_init(q);

    /* 3/5 exact */
    miv_init(&G_U_MIN_F6);
    mpq_set_ui(q, 3, 5);
    mpfr_set_q(G_U_MIN_F6.lo, q, MPFR_RNDD);
    mpfr_set_q(G_U_MIN_F6.hi, q, MPFR_RNDU);

    /* cos(2*pi/7) strictly enclosed */
    miv_init(&G_U_MIN_F7);
    MIval ang;
    miv_init(&ang);
    mpfr_div_ui(ang.lo, G_TWO_PI.lo, 7, MPFR_RNDD);
    mpfr_div_ui(ang.hi, G_TWO_PI.hi, 7, MPFR_RNDU);
    mpfr_cos(G_U_MIN_F7.lo, ang.hi, MPFR_RNDD);
    mpfr_cos(G_U_MIN_F7.hi, ang.lo, MPFR_RNDU);
    miv_clear(&ang);

    /* u_D <= 628094415071 / 10^12 (Root.lean) */
    miv_init(&G_U_MAX_D);
    mpq_set_ui(q, 628094415071ULL, 1000000000000ULL);
    mpfr_set_q(G_U_MAX_D.lo, q, MPFR_RNDD);
    mpfr_set_q(G_U_MAX_D.hi, q, MPFR_RNDU);

    /* Exact rational 5-gon constants (proved by --verify-5gon-lemmas in 128-bit MPFR) */
    mpq_init(Q_5GON_SUM_LB); mpq_set_ui(Q_5GON_SUM_LB, 1071, 100);
    mpq_init(Q_5GON_ADJ_LB); mpq_set_ui(Q_5GON_ADJ_LB, 359, 100);
    mpq_init(Q_5GON_ADJ_UB); mpq_set_ui(Q_5GON_ADJ_UB, 484, 100);

    miv_init(&G_5GON_SUM_LB);
    mpfr_set_q(G_5GON_SUM_LB.lo, Q_5GON_SUM_LB, MPFR_RNDD);
    mpfr_set_q(G_5GON_SUM_LB.hi, Q_5GON_SUM_LB, MPFR_RNDU);

    miv_init(&G_5GON_ADJ_LB);
    mpfr_set_q(G_5GON_ADJ_LB.lo, Q_5GON_ADJ_LB, MPFR_RNDD);
    mpfr_set_q(G_5GON_ADJ_LB.hi, Q_5GON_ADJ_LB, MPFR_RNDU);

    miv_init(&G_5GON_ADJ_UB);
    mpfr_set_q(G_5GON_ADJ_UB.lo, Q_5GON_ADJ_UB, MPFR_RNDD);
    mpfr_set_q(G_5GON_ADJ_UB.hi, Q_5GON_ADJ_UB, MPFR_RNDU);

    /* M7a Track E exact rational P5 (4-chain, L>=5) and P6 (closed 6-gon) constants */
    mpq_init(Q_P5_CHAIN_LB); mpq_set_ui(Q_P5_CHAIN_LB, 587, 100);
    mpq_init(Q_6GON_SUM_LB); mpq_set_ui(Q_6GON_SUM_LB, 1420, 100);
    mpq_init(Q_6GON_ADJ_LB); mpq_set_ui(Q_6GON_ADJ_LB, 395, 100);
    mpq_init(Q_6GON_ADJ_UB); mpq_set_ui(Q_6GON_ADJ_UB, 605, 100);
    mpq_init(Q_6GON_TRI_LB); mpq_set_ui(Q_6GON_TRI_LB, 680, 100);
    mpq_init(Q_6GON_TRI_UB); mpq_set_ui(Q_6GON_TRI_UB, 830, 100);
    mpq_init(Q_6GON_ALT_LB); mpq_set_ui(Q_6GON_ALT_LB, 550, 100);

    miv_init(&G_P5_CHAIN_LB); mpfr_set_q(G_P5_CHAIN_LB.lo, Q_P5_CHAIN_LB, MPFR_RNDD); mpfr_set_q(G_P5_CHAIN_LB.hi, Q_P5_CHAIN_LB, MPFR_RNDU);
    miv_init(&G_6GON_SUM_LB); mpfr_set_q(G_6GON_SUM_LB.lo, Q_6GON_SUM_LB, MPFR_RNDD); mpfr_set_q(G_6GON_SUM_LB.hi, Q_6GON_SUM_LB, MPFR_RNDU);
    miv_init(&G_6GON_ADJ_LB); mpfr_set_q(G_6GON_ADJ_LB.lo, Q_6GON_ADJ_LB, MPFR_RNDD); mpfr_set_q(G_6GON_ADJ_LB.hi, Q_6GON_ADJ_LB, MPFR_RNDU);
    miv_init(&G_6GON_ADJ_UB); mpfr_set_q(G_6GON_ADJ_UB.lo, Q_6GON_ADJ_UB, MPFR_RNDD); mpfr_set_q(G_6GON_ADJ_UB.hi, Q_6GON_ADJ_UB, MPFR_RNDU);
    miv_init(&G_6GON_TRI_LB); mpfr_set_q(G_6GON_TRI_LB.lo, Q_6GON_TRI_LB, MPFR_RNDD); mpfr_set_q(G_6GON_TRI_LB.hi, Q_6GON_TRI_LB, MPFR_RNDU);
    miv_init(&G_6GON_TRI_UB); mpfr_set_q(G_6GON_TRI_UB.lo, Q_6GON_TRI_UB, MPFR_RNDD); mpfr_set_q(G_6GON_TRI_UB.hi, Q_6GON_TRI_UB, MPFR_RNDU);
    miv_init(&G_6GON_ALT_LB); mpfr_set_q(G_6GON_ALT_LB.lo, Q_6GON_ALT_LB, MPFR_RNDD); mpfr_set_q(G_6GON_ALT_LB.hi, Q_6GON_ALT_LB, MPFR_RNDU);

    mpq_clear(q);
}

/* cos on [0, pi]; returns -1 if th strictly outside [0, pi], 1 if ok, 0 if non-finite */
static int miv_cos_0_pi(MIval *out, const MIval *th) {
    if (!miv_finite(th)) return 0;
    if (mpfr_sgn(th->hi) < 0 || mpfr_cmp(th->lo, G_PI.hi) > 0) return -1;
    mpfr_t a, b, zero;
    mpfr_init2(a, PREC); mpfr_init2(b, PREC); mpfr_init2(zero, PREC);
    mpfr_set_ui(zero, 0, MPFR_RNDN);
    mpfr_max(a, th->lo, zero, MPFR_RNDD);
    mpfr_min(b, th->hi, G_PI.hi, MPFR_RNDU);
    mpfr_cos(out->lo, b, MPFR_RNDD);
    mpfr_cos(out->hi, a, MPFR_RNDU);
    mpfr_clear(a); mpfr_clear(b); mpfr_clear(zero);
    return miv_finite(out) ? 1 : 0;
}

/* cos on [0, 2*pi]; returns -1 if th strictly outside [0, 2*pi], 1 if ok, 0 if non-finite */
static int miv_cos_0_2pi(MIval *out, const MIval *th) {
    if (!miv_finite(th)) return 0;
    if (mpfr_sgn(th->hi) < 0 || mpfr_cmp(th->lo, G_TWO_PI.hi) > 0) return -1;
    mpfr_t a, b, zero, ca_lo, cb_lo, ca_hi, cb_hi;
    mpfr_init2(a, PREC); mpfr_init2(b, PREC); mpfr_init2(zero, PREC);
    mpfr_init2(ca_lo, PREC); mpfr_init2(cb_lo, PREC);
    mpfr_init2(ca_hi, PREC); mpfr_init2(cb_hi, PREC);
    mpfr_set_ui(zero, 0, MPFR_RNDN);
    mpfr_max(a, th->lo, zero, MPFR_RNDD);
    mpfr_min(b, th->hi, G_TWO_PI.hi, MPFR_RNDU);
    if (mpfr_cmp(a, G_PI.hi) <= 0 && mpfr_cmp(b, G_PI.lo) >= 0) {
        mpfr_set_si(out->lo, -1, MPFR_RNDD);
    } else {
        mpfr_cos(ca_lo, a, MPFR_RNDD);
        mpfr_cos(cb_lo, b, MPFR_RNDD);
        mpfr_min(out->lo, ca_lo, cb_lo, MPFR_RNDD);
    }
    if (mpfr_sgn(a) <= 0 || mpfr_cmp(b, G_TWO_PI.lo) >= 0) {
        mpfr_set_si(out->hi, 1, MPFR_RNDU);
    } else {
        mpfr_cos(ca_hi, a, MPFR_RNDU);
        mpfr_cos(cb_hi, b, MPFR_RNDU);
        mpfr_max(out->hi, ca_hi, cb_hi, MPFR_RNDU);
    }
    mpfr_clear(a); mpfr_clear(b); mpfr_clear(zero);
    mpfr_clear(ca_lo); mpfr_clear(cb_lo); mpfr_clear(ca_hi); mpfr_clear(cb_hi);
    return miv_finite(out) ? 1 : 0;
}

/* sin on [0, pi] */
static int miv_sin_0_pi(MIval *out, const MIval *th) {
    if (!miv_finite(th)) return 0;
    if (mpfr_sgn(th->hi) < 0 || mpfr_cmp(th->lo, G_PI.hi) > 0) return -1;
    mpfr_t a, b, zero, half_pi_lo, half_pi_hi, sa_d, sb_d, sa_u, sb_u;
    mpfr_init2(a, PREC); mpfr_init2(b, PREC); mpfr_init2(zero, PREC);
    mpfr_init2(half_pi_lo, PREC); mpfr_init2(half_pi_hi, PREC);
    mpfr_init2(sa_d, PREC); mpfr_init2(sb_d, PREC);
    mpfr_init2(sa_u, PREC); mpfr_init2(sb_u, PREC);
    mpfr_set_ui(zero, 0, MPFR_RNDN);
    mpfr_div_ui(half_pi_lo, G_PI.lo, 2, MPFR_RNDD);
    mpfr_div_ui(half_pi_hi, G_PI.hi, 2, MPFR_RNDU);
    mpfr_max(a, th->lo, zero, MPFR_RNDD);
    mpfr_min(b, th->hi, G_PI.hi, MPFR_RNDU);

    mpfr_sin(sa_d, a, MPFR_RNDD);
    mpfr_sin(sb_d, b, MPFR_RNDD);
    mpfr_min(out->lo, sa_d, sb_d, MPFR_RNDD);
    if (mpfr_sgn(out->lo) < 0) mpfr_set_ui(out->lo, 0, MPFR_RNDD);

    if (mpfr_cmp(a, half_pi_hi) <= 0 && mpfr_cmp(b, half_pi_lo) >= 0) {
        mpfr_set_ui(out->hi, 1, MPFR_RNDU);
    } else {
        mpfr_sin(sa_u, a, MPFR_RNDU);
        mpfr_sin(sb_u, b, MPFR_RNDU);
        mpfr_max(out->hi, sa_u, sb_u, MPFR_RNDU);
        if (mpfr_cmp_ui(out->hi, 1) > 0) mpfr_set_ui(out->hi, 1, MPFR_RNDU);
    }
    mpfr_clear(a); mpfr_clear(b); mpfr_clear(zero);
    mpfr_clear(half_pi_lo); mpfr_clear(half_pi_hi);
    mpfr_clear(sa_d); mpfr_clear(sb_d); mpfr_clear(sa_u); mpfr_clear(sb_u);
    return miv_finite(out) ? 1 : 0;
}

static void miv_alpha(MIval *out, const MIval *u) {
    MIval one, den, ratio;
    miv_init(&one); miv_init(&den); miv_init(&ratio);
    miv_set_pt_d(&one, 1.0);
    miv_add(&den, &one, u);
    miv_div(&ratio, u, &den);
    miv_acos(out, &ratio);
    miv_clear(&one); miv_clear(&den); miv_clear(&ratio);
}

static void miv_theta_sq(MIval *out, const MIval *u) {
    MIval one, num, den, ratio;
    miv_init(&one); miv_init(&num); miv_init(&den); miv_init(&ratio);
    miv_set_pt_d(&one, 1.0);
    miv_sub(&num, u, &one);
    miv_add(&den, &one, u);
    miv_div(&ratio, &num, &den);
    miv_acos(out, &ratio);
    miv_clear(&one); miv_clear(&num); miv_clear(&den); miv_clear(&ratio);
}

/* Track B P1a (MPFR): Spherical cap isoperimetric angle-sum upper bound for L-gon at u_iv */
static void miv_cap_sum_ub(mpfr_t ub_out, int L, const MIval *u_iv) {
    mpfr_mul_ui(ub_out, G_PI.hi, (unsigned long)L, MPFR_RNDU); /* fallback L*pi */
    if (L != 5 && L != 6) return;
    MIval t_iv, one, p_iv, ratio, r2, omr2, sq, one_m_sq, cap_area;
    miv_init(&t_iv); miv_init(&one); miv_init(&p_iv); miv_init(&ratio);
    miv_init(&r2); miv_init(&omr2); miv_init(&sq); miv_init(&one_m_sq); miv_init(&cap_area);
    miv_set_pt_d(&one, 1.0);
    if (miv_acos(&t_iv, u_iv) == 1) {
        mpfr_mul_ui(p_iv.lo, t_iv.lo, (unsigned long)L, MPFR_RNDD);
        mpfr_mul_ui(p_iv.hi, t_iv.hi, (unsigned long)L, MPFR_RNDU);
        if (mpfr_cmp(p_iv.hi, G_TWO_PI.lo) < 0 && miv_div(&ratio, &p_iv, &G_TWO_PI)) {
            miv_sqr(&r2, &ratio);
            miv_sub(&omr2, &one, &r2);
            if (miv_sqrt(&sq, &omr2) == 1) {
                miv_sub(&one_m_sq, &one, &sq);
                miv_mul(&cap_area, &G_TWO_PI, &one_m_sq);
                mpfr_t base_hi;
                mpfr_init2(base_hi, PREC);
                mpfr_mul_ui(base_hi, G_PI.hi, (unsigned long)(L - 2), MPFR_RNDU);
                mpfr_add(ub_out, base_hi, cap_area.hi, MPFR_RNDU);
                mpfr_clear(base_hi);
            }
        }
    }
    miv_clear(&t_iv); miv_clear(&one); miv_clear(&p_iv); miv_clear(&ratio);
    miv_clear(&r2); miv_clear(&omr2); miv_clear(&sq); miv_clear(&one_m_sq); miv_clear(&cap_area);
}

/* Track B P1b (MPFR): Regular spherical L-gon isoperimetric angle-sum upper bound at u_iv */
static void miv_reg_poly_sum_ub(mpfr_t ub_out, int L, const MIval *u_iv) {
    mpfr_mul_ui(ub_out, G_PI.hi, (unsigned long)L, MPFR_RNDU); /* fallback L*pi */
    if (L < 5 || L > 7) return;
    MIval t_iv, half_t, cos_ht, pi_L, cos_piL, ratio, ang;
    miv_init(&t_iv); miv_init(&half_t); miv_init(&cos_ht);
    miv_init(&pi_L); miv_init(&cos_piL); miv_init(&ratio); miv_init(&ang);
    if (miv_acos(&t_iv, u_iv) == 1) {
        mpfr_div_ui(half_t.lo, t_iv.lo, 2, MPFR_RNDD);
        mpfr_div_ui(half_t.hi, t_iv.hi, 2, MPFR_RNDU);
        mpfr_div_ui(pi_L.lo, G_PI.lo, (unsigned long)L, MPFR_RNDD);
        mpfr_div_ui(pi_L.hi, G_PI.hi, (unsigned long)L, MPFR_RNDU);
        if (miv_cos_0_pi(&cos_ht, &half_t) == 1 && miv_cos_0_pi(&cos_piL, &pi_L) == 1) {
            if (miv_div(&ratio, &cos_piL, &cos_ht) && mpfr_cmp_ui(ratio.hi, 1) < 0) {
                if (miv_asin(&ang, &ratio) == 1) {
                    mpfr_mul_ui(ub_out, ang.hi, (unsigned long)(2 * L), MPFR_RNDU);
                }
            }
        }
    }
    miv_clear(&t_iv); miv_clear(&half_t); miv_clear(&cos_ht);
    miv_clear(&pi_L); miv_clear(&cos_piL); miv_clear(&ratio); miv_clear(&ang);
}

/* Track D (MPFR): Disjoint-cap angle-sum lower bound for an L-gon forced to contain >= r_min rattlers:
 *   S >= ((L - 2 + 2*r_min)*pi) / sqrt((1 + u_hi)/2) - 2*pi*r_min. */
static void miv_rattler_face_sum_lb(mpfr_t lb_out, int L, int r_min, const MIval *u_iv) {
    mpfr_set_ui(lb_out, 0, MPFR_RNDD);
    if (r_min <= 0 || !miv_finite(u_iv)) return;
    mpfr_t one_p_u, half_1pu, cos_ht_hi, num_lo, q_lo, sub_hi;
    mpfr_init2(one_p_u, PREC); mpfr_init2(half_1pu, PREC); mpfr_init2(cos_ht_hi, PREC);
    mpfr_init2(num_lo, PREC); mpfr_init2(q_lo, PREC); mpfr_init2(sub_hi, PREC);
    mpfr_add_ui(one_p_u, u_iv->hi, 1, MPFR_RNDU);
    mpfr_div_ui(half_1pu, one_p_u, 2, MPFR_RNDU);
    mpfr_sqrt(cos_ht_hi, half_1pu, MPFR_RNDU);
    if (mpfr_sgn(cos_ht_hi) > 0) {
        mpfr_mul_ui(num_lo, G_PI.lo, (unsigned long)(L - 2 + 2 * r_min), MPFR_RNDD);
        mpfr_div(q_lo, num_lo, cos_ht_hi, MPFR_RNDD);
        mpfr_mul_ui(sub_hi, G_PI.hi, (unsigned long)(2 * r_min), MPFR_RNDU);
        mpfr_sub(lb_out, q_lo, sub_hi, MPFR_RNDD);
        if (mpfr_sgn(lb_out) < 0) mpfr_set_ui(lb_out, 0, MPFR_RNDD);
    }
    mpfr_clear(one_p_u); mpfr_clear(half_1pu); mpfr_clear(cos_ht_hi);
    mpfr_clear(num_lo); mpfr_clear(q_lo); mpfr_clear(sub_hi);
}

/* Exact spherical rhombus coupling (M6 A3(a)): (1+c1)(1+c2) = 4u^2.
 * Returns: 1 = ok, -1 = genuine mathematical contradiction, 0 = inconclusive */
static int miv_rhombus_partner(MIval *th2_out, const MIval *u, const MIval *th1) {
    MIval one, four, u2, one_m_u2, cth1, c1, denom, four_u2, one_p_c2, c2, num, cth2;
    miv_init(&one); miv_init(&four); miv_init(&u2); miv_init(&one_m_u2);
    miv_init(&cth1); miv_init(&c1); miv_init(&denom); miv_init(&four_u2);
    miv_init(&one_p_c2); miv_init(&c2); miv_init(&num); miv_init(&cth2);
    miv_set_pt_d(&one, 1.0);
    miv_set_pt_d(&four, 4.0);

    int rc = miv_cos_0_pi(&cth1, th1);
    if (rc != 1) goto cleanup;

    miv_sqr(&u2, u);
    miv_sub(&one_m_u2, &one, &u2);
    miv_mul(&c1, &one_m_u2, &cth1);
    miv_add(&c1, &u2, &c1);
    miv_add(&denom, &one, &c1);
    miv_mul(&four_u2, &four, &u2);
    if (!miv_div(&one_p_c2, &four_u2, &denom)) { rc = 0; goto cleanup; }
    miv_sub(&c2, &one_p_c2, &one);
    miv_sub(&num, &c2, &u2);
    if (!miv_div(&cth2, &num, &one_m_u2)) { rc = 0; goto cleanup; }
    rc = miv_acos(th2_out, &cth2);

cleanup:
    miv_clear(&one); miv_clear(&four); miv_clear(&u2); miv_clear(&one_m_u2);
    miv_clear(&cth1); miv_clear(&c1); miv_clear(&denom); miv_clear(&four_u2);
    miv_clear(&one_p_c2); miv_clear(&c2); miv_clear(&num); miv_clear(&cth2);
    return rc;
}

typedef struct {
    MIval x, y, z;
} MVec3;

static void mvec_init(MVec3 *v) { miv_init(&v->x); miv_init(&v->y); miv_init(&v->z); }
static void mvec_clear(MVec3 *v) { miv_clear(&v->x); miv_clear(&v->y); miv_clear(&v->z); }
static void mvec_set(MVec3 *d, const MVec3 *s) { miv_set(&d->x, &s->x); miv_set(&d->y, &s->y); miv_set(&d->z, &s->z); }

static void mvec_add(MVec3 *o, const MVec3 *a, const MVec3 *b) {
    miv_add(&o->x, &a->x, &b->x); miv_add(&o->y, &a->y, &b->y); miv_add(&o->z, &a->z, &b->z);
}
static void mvec_sub(MVec3 *o, const MVec3 *a, const MVec3 *b) {
    miv_sub(&o->x, &a->x, &b->x); miv_sub(&o->y, &a->y, &b->y); miv_sub(&o->z, &a->z, &b->z);
}
static void mvec_scale(MVec3 *o, const MIval *s, const MVec3 *a) {
    miv_mul(&o->x, s, &a->x); miv_mul(&o->y, s, &a->y); miv_mul(&o->z, s, &a->z);
}
static void mvec_dot(MIval *o, const MVec3 *a, const MVec3 *b) {
    MIval t1, t2, t3, t12;
    miv_init(&t1); miv_init(&t2); miv_init(&t3); miv_init(&t12);
    miv_mul(&t1, &a->x, &b->x);
    miv_mul(&t2, &a->y, &b->y);
    miv_mul(&t3, &a->z, &b->z);
    miv_add(&t12, &t1, &t2);
    miv_add(o, &t12, &t3);
    miv_clear(&t1); miv_clear(&t2); miv_clear(&t3); miv_clear(&t12);
}
static void mvec_cross(MVec3 *o, const MVec3 *a, const MVec3 *b) {
    MIval p1, p2, rx, ry, rz;
    miv_init(&p1); miv_init(&p2); miv_init(&rx); miv_init(&ry); miv_init(&rz);
    miv_mul(&p1, &a->y, &b->z); miv_mul(&p2, &a->z, &b->y); miv_sub(&rx, &p1, &p2);
    miv_mul(&p1, &a->z, &b->x); miv_mul(&p2, &a->x, &b->z); miv_sub(&ry, &p1, &p2);
    miv_mul(&p1, &a->x, &b->y); miv_mul(&p2, &a->y, &b->x); miv_sub(&rz, &p1, &p2);
    miv_set(&o->x, &rx); miv_set(&o->y, &ry); miv_set(&o->z, &rz);
    miv_clear(&p1); miv_clear(&p2); miv_clear(&rx); miv_clear(&ry); miv_clear(&rz);
}
static void mvec_norm2(MIval *o, const MVec3 *a) {
    MIval sx, sy, sz, sxy;
    miv_init(&sx); miv_init(&sy); miv_init(&sz); miv_init(&sxy);
    miv_sqr(&sx, &a->x); miv_sqr(&sy, &a->y); miv_sqr(&sz, &a->z);
    miv_add(&sxy, &sx, &sy); miv_add(o, &sxy, &sz);
    miv_clear(&sx); miv_clear(&sy); miv_clear(&sz); miv_clear(&sxy);
}

/* Convert MPFR exact dyadic float to exact GMP rational mpq_t */
static void mpfr_to_mpq_exact(mpq_t q, const mpfr_t x) {
    if (mpfr_zero_p(x)) {
        mpq_set_ui(q, 0, 1);
        return;
    }
    mpz_t mant;
    mpz_init(mant);
    mpfr_exp_t exp = mpfr_get_z_2exp(mant, x);
    if (exp >= 0) {
        mpz_mul_2exp(mant, mant, (mp_bitcnt_t)exp);
        mpq_set_z(q, mant);
    } else {
        mpz_set(mpq_numref(q), mant);
        mpz_set_ui(mpq_denref(q), 1);
        mpz_mul_2exp(mpq_denref(q), mpq_denref(q), (mp_bitcnt_t)(-exp));
        mpq_canonicalize(q);
    }
    mpz_clear(mant);
}

/* ---------------- Independent 128-bit MPFR Proof of 5-gon Lemmas (P2a & P2b) ----------------
 * Proves that for EVERY strictly convex equilateral spherical 5-gon with edge cosine
 *   u in [3/5, 628094415071/10^12]
 * and all 5 interior angles in [alpha(u), pi]:
 *   (P2a) sum_{i=0}^4 theta_i >= 1071/100  (10.71)
 *   (P2b) 359/100 <= theta_i + theta_{(i+1)%5} <= 484/100  for all i = 0..4
 *
 * Smooth C^infty parameterization by (u, th1, th4) in [3/5, u_D] x [alpha(u), pi]^2
 * (triangulated from v0 with isosceles triangles (v0,v1,v2) and (v0,v4,v3) of apex angles th1, th4).
 * This completely eliminates the acos(-1) square-root singularity at th1=pi or th4=pi:
 *   c(u, th) = cos(th) + u^2*(1 - cos(th))  (increasing in u, decreasing in th)
 *   b(u, th) = atan(cos(th/2)/(u*sin(th/2))) (decreasing in u, decreasing in th; b(u,pi)=0)
 */
typedef struct {
    MIval u, t1, t4;
} FiveGonBox;

static void eval_diag_cos_mono(MIval *c_out, const MIval *u, const MIval *th) {
    /* c(u, th) = cos(th) + u^2*(1 - cos(th)), increasing in u >= 0, decreasing in th in [0, pi]. */
    MIval one, pu, pth, cth, omc, u2, prod, r;
    miv_init(&one); miv_init(&pu); miv_init(&pth); miv_init(&cth);
    miv_init(&omc); miv_init(&u2); miv_init(&prod); miv_init(&r);
    miv_set_pt_d(&one, 1.0);

    /* Min c at (u.lo, th.hi) */
    mpfr_set(pu.lo, u->lo, MPFR_RNDD); mpfr_set(pu.hi, u->lo, MPFR_RNDU);
    mpfr_set(pth.lo, th->hi, MPFR_RNDD); mpfr_set(pth.hi, th->hi, MPFR_RNDU);
    miv_cos_0_pi(&cth, &pth);
    miv_sub(&omc, &one, &cth);
    miv_sqr(&u2, &pu);
    miv_mul(&prod, &u2, &omc);
    miv_add(&r, &cth, &prod);
    mpfr_set(c_out->lo, r.lo, MPFR_RNDD);

    /* Max c at (u.hi, th.lo) */
    mpfr_set(pu.lo, u->hi, MPFR_RNDD); mpfr_set(pu.hi, u->hi, MPFR_RNDU);
    mpfr_set(pth.lo, th->lo, MPFR_RNDD); mpfr_set(pth.hi, th->lo, MPFR_RNDU);
    miv_cos_0_pi(&cth, &pth);
    miv_sub(&omc, &one, &cth);
    miv_sqr(&u2, &pu);
    miv_mul(&prod, &u2, &omc);
    miv_add(&r, &cth, &prod);
    mpfr_set(c_out->hi, r.hi, MPFR_RNDU);

    miv_clear(&one); miv_clear(&pu); miv_clear(&pth); miv_clear(&cth);
    miv_clear(&omc); miv_clear(&u2); miv_clear(&prod); miv_clear(&r);
}

static void eval_base_angle_mono(MIval *b_out, const MIval *u, const MIval *th) {
    /* b(u, th) = atan(cos(th/2) / (u * sin(th/2))), decreasing in u > 0 and decreasing in th in (0, pi]. */
    mpfr_t half, cs, sn, den, rat;
    mpfr_init2(half, PREC); mpfr_init2(cs, PREC); mpfr_init2(sn, PREC);
    mpfr_init2(den, PREC); mpfr_init2(rat, PREC);

    /* Min b at (u.hi, th.hi) */
    if (mpfr_cmp(th->hi, G_PI.lo) >= 0) {
        mpfr_set_ui(b_out->lo, 0, MPFR_RNDD);
    } else {
        mpfr_div_ui(half, th->hi, 2, MPFR_RNDU);
        mpfr_cos(cs, half, MPFR_RNDD);
        mpfr_sin(sn, half, MPFR_RNDU);
        if (mpfr_sgn(cs) <= 0) {
            mpfr_set_ui(b_out->lo, 0, MPFR_RNDD);
        } else {
            mpfr_mul(den, u->hi, sn, MPFR_RNDU);
            mpfr_div(rat, cs, den, MPFR_RNDD);
            mpfr_atan(b_out->lo, rat, MPFR_RNDD);
        }
    }

    /* Max b at (u.lo, th.lo) */
    mpfr_div_ui(half, th->lo, 2, MPFR_RNDD);
    mpfr_cos(cs, half, MPFR_RNDU);
    mpfr_sin(sn, half, MPFR_RNDD);
    mpfr_mul(den, u->lo, sn, MPFR_RNDD);
    mpfr_div(rat, cs, den, MPFR_RNDU);
    mpfr_atan(b_out->hi, rat, MPFR_RNDU);

    mpfr_clear(half); mpfr_clear(cs); mpfr_clear(sn); mpfr_clear(den); mpfr_clear(rat);
}

static int eval_5gon_box(const FiveGonBox *b, mpfr_t min_sum_seen, mpfr_t min_adj_seen, mpfr_t max_adj_seen) {
    /* Returns: 1 = box pruned (infeasible), 2 = box certified (P2a & P2b hold), 0 = needs split */
    MIval a_iv;
    miv_init(&a_iv);
    miv_alpha(&a_iv, &b->u);
    if (mpfr_cmp(b->t1.hi, a_iv.lo) < 0 || mpfr_cmp(b->t4.hi, a_iv.lo) < 0) {
        miv_clear(&a_iv);
        return 1;
    }

    int res = 0;
    MIval one, u2, om_u2, sq_omu2, c1, c2, b1, b2, c1_2, c2_2, c1c2, om_c1_2, om_c2_2, sq_c1, sq_c2;
    miv_init(&one); miv_init(&u2); miv_init(&om_u2); miv_init(&sq_omu2);
    miv_init(&c1); miv_init(&c2); miv_init(&b1); miv_init(&b2);
    miv_init(&c1_2); miv_init(&c2_2); miv_init(&c1c2);
    miv_init(&om_c1_2); miv_init(&om_c2_2); miv_init(&sq_c1); miv_init(&sq_c2);
    miv_set_pt_d(&one, 1.0);

    eval_diag_cos_mono(&c1, &b->u, &b->t1);
    eval_diag_cos_mono(&c2, &b->u, &b->t4);
    eval_base_angle_mono(&b1, &b->u, &b->t1);
    eval_base_angle_mono(&b2, &b->u, &b->t4);

    miv_sqr(&u2, &b->u); miv_sub(&om_u2, &one, &u2);
    miv_sqr(&c1_2, &c1); miv_sub(&om_c1_2, &one, &c1_2);
    miv_sqr(&c2_2, &c2); miv_sub(&om_c2_2, &one, &c2_2);
    miv_mul(&c1c2, &c1, &c2);

    if (miv_sqrt(&sq_omu2, &om_u2) != 1 || miv_sqrt(&sq_c1, &om_c1_2) != 1 || miv_sqrt(&sq_c2, &om_c2_2) != 1) {
        goto cleanup_mid;
    }

    MIval num, den, ratio, th[5], g0, g2, g3, c1u, c2u;
    miv_init(&num); miv_init(&den); miv_init(&ratio);
    for (int i = 0; i < 5; ++i) miv_init(&th[i]);
    miv_init(&g0); miv_init(&g2); miv_init(&g3); miv_init(&c1u); miv_init(&c2u);

    int rc;
    /* g0 = acos((u - c1*c2)/(sqrt(1-c1^2)*sqrt(1-c2^2))) */
    miv_sub(&num, &b->u, &c1c2);
    miv_mul(&den, &sq_c1, &sq_c2);
    if (!miv_div(&ratio, &num, &den)) goto cleanup_ang;
    rc = miv_acos(&g0, &ratio);
    if (rc != 1) { if (rc == -1) res = 1; goto cleanup_ang; }

    /* g2 = acos((c2 - c1*u)/(sqrt(1-c1^2)*sqrt(1-u^2))) */
    miv_mul(&c1u, &c1, &b->u);
    miv_sub(&num, &c2, &c1u);
    miv_mul(&den, &sq_c1, &sq_omu2);
    if (!miv_div(&ratio, &num, &den)) goto cleanup_ang;
    rc = miv_acos(&g2, &ratio);
    if (rc != 1) { if (rc == -1) res = 1; goto cleanup_ang; }

    /* g3 = acos((c1 - c2*u)/(sqrt(1-c2^2)*sqrt(1-u^2))) */
    miv_mul(&c2u, &c2, &b->u);
    miv_sub(&num, &c1, &c2u);
    miv_mul(&den, &sq_c2, &sq_omu2);
    if (!miv_div(&ratio, &num, &den)) goto cleanup_ang;
    rc = miv_acos(&g3, &ratio);
    if (rc != 1) { if (rc == -1) res = 1; goto cleanup_ang; }

    /* Interior angles: th0 = b1 + g0 + b2, th1 = t1, th2 = b1 + g2, th3 = b2 + g3, th4 = t4 */
    MIval b1g0; miv_init(&b1g0);
    miv_add(&b1g0, &b1, &g0);
    miv_add(&th[0], &b1g0, &b2);
    miv_clear(&b1g0);
    miv_set(&th[1], &b->t1);
    miv_add(&th[2], &b1, &g2);
    miv_add(&th[3], &b2, &g3);
    miv_set(&th[4], &b->t4);

    /* Feasibility pruning & clamping: every interior angle must satisfy alpha(u) <= th[i] <= pi */
    MIval feas_ang;
    miv_init(&feas_ang);
    mpfr_set(feas_ang.lo, a_iv.lo, MPFR_RNDD);
    mpfr_set(feas_ang.hi, G_PI.hi, MPFR_RNDU);
    for (int i = 0; i < 5; ++i) {
        miv_inter(&th[i], &th[i], &feas_ang);
        if (miv_empty(&th[i])) {
            miv_clear(&feas_ang);
            res = 1;
            goto cleanup_ang;
        }
    }
    miv_clear(&feas_ang);

    /* Check P2a: sum_{i=0}^4 th[i] >= 1071/100 and P2b: 359/100 <= th[i]+th[i+1] <= 484/100 */
    MIval sum_th, adj;
    miv_init(&sum_th); miv_init(&adj);
    miv_set_pt_d(&sum_th, 0.0);
    for (int i = 0; i < 5; ++i) miv_add(&sum_th, &sum_th, &th[i]);

    int cert_ok = (mpfr_cmp(sum_th.lo, G_5GON_SUM_LB.hi) >= 0);
    if (cert_ok) {
        for (int i = 0; i < 5; ++i) {
            miv_add(&adj, &th[i], &th[(i + 1) % 5]);
            if (mpfr_cmp(adj.lo, G_5GON_ADJ_LB.hi) < 0 || mpfr_cmp(adj.hi, G_5GON_ADJ_UB.lo) > 0) {
                cert_ok = 0;
                break;
            }
        }
    }

    if (cert_ok) {
        if (mpfr_cmp(sum_th.lo, min_sum_seen) < 0) mpfr_set(min_sum_seen, sum_th.lo, MPFR_RNDD);
        for (int i = 0; i < 5; ++i) {
            miv_add(&adj, &th[i], &th[(i + 1) % 5]);
            if (mpfr_cmp(adj.lo, min_adj_seen) < 0) mpfr_set(min_adj_seen, adj.lo, MPFR_RNDD);
            if (mpfr_cmp(adj.hi, max_adj_seen) > 0) mpfr_set(max_adj_seen, adj.hi, MPFR_RNDU);
        }
        res = 2;
    }
    miv_clear(&sum_th); miv_clear(&adj);

cleanup_ang:
    miv_clear(&num); miv_clear(&den); miv_clear(&ratio);
    for (int i = 0; i < 5; ++i) miv_clear(&th[i]);
    miv_clear(&g0); miv_clear(&g2); miv_clear(&g3); miv_clear(&c1u); miv_clear(&c2u);
cleanup_mid:
    miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&sq_omu2);
    miv_clear(&c1); miv_clear(&c2); miv_clear(&b1); miv_clear(&b2);
    miv_clear(&c1_2); miv_clear(&c2_2); miv_clear(&c1c2);
    miv_clear(&om_c1_2); miv_clear(&om_c2_2); miv_clear(&sq_c1); miv_clear(&sq_c2);
    miv_clear(&a_iv);
    return res;
}

static inline double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e3 + (double)ts.tv_nsec * 1e-6;
}

static int run_verify_5gon_lemmas(void) {
    double t0 = now_ms();
    int cap = 131072;
    FiveGonBox *stk = (FiveGonBox *)malloc((size_t)cap * sizeof(FiveGonBox));
    if (!stk) return 2;

    mpfr_t min_sum, min_adj, max_adj;
    mpfr_init2(min_sum, PREC); mpfr_init2(min_adj, PREC); mpfr_init2(max_adj, PREC);
    mpfr_set_d(min_sum, 100.0, MPFR_RNDN);
    mpfr_set_d(min_adj, 100.0, MPFR_RNDN);
    mpfr_set_d(max_adj, 0.0, MPFR_RNDN);

    int sp = 0;
    miv_init(&stk[0].u); miv_init(&stk[0].t1); miv_init(&stk[0].t4);
    /* Exact Lean-proved u interval [3/5, 628094415071/10^12] */
    mpfr_set(stk[0].u.lo, G_U_MIN_F6.lo, MPFR_RNDD);
    mpfr_set(stk[0].u.hi, G_U_MAX_D.hi, MPFR_RNDU);
    MIval a_init; miv_init(&a_init);
    miv_alpha(&a_init, &stk[0].u);
    mpfr_set(stk[0].t1.lo, a_init.lo, MPFR_RNDD); mpfr_set(stk[0].t1.hi, G_PI.hi, MPFR_RNDU);
    mpfr_set(stk[0].t4.lo, a_init.lo, MPFR_RNDD); mpfr_set(stk[0].t4.hi, G_PI.hi, MPFR_RNDU);
    miv_clear(&a_init);
    sp = 1;

    uint64_t boxes = 0, pruned = 0, certified = 0;
    int ok = 1;
    while (sp > 0) {
        FiveGonBox cur = stk[--sp];
        boxes++;
        /* Exploiting th1 <-> th4 symmetry: if t1.lo > t4.hi, symmetric mirror is already covered! */
        if (mpfr_cmp(cur.t1.lo, cur.t4.hi) > 0) {
            pruned++;
            miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t4);
            continue;
        }
        int ev = eval_5gon_box(&cur, min_sum, min_adj, max_adj);
        if (ev == 1) {
            pruned++;
            miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t4);
            continue;
        }
        if (ev == 2) {
            certified++;
            miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t4);
            continue;
        }
        double wu = mpfr_get_d(cur.u.hi, MPFR_RNDU) - mpfr_get_d(cur.u.lo, MPFR_RNDD);
        double w1 = mpfr_get_d(cur.t1.hi, MPFR_RNDU) - mpfr_get_d(cur.t1.lo, MPFR_RNDD);
        double w2 = mpfr_get_d(cur.t4.hi, MPFR_RNDU) - mpfr_get_d(cur.t4.lo, MPFR_RNDD);
        if ((wu < 1e-7 && w1 < 1e-7 && w2 < 1e-7) || sp + 2 >= cap || boxes > 5000000ULL) {
            ok = 0;
            miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t4);
            break;
        }
        int dim = 1;
        double su = wu * 8.0;
        if (su >= w1 && su >= w2) dim = 0;
        else if (w2 > w1) dim = 2;

        FiveGonBox a, b;
        miv_init(&a.u); miv_init(&a.t1); miv_init(&a.t4);
        miv_init(&b.u); miv_init(&b.t1); miv_init(&b.t4);
        miv_set(&a.u, &cur.u); miv_set(&a.t1, &cur.t1); miv_set(&a.t4, &cur.t4);
        miv_set(&b.u, &cur.u); miv_set(&b.t1, &cur.t1); miv_set(&b.t4, &cur.t4);
        mpfr_t mid; mpfr_init2(mid, PREC);
        if (dim == 0) {
            mpfr_add(mid, cur.u.lo, cur.u.hi, MPFR_RNDN); mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
            mpfr_set(a.u.hi, mid, MPFR_RNDU); mpfr_set(b.u.lo, mid, MPFR_RNDD);
        } else if (dim == 1) {
            mpfr_add(mid, cur.t1.lo, cur.t1.hi, MPFR_RNDN); mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
            mpfr_set(a.t1.hi, mid, MPFR_RNDU); mpfr_set(b.t1.lo, mid, MPFR_RNDD);
        } else {
            mpfr_add(mid, cur.t4.lo, cur.t4.hi, MPFR_RNDN); mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
            mpfr_set(a.t4.hi, mid, MPFR_RNDU); mpfr_set(b.t4.lo, mid, MPFR_RNDD);
        }
        mpfr_clear(mid);
        miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t4);
        stk[sp++] = a;
        stk[sp++] = b;
    }

    while (sp > 0) {
        sp--;
        miv_clear(&stk[sp].u); miv_clear(&stk[sp].t1); miv_clear(&stk[sp].t4);
    }
    free(stk);

    double elapsed_ms = now_ms() - t0;
    printf("{\n");
    printf("  \"mode\": \"verify_5gon_lemmas_mpfr_128bit\",\n");
    printf("  \"parameterization\": \"smooth_angle_u_theta1_theta4\",\n");
    printf("  \"u_domain\": [\"3/5\", \"628094415071/1000000000000\"],\n");
    printf("  \"p2a_sum_lb_claimed\": \"1071/100\",\n");
    printf("  \"p2b_adj_lb_claimed\": \"359/100\",\n");
    printf("  \"p2b_adj_ub_claimed\": \"484/100\",\n");
    printf("  \"proved\": %s,\n", ok ? "true" : "false");
    printf("  \"boxes_total\": %llu,\n", (unsigned long long)boxes);
    printf("  \"boxes_pruned\": %llu,\n", (unsigned long long)pruned);
    printf("  \"boxes_certified\": %llu,\n", (unsigned long long)certified);
    printf("  \"rigorous_min_sum_lb\": %.10f,\n", mpfr_get_d(min_sum, MPFR_RNDD));
    printf("  \"rigorous_min_adj_lb\": %.10f,\n", mpfr_get_d(min_adj, MPFR_RNDD));
    printf("  \"rigorous_max_adj_ub\": %.10f,\n", mpfr_get_d(max_adj, MPFR_RNDU));
    printf("  \"elapsed_ms\": %.3f\n", elapsed_ms);
    printf("}\n");

    mpfr_clear(min_sum); mpfr_clear(min_adj); mpfr_clear(max_adj);
    return ok ? 0 : 1;
}

/* ---------------- Independent 128-bit MPFR Proof of P5 (4-Edge Chain, all L >= 5) ----------------
 * Proves that for EVERY strictly convex 4-edge chain (v0,v1,v2,v3,v4) of a Tammes L-gon (L >= 5)
 * with edge cosine u in [3/5, 628094415072/10^12], interior angles th1,th2,th3 in [alpha(u), pi],
 * and non-edge separation v0.v3 <= u, v1.v4 <= u, v0.v4 <= u (equality allowed for L=5):
 *   th1 + th2 + th3 >= 587/100.
 */
typedef struct { MIval u, t1, t2, t3; } FourChainBox;

static int eval_p5_chain_box(const FourChainBox *b) {
    if (mpfr_cmp(b->t1.lo, b->t3.hi) > 0) return 1; /* reversal symmetry t1 <-> t3 */
    MIval s12, s123; miv_init(&s12); miv_init(&s123);
    miv_add(&s12, &b->t1, &b->t2); miv_add(&s123, &s12, &b->t3);
    int cert_now = (mpfr_cmp(s123.lo, G_P5_CHAIN_LB.hi) >= 0);
    miv_clear(&s12); miv_clear(&s123);
    if (cert_now) return 2;

    MIval a_iv, a3, p12, p23;
    miv_init(&a_iv); miv_init(&a3); miv_init(&p12); miv_init(&p23);
    miv_alpha(&a_iv, &b->u);
    mpfr_mul_ui(a3.lo, a_iv.lo, 3, MPFR_RNDD); mpfr_mul_ui(a3.hi, a_iv.hi, 3, MPFR_RNDU);
    miv_add(&p12, &b->t1, &b->t2); miv_add(&p23, &b->t2, &b->t3);
    int p4_prune = (mpfr_cmp(b->t1.hi, a_iv.lo) < 0 || mpfr_cmp(b->t2.hi, a_iv.lo) < 0 || mpfr_cmp(b->t3.hi, a_iv.lo) < 0 ||
                    mpfr_cmp(p12.hi, a3.lo) < 0 || mpfr_cmp(p23.hi, a3.lo) < 0);
    miv_clear(&a3); miv_clear(&p12); miv_clear(&p23);
    if (p4_prune) { miv_clear(&a_iv); return 1; }

    MIval one, u2, omu2, su, ct1, st1, ct2, st2, ct3, st3;
    miv_init(&one); miv_init(&u2); miv_init(&omu2); miv_init(&su);
    miv_init(&ct1); miv_init(&st1); miv_init(&ct2); miv_init(&st2); miv_init(&ct3); miv_init(&st3);
    miv_set_pt_d(&one, 1.0);
    miv_sqr(&u2, &b->u); miv_sub(&omu2, &one, &u2);
    int res = 0;
    if (miv_sqrt(&su, &omu2) != 1) goto clean_top;
    if (miv_cos_0_pi(&ct1, &b->t1) != 1 || miv_sin_0_pi(&st1, &b->t1) != 1 ||
        miv_cos_0_pi(&ct2, &b->t2) != 1 || miv_sin_0_pi(&st2, &b->t2) != 1 ||
        miv_cos_0_pi(&ct3, &b->t3) != 1 || miv_sin_0_pi(&st3, &b->t3) != 1) goto clean_top;

    MIval v0[3], v2[3], v3[3], v4[3], t1, t2, t3;
    for (int k = 0; k < 3; ++k) { miv_init(&v0[k]); miv_init(&v2[k]); miv_init(&v3[k]); miv_init(&v4[k]); }
    miv_init(&t1); miv_init(&t2); miv_init(&t3);

    miv_set(&v0[0], &b->u); miv_mul(&v0[1], &su, &ct1); miv_mul(&v0[2], &su, &st1);
    miv_set(&v2[0], &b->u); miv_set(&v2[1], &su); miv_set_pt_d(&v2[2], 0.0);
    miv_mul(&t1, &omu2, &ct2); miv_add(&v3[0], &u2, &t1);
    miv_sub(&t1, &one, &ct2); miv_mul(&t2, &b->u, &su); miv_mul(&v3[1], &t2, &t1);
    miv_mul(&v3[2], &su, &st2);

    MIval d03, p0, p1, p2; miv_init(&d03); miv_init(&p0); miv_init(&p1); miv_init(&p2);
    miv_mul(&p0, &v0[0], &v3[0]); miv_mul(&p1, &v0[1], &v3[1]); miv_mul(&p2, &v0[2], &v3[2]);
    miv_add(&t1, &p0, &p1); miv_add(&d03, &t1, &p2);
    if (mpfr_cmp(d03.lo, b->u.hi) > 0) { res = 1; goto clean_vec; }

    MIval e3[3], n3[3];
    for (int k = 0; k < 3; ++k) { miv_init(&e3[k]); miv_init(&n3[k]); }
    for (int k = 0; k < 3; ++k) {
        miv_mul(&t1, &b->u, &v3[k]); miv_sub(&t2, &v2[k], &t1);
        if (!miv_div(&e3[k], &t2, &su)) goto clean_e3;
    }
    miv_mul(&t1, &v2[1], &v3[2]); miv_mul(&t2, &v2[2], &v3[1]); miv_sub(&t3, &t1, &t2); if (!miv_div(&n3[0], &t3, &su)) goto clean_e3;
    miv_mul(&t1, &v2[2], &v3[0]); miv_mul(&t2, &v2[0], &v3[2]); miv_sub(&t3, &t1, &t2); if (!miv_div(&n3[1], &t3, &su)) goto clean_e3;
    miv_mul(&t1, &v2[0], &v3[1]); miv_mul(&t2, &v2[1], &v3[0]); miv_sub(&t3, &t1, &t2); if (!miv_div(&n3[2], &t3, &su)) goto clean_e3;
    for (int k = 0; k < 3; ++k) {
        miv_mul(&p0, &b->u, &v3[k]);
        miv_mul(&p1, &ct3, &e3[k]); miv_mul(&p2, &st3, &n3[k]); miv_add(&t1, &p1, &p2);
        miv_mul(&t2, &su, &t1); miv_add(&v4[k], &p0, &t2);
    }
    if (mpfr_cmp(v4[0].lo, b->u.hi) > 0) { res = 1; goto clean_e3; }
    MIval d04; miv_init(&d04);
    miv_mul(&p0, &v0[0], &v4[0]); miv_mul(&p1, &v0[1], &v4[1]); miv_mul(&p2, &v0[2], &v4[2]);
    miv_add(&t1, &p0, &p1); miv_add(&d04, &t1, &p2);
    if (mpfr_cmp(d04.lo, b->u.hi) > 0) res = 1;
    miv_clear(&d04);
clean_e3:
    for (int k = 0; k < 3; ++k) { miv_clear(&e3[k]); miv_clear(&n3[k]); }
clean_vec:
    miv_clear(&d03); miv_clear(&p0); miv_clear(&p1); miv_clear(&p2);
    for (int k = 0; k < 3; ++k) { miv_clear(&v0[k]); miv_clear(&v2[k]); miv_clear(&v3[k]); miv_clear(&v4[k]); }
    miv_clear(&t1); miv_clear(&t2); miv_clear(&t3);
clean_top:
    miv_clear(&one); miv_clear(&u2); miv_clear(&omu2); miv_clear(&su);
    miv_clear(&ct1); miv_clear(&st1); miv_clear(&ct2); miv_clear(&st2); miv_clear(&ct3); miv_clear(&st3);
    miv_clear(&a_iv);
    return res;
}

static int run_verify_p5_chain_lemma(void) {
    double t0 = now_ms();
    int cap = 1 << 18;
    FourChainBox *stk = (FourChainBox *)malloc((size_t)cap * sizeof(FourChainBox));
    if (!stk) return 2;

    int sp = 0;
    miv_init(&stk[0].u); miv_init(&stk[0].t1); miv_init(&stk[0].t2); miv_init(&stk[0].t3);
    mpq_t q; mpq_init(q);
    mpq_set_ui(q, 3, 5); mpfr_set_q(stk[0].u.lo, q, MPFR_RNDD);
    mpq_set_ui(q, 628094415072ULL, 1000000000000ULL); mpfr_set_q(stk[0].u.hi, q, MPFR_RNDU);
    mpq_clear(q);
    MIval a0; miv_init(&a0); miv_alpha(&a0, &stk[0].u);
    mpfr_set(stk[0].t1.lo, a0.lo, MPFR_RNDD); mpfr_set(stk[0].t1.hi, G_PI.hi, MPFR_RNDU);
    mpfr_set(stk[0].t2.lo, a0.lo, MPFR_RNDD); mpfr_set(stk[0].t2.hi, G_PI.hi, MPFR_RNDU);
    mpfr_set(stk[0].t3.lo, a0.lo, MPFR_RNDD); mpfr_set(stk[0].t3.hi, G_PI.hi, MPFR_RNDU);
    miv_clear(&a0);
    sp = 1;

    uint64_t boxes = 0, pruned = 0, certified = 0;
    int ok = 1;
    while (sp > 0) {
        FourChainBox cur = stk[--sp];
        boxes++;
        int ev = eval_p5_chain_box(&cur);
        if (ev == 1) { pruned++; miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t2); miv_clear(&cur.t3); continue; }
        if (ev == 2) { certified++; miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t2); miv_clear(&cur.t3); continue; }
        double wu = mpfr_get_d(cur.u.hi, MPFR_RNDU) - mpfr_get_d(cur.u.lo, MPFR_RNDD);
        double w1 = mpfr_get_d(cur.t1.hi, MPFR_RNDU) - mpfr_get_d(cur.t1.lo, MPFR_RNDD);
        double w2 = mpfr_get_d(cur.t2.hi, MPFR_RNDU) - mpfr_get_d(cur.t2.lo, MPFR_RNDD);
        double w3 = mpfr_get_d(cur.t3.hi, MPFR_RNDU) - mpfr_get_d(cur.t3.lo, MPFR_RNDD);
        if (boxes > 2000000ULL || sp + 2 >= cap) {
            ok = 0; miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t2); miv_clear(&cur.t3); break;
        }
        int dim = 1; double bw = w1;
        if (w2 > bw) { bw = w2; dim = 2; }
        if (w3 > bw) { bw = w3; dim = 3; }
        if (wu * 8.0 > bw) dim = 0;
        FourChainBox a, b;
        miv_init(&a.u); miv_init(&a.t1); miv_init(&a.t2); miv_init(&a.t3);
        miv_init(&b.u); miv_init(&b.t1); miv_init(&b.t2); miv_init(&b.t3);
        miv_set(&a.u, &cur.u); miv_set(&a.t1, &cur.t1); miv_set(&a.t2, &cur.t2); miv_set(&a.t3, &cur.t3);
        miv_set(&b.u, &cur.u); miv_set(&b.t1, &cur.t1); miv_set(&b.t2, &cur.t2); miv_set(&b.t3, &cur.t3);
        MIval *ma = (dim == 0) ? &a.u : (dim == 1) ? &a.t1 : (dim == 2) ? &a.t2 : &a.t3;
        MIval *mb = (dim == 0) ? &b.u : (dim == 1) ? &b.t1 : (dim == 2) ? &b.t2 : &b.t3;
        mpfr_t mid; mpfr_init2(mid, PREC);
        mpfr_add(mid, ma->lo, ma->hi, MPFR_RNDN); mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
        mpfr_set(ma->hi, mid, MPFR_RNDU); mpfr_set(mb->lo, mid, MPFR_RNDD);
        mpfr_clear(mid);
        miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t2); miv_clear(&cur.t3);
        stk[sp++] = a; stk[sp++] = b;
    }
    while (sp > 0) { sp--; miv_clear(&stk[sp].u); miv_clear(&stk[sp].t1); miv_clear(&stk[sp].t2); miv_clear(&stk[sp].t3); }
    free(stk);
    double elapsed_ms = now_ms() - t0;
    printf("{\n");
    printf("  \"mode\": \"verify_p5_chain_lemma_mpfr_128bit\",\n");
    printf("  \"parameterization\": \"direct_3d_4edge_chain_u_th1_th2_th3\",\n");
    printf("  \"u_domain\": [\"3/5\", \"628094415072/1000000000000\"],\n");
    printf("  \"p5_3angle_sum_lb_claimed\": \"587/100\",\n");
    printf("  \"proved\": %s,\n", ok ? "true" : "false");
    printf("  \"boxes_total\": %llu,\n", (unsigned long long)boxes);
    printf("  \"boxes_pruned\": %llu,\n", (unsigned long long)pruned);
    printf("  \"boxes_certified\": %llu,\n", (unsigned long long)certified);
    printf("  \"elapsed_ms\": %.3f\n", elapsed_ms);
    printf("}\n");
    return ok ? 0 : 1;
}

/* ---------------- Independent 128-bit MPFR Proof of 6-gon Lemmas (P6) ----------------
 * Proves that for EVERY strictly convex equilateral spherical 6-gon with edge cosine
 * u in [3/5, 628094415072/10^12], all 6 interior angles in [alpha(u), pi], and
 * Lean-proved P4 adjacent-angle lower bound th_i + th_{i+1} >= 3*alpha(u):
 *   sum >= 1420/100,  395/100 <= adj <= 605/100,  680/100 <= tri <= 830/100,  alt3 >= 550/100.
 * Smooth central-triangle triangulation (v0,v2,v4) parameterized by (u, th1, th3, th5)
 * with S_3 symmetry th1 <= th3 <= th5.
 */
typedef struct { MIval u, t1, t3, t5; } SixGonBox;

static int eval_6gon_box(const SixGonBox *b) {
    if (mpfr_cmp(b->t1.lo, b->t3.hi) > 0 || mpfr_cmp(b->t3.lo, b->t5.hi) > 0) return 1;
    MIval a_iv; miv_init(&a_iv); miv_alpha(&a_iv, &b->u);
    if (mpfr_cmp(b->t1.hi, a_iv.lo) < 0) { miv_clear(&a_iv); return 1; }

    int res = 0;
    MIval one, c1, c3, c5, b1, b3, b5, c1_2, c3_2, c5_2, om1, om3, om5, s1, s3, s5;
    miv_init(&one); miv_set_pt_d(&one, 1.0);
    miv_init(&c1); miv_init(&c3); miv_init(&c5); miv_init(&b1); miv_init(&b3); miv_init(&b5);
    miv_init(&c1_2); miv_init(&c3_2); miv_init(&c5_2); miv_init(&om1); miv_init(&om3); miv_init(&om5);
    miv_init(&s1); miv_init(&s3); miv_init(&s5);
    eval_diag_cos_mono(&c1, &b->u, &b->t1); eval_diag_cos_mono(&c3, &b->u, &b->t3); eval_diag_cos_mono(&c5, &b->u, &b->t5);
    eval_base_angle_mono(&b1, &b->u, &b->t1); eval_base_angle_mono(&b3, &b->u, &b->t3); eval_base_angle_mono(&b5, &b->u, &b->t5);
    miv_sqr(&c1_2, &c1); miv_sub(&om1, &one, &c1_2);
    miv_sqr(&c3_2, &c3); miv_sub(&om3, &one, &c3_2);
    miv_sqr(&c5_2, &c5); miv_sub(&om5, &one, &c5_2);
    if (miv_sqrt(&s1, &om1) != 1 || miv_sqrt(&s3, &om3) != 1 || miv_sqrt(&s5, &om5) != 1) goto clean1;

    MIval p15, p13, p35, n0, n2, n4, d0, d2, d4, r0, r2, r4, g0, g2, g4;
    miv_init(&p15); miv_init(&p13); miv_init(&p35);
    miv_init(&n0); miv_init(&n2); miv_init(&n4); miv_init(&d0); miv_init(&d2); miv_init(&d4);
    miv_init(&r0); miv_init(&r2); miv_init(&r4); miv_init(&g0); miv_init(&g2); miv_init(&g4);
    miv_mul(&p15, &c1, &c5); miv_sub(&n0, &c3, &p15); miv_mul(&d0, &s1, &s5);
    miv_mul(&p13, &c1, &c3); miv_sub(&n2, &c5, &p13); miv_mul(&d2, &s1, &s3);
    miv_mul(&p35, &c3, &c5); miv_sub(&n4, &c1, &p35); miv_mul(&d4, &s3, &s5);
    if (!miv_div(&r0, &n0, &d0) || !miv_div(&r2, &n2, &d2) || !miv_div(&r4, &n4, &d4)) goto clean2;
    int rc0 = miv_acos(&g0, &r0), rc2 = miv_acos(&g2, &r2), rc4 = miv_acos(&g4, &r4);
    if (rc0 != 1 || rc2 != 1 || rc4 != 1) {
        if (rc0 == -1 || rc2 == -1 || rc4 == -1) res = 1;
        goto clean2;
    }

    MIval ang[6], tmp, feas;
    for (int k = 0; k < 6; ++k) miv_init(&ang[k]);
    miv_init(&tmp); miv_init(&feas);
    miv_add(&tmp, &b1, &g0); miv_add(&ang[0], &tmp, &b5);
    miv_set(&ang[1], &b->t1);
    miv_add(&tmp, &b1, &g2); miv_add(&ang[2], &tmp, &b3);
    miv_set(&ang[3], &b->t3);
    miv_add(&tmp, &b3, &g4); miv_add(&ang[4], &tmp, &b5);
    miv_set(&ang[5], &b->t5);

    mpfr_set(feas.lo, a_iv.lo, MPFR_RNDD); mpfr_set(feas.hi, G_PI.hi, MPFR_RNDU);
    for (int k = 0; k < 6; ++k) {
        miv_inter(&ang[k], &ang[k], &feas);
        if (miv_empty(&ang[k])) { res = 1; goto clean3; }
    }
    MIval a3, pair; miv_init(&a3); miv_init(&pair);
    mpfr_mul_ui(a3.lo, a_iv.lo, 3, MPFR_RNDD); mpfr_mul_ui(a3.hi, a_iv.hi, 3, MPFR_RNDU);
    for (int k = 0; k < 6; ++k) {
        miv_add(&pair, &ang[k], &ang[(k + 1) % 6]);
        if (mpfr_cmp(pair.hi, a3.lo) < 0) { res = 1; miv_clear(&a3); miv_clear(&pair); goto clean3; }
    }
    miv_clear(&a3);

    MIval sm, tri, alt; miv_init(&sm); miv_init(&tri); miv_init(&alt);
    miv_set_pt_d(&sm, 0.0);
    for (int k = 0; k < 6; ++k) miv_add(&sm, &sm, &ang[k]);
    int ok = (mpfr_cmp(sm.lo, G_6GON_SUM_LB.hi) >= 0);
    for (int k = 0; k < 6 && ok; ++k) {
        miv_add(&pair, &ang[k], &ang[(k + 1) % 6]);
        if (mpfr_cmp(pair.lo, G_6GON_ADJ_LB.hi) < 0 || mpfr_cmp(pair.hi, G_6GON_ADJ_UB.lo) > 0) ok = 0;
        miv_add(&tri, &pair, &ang[(k + 2) % 6]);
        if (mpfr_cmp(tri.lo, G_6GON_TRI_LB.hi) < 0 || mpfr_cmp(tri.hi, G_6GON_TRI_UB.lo) > 0) ok = 0;
    }
    for (int p = 0; p < 2 && ok; ++p) {
        miv_add(&pair, &ang[p], &ang[p + 2]);
        miv_add(&alt, &pair, &ang[p + 4]);
        if (mpfr_cmp(alt.lo, G_6GON_ALT_LB.hi) < 0) ok = 0;
    }
    if (ok) res = 2;
    miv_clear(&sm); miv_clear(&tri); miv_clear(&alt); miv_clear(&pair);
clean3:
    for (int k = 0; k < 6; ++k) miv_clear(&ang[k]);
    miv_clear(&tmp); miv_clear(&feas);
clean2:
    miv_clear(&p15); miv_clear(&p13); miv_clear(&p35);
    miv_clear(&n0); miv_clear(&n2); miv_clear(&n4); miv_clear(&d0); miv_clear(&d2); miv_clear(&d4);
    miv_clear(&r0); miv_clear(&r2); miv_clear(&r4); miv_clear(&g0); miv_clear(&g2); miv_clear(&g4);
clean1:
    miv_clear(&one);
    miv_clear(&c1); miv_clear(&c3); miv_clear(&c5); miv_clear(&b1); miv_clear(&b3); miv_clear(&b5);
    miv_clear(&c1_2); miv_clear(&c3_2); miv_clear(&c5_2); miv_clear(&om1); miv_clear(&om3); miv_clear(&om5);
    miv_clear(&s1); miv_clear(&s3); miv_clear(&s5);
    miv_clear(&a_iv);
    return res;
}

static int run_verify_6gon_lemmas(void) {
    double t0 = now_ms();
    int cap = 1 << 18;
    SixGonBox *stk = (SixGonBox *)malloc((size_t)cap * sizeof(SixGonBox));
    if (!stk) return 2;

    int sp = 0;
    miv_init(&stk[0].u); miv_init(&stk[0].t1); miv_init(&stk[0].t3); miv_init(&stk[0].t5);
    mpq_t q; mpq_init(q);
    mpq_set_ui(q, 3, 5); mpfr_set_q(stk[0].u.lo, q, MPFR_RNDD);
    mpq_set_ui(q, 628094415072ULL, 1000000000000ULL); mpfr_set_q(stk[0].u.hi, q, MPFR_RNDU);
    mpq_clear(q);
    MIval a0; miv_init(&a0); miv_alpha(&a0, &stk[0].u);
    mpfr_set(stk[0].t1.lo, a0.lo, MPFR_RNDD); mpfr_set(stk[0].t1.hi, G_PI.hi, MPFR_RNDU);
    mpfr_set(stk[0].t3.lo, a0.lo, MPFR_RNDD); mpfr_set(stk[0].t3.hi, G_PI.hi, MPFR_RNDU);
    mpfr_set(stk[0].t5.lo, a0.lo, MPFR_RNDD); mpfr_set(stk[0].t5.hi, G_PI.hi, MPFR_RNDU);
    miv_clear(&a0);
    sp = 1;

    uint64_t boxes = 0, pruned = 0, certified = 0;
    int ok = 1;
    while (sp > 0) {
        SixGonBox cur = stk[--sp];
        boxes++;
        int ev = eval_6gon_box(&cur);
        if (ev == 1) { pruned++; miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t3); miv_clear(&cur.t5); continue; }
        if (ev == 2) { certified++; miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t3); miv_clear(&cur.t5); continue; }
        double wu = mpfr_get_d(cur.u.hi, MPFR_RNDU) - mpfr_get_d(cur.u.lo, MPFR_RNDD);
        double w1 = mpfr_get_d(cur.t1.hi, MPFR_RNDU) - mpfr_get_d(cur.t1.lo, MPFR_RNDD);
        double w3 = mpfr_get_d(cur.t3.hi, MPFR_RNDU) - mpfr_get_d(cur.t3.lo, MPFR_RNDD);
        double w5 = mpfr_get_d(cur.t5.hi, MPFR_RNDU) - mpfr_get_d(cur.t5.lo, MPFR_RNDD);
        if (boxes > 2000000ULL || sp + 2 >= cap) {
            ok = 0; miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t3); miv_clear(&cur.t5); break;
        }
        int dim = 1; double bw = w1;
        if (w3 > bw) { bw = w3; dim = 2; }
        if (w5 > bw) { bw = w5; dim = 3; }
        if (wu * 8.0 > bw) dim = 0;
        SixGonBox a, b;
        miv_init(&a.u); miv_init(&a.t1); miv_init(&a.t3); miv_init(&a.t5);
        miv_init(&b.u); miv_init(&b.t1); miv_init(&b.t3); miv_init(&b.t5);
        miv_set(&a.u, &cur.u); miv_set(&a.t1, &cur.t1); miv_set(&a.t3, &cur.t3); miv_set(&a.t5, &cur.t5);
        miv_set(&b.u, &cur.u); miv_set(&b.t1, &cur.t1); miv_set(&b.t3, &cur.t3); miv_set(&b.t5, &cur.t5);
        MIval *ma = (dim == 0) ? &a.u : (dim == 1) ? &a.t1 : (dim == 2) ? &a.t3 : &a.t5;
        MIval *mb = (dim == 0) ? &b.u : (dim == 1) ? &b.t1 : (dim == 2) ? &b.t3 : &b.t5;
        mpfr_t mid; mpfr_init2(mid, PREC);
        mpfr_add(mid, ma->lo, ma->hi, MPFR_RNDN); mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
        mpfr_set(ma->hi, mid, MPFR_RNDU); mpfr_set(mb->lo, mid, MPFR_RNDD);
        mpfr_clear(mid);
        miv_clear(&cur.u); miv_clear(&cur.t1); miv_clear(&cur.t3); miv_clear(&cur.t5);
        stk[sp++] = a; stk[sp++] = b;
    }
    while (sp > 0) { sp--; miv_clear(&stk[sp].u); miv_clear(&stk[sp].t1); miv_clear(&stk[sp].t3); miv_clear(&stk[sp].t5); }
    free(stk);
    double elapsed_ms = now_ms() - t0;
    printf("{\n");
    printf("  \"mode\": \"verify_6gon_lemmas_mpfr_128bit\",\n");
    printf("  \"parameterization\": \"smooth_central_triangle_u_theta1_theta3_theta5\",\n");
    printf("  \"u_domain\": [\"3/5\", \"628094415072/1000000000000\"],\n");
    printf("  \"p6_sum_lb_claimed\": \"1420/100\",\n");
    printf("  \"p6_adj_lb_claimed\": \"395/100\",\n");
    printf("  \"p6_adj_ub_claimed\": \"605/100\",\n");
    printf("  \"p6_tri_lb_claimed\": \"680/100\",\n");
    printf("  \"p6_tri_ub_claimed\": \"830/100\",\n");
    printf("  \"p6_alt_lb_claimed\": \"550/100\",\n");
    printf("  \"proved\": %s,\n", ok ? "true" : "false");
    printf("  \"boxes_total\": %llu,\n", (unsigned long long)boxes);
    printf("  \"boxes_pruned\": %llu,\n", (unsigned long long)pruned);
    printf("  \"boxes_certified\": %llu,\n", (unsigned long long)certified);
    printf("  \"elapsed_ms\": %.3f\n", elapsed_ms);
    printf("}\n");
    return ok ? 0 : 1;
}

/* ---------------- Track D: Independent 128-bit MPFR Proof of cap(6-gon) <= 1 ----------------
 * Rigorously repaired (P0): a rattler p in int(F) separated by >= t from every boundary vertex
 * has distance >= h(t) = acos(cos(t) / cos(t/2)) from EVERY boundary edge of length t
 * (hence D(p, h(t)) subseteq F, and h(t) > t/2 so D(p, t/2) subset D(p, h(t)) subseteq F).
 * For any two rattlers p, q in int(F) with d = d_{S^2}(p, q) >= t:
 *   - Since perim(F) = 6t < 2*pi, F lies in an open hemisphere, so d + 2*h(t) < pi.
 *   - The spherical convex hull conv_{S^2}(D(p, h) U D(q, h)) has exact perimeter:
 *       P(h, d) = 2*acos((cos(d) - sin^2(h)) / cos^2(h)) + 4*sin(h)*acos(tan(h)*tan(d/2))
 *     with dP/dd = 2*sqrt(cos^2(h) - sin^2(d/2)) / cos(d/2) > 0 on (0, pi - 2h).
 *   - By Cauchy-Crofton monotonicity for nested spherical convex bodies:
 *       6*t >= P(h(t), d) >= P(h(t), t).
 * This function certifies in 128-bit outward-rounded MPFR across 256 subintervals of
 * u in [3/5, 628094415072/10^12] that:
 *   (1) 6*t < 2*pi, (2) t + 2*h(t) < pi, (3) h(t) > t/2,
 *   (4) both acos arguments lie strictly inside their open domains, and
 *   (5) P(h(t), t) - 6*t > 0 everywhere on the domain. */
static int run_verify_rattler_lemmas(void) {
    double t0 = now_ms();
    const int NSUB = 256;
    mpq_t q; mpq_init(q);
    mpfr_t u_start, u_end, span, min_margin, max_t_plus_2h, u_lo, u_hi;
    mpfr_init2(u_start, PREC); mpfr_init2(u_end, PREC); mpfr_init2(span, PREC);
    mpfr_init2(min_margin, PREC); mpfr_init2(max_t_plus_2h, PREC);
    mpfr_init2(u_lo, PREC); mpfr_init2(u_hi, PREC);
    mpq_set_ui(q, 3, 5); mpfr_set_q(u_start, q, MPFR_RNDD);
    mpq_set_ui(q, 628094415072ULL, 1000000000000ULL); mpfr_set_q(u_end, q, MPFR_RNDU);
    mpq_clear(q);
    mpfr_sub(span, u_end, u_start, MPFR_RNDU);
    mpfr_set_d(min_margin, 100.0, MPFR_RNDN);
    mpfr_set_d(max_t_plus_2h, 0.0, MPFR_RNDN);

    MIval u_iv, one, t_iv, half_t, cos_ht, sin_ht, cos_h, h_iv, two_h, t_plus_2h;
    MIval cos_h_sq, sin_h_sq, sin_h, num1, arg1, phi, tan_h, tan_ht, arg2, beta;
    MIval term1, term2, p_hull, perim6, diff;
    miv_init(&u_iv); miv_init(&one); miv_init(&t_iv); miv_init(&half_t);
    miv_init(&cos_ht); miv_init(&sin_ht); miv_init(&cos_h); miv_init(&h_iv);
    miv_init(&two_h); miv_init(&t_plus_2h); miv_init(&cos_h_sq); miv_init(&sin_h_sq);
    miv_init(&sin_h); miv_init(&num1); miv_init(&arg1); miv_init(&phi);
    miv_init(&tan_h); miv_init(&tan_ht); miv_init(&arg2); miv_init(&beta);
    miv_init(&term1); miv_init(&term2); miv_init(&p_hull); miv_init(&perim6); miv_init(&diff);
    miv_set_pt_d(&one, 1.0);

    int ok = 1;
    mpfr_set(u_lo, u_start, MPFR_RNDD);
    for (int s = 0; s < NSUB; ++s) {
        if (s == NSUB - 1) mpfr_set(u_hi, u_end, MPFR_RNDU);
        else {
            mpfr_t tmp; mpfr_init2(tmp, PREC);
            mpfr_mul_ui(tmp, span, (unsigned long)(s + 1), MPFR_RNDU);
            mpfr_div_ui(tmp, tmp, (unsigned long)NSUB, MPFR_RNDU);
            mpfr_add(u_hi, u_start, tmp, MPFR_RNDU);
            mpfr_clear(tmp);
        }
        mpfr_set(u_iv.lo, u_lo, MPFR_RNDD);
        mpfr_set(u_iv.hi, u_hi, MPFR_RNDU);

        if (miv_acos(&t_iv, &u_iv) != 1) { ok = 0; break; }
        mpfr_mul_ui(perim6.lo, t_iv.lo, 6, MPFR_RNDD);
        mpfr_mul_ui(perim6.hi, t_iv.hi, 6, MPFR_RNDU);
        /* Condition (1): 6*t < 2*pi (ensures F lies strictly in an open hemisphere) */
        if (!miv_finite(&perim6) || mpfr_cmp(perim6.hi, G_TWO_PI.lo) >= 0) { ok = 0; break; }

        mpfr_div_ui(half_t.lo, t_iv.lo, 2, MPFR_RNDD);
        mpfr_div_ui(half_t.hi, t_iv.hi, 2, MPFR_RNDU);
        if (miv_cos_0_pi(&cos_ht, &half_t) != 1 || miv_sin_0_pi(&sin_ht, &half_t) != 1) { ok = 0; break; }

        /* h(t) = acos(cos(t) / cos(t/2)) with cos(t) = u */
        if (!miv_div(&cos_h, &u_iv, &cos_ht)) { ok = 0; break; }
        if (!miv_finite(&cos_h) || mpfr_sgn(cos_h.lo) <= 0 || mpfr_cmp_ui(cos_h.hi, 1) >= 0) { ok = 0; break; }
        if (miv_acos(&h_iv, &cos_h) != 1) { ok = 0; break; }

        /* Condition (2): t + 2*h(t) < pi (hull existence & monotonicity domain at d = t) */
        mpfr_mul_ui(two_h.lo, h_iv.lo, 2, MPFR_RNDD);
        mpfr_mul_ui(two_h.hi, h_iv.hi, 2, MPFR_RNDU);
        miv_add(&t_plus_2h, &t_iv, &two_h);
        if (!miv_finite(&t_plus_2h) || mpfr_cmp(t_plus_2h.hi, G_PI.lo) >= 0) { ok = 0; break; }
        if (mpfr_cmp(t_plus_2h.hi, max_t_plus_2h) > 0) mpfr_set(max_t_plus_2h, t_plus_2h.hi, MPFR_RNDU);

        /* Condition (3): h(t) > t/2 (ensures D(p, t/2) subset D(p, h(t)) subseteq F) */
        if (mpfr_cmp(h_iv.lo, half_t.hi) <= 0) { ok = 0; break; }

        /* sin(h) = sqrt(1 - cos^2(h)), arg1 = (cos(t) - sin^2(h)) / cos^2(h) in (-1, 1) */
        miv_sqr(&cos_h_sq, &cos_h);
        miv_sub(&sin_h_sq, &one, &cos_h_sq);
        if (miv_sqrt(&sin_h, &sin_h_sq) != 1) { ok = 0; break; }
        miv_sub(&num1, &u_iv, &sin_h_sq);
        if (!miv_div(&arg1, &num1, &cos_h_sq)) { ok = 0; break; }
        if (!miv_finite(&arg1) || mpfr_cmp_si(arg1.lo, -1) <= 0 || mpfr_cmp_si(arg1.hi, 1) >= 0) { ok = 0; break; }
        if (miv_acos(&phi, &arg1) != 1) { ok = 0; break; }

        /* arg2 = tan(h) * tan(t/2) in (0, 1) */
        if (!miv_div(&tan_h, &sin_h, &cos_h) || !miv_div(&tan_ht, &sin_ht, &cos_ht)) { ok = 0; break; }
        miv_mul(&arg2, &tan_h, &tan_ht);
        if (!miv_finite(&arg2) || mpfr_sgn(arg2.lo) <= 0 || mpfr_cmp_si(arg2.hi, 1) >= 0) { ok = 0; break; }
        if (miv_acos(&beta, &arg2) != 1) { ok = 0; break; }

        /* P(h(t), t) = 2*acos(arg1) + 4*sin(h)*acos(arg2) */
        mpfr_mul_ui(term1.lo, phi.lo, 2, MPFR_RNDD);
        mpfr_mul_ui(term1.hi, phi.hi, 2, MPFR_RNDU);
        miv_mul(&term2, &sin_h, &beta);
        mpfr_mul_ui(term2.lo, term2.lo, 4, MPFR_RNDD);
        mpfr_mul_ui(term2.hi, term2.hi, 4, MPFR_RNDU);
        miv_add(&p_hull, &term1, &term2);

        miv_sub(&diff, &p_hull, &perim6);
        if (!miv_finite(&diff) || mpfr_sgn(diff.lo) <= 0) { ok = 0; break; }
        if (mpfr_cmp(diff.lo, min_margin) < 0) mpfr_set(min_margin, diff.lo, MPFR_RNDD);
        mpfr_set(u_lo, u_hi, MPFR_RNDD);
    }

    mpfr_t lb6_r1, lb7_r1;
    mpfr_init2(lb6_r1, PREC); mpfr_init2(lb7_r1, PREC);
    mpfr_set(u_iv.lo, u_start, MPFR_RNDD); mpfr_set(u_iv.hi, u_end, MPFR_RNDU);
    miv_rattler_face_sum_lb(lb6_r1, 6, 1, &u_iv);
    miv_rattler_face_sum_lb(lb7_r1, 7, 1, &u_iv);

    double elapsed_ms = now_ms() - t0;
    printf("{\n");
    printf("  \"mode\": \"verify_rattler_lemmas_mpfr_128bit\",\n");
    printf("  \"formula\": \"P(h(t),t)=2*acos((cos(t)-sin^2(h))/cos^2(h))+4*sin(h)*acos(tan(h)*tan(t/2)), h(t)=acos(cos(t)/cos(t/2))\",\n");
    printf("  \"u_domain\": [\"3/5\", \"628094415072/1000000000000\"],\n");
    printf("  \"subintervals\": %d,\n", NSUB);
    printf("  \"cap_6gon_le_1_proved\": %s,\n", ok ? "true" : "false");
    printf("  \"min_perimeter_margin_rad\": %.10f,\n", mpfr_get_d(min_margin, MPFR_RNDD));
    printf("  \"max_t_plus_2h_rad\": %.10f,\n", mpfr_get_d(max_t_plus_2h, MPFR_RNDU));
    printf("  \"disjoint_cap_lb_L6_r1_rad\": %.10f,\n", mpfr_get_d(lb6_r1, MPFR_RNDD));
    printf("  \"disjoint_cap_lb_L7_r1_rad\": %.10f,\n", mpfr_get_d(lb7_r1, MPFR_RNDD));
    printf("  \"elapsed_ms\": %.3f\n", elapsed_ms);
    printf("}\n");

    mpfr_clear(lb6_r1); mpfr_clear(lb7_r1);
    mpfr_clear(u_start); mpfr_clear(u_end); mpfr_clear(span);
    mpfr_clear(min_margin); mpfr_clear(max_t_plus_2h); mpfr_clear(u_lo); mpfr_clear(u_hi);
    miv_clear(&u_iv); miv_clear(&one); miv_clear(&t_iv); miv_clear(&half_t);
    miv_clear(&cos_ht); miv_clear(&sin_ht); miv_clear(&cos_h); miv_clear(&h_iv);
    miv_clear(&two_h); miv_clear(&t_plus_2h); miv_clear(&cos_h_sq); miv_clear(&sin_h_sq);
    miv_clear(&sin_h); miv_clear(&num1); miv_clear(&arg1); miv_clear(&phi);
    miv_clear(&tan_h); miv_clear(&tan_ht); miv_clear(&arg2); miv_clear(&beta);
    miv_clear(&term1); miv_clear(&term2); miv_clear(&p_hull); miv_clear(&perim6); miv_clear(&diff);
    return ok ? 0 : 1;
}

/* ---------------- Independent Planar Code Decoder ---------------- */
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
} Graph;

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int decode_pc_hex(const char *hex, Graph *g) {
    size_t slen = strlen(hex);
    if (slen < 4 || (slen & 1)) return 0;
    size_t blen = slen / 2;
    if (blen > 512) return 0;
    unsigned char raw[512];
    for (size_t i = 0; i < blen; ++i) {
        int hi = hex_val(hex[2 * i]), lo = hex_val(hex[2 * i + 1]);
        if (hi < 0 || lo < 0) return 0;
        raw[i] = (unsigned char)((hi << 4) | lo);
    }

    memset(g, 0, sizeof(*g));
    int n = raw[0];
    if (n < 4 || n >= MAXN) return 0;
    g->n = n;
    size_t pos = 1;
    int sum_deg = 0;
    for (int i = 0; i < n; ++i) {
        int d = 0;
        uint32_t mask = 0;
        while (pos < blen && raw[pos] != 0) {
            int v = (int)raw[pos++] - 1;
            if (v < 0 || v >= n || v == i || (mask & (1U << v)) || d >= MAXDEG) return 0;
            mask |= (1U << v);
            g->nbr[i][d++] = v;
        }
        if (pos >= blen || raw[pos] != 0) return 0;
        pos++;
        if (d < 3 || d > MAXDEG) return 0;
        g->deg[i] = d;
        g->adj_mask[i] = mask;
        sum_deg += d;
    }
    if (pos != blen || (sum_deg & 1)) return 0;
    g->e = sum_deg >> 1;

    uint8_t used[MAXN][MAXDEG];
    memset(used, 0, sizeof(used));
    for (int u = 0; u < n; ++u) {
        for (int idx = 0; idx < g->deg[u]; ++idx) {
            if (used[u][idx]) continue;
            if (g->f_total >= MAXF) return 0;
            int fid = g->f_total++;
            int cu = u, cidx = idx, flen = 0;
            while (!used[cu][cidx]) {
                used[cu][cidx] = 1;
                if (flen >= 7) return 0;
                g->fverts[fid][flen] = cu;
                int v = g->nbr[cu][cidx];
                int dv = g->deg[v], p = -1;
                for (int t = 0; t < dv; ++t) if (g->nbr[v][t] == cu) { p = t; break; }
                if (p < 0) return 0;
                cidx = (p == 0) ? (dv - 1) : (p - 1);
                cu = v;
                flen++;
            }
            if (flen < 3 || flen > 7 || cu != u || cidx != idx) return 0;
            g->flen[fid] = flen;
            g->f_cnt[flen]++;
            if (flen > g->max_f) g->max_f = flen;
        }
    }
    if (g->n - g->e + g->f_total != 2) return 0;

    for (int v = 0; v < g->n; ++v)
        for (int r = 0; r < MAXDEG; ++r) g->v_sector_var[v][r] = -2;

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
            if (k >= MAXDEG) return 0;
            g->v_inc_var[v][k] = g->face_var_idx[fid][t];
            g->v_inc_face[v][k] = fid;
            g->v_inc_fpos[v][k] = t;
            int b_next = g->fverts[fid][(t + 1) % L];
            for (int r = 0; r < g->deg[v]; ++r) {
                if (g->nbr[v][r] == b_next) {
                    g->v_sector_var[v][r] = g->face_var_idx[fid][t];
                    break;
                }
            }
            if (L == 3) g->v_tri_count[v]++;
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

/* Verify that claimed [u_lo, u_hi] encloses the exact Lean-proved interval for graph g */
static int check_u_enclosure_strict(const Graph *g, const MIval *u_iv) {
    if (!miv_finite(u_iv) || miv_empty(u_iv)) return 0;
    const MIval *req_lo = (g->f_cnt[7] > 0) ? &G_U_MIN_F7 : &G_U_MIN_F6;
    if (mpfr_cmp(u_iv->lo, req_lo->lo) > 0) return 0;
    if (mpfr_cmp(u_iv->hi, G_U_MAX_D.hi) < 0) return 0;
    return 1;
}

typedef struct {
    MIval var[MAXCORNERS];
} MAngleBox;

/* ---------------- Stage 1: 100% Exact GMP Rational Farkas Verifier ---------------- */
typedef struct {
    int idx;
    double val;
} YPair;

static int verify_s1_exact_mpq(
    const Graph *g,
    const MIval *u_iv,
    const YPair *yp,
    int n_yp,
    int poly_flags,
    const MAngleBox *opt_box)
{
    int nvars = 1 + g->n_vars;
    if (nvars > MAX_LP_VARS) return 0;

    MIval a_iv, tsq_iv;
    miv_init(&a_iv); miv_init(&tsq_iv);
    miv_alpha(&a_iv, u_iv);
    miv_theta_sq(&tsq_iv, u_iv);

    mpq_t q_a_lo, q_a_hi, q_2a_hi, q_2tsq_hi, q_pi_lo, q_pi_hi, q_2pi_lo, q_2pi_hi;
    mpq_init(q_a_lo); mpq_init(q_a_hi); mpq_init(q_2a_hi); mpq_init(q_2tsq_hi);
    mpq_init(q_pi_lo); mpq_init(q_pi_hi); mpq_init(q_2pi_lo); mpq_init(q_2pi_hi);

    mpfr_to_mpq_exact(q_a_lo, a_iv.lo);
    mpfr_to_mpq_exact(q_a_hi, a_iv.hi);
    mpq_add(q_2a_hi, q_a_hi, q_a_hi);
    mpfr_to_mpq_exact(q_2tsq_hi, tsq_iv.hi);
    mpq_add(q_2tsq_hi, q_2tsq_hi, q_2tsq_hi);
    mpfr_to_mpq_exact(q_pi_lo, G_PI.lo);
    mpfr_to_mpq_exact(q_pi_hi, G_PI.hi);
    mpfr_to_mpq_exact(q_2pi_lo, G_TWO_PI.lo);
    mpfr_to_mpq_exact(q_2pi_hi, G_TWO_PI.hi);

    miv_clear(&a_iv); miv_clear(&tsq_iv);

    int is_quad[MAX_LP_VARS];
    memset(is_quad, 0, sizeof(is_quad));
    for (int fid = 0; fid < g->f_total; ++fid) {
        if (g->flen[fid] == 4) {
            is_quad[1 + g->face_var_idx[fid][0]] = 1;
            is_quad[1 + g->face_var_idx[fid][1]] = 1;
        }
    }

    mpq_t lb[MAX_LP_VARS], ub[MAX_LP_VARS], r_vec[MAX_LP_VARS];
    for (int j = 0; j < nvars; ++j) {
        mpq_init(lb[j]); mpq_init(ub[j]); mpq_init(r_vec[j]);
        mpq_set(lb[j], q_a_lo);
        if (j == 0) mpq_set(ub[j], q_a_hi);
        else {
            mpq_set(ub[j], is_quad[j] ? q_2a_hi : q_pi_hi);
            if (opt_box) {
                mpq_t blo, bhi; mpq_init(blo); mpq_init(bhi);
                mpfr_to_mpq_exact(blo, opt_box->var[j - 1].lo);
                mpfr_to_mpq_exact(bhi, opt_box->var[j - 1].hi);
                if (mpq_cmp(blo, lb[j]) > 0) mpq_set(lb[j], blo);
                if (mpq_cmp(bhi, ub[j]) < 0) mpq_set(ub[j], bhi);
                mpq_clear(blo); mpq_clear(bhi);
            }
        }
        mpq_set_ui(r_vec[j], 0, 1);
    }

    static int A[MAX_LP_ROWS][MAX_LP_VARS];
    static mpq_t b[MAX_LP_ROWS];
    int nrows = 0;
    for (int i = 0; i < MAX_LP_ROWS; ++i) mpq_init(b[i]);

    /* 1. Vertex angle sums == 2*pi */
    for (int v = 0; v < g->n; ++v) {
        if (nrows + 2 > MAX_LP_ROWS) break;
        memset(A[nrows], 0, (size_t)nvars * sizeof(int));
        A[nrows][0] = g->v_tri_count[v];
        for (int k = 0; k < g->v_inc_count[v]; ++k) {
            int vi = g->v_inc_var[v][k];
            if (vi >= 0) A[nrows][1 + vi] += 1;
        }
        mpq_set(b[nrows], q_2pi_hi);
        nrows++;

        for (int j = 0; j < nvars; ++j) A[nrows][j] = -A[nrows - 1][j];
        mpq_neg(b[nrows], q_2pi_lo);
        nrows++;
    }

    /* 2. Variable-to-alpha couplings */
    for (int j = 1; j < nvars; ++j) {
        if (nrows >= MAX_LP_ROWS) break;
        memset(A[nrows], 0, (size_t)nvars * sizeof(int));
        A[nrows][0] = 1; A[nrows][j] = -1;
        mpq_set_ui(b[nrows], 0, 1);
        nrows++;
        if (is_quad[j] && nrows < MAX_LP_ROWS) {
            memset(A[nrows], 0, (size_t)nvars * sizeof(int));
            A[nrows][0] = -2; A[nrows][j] = 1;
            mpq_set_ui(b[nrows], 0, 1);
            nrows++;
        }
    }

    /* Precompute exact MPFR upper bounds for P1a and P1b */
    mpfr_t cap_ub[8], reg_ub[8];
    for (int L = 5; L <= 7; ++L) {
        mpfr_init2(cap_ub[L], PREC);
        mpfr_init2(reg_ub[L], PREC);
        miv_cap_sum_ub(cap_ub[L], L, u_iv);
        miv_reg_poly_sum_ub(reg_ub[L], L, u_iv);
    }

    /* 3. Face constraints (exact row order matching m2_geometric_refuter_v2.c) */
    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 4) {
            if (nrows + 2 > MAX_LP_ROWS) break;
            int j0 = 1 + g->face_var_idx[fid][0];
            int j1 = 1 + g->face_var_idx[fid][1];
            memset(A[nrows], 0, (size_t)nvars * sizeof(int));
            A[nrows][0] = 3; A[nrows][j0] = -1; A[nrows][j1] = -1;
            mpq_set_ui(b[nrows], 0, 1);
            nrows++;

            memset(A[nrows], 0, (size_t)nvars * sizeof(int));
            A[nrows][j0] = 1; A[nrows][j1] = 1;
            mpq_set(b[nrows], q_2tsq_hi);
            nrows++;
        } else if (L >= 5) {
            /* Girard lower bound: -sum x_c <= -(L-2)*pi_lo */
            if (nrows < MAX_LP_ROWS) {
                memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                for (int t = 0; t < L; ++t) A[nrows][1 + g->face_var_idx[fid][t]] -= 1;
                mpq_t lm2; mpq_init(lm2);
                mpq_set_si(lm2, -(L - 2), 1);
                mpq_mul(b[nrows], lm2, q_pi_lo);
                mpq_clear(lm2);
                nrows++;
            }

            /* Track B P1a: Spherical cap area upper bound (L=5,6) */
            if ((poly_flags & PF_P1A_CAP_UB) && (L == 5 || L == 6) && nrows < MAX_LP_ROWS) {
                memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                for (int t = 0; t < L; ++t) A[nrows][1 + g->face_var_idx[fid][t]] += 1;
                mpfr_to_mpq_exact(b[nrows], cap_ub[L]);
                nrows++;
            }

            /* Track B P1b: Regular spherical L-gon area upper bound (L=5,6,7) */
            if ((poly_flags & PF_P1B_REG_UB) && (L == 5 || L == 6 || L == 7) && nrows < MAX_LP_ROWS) {
                memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                for (int t = 0; t < L; ++t) A[nrows][1 + g->face_var_idx[fid][t]] += 1;
                mpfr_to_mpq_exact(b[nrows], reg_ub[L]);
                nrows++;
            }

            /* Track B P2a: MPFR-proved 5-gon angle sum lower bound (-sum <= -1071/100) */
            if ((poly_flags & PF_P2A_5GON_LB) && L == 5 && nrows < MAX_LP_ROWS) {
                memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                for (int t = 0; t < 5; ++t) A[nrows][1 + g->face_var_idx[fid][t]] -= 1;
                mpq_neg(b[nrows], Q_5GON_SUM_LB);
                nrows++;
            }

            /* Track B P2b: MPFR-proved 5-gon adjacent-angle pair bounds */
            if ((poly_flags & PF_P2B_5GON_ADJ) && L == 5) {
                for (int t = 0; t < 5; ++t) {
                    if (nrows + 2 > MAX_LP_ROWS) break;
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % 5];
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][j0] = -1; A[nrows][j1] = -1;
                    mpq_neg(b[nrows], Q_5GON_ADJ_LB);
                    nrows++;

                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][j0] = 1; A[nrows][j1] = 1;
                    mpq_set(b[nrows], Q_5GON_ADJ_UB);
                    nrows++;
                }
            }

            /* Track B P4: Universal 3-edge chain adjacent-angle lower bound (all L >= 5):
             * 3*alpha - th_i - th_{i+1} <= 0 */
            if (poly_flags & PF_P4_CHAIN_ADJ) {
                for (int t = 0; t < L; ++t) {
                    if (nrows >= MAX_LP_ROWS) break;
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % L];
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][0] = 3; A[nrows][j0] = -1; A[nrows][j1] = -1;
                    mpq_set_ui(b[nrows], 0, 1);
                    nrows++;
                }
            }

            /* M7a Track E P5: MPFR-proved 4-edge chain 3-angle lower bound (all L >= 5) */
            if (poly_flags & PF_P5_4CHAIN_LB) {
                for (int t = 0; t < L; ++t) {
                    if (nrows >= MAX_LP_ROWS) break;
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % L];
                    int j2 = 1 + g->face_var_idx[fid][(t + 2) % L];
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][j0] = -1; A[nrows][j1] = -1; A[nrows][j2] = -1;
                    mpq_neg(b[nrows], Q_P5_CHAIN_LB);
                    nrows++;
                }
            }

            /* M7a Track E P6: MPFR-proved closed 6-gon bounds (exact row order match) */
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6) {
                if (nrows < MAX_LP_ROWS) {
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    for (int t = 0; t < 6; ++t) A[nrows][1 + g->face_var_idx[fid][t]] -= 1;
                    mpq_neg(b[nrows], Q_6GON_SUM_LB);
                    nrows++;
                }
                for (int t = 0; t < 6; ++t) {
                    if (nrows + 4 > MAX_LP_ROWS) break;
                    int j0 = 1 + g->face_var_idx[fid][t];
                    int j1 = 1 + g->face_var_idx[fid][(t + 1) % 6];
                    int j2 = 1 + g->face_var_idx[fid][(t + 2) % 6];
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][j0] = -1; A[nrows][j1] = -1;
                    mpq_neg(b[nrows], Q_6GON_ADJ_LB);
                    nrows++;
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][j0] = 1; A[nrows][j1] = 1;
                    mpq_set(b[nrows], Q_6GON_ADJ_UB);
                    nrows++;
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][j0] = -1; A[nrows][j1] = -1; A[nrows][j2] = -1;
                    mpq_neg(b[nrows], Q_6GON_TRI_LB);
                    nrows++;
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][j0] = 1; A[nrows][j1] = 1; A[nrows][j2] = 1;
                    mpq_set(b[nrows], Q_6GON_TRI_UB);
                    nrows++;
                }
                for (int p = 0; p < 2; ++p) {
                    if (nrows >= MAX_LP_ROWS) break;
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    A[nrows][1 + g->face_var_idx[fid][p]] = -1;
                    A[nrows][1 + g->face_var_idx[fid][p + 2]] = -1;
                    A[nrows][1 + g->face_var_idx[fid][p + 4]] = -1;
                    mpq_neg(b[nrows], Q_6GON_ALT_LB);
                    nrows++;
                }
            }
            if ((poly_flags & PF_RATTLER_OCC) && g->face_min_rattlers[fid] > 0 && nrows < MAX_LP_ROWS) {
                mpfr_t rat_lb; mpfr_init2(rat_lb, PREC);
                miv_rattler_face_sum_lb(rat_lb, L, g->face_min_rattlers[fid], u_iv);
                if (mpfr_sgn(rat_lb) > 0) {
                    memset(A[nrows], 0, (size_t)nvars * sizeof(int));
                    for (int t = 0; t < L; ++t) A[nrows][1 + g->face_var_idx[fid][t]] -= 1;
                    mpfr_to_mpq_exact(b[nrows], rat_lb);
                    mpq_neg(b[nrows], b[nrows]);
                    nrows++;
                }
                mpfr_clear(rat_lb);
            }
        }
    }

    for (int L = 5; L <= 7; ++L) { mpfr_clear(cap_ub[L]); mpfr_clear(reg_ub[L]); }

    /* Exact rational Farkas check */
    mpq_t yb, lhs, yq, term, prod;
    mpq_init(yb); mpq_init(lhs); mpq_init(yq); mpq_init(term); mpq_init(prod);
    mpq_set_ui(yb, 0, 1);
    mpq_set_ui(lhs, 0, 1);

    int ok = 1;
    for (int k = 0; k < n_yp; ++k) {
        int idx = yp[k].idx;
        double val = yp[k].val;
        if (idx < 0 || idx >= nrows || !isfinite(val) || val < 0.0) { ok = 0; break; }
        if (val == 0.0) continue;
        mpq_set_d(yq, val);
        mpq_mul(prod, yq, b[idx]);
        mpq_add(yb, yb, prod);
        for (int j = 0; j < nvars; ++j) {
            if (A[idx][j] == 0) continue;
            mpq_set_si(term, A[idx][j], 1);
            mpq_mul(prod, yq, term);
            mpq_add(r_vec[j], r_vec[j], prod);
        }
    }

    if (ok) {
        for (int j = 0; j < nvars; ++j) {
            int sgn = mpq_sgn(r_vec[j]);
            if (sgn > 0) {
                mpq_mul(prod, r_vec[j], lb[j]);
                mpq_add(lhs, lhs, prod);
            } else if (sgn < 0) {
                mpq_mul(prod, r_vec[j], ub[j]);
                mpq_add(lhs, lhs, prod);
            }
        }
        /* Strictly certified iff lhs > yb in EXACT rational arithmetic! */
        ok = (mpq_cmp(lhs, yb) > 0) ? 1 : 0;
    }

    mpq_clear(yb); mpq_clear(lhs); mpq_clear(yq); mpq_clear(term); mpq_clear(prod);
    for (int i = 0; i < MAX_LP_ROWS; ++i) mpq_clear(b[i]);
    for (int j = 0; j < nvars; ++j) { mpq_clear(lb[j]); mpq_clear(ub[j]); mpq_clear(r_vec[j]); }
    mpq_clear(q_a_lo); mpq_clear(q_a_hi); mpq_clear(q_2a_hi); mpq_clear(q_2tsq_hi);
    mpq_clear(q_pi_lo); mpq_clear(q_pi_hi); mpq_clear(q_2pi_lo); mpq_clear(q_2pi_hi);
    return ok;
}

/* ---------------- Stage 2: 128-bit MPFR Angle Propagation ---------------- */

static void mab_init(MAngleBox *box, int nvars) {
    for (int i = 0; i < nvars; ++i) miv_init(&box->var[i]);
}
static void mab_clear(MAngleBox *box, int nvars) {
    for (int i = 0; i < nvars; ++i) miv_clear(&box->var[i]);
}
static void mab_copy(MAngleBox *dst, const MAngleBox *src, int nvars) {
    for (int i = 0; i < nvars; ++i) miv_set(&dst->var[i], &src->var[i]);
}

static void init_mangle_box(const Graph *g, const MIval *u_iv, MAngleBox *box) {
    MIval a_iv, two_a, gen;
    miv_init(&a_iv); miv_init(&two_a); miv_init(&gen);
    miv_alpha(&a_iv, u_iv);
    mpfr_set(two_a.lo, a_iv.lo, MPFR_RNDD);
    mpfr_mul_ui(two_a.hi, a_iv.hi, 2, MPFR_RNDU);
    mpfr_set(gen.lo, a_iv.lo, MPFR_RNDD);
    mpfr_set(gen.hi, G_PI.hi, MPFR_RNDU);

    for (int fid = 0; fid < g->f_total; ++fid) {
        int L = g->flen[fid];
        if (L == 4) {
            miv_set(&box->var[g->face_var_idx[fid][0]], &two_a);
            miv_set(&box->var[g->face_var_idx[fid][1]], &two_a);
        } else if (L >= 5) {
            for (int t = 0; t < L; ++t) miv_set(&box->var[g->face_var_idx[fid][t]], &gen);
        }
    }
    miv_clear(&a_iv); miv_clear(&two_a); miv_clear(&gen);
}

/* Returns: 1 = still feasible, -1 = CERTIFIED mathematical contradiction, 0 = inconclusive */
static int propagate_mangles(const Graph *g, const MIval *u_iv, int poly_flags, MAngleBox *box) {
    MIval a_iv, sum, rest, req, nv, p1, p0, sum_target, adj_target;
    miv_init(&a_iv); miv_init(&sum); miv_init(&rest); miv_init(&req); miv_init(&nv);
    miv_init(&p1); miv_init(&p0); miv_init(&sum_target); miv_init(&adj_target);
    miv_alpha(&a_iv, u_iv);

    mpfr_t cap_ub[8], reg_ub[8];
    for (int L = 5; L <= 7; ++L) {
        mpfr_init2(cap_ub[L], PREC);
        mpfr_init2(reg_ub[L], PREC);
        if (poly_flags & PF_P1A_CAP_UB) miv_cap_sum_ub(cap_ub[L], L, u_iv);
        if (poly_flags & PF_P1B_REG_UB) miv_reg_poly_sum_ub(reg_ub[L], L, u_iv);
    }
    mpfr_set(adj_target.lo, G_5GON_ADJ_LB.lo, MPFR_RNDD);
    mpfr_set(adj_target.hi, G_5GON_ADJ_UB.hi, MPFR_RNDU);

    int status = 1;
    for (int sweep = 0; sweep < 48; ++sweep) {
        int changed = 0;
        /* 1. Vertex sums == 2*pi */
        for (int v = 0; v < g->n; ++v) {
            int cnt = g->v_inc_count[v];
            miv_set_pt_d(&sum, 0.0);
            for (int k = 0; k < cnt; ++k) {
                int vi = g->v_inc_var[v][k];
                miv_add(&sum, &sum, (vi < 0) ? &a_iv : &box->var[vi]);
            }
            if (!miv_finite(&sum)) { status = 0; goto done; }
            if (mpfr_cmp(sum.hi, G_TWO_PI.lo) < 0 || mpfr_cmp(sum.lo, G_TWO_PI.hi) > 0) {
                status = -1; goto done;
            }
            for (int k = 0; k < cnt; ++k) {
                int vi = g->v_inc_var[v][k];
                if (vi < 0) continue;
                miv_set_pt_d(&rest, 0.0);
                for (int j = 0; j < cnt; ++j) {
                    if (j == k) continue;
                    int vj = g->v_inc_var[v][j];
                    miv_add(&rest, &rest, (vj < 0) ? &a_iv : &box->var[vj]);
                }
                miv_sub(&req, &G_TWO_PI, &rest);
                miv_inter(&nv, &box->var[vi], &req);
                if (!miv_finite(&nv)) { status = 0; goto done; }
                if (miv_empty(&nv)) { status = -1; goto done; }
                if (mpfr_cmp(nv.lo, box->var[vi].lo) > 0 || mpfr_cmp(nv.hi, box->var[vi].hi) < 0) {
                    mpfr_t dl, dh;
                    mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                    mpfr_sub(dl, nv.lo, box->var[vi].lo, MPFR_RNDN);
                    mpfr_sub(dh, box->var[vi].hi, nv.hi, MPFR_RNDN);
                    if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                    mpfr_clear(dl); mpfr_clear(dh);
                    miv_set(&box->var[vi], &nv);
                }
            }
        }

        /* 2. Exact spherical rhombus coupling */
        for (int fid = 0; fid < g->f_total; ++fid) {
            if (g->flen[fid] != 4) continue;
            int v0 = g->face_var_idx[fid][0], v1 = g->face_var_idx[fid][1];
            int rc = miv_rhombus_partner(&p1, u_iv, &box->var[v0]);
            if (rc == -1) { status = -1; goto done; }
            if (rc == 1) {
                miv_inter(&nv, &box->var[v1], &p1);
                if (miv_empty(&nv)) { status = -1; goto done; }
                if (miv_finite(&nv)) {
                    mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                    mpfr_sub(dl, nv.lo, box->var[v1].lo, MPFR_RNDN);
                    mpfr_sub(dh, box->var[v1].hi, nv.hi, MPFR_RNDN);
                    if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                    mpfr_clear(dl); mpfr_clear(dh);
                    miv_set(&box->var[v1], &nv);
                }
            }
            rc = miv_rhombus_partner(&p0, u_iv, &box->var[v1]);
            if (rc == -1) { status = -1; goto done; }
            if (rc == 1) {
                miv_inter(&nv, &box->var[v0], &p0);
                if (miv_empty(&nv)) { status = -1; goto done; }
                if (miv_finite(&nv)) {
                    mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                    mpfr_sub(dl, nv.lo, box->var[v0].lo, MPFR_RNDN);
                    mpfr_sub(dh, box->var[v0].hi, nv.hi, MPFR_RNDN);
                    if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                    mpfr_clear(dl); mpfr_clear(dh);
                    miv_set(&box->var[v0], &nv);
                }
            }
        }

        /* 3. Girard + Track B face constraints in STRICT 128-bit MPFR */
        for (int fid = 0; fid < g->f_total; ++fid) {
            int L = g->flen[fid];
            if (L < 5) continue;
            mpfr_mul_ui(sum_target.lo, G_PI.lo, (unsigned long)(L - 2), MPFR_RNDD);
            if ((poly_flags & PF_P2A_5GON_LB) && L == 5 && mpfr_cmp(G_5GON_SUM_LB.lo, sum_target.lo) > 0) {
                mpfr_set(sum_target.lo, G_5GON_SUM_LB.lo, MPFR_RNDD);
            }
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6 && mpfr_cmp(G_6GON_SUM_LB.lo, sum_target.lo) > 0) {
                mpfr_set(sum_target.lo, G_6GON_SUM_LB.lo, MPFR_RNDD);
            }
            if ((poly_flags & PF_RATTLER_OCC) && g->face_min_rattlers[fid] > 0) {
                mpfr_t rat_lb; mpfr_init2(rat_lb, PREC);
                miv_rattler_face_sum_lb(rat_lb, L, g->face_min_rattlers[fid], u_iv);
                if (mpfr_cmp(rat_lb, sum_target.lo) > 0) mpfr_set(sum_target.lo, rat_lb, MPFR_RNDD);
                mpfr_clear(rat_lb);
            }
            mpfr_mul_ui(sum_target.hi, G_PI.hi, (unsigned long)L, MPFR_RNDU);
            if ((poly_flags & PF_P1A_CAP_UB) && (L == 5 || L == 6) && mpfr_cmp(cap_ub[L], sum_target.hi) < 0) {
                mpfr_set(sum_target.hi, cap_ub[L], MPFR_RNDU);
            }
            if ((poly_flags & PF_P1B_REG_UB) && (L == 5 || L == 6 || L == 7) && mpfr_cmp(reg_ub[L], sum_target.hi) < 0) {
                mpfr_set(sum_target.hi, reg_ub[L], MPFR_RNDU);
            }

            miv_set_pt_d(&sum, 0.0);
            for (int t = 0; t < L; ++t) miv_add(&sum, &sum, &box->var[g->face_var_idx[fid][t]]);
            if (!miv_finite(&sum)) { status = 0; goto done; }
            if (mpfr_cmp(sum.hi, sum_target.lo) < 0 || mpfr_cmp(sum.lo, sum_target.hi) > 0) {
                status = -1; goto done;
            }
            for (int t = 0; t < L; ++t) {
                int vi = g->face_var_idx[fid][t];
                miv_set_pt_d(&rest, 0.0);
                for (int j = 0; j < L; ++j) {
                    if (j == t) continue;
                    miv_add(&rest, &rest, &box->var[g->face_var_idx[fid][j]]);
                }
                miv_sub(&req, &sum_target, &rest);
                miv_inter(&nv, &box->var[vi], &req);
                if (!miv_finite(&nv)) { status = 0; goto done; }
                if (miv_empty(&nv)) { status = -1; goto done; }
                if (mpfr_cmp(nv.lo, box->var[vi].lo) > 0 || mpfr_cmp(nv.hi, box->var[vi].hi) < 0) {
                    mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                    mpfr_sub(dl, nv.lo, box->var[vi].lo, MPFR_RNDN);
                    mpfr_sub(dh, box->var[vi].hi, nv.hi, MPFR_RNDN);
                    if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                    mpfr_clear(dl); mpfr_clear(dh);
                    miv_set(&box->var[vi], &nv);
                }
            }

            /* Track B P2b: 5-gon adjacent pair propagation */
            if ((poly_flags & PF_P2B_5GON_ADJ) && L == 5) {
                for (int t = 0; t < 5; ++t) {
                    int v0 = g->face_var_idx[fid][t];
                    int v1 = g->face_var_idx[fid][(t + 1) % 5];
                    miv_add(&sum, &box->var[v0], &box->var[v1]);
                    if (!miv_finite(&sum)) { status = 0; goto done; }
                    if (mpfr_cmp(sum.hi, adj_target.lo) < 0 || mpfr_cmp(sum.lo, adj_target.hi) > 0) {
                        status = -1; goto done;
                    }
                    miv_sub(&req, &adj_target, &box->var[v0]);
                    miv_inter(&nv, &box->var[v1], &req);
                    if (miv_empty(&nv)) { status = -1; goto done; }
                    if (miv_finite(&nv)) {
                        mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                        mpfr_sub(dl, nv.lo, box->var[v1].lo, MPFR_RNDN);
                        mpfr_sub(dh, box->var[v1].hi, nv.hi, MPFR_RNDN);
                        if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                        mpfr_clear(dl); mpfr_clear(dh);
                        miv_set(&box->var[v1], &nv);
                    }
                    miv_sub(&req, &adj_target, &box->var[v1]);
                    miv_inter(&nv, &box->var[v0], &req);
                    if (miv_empty(&nv)) { status = -1; goto done; }
                    if (miv_finite(&nv)) {
                        mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                        mpfr_sub(dl, nv.lo, box->var[v0].lo, MPFR_RNDN);
                        mpfr_sub(dh, box->var[v0].hi, nv.hi, MPFR_RNDN);
                        if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                        mpfr_clear(dl); mpfr_clear(dh);
                        miv_set(&box->var[v0], &nv);
                    }
                }
            }

            /* Track B P4: Universal 3-edge chain nonlinear bound for ALL L >= 5:
             * cot(th_a/2)*cot(th_b/2) <= u ==> th_b >= 2*atan(cot(th_a_hi/2) / u_hi) */
            if (poly_flags & PF_P4_CHAIN_ADJ) {
                mpfr_t half_hi, c_lo, s_hi, cot_lo, ratio_lo, at_lo, req_lo, dl;
                mpfr_init2(half_hi, PREC); mpfr_init2(c_lo, PREC); mpfr_init2(s_hi, PREC);
                mpfr_init2(cot_lo, PREC); mpfr_init2(ratio_lo, PREC); mpfr_init2(at_lo, PREC);
                mpfr_init2(req_lo, PREC); mpfr_init2(dl, PREC);
                for (int t = 0; t < L; ++t) {
                    int pairs[2][2] = {
                        { g->face_var_idx[fid][t], g->face_var_idx[fid][(t + 1) % L] },
                        { g->face_var_idx[fid][(t + 1) % L], g->face_var_idx[fid][t] }
                    };
                    for (int dir = 0; dir < 2; ++dir) {
                        int va = pairs[dir][0], vb = pairs[dir][1];
                        if (mpfr_sgn(box->var[va].hi) > 0 && mpfr_cmp(box->var[va].hi, G_PI.lo) < 0) {
                            mpfr_div_ui(half_hi, box->var[va].hi, 2, MPFR_RNDU);
                            mpfr_cos(c_lo, half_hi, MPFR_RNDD);
                            mpfr_sin(s_hi, half_hi, MPFR_RNDU);
                            if (mpfr_sgn(c_lo) > 0 && mpfr_sgn(s_hi) > 0 && mpfr_sgn(u_iv->hi) > 0) {
                                mpfr_div(cot_lo, c_lo, s_hi, MPFR_RNDD);
                                mpfr_div(ratio_lo, cot_lo, u_iv->hi, MPFR_RNDD);
                                mpfr_atan(at_lo, ratio_lo, MPFR_RNDD);
                                mpfr_mul_ui(req_lo, at_lo, 2, MPFR_RNDD);
                                if (mpfr_number_p(req_lo) && mpfr_cmp(req_lo, box->var[vb].lo) > 0) {
                                    if (mpfr_cmp(req_lo, box->var[vb].hi) > 0) {
                                        mpfr_clear(half_hi); mpfr_clear(c_lo); mpfr_clear(s_hi);
                                        mpfr_clear(cot_lo); mpfr_clear(ratio_lo); mpfr_clear(at_lo);
                                        mpfr_clear(req_lo); mpfr_clear(dl);
                                        status = -1;
                                        goto done;
                                    }
                                    mpfr_sub(dl, req_lo, box->var[vb].lo, MPFR_RNDN);
                                    if (mpfr_cmp_d(dl, 1e-12) > 0) changed = 1;
                                    mpfr_set(box->var[vb].lo, req_lo, MPFR_RNDD);
                                }
                            }
                        }
                    }
                }
                mpfr_clear(half_hi); mpfr_clear(c_lo); mpfr_clear(s_hi);
                mpfr_clear(cot_lo); mpfr_clear(ratio_lo); mpfr_clear(at_lo);
                mpfr_clear(req_lo); mpfr_clear(dl);
            }

            /* M7a Track E P5: 4-edge chain 3-angle lower bound propagation (all L >= 5) */
            if (poly_flags & PF_P5_4CHAIN_LB) {
                MIval p5_t; miv_init(&p5_t);
                mpfr_set(p5_t.lo, G_P5_CHAIN_LB.lo, MPFR_RNDD);
                mpfr_mul_ui(p5_t.hi, G_PI.hi, 3, MPFR_RNDU);
                for (int t = 0; t < L; ++t) {
                    int vs[3] = { g->face_var_idx[fid][t], g->face_var_idx[fid][(t + 1) % L], g->face_var_idx[fid][(t + 2) % L] };
                    miv_add(&sum, &box->var[vs[0]], &box->var[vs[1]]);
                    miv_add(&sum, &sum, &box->var[vs[2]]);
                    if (!miv_finite(&sum)) { miv_clear(&p5_t); status = 0; goto done; }
                    if (mpfr_cmp(sum.hi, p5_t.lo) < 0) { miv_clear(&p5_t); status = -1; goto done; }
                    for (int k = 0; k < 3; ++k) {
                        miv_add(&rest, &box->var[vs[(k + 1) % 3]], &box->var[vs[(k + 2) % 3]]);
                        miv_sub(&req, &p5_t, &rest);
                        miv_inter(&nv, &box->var[vs[k]], &req);
                        if (miv_empty(&nv)) { miv_clear(&p5_t); status = -1; goto done; }
                        if (miv_finite(&nv)) {
                            mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                            mpfr_sub(dl, nv.lo, box->var[vs[k]].lo, MPFR_RNDN);
                            mpfr_sub(dh, box->var[vs[k]].hi, nv.hi, MPFR_RNDN);
                            if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                            mpfr_clear(dl); mpfr_clear(dh);
                            miv_set(&box->var[vs[k]], &nv);
                        }
                    }
                }
                miv_clear(&p5_t);
            }

            /* M7a Track E P6: Closed 6-gon adj/tri/alt propagation */
            if ((poly_flags & PF_P6_6GON_CERT) && L == 6) {
                MIval adj6_t, tri6_t, alt6_t;
                miv_init(&adj6_t); miv_init(&tri6_t); miv_init(&alt6_t);
                mpfr_set(adj6_t.lo, G_6GON_ADJ_LB.lo, MPFR_RNDD); mpfr_set(adj6_t.hi, G_6GON_ADJ_UB.hi, MPFR_RNDU);
                mpfr_set(tri6_t.lo, G_6GON_TRI_LB.lo, MPFR_RNDD); mpfr_set(tri6_t.hi, G_6GON_TRI_UB.hi, MPFR_RNDU);
                mpfr_set(alt6_t.lo, G_6GON_ALT_LB.lo, MPFR_RNDD); mpfr_mul_ui(alt6_t.hi, G_PI.hi, 3, MPFR_RNDU);
                for (int t = 0; t < 6; ++t) {
                    int v0 = g->face_var_idx[fid][t];
                    int v1 = g->face_var_idx[fid][(t + 1) % 6];
                    int v2 = g->face_var_idx[fid][(t + 2) % 6];
                    miv_add(&sum, &box->var[v0], &box->var[v1]);
                    if (!miv_finite(&sum)) { miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = 0; goto done; }
                    if (mpfr_cmp(sum.hi, adj6_t.lo) < 0 || mpfr_cmp(sum.lo, adj6_t.hi) > 0) {
                        miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = -1; goto done;
                    }
                    miv_sub(&req, &adj6_t, &box->var[v0]); miv_inter(&nv, &box->var[v1], &req);
                    if (miv_empty(&nv)) { miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = -1; goto done; }
                    if (miv_finite(&nv)) {
                        mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                        mpfr_sub(dl, nv.lo, box->var[v1].lo, MPFR_RNDN); mpfr_sub(dh, box->var[v1].hi, nv.hi, MPFR_RNDN);
                        if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                        mpfr_clear(dl); mpfr_clear(dh); miv_set(&box->var[v1], &nv);
                    }
                    miv_sub(&req, &adj6_t, &box->var[v1]); miv_inter(&nv, &box->var[v0], &req);
                    if (miv_empty(&nv)) { miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = -1; goto done; }
                    if (miv_finite(&nv)) {
                        mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                        mpfr_sub(dl, nv.lo, box->var[v0].lo, MPFR_RNDN); mpfr_sub(dh, box->var[v0].hi, nv.hi, MPFR_RNDN);
                        if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                        mpfr_clear(dl); mpfr_clear(dh); miv_set(&box->var[v0], &nv);
                    }
                    int vs[3] = { v0, v1, v2 };
                    miv_add(&sum, &box->var[v0], &box->var[v1]); miv_add(&sum, &sum, &box->var[v2]);
                    if (!miv_finite(&sum)) { miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = 0; goto done; }
                    if (mpfr_cmp(sum.hi, tri6_t.lo) < 0 || mpfr_cmp(sum.lo, tri6_t.hi) > 0) {
                        miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = -1; goto done;
                    }
                    for (int k = 0; k < 3; ++k) {
                        miv_add(&rest, &box->var[vs[(k + 1) % 3]], &box->var[vs[(k + 2) % 3]]);
                        miv_sub(&req, &tri6_t, &rest); miv_inter(&nv, &box->var[vs[k]], &req);
                        if (miv_empty(&nv)) { miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = -1; goto done; }
                        if (miv_finite(&nv)) {
                            mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                            mpfr_sub(dl, nv.lo, box->var[vs[k]].lo, MPFR_RNDN); mpfr_sub(dh, box->var[vs[k]].hi, nv.hi, MPFR_RNDN);
                            if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                            mpfr_clear(dl); mpfr_clear(dh); miv_set(&box->var[vs[k]], &nv);
                        }
                    }
                }
                for (int p = 0; p < 2; ++p) {
                    int vs[3] = { g->face_var_idx[fid][p], g->face_var_idx[fid][p + 2], g->face_var_idx[fid][p + 4] };
                    miv_add(&sum, &box->var[vs[0]], &box->var[vs[1]]); miv_add(&sum, &sum, &box->var[vs[2]]);
                    if (!miv_finite(&sum)) { miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = 0; goto done; }
                    if (mpfr_cmp(sum.hi, alt6_t.lo) < 0) {
                        miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = -1; goto done;
                    }
                    for (int k = 0; k < 3; ++k) {
                        miv_add(&rest, &box->var[vs[(k + 1) % 3]], &box->var[vs[(k + 2) % 3]]);
                        miv_sub(&req, &alt6_t, &rest); miv_inter(&nv, &box->var[vs[k]], &req);
                        if (miv_empty(&nv)) { miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t); status = -1; goto done; }
                        if (miv_finite(&nv)) {
                            mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                            mpfr_sub(dl, nv.lo, box->var[vs[k]].lo, MPFR_RNDN);
                            mpfr_sub(dh, box->var[vs[k]].hi, nv.hi, MPFR_RNDN);
                            if (mpfr_cmp_d(dl, 1e-12) > 0 || mpfr_cmp_d(dh, 1e-12) > 0) changed = 1;
                            mpfr_clear(dl); mpfr_clear(dh); miv_set(&box->var[vs[k]], &nv);
                        }
                    }
                }
                miv_clear(&adj6_t); miv_clear(&tri6_t); miv_clear(&alt6_t);
            }
        }
        if (!changed) break;
    }

done:
    for (int L = 5; L <= 7; ++L) { mpfr_clear(cap_ub[L]); mpfr_clear(reg_ub[L]); }
    miv_clear(&a_iv); miv_clear(&sum); miv_clear(&rest); miv_clear(&req); miv_clear(&nv);
    miv_clear(&p1); miv_clear(&p0); miv_clear(&sum_target); miv_clear(&adj_target);
    return status;
}

static int verify_s2_mpfr(const Graph *g, const MIval *u_iv, int poly_flags, int u_splits) {
    if (u_splits < 0 || u_splits > 10) return 0;
    int n_sub = 1 << u_splits;
    MIval sub_u;
    miv_init(&sub_u);
    mpfr_t span, cur_lo, next_hi, tmp;
    mpfr_init2(span, PREC); mpfr_init2(cur_lo, PREC);
    mpfr_init2(next_hi, PREC); mpfr_init2(tmp, PREC);
    mpfr_sub(span, u_iv->hi, u_iv->lo, MPFR_RNDU);

    MAngleBox box;
    mab_init(&box, g->n_vars);

    int all_refuted = 1;
    mpfr_set(cur_lo, u_iv->lo, MPFR_RNDD);
    for (int s = 0; s < n_sub; ++s) {
        if (s == n_sub - 1) {
            mpfr_set(next_hi, u_iv->hi, MPFR_RNDU);
        } else {
            mpfr_mul_ui(tmp, span, (unsigned long)(s + 1), MPFR_RNDU);
            mpfr_div_ui(tmp, tmp, (unsigned long)n_sub, MPFR_RNDU);
            mpfr_add(next_hi, u_iv->lo, tmp, MPFR_RNDU);
        }
        mpfr_set(sub_u.lo, cur_lo, MPFR_RNDD);
        mpfr_set(sub_u.hi, next_hi, MPFR_RNDU);
        init_mangle_box(g, &sub_u, &box);
        if (propagate_mangles(g, &sub_u, poly_flags, &box) != -1) {
            all_refuted = 0;
            break;
        }
        mpfr_set(cur_lo, next_hi, MPFR_RNDD);
    }

    mab_clear(&box, g->n_vars);
    miv_clear(&sub_u);
    mpfr_clear(span); mpfr_clear(cur_lo); mpfr_clear(next_hi); mpfr_clear(tmp);
    return all_refuted;
}

/* ---------------- Stage 3: 128-bit MPFR 3D Propagation & Verification ---------------- */
static int check_placed_3d_mpfr(const Graph *g, const MIval *u_iv, uint32_t placed, const MVec3 pos[MAXN]) {
    MIval n2, dot;
    miv_init(&n2); miv_init(&dot);
    int res = 1;
    for (int i = 0; i < g->n && res == 1; ++i) {
        if (!((placed >> i) & 1U)) continue;
        mvec_norm2(&n2, &pos[i]);
        if (!miv_finite(&n2)) { res = 0; break; }
        if (mpfr_cmp_d(n2.hi, 1.0 - 1e-9) < 0 || mpfr_cmp_d(n2.lo, 1.0 + 1e-9) > 0) {
            res = -1; break;
        }
        for (int j = i + 1; j < g->n; ++j) {
            if (!((placed >> j) & 1U)) continue;
            mvec_dot(&dot, &pos[i], &pos[j]);
            if (!miv_finite(&dot)) { res = 0; break; }
            if ((g->adj_mask[i] >> j) & 1U) {
                if (mpfr_cmp(dot.hi, u_iv->lo) < 0 || mpfr_cmp(dot.lo, u_iv->hi) > 0) {
                    res = -1; break;
                }
            } else {
                if (mpfr_cmp(dot.lo, u_iv->hi) > 0) {
                    res = -1; break;
                }
            }
        }
    }
    miv_clear(&n2); miv_clear(&dot);
    return res;
}

static int place_triangle_3d_mpfr(MVec3 *pc_out, const MIval *u, const MVec3 *pa, const MVec3 *pb) {
    MIval one, two, one_p_u, c1, two_u, one_p_2u, sq, c2;
    MVec3 sum, crs, t1, t2;
    miv_init(&one); miv_init(&two); miv_init(&one_p_u); miv_init(&c1);
    miv_init(&two_u); miv_init(&one_p_2u); miv_init(&sq); miv_init(&c2);
    mvec_init(&sum); mvec_init(&crs); mvec_init(&t1); mvec_init(&t2);
    miv_set_pt_d(&one, 1.0); miv_set_pt_d(&two, 2.0);
    int ok = 0;
    miv_add(&one_p_u, &one, u);
    if (!miv_div(&c1, u, &one_p_u)) goto done;
    miv_mul(&two_u, &two, u);
    miv_add(&one_p_2u, &one, &two_u);
    if (miv_sqrt(&sq, &one_p_2u) != 1) goto done;
    if (!miv_div(&c2, &sq, &one_p_u)) goto done;
    mvec_add(&sum, pa, pb);
    mvec_cross(&crs, pb, pa);
    mvec_scale(&t1, &c1, &sum);
    mvec_scale(&t2, &c2, &crs);
    mvec_add(pc_out, &t1, &t2);
    ok = 1;
done:
    miv_clear(&one); miv_clear(&two); miv_clear(&one_p_u); miv_clear(&c1);
    miv_clear(&two_u); miv_clear(&one_p_2u); miv_clear(&sq); miv_clear(&c2);
    mvec_clear(&sum); mvec_clear(&crs); mvec_clear(&t1); mvec_clear(&t2);
    return ok;
}

static int place_rhombus_3d_mpfr(MVec3 *pe_out, const MVec3 *pa, const MVec3 *pb, const MVec3 *pc) {
    MVec3 n, scaled;
    MIval n2, bn, two, two_bn, coef;
    mvec_init(&n); mvec_init(&scaled);
    miv_init(&n2); miv_init(&bn); miv_init(&two); miv_init(&two_bn); miv_init(&coef);
    miv_set_pt_d(&two, 2.0);
    int ok = 0;
    mvec_cross(&n, pa, pc);
    mvec_norm2(&n2, &n);
    if (!miv_finite(&n2) || mpfr_cmp_d(n2.lo, 1e-12) <= 0) goto done;
    mvec_dot(&bn, pb, &n);
    miv_mul(&two_bn, &two, &bn);
    if (!miv_div(&coef, &two_bn, &n2)) goto done;
    mvec_scale(&scaled, &coef, &n);
    mvec_sub(pe_out, pb, &scaled);
    ok = 1;
done:
    mvec_clear(&n); mvec_clear(&scaled);
    miv_clear(&n2); miv_clear(&bn); miv_clear(&two); miv_clear(&two_bn); miv_clear(&coef);
    return ok;
}

static int place_hinge_3d_mpfr(MVec3 *pw_out, const MIval *u, const MVec3 *pa, const MVec3 *pb, const MIval *th) {
    MIval one, u2, om_u2, s, inv_s, cth, sth;
    MVec3 upa, raw_e1, e1, e2, ce1, se2, tang, stang;
    miv_init(&one); miv_init(&u2); miv_init(&om_u2); miv_init(&s);
    miv_init(&inv_s); miv_init(&cth); miv_init(&sth);
    mvec_init(&upa); mvec_init(&raw_e1); mvec_init(&e1); mvec_init(&e2);
    mvec_init(&ce1); mvec_init(&se2); mvec_init(&tang); mvec_init(&stang);
    miv_set_pt_d(&one, 1.0);
    int ok = 0;
    miv_sqr(&u2, u);
    miv_sub(&om_u2, &one, &u2);
    if (miv_sqrt(&s, &om_u2) != 1 || mpfr_cmp_d(s.lo, 1e-12) <= 0) goto done;
    if (!miv_div(&inv_s, &one, &s)) goto done;
    if (miv_cos_0_pi(&cth, th) != 1 || miv_sin_0_pi(&sth, th) != 1) goto done;
    mvec_scale(&upa, u, pa);
    mvec_sub(&raw_e1, pb, &upa);
    mvec_scale(&e1, &inv_s, &raw_e1);
    mvec_cross(&e2, pa, &e1);
    mvec_scale(&ce1, &cth, &e1);
    mvec_scale(&se2, &sth, &e2);
    mvec_sub(&tang, &ce1, &se2);
    mvec_scale(&stang, &s, &tang);
    mvec_add(pw_out, &upa, &stang);
    ok = 1;
done:
    miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&s);
    miv_clear(&inv_s); miv_clear(&cth); miv_clear(&sth);
    mvec_clear(&upa); mvec_clear(&raw_e1); mvec_clear(&e1); mvec_clear(&e2);
    mvec_clear(&ce1); mvec_clear(&se2); mvec_clear(&tang); mvec_clear(&stang);
    return ok;
}

/* Track B P3 (MPFR): Exact 3D two-neighbor circle intersection on S^2.
 * Formula: w = (u/(1+c))*(pa + pb) + sign * sqrt((1 + c - 2*u^2)/((1 + c)*(1 - c^2))) * (pa x pb)
 * Returns: 1 = ok, -1 = genuine contradiction (1 + c - 2u^2 < 0), 0 = inconclusive */
static int place_two_circle_3d_mpfr(MVec3 *pw_out, const MIval *u, const MVec3 *pa, const MVec3 *pb, int sign) {
    MIval one, two, c, one_p_c, u2, two_u2, rad_num, c2_iv, om_c2, rad_den, c1, ratio, c2_coef;
    MVec3 sum, crs, base, perp;
    miv_init(&one); miv_init(&two); miv_init(&c); miv_init(&one_p_c);
    miv_init(&u2); miv_init(&two_u2); miv_init(&rad_num); miv_init(&c2_iv);
    miv_init(&om_c2); miv_init(&rad_den); miv_init(&c1); miv_init(&ratio); miv_init(&c2_coef);
    mvec_init(&sum); mvec_init(&crs); mvec_init(&base); mvec_init(&perp);
    miv_set_pt_d(&one, 1.0); miv_set_pt_d(&two, 2.0);
    int rc = 0;

    mvec_dot(&c, pa, pb);
    if (!miv_finite(&c)) goto done;
    miv_add(&one_p_c, &one, &c);
    miv_sqr(&u2, u);
    miv_mul(&two_u2, &two, &u2);
    miv_sub(&rad_num, &one_p_c, &two_u2);
    if (!miv_finite(&rad_num)) goto done;
    if (mpfr_sgn(rad_num.hi) < 0) { rc = -1; goto done; }

    miv_sqr(&c2_iv, &c);
    miv_sub(&om_c2, &one, &c2_iv);
    if (!miv_finite(&one_p_c) || mpfr_cmp_d(one_p_c.lo, 1e-10) <= 0) goto done;
    if (!miv_finite(&om_c2) || mpfr_cmp_d(om_c2.lo, 1e-10) <= 0) goto done;
    miv_mul(&rad_den, &one_p_c, &om_c2);
    if (!miv_finite(&rad_den) || mpfr_cmp_d(rad_den.lo, 1e-12) <= 0) goto done;

    if (!miv_div(&c1, u, &one_p_c)) goto done;
    if (!miv_div(&ratio, &rad_num, &rad_den)) goto done;
    int sq_rc = miv_sqrt(&c2_coef, &ratio);
    if (sq_rc != 1) { rc = sq_rc; goto done; }

    mvec_add(&sum, pa, pb);
    mvec_cross(&crs, pa, pb);
    mvec_scale(&base, &c1, &sum);
    mvec_scale(&perp, &c2_coef, &crs);
    if (sign >= 0) mvec_add(pw_out, &base, &perp);
    else mvec_sub(pw_out, &base, &perp);
    rc = 1;
done:
    miv_clear(&one); miv_clear(&two); miv_clear(&c); miv_clear(&one_p_c);
    miv_clear(&u2); miv_clear(&two_u2); miv_clear(&rad_num); miv_clear(&c2_iv);
    miv_clear(&om_c2); miv_clear(&rad_den); miv_clear(&c1); miv_clear(&ratio); miv_clear(&c2_coef);
    mvec_clear(&sum); mvec_clear(&crs); mvec_clear(&base); mvec_clear(&perp);
    return rc;
}

#define MAX_AD_DIM 6
#define MAX_TAPE_STEPS 64
enum {
    PSTEP_TRI = 0,
    PSTEP_RHOMBUS = 1,
    PSTEP_HINGE = 2,
    PSTEP_TWO_CIRCLE = 3
};
typedef struct {
    uint8_t kind, w, a, b, c;
} PlaceStep;
typedef struct {
    PlaceStep tape[MAX_TAPE_STEPS];
    int tape_len;
    int used_hinges[MAX_AD_DIM];
    int n_used_hinges;
} TapeState;

/* Returns: 1 = still feasible, -1 = CERTIFIED contradiction, 0 = inconclusive */
static int propagate_3d_mpfr(const Graph *g, const MIval *u_iv, int poly_flags, uint32_t *placed, MVec3 pos[MAXN], TapeState *ts_opt) {
    int chk = check_placed_3d_mpfr(g, u_iv, *placed, pos);
    if (chk != 1) return chk;
    MVec3 tmp;
    mvec_init(&tmp);
    int prog = 1, res = 1;
    while (prog && res == 1) {
        prog = 0;
        for (int fid = 0; fid < g->f_total && res == 1; ++fid) {
            int L = g->flen[fid];
            if (L == 3) {
                for (int t = 0; t < 3; ++t) {
                    int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) % 3], c = g->fverts[fid][(t + 2) % 3];
                    if (((*placed >> a) & 1U) && ((*placed >> b) & 1U) && !((*placed >> c) & 1U)) {
                        if (place_triangle_3d_mpfr(&tmp, u_iv, &pos[a], &pos[b])) {
                            mvec_set(&pos[c], &tmp);
                            *placed |= (1U << c);
                            if (ts_opt && ts_opt->tape_len < MAX_TAPE_STEPS) {
                                PlaceStep ps = {PSTEP_TRI, (uint8_t)c, (uint8_t)a, (uint8_t)b, 0};
                                ts_opt->tape[ts_opt->tape_len++] = ps;
                            }
                            chk = check_placed_3d_mpfr(g, u_iv, *placed, pos);
                            if (chk != 1) { res = chk; break; }
                            prog = 1;
                        }
                    }
                }
            } else if (L == 4) {
                for (int t = 0; t < 4; ++t) {
                    int a = g->fverts[fid][t], b = g->fverts[fid][(t + 1) & 3];
                    int c = g->fverts[fid][(t + 2) & 3], e = g->fverts[fid][(t + 3) & 3];
                    if (((*placed >> a) & 1U) && ((*placed >> b) & 1U) &&
                        ((*placed >> c) & 1U) && !((*placed >> e) & 1U)) {
                        if (place_rhombus_3d_mpfr(&tmp, &pos[a], &pos[b], &pos[c])) {
                            mvec_set(&pos[e], &tmp);
                            *placed |= (1U << e);
                            if (ts_opt && ts_opt->tape_len < MAX_TAPE_STEPS) {
                                PlaceStep ps = {PSTEP_RHOMBUS, (uint8_t)e, (uint8_t)a, (uint8_t)b, (uint8_t)c};
                                ts_opt->tape[ts_opt->tape_len++] = ps;
                            }
                            chk = check_placed_3d_mpfr(g, u_iv, *placed, pos);
                            if (chk != 1) { res = chk; break; }
                            prog = 1;
                        }
                    }
                }
            }
        }
        /* Track B P3: 2-edge reachability check for unplaced vertices with >= 2 placed neighbors */
        if (res == 1 && (poly_flags & PF_P3_R3_CLOSE)) {
            MIval one, two, u2, two_u2, two_u2_m1, c;
            miv_init(&one); miv_init(&two); miv_init(&u2); miv_init(&two_u2);
            miv_init(&two_u2_m1); miv_init(&c);
            miv_set_pt_d(&one, 1.0); miv_set_pt_d(&two, 2.0);
            miv_sqr(&u2, u_iv);
            miv_mul(&two_u2, &two, &u2);
            miv_sub(&two_u2_m1, &two_u2, &one);
            for (int w = 0; w < g->n && res == 1; ++w) {
                if ((*placed >> w) & 1U) continue;
                int pn[MAXDEG], pcnt = 0;
                for (int k = 0; k < g->deg[w]; ++k) {
                    int nb = g->nbr[w][k];
                    if ((*placed >> nb) & 1U) pn[pcnt++] = nb;
                }
                for (int i = 0; i < pcnt && res == 1; ++i) {
                    for (int j = i + 1; j < pcnt; ++j) {
                        mvec_dot(&c, &pos[pn[i]], &pos[pn[j]]);
                        if (!miv_finite(&c)) { res = 0; break; }
                        if (mpfr_cmp(c.hi, two_u2_m1.lo) < 0) { res = -1; break; }
                    }
                }
            }
            miv_clear(&one); miv_clear(&two); miv_clear(&u2); miv_clear(&two_u2);
            miv_clear(&two_u2_m1); miv_clear(&c);
        }
    }
    mvec_clear(&tmp);
    return res;
}

/* Legacy M2-v1 Stage 3 replay verifier (used only when certificate has no explicit `"tree"` object) */
typedef struct {
    MIval u;
    MAngleBox abox;
    int depth;
} MBnBNode;

static int verify_s3_v1_mpfr(const Graph *g, const MIval *u_root, int poly_flags, int sa, int sb, int max_nodes) {
    if (sa < 0 || sa >= g->n || sb < 0 || sb >= g->n || !((g->adj_mask[sa] >> sb) & 1U)) return 0;
    uint32_t all_mask = (1U << g->n) - 1U;
    int limit = (max_nodes * 4 > 512) ? (max_nodes * 4) : 512;

    MBnBNode stack[64];
    for (int i = 0; i < 64; ++i) { miv_init(&stack[i].u); mab_init(&stack[i].abox, g->n_vars); }
    int sp = 0;
    miv_set(&stack[0].u, u_root);
    init_mangle_box(g, u_root, &stack[0].abox);
    stack[0].depth = 0;
    sp = 1;

    MVec3 pos[MAXN], probe_pos[MAXN], pw, pw_l, pw_r;
    for (int i = 0; i < MAXN; ++i) { mvec_init(&pos[i]); mvec_init(&probe_pos[i]); }
    mvec_init(&pw); mvec_init(&pw_l); mvec_init(&pw_r);
    MIval one, u2, om_u2, s_u;
    miv_init(&one); miv_init(&u2); miv_init(&om_u2); miv_init(&s_u);
    miv_set_pt_d(&one, 1.0);

    int used = 0, verified = 1;
    while (sp > 0) {
        if (used >= limit) { verified = 0; break; }
        sp--;
        MIval u_iv; miv_init(&u_iv); miv_set(&u_iv, &stack[sp].u);
        MAngleBox abox; mab_init(&abox, g->n_vars); mab_copy(&abox, &stack[sp].abox, g->n_vars);
        int depth = stack[sp].depth;
        used++;

        int pa_rc = propagate_mangles(g, &u_iv, poly_flags, &abox);
        if (pa_rc == -1) { miv_clear(&u_iv); mab_clear(&abox, g->n_vars); continue; }
        if (pa_rc == 0) { verified = 0; miv_clear(&u_iv); mab_clear(&abox, g->n_vars); break; }

        miv_sqr(&u2, &u_iv);
        miv_sub(&om_u2, &one, &u2);
        if (miv_sqrt(&s_u, &om_u2) != 1) { verified = 0; miv_clear(&u_iv); mab_clear(&abox, g->n_vars); break; }

        miv_set_pt_d(&pos[sa].x, 0.0); miv_set_pt_d(&pos[sa].y, 0.0); miv_set_pt_d(&pos[sa].z, 1.0);
        miv_set(&pos[sb].x, &s_u); miv_set_pt_d(&pos[sb].y, 0.0); miv_set(&pos[sb].z, &u_iv);
        uint32_t placed = (1U << sa) | (1U << sb);

        int p3_rc = propagate_3d_mpfr(g, &u_iv, poly_flags, &placed, pos, NULL);
        if (p3_rc == -1) { miv_clear(&u_iv); mab_clear(&abox, g->n_vars); continue; }
        if (p3_rc == 0) { verified = 0; miv_clear(&u_iv); mab_clear(&abox, g->n_vars); break; }

        int refuted_here = 0;
        int best_var = -1;
        while (placed != all_mask) {
            int ncand = 0;
            int c_var[MAXCORNERS], c_w[MAXCORNERS], c_a[MAXCORNERS], c_b[MAXCORNERS];
            double c_score[MAXCORNERS], c_wid[MAXCORNERS];
            for (int fid = 0; fid < g->f_total; ++fid) {
                int L = g->flen[fid];
                if (L < 4) continue;
                for (int t = 0; t < L; ++t) {
                    int w = g->fverts[fid][(t + L - 1) % L];
                    int a = g->fverts[fid][t];
                    int b = g->fverts[fid][(t + 1) % L];
                    if (((placed >> a) & 1U) && ((placed >> b) & 1U) && !((placed >> w) & 1U)) {
                        int vi = g->face_var_idx[fid][t];
                        double wid = mpfr_get_d(abox.var[vi].hi, MPFR_RNDU) - mpfr_get_d(abox.var[vi].lo, MPFR_RNDD);
                        c_var[ncand] = vi; c_w[ncand] = w; c_a[ncand] = a; c_b[ncand] = b;
                        c_wid[ncand] = wid;
                        c_score[ncand] = wid + (L == 4 ? 0.0 : 2.0);
                        ncand++;
                    }
                }
            }
            if (ncand == 0) { best_var = -1; break; }

            for (int i = 0; i < ncand; ++i) {
                if (place_hinge_3d_mpfr(&pw, &u_iv, &pos[c_a[i]], &pos[c_b[i]], &abox.var[c_var[i]])) {
                    for (int v = 0; v < g->n; ++v) if ((placed >> v) & 1U) mvec_set(&probe_pos[v], &pos[v]);
                    mvec_set(&probe_pos[c_w[i]], &pw);
                    uint32_t pl2 = placed | (1U << c_w[i]);
                    if (propagate_3d_mpfr(g, &u_iv, poly_flags, &pl2, probe_pos, NULL) == -1) {
                        refuted_here = 1; break;
                    }
                }
            }
            if (refuted_here) break;

            int bi = 0;
            for (int i = 1; i < ncand; ++i) if (c_score[i] < c_score[bi] - 1e-9) bi = i;
            best_var = c_var[bi];
            if (c_wid[bi] <= 0.15) {
                if (place_hinge_3d_mpfr(&pw, &u_iv, &pos[c_a[bi]], &pos[c_b[bi]], &abox.var[best_var])) {
                    mvec_set(&pos[c_w[bi]], &pw);
                    placed |= (1U << c_w[bi]);
                    if (propagate_3d_mpfr(g, &u_iv, poly_flags, &placed, pos, NULL) == -1) { refuted_here = 1; break; }
                    continue;
                }
            }
            for (int i = 0; i < ncand; ++i) {
                if (c_wid[i] <= 1e-4) continue;
                MIval left_iv, right_iv;
                miv_init(&left_iv); miv_init(&right_iv);
                mpfr_t mid; mpfr_init2(mid, PREC);
                mpfr_add(mid, abox.var[c_var[i]].lo, abox.var[c_var[i]].hi, MPFR_RNDN);
                mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
                mpfr_set(left_iv.lo, abox.var[c_var[i]].lo, MPFR_RNDD);
                mpfr_set(left_iv.hi, mid, MPFR_RNDU);
                mpfr_set(right_iv.lo, mid, MPFR_RNDD);
                mpfr_set(right_iv.hi, abox.var[c_var[i]].hi, MPFR_RNDU);
                if (place_hinge_3d_mpfr(&pw_l, &u_iv, &pos[c_a[i]], &pos[c_b[i]], &left_iv) &&
                    place_hinge_3d_mpfr(&pw_r, &u_iv, &pos[c_a[i]], &pos[c_b[i]], &right_iv)) {
                    for (int v = 0; v < g->n; ++v) if ((placed >> v) & 1U) mvec_set(&probe_pos[v], &pos[v]);
                    mvec_set(&probe_pos[c_w[i]], &pw_l);
                    uint32_t pl_l = placed | (1U << c_w[i]);
                    if (propagate_3d_mpfr(g, &u_iv, poly_flags, &pl_l, probe_pos, NULL) == -1) {
                        for (int v = 0; v < g->n; ++v) if ((placed >> v) & 1U) mvec_set(&probe_pos[v], &pos[v]);
                        mvec_set(&probe_pos[c_w[i]], &pw_r);
                        uint32_t pl_r = placed | (1U << c_w[i]);
                        if (propagate_3d_mpfr(g, &u_iv, poly_flags, &pl_r, probe_pos, NULL) == -1) {
                            refuted_here = 1;
                        }
                    }
                }
                mpfr_clear(mid); miv_clear(&left_iv); miv_clear(&right_iv);
                if (refuted_here) break;
            }
            break;
        }
        if (refuted_here) { miv_clear(&u_iv); mab_clear(&abox, g->n_vars); continue; }

        double u_w = mpfr_get_d(u_iv.hi, MPFR_RNDU) - mpfr_get_d(u_iv.lo, MPFR_RNDD);
        if (placed == all_mask) {
            if (u_w > 1e-4 && depth < 14 && sp + 2 <= 64) {
                mpfr_t mid; mpfr_init2(mid, PREC);
                mpfr_add(mid, u_iv.lo, u_iv.hi, MPFR_RNDN);
                mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
                mpfr_set(stack[sp].u.lo, u_iv.lo, MPFR_RNDD); mpfr_set(stack[sp].u.hi, mid, MPFR_RNDU);
                mab_copy(&stack[sp].abox, &abox, g->n_vars); stack[sp].depth = depth + 1; sp++;
                mpfr_set(stack[sp].u.lo, mid, MPFR_RNDD); mpfr_set(stack[sp].u.hi, u_iv.hi, MPFR_RNDU);
                mab_copy(&stack[sp].abox, &abox, g->n_vars); stack[sp].depth = depth + 1; sp++;
                mpfr_clear(mid);
                miv_clear(&u_iv); mab_clear(&abox, g->n_vars);
                continue;
            }
            verified = 0; miv_clear(&u_iv); mab_clear(&abox, g->n_vars); break;
        }
        if (best_var < 0 || depth >= 14 || sp + 2 > 64) {
            verified = 0; miv_clear(&u_iv); mab_clear(&abox, g->n_vars); break;
        }
        double var_w = mpfr_get_d(abox.var[best_var].hi, MPFR_RNDU) - mpfr_get_d(abox.var[best_var].lo, MPFR_RNDD);
        if (var_w > 1e-4 && var_w >= 4.0 * u_w) {
            mpfr_t mid; mpfr_init2(mid, PREC);
            mpfr_add(mid, abox.var[best_var].lo, abox.var[best_var].hi, MPFR_RNDN);
            mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
            miv_set(&stack[sp].u, &u_iv); mab_copy(&stack[sp].abox, &abox, g->n_vars);
            mpfr_set(stack[sp].abox.var[best_var].hi, mid, MPFR_RNDU); stack[sp].depth = depth + 1; sp++;
            miv_set(&stack[sp].u, &u_iv); mab_copy(&stack[sp].abox, &abox, g->n_vars);
            mpfr_set(stack[sp].abox.var[best_var].lo, mid, MPFR_RNDD); stack[sp].depth = depth + 1; sp++;
            mpfr_clear(mid);
        } else if (u_w > 1e-5) {
            mpfr_t mid; mpfr_init2(mid, PREC);
            mpfr_add(mid, u_iv.lo, u_iv.hi, MPFR_RNDN);
            mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
            mpfr_set(stack[sp].u.lo, u_iv.lo, MPFR_RNDD); mpfr_set(stack[sp].u.hi, mid, MPFR_RNDU);
            mab_copy(&stack[sp].abox, &abox, g->n_vars); stack[sp].depth = depth + 1; sp++;
            mpfr_set(stack[sp].u.lo, mid, MPFR_RNDD); mpfr_set(stack[sp].u.hi, u_iv.hi, MPFR_RNDU);
            mab_copy(&stack[sp].abox, &abox, g->n_vars); stack[sp].depth = depth + 1; sp++;
            mpfr_clear(mid);
        } else {
            verified = 0; miv_clear(&u_iv); mab_clear(&abox, g->n_vars); break;
        }
        miv_clear(&u_iv); mab_clear(&abox, g->n_vars);
    }

    for (int i = 0; i < 64; ++i) { miv_clear(&stack[i].u); mab_clear(&stack[i].abox, g->n_vars); }
    for (int i = 0; i < MAXN; ++i) { mvec_clear(&pos[i]); mvec_clear(&probe_pos[i]); }
    mvec_clear(&pw); mvec_clear(&pw_l); mvec_clear(&pw_r);
    miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&s_u);
    return verified;
}

/* ---------------- Track B2: 128-bit MPFR 3D-to-Angle Feedback Contraction ---------------- */
static int feedback_3d_to_angles_mpfr(
    const Graph *g, const MIval *u_iv, int poly_flags,
    uint32_t placed, const MVec3 pos[MAXN], MAngleBox *box)
{
    MIval one, u2, om_u2, orient, d_wb, num, cth, th, nv;
    MVec3 crs;
    miv_init(&one); miv_init(&u2); miv_init(&om_u2); miv_init(&orient);
    miv_init(&d_wb); miv_init(&num); miv_init(&cth); miv_init(&th); miv_init(&nv);
    mvec_init(&crs);
    miv_set_pt_d(&one, 1.0);
    miv_sqr(&u2, u_iv);
    miv_sub(&om_u2, &one, &u2);
    int res = 1, tightened = 0;
    if (!miv_finite(&om_u2) || mpfr_cmp_d(om_u2.lo, 1e-9) <= 0) { res = 0; goto done; }

    for (int fid = 0; fid < g->f_total && res == 1; ++fid) {
        int L = g->flen[fid];
        if (L < 4) continue;
        for (int t = 0; t < L; ++t) {
            int w = g->fverts[fid][(t + L - 1) % L];
            int a = g->fverts[fid][t];
            int b = g->fverts[fid][(t + 1) % L];
            if (!(((placed >> w) & 1U) && ((placed >> a) & 1U) && ((placed >> b) & 1U))) continue;

            mvec_cross(&crs, &pos[b], &pos[a]);
            mvec_dot(&orient, &pos[w], &crs);
            if (!miv_finite(&orient)) { res = 0; break; }
            if (mpfr_sgn(orient.hi) < 0) { res = -1; break; }

            mvec_dot(&d_wb, &pos[w], &pos[b]);
            miv_sub(&num, &d_wb, &u2);
            if (!miv_div(&cth, &num, &om_u2)) { res = 0; break; }
            int ac_rc = miv_acos(&th, &cth);
            if (ac_rc == -1) { res = -1; break; }
            if (ac_rc != 1) continue;

            int vi = g->face_var_idx[fid][t];
            miv_inter(&nv, &box->var[vi], &th);
            if (miv_empty(&nv)) { res = -1; break; }
            if (miv_finite(&nv)) {
                mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                mpfr_sub(dl, nv.lo, box->var[vi].lo, MPFR_RNDN);
                mpfr_sub(dh, box->var[vi].hi, nv.hi, MPFR_RNDN);
                if (mpfr_cmp_d(dl, 1e-10) > 0 || mpfr_cmp_d(dh, 1e-10) > 0) tightened = 1;
                mpfr_clear(dl); mpfr_clear(dh);
                miv_set(&box->var[vi], &nv);
            }
        }
    }
    if (res == 1 && tightened) {
        res = propagate_mangles(g, u_iv, poly_flags, box);
    }
done:
    miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&orient);
    miv_clear(&d_wb); miv_clear(&num); miv_clear(&cth); miv_clear(&th); miv_clear(&nv);
    mvec_clear(&crs);
    return res;
}

/* ---------------- Track C4: 128-bit MPFR + Exact GMP Danzer N=17 Gram-Ball Verifier ---------------- */
static int G_DANZER_MPFR_INIT = 0;
static int G_DANZER_MPFR_OK = 0;
static MIval G_DANZER_U_IV;
static MIval G_DANZER_GRAM[17][17];
static mpfr_t G_DELTA_GRAM_DANZER;

/* 100% EXACT GMP rational Horner evaluation of integer-coefficient polynomial */
static void eval_poly_mpq(mpq_t out, const long *c, int deg, const mpq_t x) {
    mpq_t coeff;
    mpq_init(coeff);
    mpq_set_si(out, c[deg], 1);
    for (int i = deg - 1; i >= 0; --i) {
        mpq_mul(out, out, x);
        mpq_set_si(coeff, c[i], 1);
        mpq_add(out, out, coeff);
    }
    mpq_clear(coeff);
}

static void eval_poly_miv(MIval *out, const long *c, int deg, const MIval *x) {
    MIval coeff, prod;
    miv_init(&coeff); miv_init(&prod);
    mpfr_set_si(out->lo, c[deg], MPFR_RNDD);
    mpfr_set_si(out->hi, c[deg], MPFR_RNDU);
    for (int i = deg - 1; i >= 0; --i) {
        miv_mul(&prod, out, x);
        mpfr_set_si(coeff.lo, c[i], MPFR_RNDD);
        mpfr_set_si(coeff.hi, c[i], MPFR_RNDU);
        miv_add(out, &prod, &coeff);
    }
    miv_clear(&coeff); miv_clear(&prod);
}

/* Strictly fail-closed initialization of X_D Gram matrix enclosure:
 * - Root u_D isolated starting from Lean-proved J_D = [628094415070/10^12, 628094415071/10^12]
 *   (Root.lean: P17_strictMonoOn_ID, uD_mem_JD) and refined via 100 exact GMP mpq_t bisection steps.
 * - Every coordinate formula matches TammesContactGraphs/Danzer17/Coords.lean 1-to-1.
 * - Every division, sqrt, and finiteness check is strictly verified; any failure fails closed. */
static int init_danzer_gram_mpfr(void) {
    if (G_DANZER_MPFR_INIT) return G_DANZER_MPFR_OK;
    G_DANZER_MPFR_INIT = 1;
    G_DANZER_MPFR_OK = 0;
    miv_init(&G_DANZER_U_IV);
    for (int i = 0; i < 17; ++i) {
        for (int j = 0; j < 17; ++j) miv_init(&G_DANZER_GRAM[i][j]);
    }
    mpfr_init2(G_DELTA_GRAM_DANZER, PREC);

    static const long P17[11] = {-1,-6,-4,32,35,-78,-58,128,24,-92,4};
    static const long ZC[10]  = {-3517,-12779,15965,74477,-51528,-151734,150272,96912,-140872,6012};
    static const long ZE[10]  = {-2437,-8643,11597,49653,-37656,-97894,101888,60368,-92008,3932};
    static const long ZF[10]  = {7059,25481,-32699,-147775,106064,297074,-299952,-187040,277000,-11828};
    static const long ZG[10]  = {-1712,-6341,7704,37029,-25158,-75502,74124,48444,-69844,2980};

    mpq_t q_lo, q_hi, q_mid, q_val, q_half;
    mpq_init(q_lo); mpq_init(q_hi); mpq_init(q_mid); mpq_init(q_val); mpq_init(q_half);
    mpq_set_ui(q_lo, 628094415070ULL, 1000000000000ULL);
    mpq_set_ui(q_hi, 628094415071ULL, 1000000000000ULL);
    mpq_set_ui(q_half, 1, 2);

    int root_ok = 1;
    eval_poly_mpq(q_val, P17, 10, q_lo);
    if (mpq_sgn(q_val) >= 0) root_ok = 0;
    eval_poly_mpq(q_val, P17, 10, q_hi);
    if (mpq_sgn(q_val) <= 0) root_ok = 0;
    for (int it = 0; it < 100 && root_ok; ++it) {
        mpq_add(q_mid, q_lo, q_hi);
        mpq_mul(q_mid, q_mid, q_half);
        eval_poly_mpq(q_val, P17, 10, q_mid);
        int s = mpq_sgn(q_val);
        if (s < 0) mpq_set(q_lo, q_mid);
        else if (s > 0) mpq_set(q_hi, q_mid);
        else { mpq_set(q_lo, q_mid); mpq_set(q_hi, q_mid); break; }
    }
    MIval u, one, three, eight, four, u2, zC, zE, zF, zG, zD, sx, sy;
    MIval rxB, rxE, rxF, ryB, ryE, ryG, t1, t2, t3, t4, num, den;
    miv_init(&u); miv_init(&one); miv_init(&three); miv_init(&eight); miv_init(&four);
    miv_init(&u2); miv_init(&zC); miv_init(&zE); miv_init(&zF); miv_init(&zG); miv_init(&zD);
    miv_init(&sx); miv_init(&sy); miv_init(&rxB); miv_init(&rxE); miv_init(&rxF);
    miv_init(&ryB); miv_init(&ryE); miv_init(&ryG);
    miv_init(&t1); miv_init(&t2); miv_init(&t3); miv_init(&t4); miv_init(&num); miv_init(&den);

    MIval xB, yB, xE, yE, xF, yG, zero, neg;
    miv_init(&xB); miv_init(&yB); miv_init(&xE); miv_init(&yE); miv_init(&xF); miv_init(&yG);
    miv_init(&zero); miv_init(&neg);
    MIval nxB, nyB, nsx, nsy, nxE, nyE, nxF, nyG;
    miv_init(&nxB); miv_init(&nyB); miv_init(&nsx); miv_init(&nsy);
    miv_init(&nxE); miv_init(&nyE); miv_init(&nxF); miv_init(&nyG);
    MVec3 pts[17];
    for (int i = 0; i < 17; ++i) mvec_init(&pts[i]);

    if (!root_ok) goto cleanup;
    mpfr_set_q(u.lo, q_lo, MPFR_RNDD);
    mpfr_set_q(u.hi, q_hi, MPFR_RNDU);
    if (!miv_finite(&u) || miv_empty(&u)) goto cleanup;
    miv_set(&G_DANZER_U_IV, &u);

    miv_set_pt_d(&one, 1.0); miv_set_pt_d(&three, 3.0); miv_set_pt_d(&eight, 8.0); miv_set_pt_d(&four, 4.0);
    miv_set_pt_d(&zero, 0.0); miv_set_pt_d(&neg, -1.0);
    miv_sqr(&u2, &u);

    eval_poly_miv(&t1, ZC, 9, &u); if (!miv_div(&zC, &t1, &eight)) goto cleanup;
    eval_poly_miv(&t1, ZE, 9, &u); if (!miv_div(&zE, &t1, &eight)) goto cleanup;
    eval_poly_miv(&t1, ZF, 9, &u); if (!miv_div(&zF, &t1, &eight)) goto cleanup;
    eval_poly_miv(&t1, ZG, 9, &u); if (!miv_div(&zG, &t1, &four)) goto cleanup;

    miv_mul(&t1, &three, &u2); miv_sub(&t1, &t1, &one);
    miv_sub(&t2, &u2, &one); miv_mul(&t2, &t2, &zC); miv_add(&num, &t1, &t2);
    miv_sub(&t3, &one, &u2);
    miv_add(&t4, &one, &u2); miv_mul(&t4, &t4, &zC); miv_add(&den, &t3, &t4);
    if (!miv_div(&zD, &num, &den)) goto cleanup;

    miv_sqr(&t1, &zC); miv_sub(&t2, &one, &t1);
    if (!miv_finite(&t2) || mpfr_sgn(t2.lo) <= 0 || miv_sqrt(&sx, &t2) != 1) goto cleanup;
    miv_sqr(&t3, &zD); miv_sub(&t4, &one, &t3);
    if (!miv_finite(&t4) || mpfr_sgn(t4.lo) <= 0 || miv_sqrt(&sy, &t4) != 1) goto cleanup;

    miv_add(&den, &one, &zC); if (!miv_div(&rxB, &u, &den)) goto cleanup;
    miv_mul(&t1, &zC, &zE); miv_sub(&num, &u, &t1); if (!miv_div(&rxE, &num, &t2)) goto cleanup;
    miv_mul(&t1, &zC, &zF); miv_sub(&num, &u, &t1); if (!miv_div(&rxF, &num, &t2)) goto cleanup;

    miv_add(&den, &one, &zD); if (!miv_div(&ryB, &u, &den)) goto cleanup;
    miv_mul(&t1, &zD, &zE); miv_sub(&num, &u, &t1); if (!miv_div(&ryE, &num, &t4)) goto cleanup;
    miv_mul(&t3, &zE, &zG); miv_sub(&t3, &u, &t3); if (!miv_div(&ryG, &t3, &num)) goto cleanup;

    miv_mul(&xB, &rxB, &sx); miv_mul(&yB, &ryB, &sy);
    miv_mul(&xE, &rxE, &sx); miv_mul(&yE, &ryE, &sy);
    miv_mul(&xF, &rxF, &sx); miv_mul(&yG, &ryG, &sy);
    miv_mul(&nxB, &neg, &xB); miv_mul(&nyB, &neg, &yB);
    miv_mul(&nsx, &neg, &sx); miv_mul(&nsy, &neg, &sy);
    miv_mul(&nxE, &neg, &xE); miv_mul(&nyE, &neg, &yE);
    miv_mul(&nxF, &neg, &xF); miv_mul(&nyG, &neg, &yG);

    miv_set(&pts[0].x, &zero); miv_set(&pts[0].y, &zero); miv_set(&pts[0].z, &one);
    miv_set(&pts[1].x, &xB);   miv_set(&pts[1].y, &yB);   miv_set(&pts[1].z, &u);
    miv_set(&pts[2].x, &xB);   miv_set(&pts[2].y, &nyB);  miv_set(&pts[2].z, &u);
    miv_set(&pts[3].x, &nxB);  miv_set(&pts[3].y, &yB);   miv_set(&pts[3].z, &u);
    miv_set(&pts[4].x, &nxB);  miv_set(&pts[4].y, &nyB);  miv_set(&pts[4].z, &u);
    miv_set(&pts[5].x, &sx);   miv_set(&pts[5].y, &zero); miv_set(&pts[5].z, &zC);
    miv_set(&pts[6].x, &nsx);  miv_set(&pts[6].y, &zero); miv_set(&pts[6].z, &zC);
    miv_set(&pts[7].x, &zero); miv_set(&pts[7].y, &sy);   miv_set(&pts[7].z, &zD);
    miv_set(&pts[8].x, &zero); miv_set(&pts[8].y, &nsy);  miv_set(&pts[8].z, &zD);
    miv_set(&pts[9].x, &xE);   miv_set(&pts[9].y, &yE);   miv_set(&pts[9].z, &zE);
    miv_set(&pts[10].x, &xE);  miv_set(&pts[10].y, &nyE); miv_set(&pts[10].z, &zE);
    miv_set(&pts[11].x, &nxE); miv_set(&pts[11].y, &yE);  miv_set(&pts[11].z, &zE);
    miv_set(&pts[12].x, &nxE); miv_set(&pts[12].y, &nyE); miv_set(&pts[12].z, &zE);
    miv_set(&pts[13].x, &xF);  miv_set(&pts[13].y, &zero); miv_set(&pts[13].z, &zF);
    miv_set(&pts[14].x, &nxF); miv_set(&pts[14].y, &zero); miv_set(&pts[14].z, &zF);
    miv_set(&pts[15].x, &zero); miv_set(&pts[15].y, &yG);  miv_set(&pts[15].z, &zG);
    miv_set(&pts[16].x, &zero); miv_set(&pts[16].y, &nyG); miv_set(&pts[16].z, &zG);

    for (int i = 0; i < 17; ++i) {
        if (!miv_finite(&pts[i].x) || !miv_finite(&pts[i].y) || !miv_finite(&pts[i].z)) goto cleanup;
        for (int j = 0; j < 17; ++j) {
            mvec_dot(&G_DANZER_GRAM[i][j], &pts[i], &pts[j]);
            if (!miv_finite(&G_DANZER_GRAM[i][j]) || miv_empty(&G_DANZER_GRAM[i][j])) goto cleanup;
        }
    }
    mpq_t qd; mpq_init(qd); mpq_set_ui(qd, 1, 2000000);
    mpfr_set_q(G_DELTA_GRAM_DANZER, qd, MPFR_RNDD);
    mpq_clear(qd);
    if (!mpfr_number_p(G_DELTA_GRAM_DANZER) || mpfr_sgn(G_DELTA_GRAM_DANZER) <= 0) goto cleanup;
    G_DANZER_MPFR_OK = 1;

cleanup:
    for (int i = 0; i < 17; ++i) mvec_clear(&pts[i]);
    miv_clear(&nxB); miv_clear(&nyB); miv_clear(&nsx); miv_clear(&nsy);
    miv_clear(&nxE); miv_clear(&nyE); miv_clear(&nxF); miv_clear(&nyG);
    miv_clear(&xB); miv_clear(&yB); miv_clear(&xE); miv_clear(&yE); miv_clear(&xF); miv_clear(&yG);
    miv_clear(&zero); miv_clear(&neg);
    miv_clear(&u); miv_clear(&one); miv_clear(&three); miv_clear(&eight); miv_clear(&four);
    miv_clear(&u2); miv_clear(&zC); miv_clear(&zE); miv_clear(&zF); miv_clear(&zG); miv_clear(&zD);
    miv_clear(&sx); miv_clear(&sy); miv_clear(&rxB); miv_clear(&rxE); miv_clear(&rxF);
    miv_clear(&ryB); miv_clear(&ryE); miv_clear(&ryG);
    miv_clear(&t1); miv_clear(&t2); miv_clear(&t3); miv_clear(&t4); miv_clear(&num); miv_clear(&den);
    mpq_clear(q_lo); mpq_clear(q_hi); mpq_clear(q_mid); mpq_clear(q_val); mpq_clear(q_half);
    return G_DANZER_MPFR_OK;
}

static int check_danzer_gram_ball_mpfr(const Graph *g, uint32_t placed, const MVec3 pos[MAXN], const uint8_t sigma[17]) {
    if (g->n != 17 || placed != ((1U << 17) - 1U)) return 0;
    uint32_t seen = 0;
    for (int i = 0; i < 17; ++i) {
        if (sigma[i] >= 17 || ((seen >> sigma[i]) & 1U)) return 0;
        seen |= (1U << sigma[i]);
    }
    if (!init_danzer_gram_mpfr()) return 0;
    MIval dot, diff;
    mpfr_t abs_lo, abs_hi, max_abs;
    miv_init(&dot); miv_init(&diff);
    mpfr_init2(abs_lo, PREC); mpfr_init2(abs_hi, PREC); mpfr_init2(max_abs, PREC);
    int ok = 1;
    for (int i = 0; i < 17 && ok; ++i) {
        for (int j = i; j < 17; ++j) {
            mvec_dot(&dot, &pos[i], &pos[j]);
            if (!miv_finite(&dot) || miv_empty(&dot)) { ok = 0; break; }
            miv_sub(&diff, &dot, &G_DANZER_GRAM[sigma[i]][sigma[j]]);
            if (!miv_finite(&diff)) { ok = 0; break; }
            mpfr_abs(abs_lo, diff.lo, MPFR_RNDU);
            mpfr_abs(abs_hi, diff.hi, MPFR_RNDU);
            mpfr_max(max_abs, abs_lo, abs_hi, MPFR_RNDU);
            if (!mpfr_number_p(max_abs) || mpfr_cmp(max_abs, G_DELTA_GRAM_DANZER) > 0) { ok = 0; break; }
        }
    }
    miv_clear(&dot); miv_clear(&diff);
    mpfr_clear(abs_lo); mpfr_clear(abs_hi); mpfr_clear(max_abs);
    return ok;
}

static int run_verify_danzer_gram(void) {
    double t0 = now_ms();
    int ok = init_danzer_gram_mpfr();
    int diag_ok = ok, contact_01_ok = ok;
    mpfr_t max_w, w, one;
    mpfr_init2(max_w, PREC); mpfr_init2(w, PREC); mpfr_init2(one, PREC);
    mpfr_set_ui(max_w, 0, MPFR_RNDN);
    mpfr_set_ui(one, 1, MPFR_RNDN);
    if (ok) {
        for (int i = 0; i < 17; ++i) {
            if (mpfr_cmp(G_DANZER_GRAM[i][i].lo, one) > 0 || mpfr_cmp(G_DANZER_GRAM[i][i].hi, one) < 0) diag_ok = 0;
            for (int j = 0; j < 17; ++j) {
                mpfr_sub(w, G_DANZER_GRAM[i][j].hi, G_DANZER_GRAM[i][j].lo, MPFR_RNDU);
                if (!mpfr_number_p(w)) { ok = 0; break; }
                if (mpfr_cmp(w, max_w) > 0) mpfr_set(max_w, w, MPFR_RNDU);
            }
        }
        if (mpfr_cmp(G_DANZER_GRAM[0][1].hi, G_DANZER_U_IV.lo) < 0 ||
            mpfr_cmp(G_DANZER_GRAM[0][1].lo, G_DANZER_U_IV.hi) > 0) contact_01_ok = 0;
        if (mpfr_cmp_d(max_w, 1e-30) > 0) ok = 0;
        ok = ok && diag_ok && contact_01_ok;
    }
    double elapsed_ms = now_ms() - t0;
    printf("{\n");
    printf("  \"mode\": \"verify_danzer_gram_mpfr_128bit\",\n");
    printf("  \"root_method\": \"exact_gmp_mpq_bisection_from_Root_lean_JD\",\n");
    printf("  \"ok\": %s,\n", ok ? "true" : "false");
    printf("  \"diag_encloses_1\": %s,\n", diag_ok ? "true" : "false");
    printf("  \"gram_01_encloses_uD\": %s,\n", contact_01_ok ? "true" : "false");
    printf("  \"u_lo\": %.17g,\n", mpfr_get_d(G_DANZER_U_IV.lo, MPFR_RNDD));
    printf("  \"u_hi\": %.17g,\n", mpfr_get_d(G_DANZER_U_IV.hi, MPFR_RNDU));
    printf("  \"max_gram_interval_width\": %.3e,\n", mpfr_get_d(max_w, MPFR_RNDU));
    printf("  \"delta_gram_danzer\": %.10g,\n", mpfr_get_d(G_DELTA_GRAM_DANZER, MPFR_RNDD));
    printf("  \"elapsed_ms\": %.3f\n", elapsed_ms);
    printf("}\n");
    mpfr_clear(max_w); mpfr_clear(w); mpfr_clear(one);
    return ok ? 0 : 1;
}

/* ---------------- M7c Track D: 128-bit MPFR Algebraic Gram Matrix Contraction ---------------- */
static int contract_gram4_pair_mpfr(MIval G[MAXN][MAXN], int p0, int p1, int p2, int p3, int *changed) {
    const MIval *a = &G[p0][p1], *b = &G[p0][p2], *c = &G[p0][p3], *d = &G[p1][p2], *e = &G[p1][p3];
    MIval one, two, a2, one_m_a2, b2, c2, d2, e2, bd, abd, two_abd, s1, s2, d012;
    MIval ce, ace, two_ace, d013, d012_p, d013_p, prod, sq, bc, de, be, cd, num0, t1, t2, r_pos, r_neg;
    MIval ip, in_iv, nv;
    miv_init(&one); miv_init(&two); miv_init(&a2); miv_init(&one_m_a2);
    miv_init(&b2); miv_init(&c2); miv_init(&d2); miv_init(&e2);
    miv_init(&bd); miv_init(&abd); miv_init(&two_abd); miv_init(&s1); miv_init(&s2); miv_init(&d012);
    miv_init(&ce); miv_init(&ace); miv_init(&two_ace); miv_init(&d013);
    miv_init(&d012_p); miv_init(&d013_p); miv_init(&prod); miv_init(&sq);
    miv_init(&bc); miv_init(&de); miv_init(&be); miv_init(&cd); miv_init(&num0);
    miv_init(&t1); miv_init(&t2); miv_init(&r_pos); miv_init(&r_neg);
    miv_init(&ip); miv_init(&in_iv); miv_init(&nv);
    miv_set_pt_d(&one, 1.0); miv_set_pt_d(&two, 2.0);
    int res = 1;

    miv_sqr(&a2, a);
    miv_sub(&one_m_a2, &one, &a2);
    if (!miv_finite(&one_m_a2) || mpfr_cmp_d(one_m_a2.lo, 1e-8) <= 0) goto cleanup;

    miv_sqr(&b2, b); miv_sqr(&d2, d);
    miv_mul(&bd, b, d); miv_mul(&abd, a, &bd); miv_mul(&two_abd, &two, &abd);
    miv_add(&s1, &one, &two_abd);
    miv_add(&s2, &b2, &d2); miv_add(&s2, &a2, &s2);
    miv_sub(&d012, &s1, &s2);
    if (!miv_finite(&d012)) goto cleanup;
    if (mpfr_sgn(d012.hi) < 0) { res = -1; goto cleanup; }

    miv_sqr(&c2, c); miv_sqr(&e2, e);
    miv_mul(&ce, c, e); miv_mul(&ace, a, &ce); miv_mul(&two_ace, &two, &ace);
    miv_add(&s1, &one, &two_ace);
    miv_add(&s2, &c2, &e2); miv_add(&s2, &a2, &s2);
    miv_sub(&d013, &s1, &s2);
    if (!miv_finite(&d013)) goto cleanup;
    if (mpfr_sgn(d013.hi) < 0) { res = -1; goto cleanup; }

    if (mpfr_sgn(d012.lo) < 0) mpfr_set_ui(d012_p.lo, 0, MPFR_RNDD); else mpfr_set(d012_p.lo, d012.lo, MPFR_RNDD);
    mpfr_set(d012_p.hi, d012.hi, MPFR_RNDU);
    if (mpfr_sgn(d013.lo) < 0) mpfr_set_ui(d013_p.lo, 0, MPFR_RNDD); else mpfr_set(d013_p.lo, d013.lo, MPFR_RNDD);
    mpfr_set(d013_p.hi, d013.hi, MPFR_RNDU);
    miv_mul(&prod, &d012_p, &d013_p);
    int sq_rc = miv_sqrt(&sq, &prod);
    if (sq_rc == -1) { res = -1; goto cleanup; }
    if (sq_rc != 1) goto cleanup;

    miv_mul(&bc, b, c); miv_mul(&de, d, e); miv_add(&t1, &bc, &de);
    miv_mul(&be, b, e); miv_mul(&cd, c, d); miv_add(&t2, &be, &cd); miv_mul(&t2, a, &t2);
    miv_sub(&num0, &t1, &t2);
    miv_add(&t1, &num0, &sq);
    miv_sub(&t2, &num0, &sq);
    if (!miv_div(&r_pos, &t1, &one_m_a2)) goto cleanup;
    if (!miv_div(&r_neg, &t2, &one_m_a2)) goto cleanup;

    miv_inter(&ip, &G[p2][p3], &r_pos);
    miv_inter(&in_iv, &G[p2][p3], &r_neg);
    int ep = miv_empty(&ip), en = miv_empty(&in_iv);
    if (ep && en) { res = -1; goto cleanup; }
    if (ep) miv_set(&nv, &in_iv);
    else if (en) miv_set(&nv, &ip);
    else miv_hull(&nv, &ip, &in_iv);
    if (miv_finite(&nv)) {
        mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
        mpfr_sub(dl, nv.lo, G[p2][p3].lo, MPFR_RNDN);
        mpfr_sub(dh, G[p2][p3].hi, nv.hi, MPFR_RNDN);
        if (mpfr_cmp_d(dl, 1e-10) > 0 || mpfr_cmp_d(dh, 1e-10) > 0) *changed = 1;
        mpfr_clear(dl); mpfr_clear(dh);
        miv_set(&G[p2][p3], &nv);
        miv_set(&G[p3][p2], &nv);
    }

cleanup:
    miv_clear(&one); miv_clear(&two); miv_clear(&a2); miv_clear(&one_m_a2);
    miv_clear(&b2); miv_clear(&c2); miv_clear(&d2); miv_clear(&e2);
    miv_clear(&bd); miv_clear(&abd); miv_clear(&two_abd); miv_clear(&s1); miv_clear(&s2); miv_clear(&d012);
    miv_clear(&ce); miv_clear(&ace); miv_clear(&two_ace); miv_clear(&d013);
    miv_clear(&d012_p); miv_clear(&d013_p); miv_clear(&prod); miv_clear(&sq);
    miv_clear(&bc); miv_clear(&de); miv_clear(&be); miv_clear(&cd); miv_clear(&num0);
    miv_clear(&t1); miv_clear(&t2); miv_clear(&r_pos); miv_clear(&r_neg);
    miv_clear(&ip); miv_clear(&in_iv); miv_clear(&nv);
    return res;
}

/* Returns: 1 = feasible (possibly tightened u_iv/box), -1 = CERTIFIED contradiction, 0 = inconclusive */
static int contract_gram_mpfr(
    const Graph *g, int poly_flags, MIval *u_iv, MAngleBox *box,
    uint32_t placed, const MVec3 pos[MAXN],
    MIval G_out[MAXN][MAXN])
{
    MIval G[MAXN][MAXN];
    for (int i = 0; i < g->n; ++i) {
        for (int j = 0; j < g->n; ++j) miv_init(&G[i][j]);
    }
    MIval one, u2, om_u2, dot, init_iv, cth, prod, gwb, nv, nu, num, th;
    MIval gab2, sab2, sab, gbc2, sbc2, sbc, base, rad, bnd;
    miv_init(&one); miv_init(&u2); miv_init(&om_u2); miv_init(&dot); miv_init(&init_iv);
    miv_init(&cth); miv_init(&prod); miv_init(&gwb); miv_init(&nv); miv_init(&nu);
    miv_init(&num); miv_init(&th);
    miv_init(&gab2); miv_init(&sab2); miv_init(&sab); miv_init(&gbc2); miv_init(&sbc2);
    miv_init(&sbc); miv_init(&base); miv_init(&rad); miv_init(&bnd);
    miv_set_pt_d(&one, 1.0);
    int res = 1;

    for (int i = 0; i < g->n && res == 1; ++i) {
        miv_set_pt_d(&G[i][i], 1.0);
        for (int j = i + 1; j < g->n; ++j) {
            if ((g->adj_mask[i] >> j) & 1U) {
                miv_set(&init_iv, u_iv);
            } else {
                mpfr_set_si(init_iv.lo, -1, MPFR_RNDD);
                mpfr_set(init_iv.hi, u_iv->hi, MPFR_RNDU);
            }
            if (((placed >> i) & 1U) && ((placed >> j) & 1U)) {
                mvec_dot(&dot, &pos[i], &pos[j]);
                if (!miv_finite(&dot)) { res = 0; break; }
                miv_inter(&init_iv, &init_iv, &dot);
                if (miv_empty(&init_iv)) { res = -1; break; }
            }
            miv_set(&G[i][j], &init_iv);
            miv_set(&G[j][i], &init_iv);
        }
    }
    if (res != 1) goto cleanup;

    miv_sqr(&u2, u_iv);
    miv_sub(&om_u2, &one, &u2);
    if (!miv_finite(&om_u2) || mpfr_cmp_d(om_u2.lo, 1e-9) <= 0) { res = 0; goto cleanup; }

    for (int pass = 0; pass < 4 && res == 1; ++pass) {
        int changed = 0;
        /* 1. Forward corner-angle -> 2-hop Gram */
        for (int fid = 0; fid < g->f_total && res == 1; ++fid) {
            int L = g->flen[fid];
            if (L < 4) continue;
            for (int t = 0; t < L; ++t) {
                int w = g->fverts[fid][(t + L - 1) % L];
                int b = g->fverts[fid][(t + 1) % L];
                int vi = g->face_var_idx[fid][t];
                int crc = miv_cos_0_pi(&cth, &box->var[vi]);
                if (crc == -1) { res = -1; break; }
                if (crc != 1) continue;
                miv_mul(&prod, &om_u2, &cth);
                miv_add(&gwb, &u2, &prod);
                miv_inter(&nv, &G[w][b], &gwb);
                if (miv_empty(&nv)) { res = -1; break; }
                if (miv_finite(&nv)) {
                    mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                    mpfr_sub(dl, nv.lo, G[w][b].lo, MPFR_RNDN);
                    mpfr_sub(dh, G[w][b].hi, nv.hi, MPFR_RNDN);
                    if (mpfr_cmp_d(dl, 1e-10) > 0 || mpfr_cmp_d(dh, 1e-10) > 0) changed = 1;
                    mpfr_clear(dl); mpfr_clear(dh);
                    miv_set(&G[w][b], &nv); miv_set(&G[b][w], &nv);
                }
            }
        }
        if (res != 1) break;

        /* 1b. Cyclic vertex-star 2-sector sum -> 2-hop Gram across adjacent sectors */
        {
            MIval a_iv; miv_init(&a_iv); miv_alpha(&a_iv, u_iv);
            for (int v = 0; v < g->n && res == 1; ++v) {
                int dv = g->deg[v];
                if (dv < 4) continue;
                for (int r = 0; r < dv; ++r) {
                    int r1 = (r + 1) % dv;
                    int r2 = (r + 2) % dv;
                    int s0 = g->v_sector_var[v][r];
                    int s1 = g->v_sector_var[v][r1];
                    if (s0 < -1 || s1 < -1) continue;
                    const MIval *ang0 = (s0 == -1) ? &a_iv : &box->var[s0];
                    const MIval *ang1 = (s1 == -1) ? &a_iv : &box->var[s1];
                    miv_add(&th, ang0, ang1);
                    int crc = miv_cos_0_2pi(&cth, &th);
                    if (crc == -1) { res = -1; break; }
                    if (crc != 1) continue;
                    int j0 = g->nbr[v][r];
                    int j2 = g->nbr[v][r2];
                    miv_mul(&prod, &om_u2, &cth);
                    miv_add(&gwb, &u2, &prod);
                    miv_inter(&nv, &G[j0][j2], &gwb);
                    if (miv_empty(&nv)) { res = -1; break; }
                    if (miv_finite(&nv)) {
                        mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                        mpfr_sub(dl, nv.lo, G[j0][j2].lo, MPFR_RNDN);
                        mpfr_sub(dh, G[j0][j2].hi, nv.hi, MPFR_RNDN);
                        if (mpfr_cmp_d(dl, 1e-10) > 0 || mpfr_cmp_d(dh, 1e-10) > 0) changed = 1;
                        mpfr_clear(dl); mpfr_clear(dh);
                        miv_set(&G[j0][j2], &nv); miv_set(&G[j2][j0], &nv);
                    }
                }
            }
            miv_clear(&a_iv);
        }
        if (res != 1) break;

        /* 2. 3-point triangle inequality det G_{a,b,c} >= 0 (pass 0) */
        if (pass == 0) {
            for (int a = 0; a < g->n && res == 1; ++a) {
                for (int b = 0; b < g->n && res == 1; ++b) {
                    if (b == a) continue;
                    double wab = mpfr_get_d(G[a][b].hi, MPFR_RNDU) - mpfr_get_d(G[a][b].lo, MPFR_RNDD);
                    if (wab > 1.2) continue;
                    miv_sqr(&gab2, &G[a][b]); miv_sub(&sab2, &one, &gab2);
                    if (mpfr_sgn(sab2.hi) < 0) { res = -1; break; }
                    if (mpfr_sgn(sab2.lo) < 0) mpfr_set_ui(sab2.lo, 0, MPFR_RNDD);
                    if (miv_sqrt(&sab, &sab2) != 1) continue;
                    for (int c = a + 1; c < g->n; ++c) {
                        if (c == b) continue;
                        double wbc = mpfr_get_d(G[b][c].hi, MPFR_RNDU) - mpfr_get_d(G[b][c].lo, MPFR_RNDD);
                        if (wbc > 1.2) continue;
                        miv_sqr(&gbc2, &G[b][c]); miv_sub(&sbc2, &one, &gbc2);
                        if (mpfr_sgn(sbc2.hi) < 0) { res = -1; break; }
                        if (mpfr_sgn(sbc2.lo) < 0) mpfr_set_ui(sbc2.lo, 0, MPFR_RNDD);
                        if (miv_sqrt(&sbc, &sbc2) != 1) continue;
                        miv_mul(&base, &G[a][b], &G[b][c]);
                        miv_mul(&rad, &sab, &sbc);
                        mpfr_sub(bnd.lo, base.lo, rad.hi, MPFR_RNDD);
                        mpfr_add(bnd.hi, base.hi, rad.hi, MPFR_RNDU);
                        miv_inter(&nv, &G[a][c], &bnd);
                        if (miv_empty(&nv)) { res = -1; break; }
                        if (miv_finite(&nv)) {
                            mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                            mpfr_sub(dl, nv.lo, G[a][c].lo, MPFR_RNDN);
                            mpfr_sub(dh, G[a][c].hi, nv.hi, MPFR_RNDN);
                            if (mpfr_cmp_d(dl, 1e-10) > 0 || mpfr_cmp_d(dh, 1e-10) > 0) changed = 1;
                            mpfr_clear(dl); mpfr_clear(dh);
                            miv_set(&G[a][c], &nv); miv_set(&G[c][a], &nv);
                        }
                    }
                }
            }
        }
        if (res != 1) break;

        /* 3a. Face 4-tuples */
        for (int fid = 0; fid < g->f_total && res == 1; ++fid) {
            int L = g->flen[fid];
            if (L < 4) continue;
            for (int i0 = 0; i0 < L && res == 1; ++i0) {
                int v0 = g->fverts[fid][i0];
                for (int i1 = i0 + 1; i1 < L && res == 1; ++i1) {
                    int v1 = g->fverts[fid][i1];
                    for (int i2 = i1 + 1; i2 < L && res == 1; ++i2) {
                        int v2 = g->fverts[fid][i2];
                        for (int i3 = i2 + 1; i3 < L && res == 1; ++i3) {
                            int v3 = g->fverts[fid][i3];
                            if (contract_gram4_pair_mpfr(G, v1, v2, v0, v3, &changed) == -1) { res = -1; break; }
                            if (contract_gram4_pair_mpfr(G, v0, v1, v2, v3, &changed) == -1) { res = -1; break; }
                            if (contract_gram4_pair_mpfr(G, v2, v3, v0, v1, &changed) == -1) { res = -1; break; }
                            if (contract_gram4_pair_mpfr(G, v1, v3, v0, v2, &changed) == -1) { res = -1; break; }
                            if (contract_gram4_pair_mpfr(G, v0, v2, v1, v3, &changed) == -1) { res = -1; break; }
                            if (contract_gram4_pair_mpfr(G, v0, v3, v1, v2, &changed) == -1) { res = -1; break; }
                        }
                    }
                }
            }
        }
        if (res != 1) break;

        /* 3b. Vertex-star 4-tuples */
        for (int a = 0; a < g->n && res == 1; ++a) {
            int da = g->deg[a];
            if (da < 3) continue;
            for (int i = 0; i < da && res == 1; ++i) {
                int n0 = g->nbr[a][i];
                for (int j = i + 1; j < da && res == 1; ++j) {
                    int n1 = g->nbr[a][j];
                    for (int k = j + 1; k < da && res == 1; ++k) {
                        int n2 = g->nbr[a][k];
                        if (contract_gram4_pair_mpfr(G, a, n0, n1, n2, &changed) == -1) { res = -1; break; }
                        if (contract_gram4_pair_mpfr(G, a, n1, n0, n2, &changed) == -1) { res = -1; break; }
                        if (contract_gram4_pair_mpfr(G, a, n2, n0, n1, &changed) == -1) { res = -1; break; }
                    }
                }
            }
        }
        if (res != 1) break;

        /* 3c. Adjacent faces sharing an edge (a,b) */
        for (int a = 0; a < g->n && res == 1; ++a) {
            for (int k = 0; k < g->v_inc_count[a] && res == 1; ++k) {
                int f1 = g->v_inc_face[a][k], t1 = g->v_inc_fpos[a][k], L1 = g->flen[f1];
                int b = g->fverts[f1][(t1 + 1) % L1];
                int w1 = g->fverts[f1][(t1 + L1 - 1) % L1];
                for (int k2 = 0; k2 < g->v_inc_count[a] && res == 1; ++k2) {
                    int f2 = g->v_inc_face[a][k2];
                    if (f2 == f1) continue;
                    int t2 = g->v_inc_fpos[a][k2], L2 = g->flen[f2];
                    if (g->fverts[f2][(t2 + L2 - 1) % L2] == b) {
                        int w2 = g->fverts[f2][(t2 + 1) % L2];
                        if (w1 != w2) {
                            if (contract_gram4_pair_mpfr(G, a, b, w1, w2, &changed) == -1) { res = -1; break; }
                            if (contract_gram4_pair_mpfr(G, a, w1, b, w2, &changed) == -1) { res = -1; break; }
                            if (contract_gram4_pair_mpfr(G, a, w2, b, w1, &changed) == -1) { res = -1; break; }
                        }
                    }
                }
            }
        }
        if (res != 1) break;

        /* 3d. Triangle + external neighbor */
        for (int fid = 0; fid < g->f_total && res == 1; ++fid) {
            if (g->flen[fid] != 3) continue;
            int v0 = g->fverts[fid][0], v1 = g->fverts[fid][1], v2 = g->fverts[fid][2];
            uint32_t tri_m = (1U << v0) | (1U << v1) | (1U << v2);
            uint32_t ext = (g->adj_mask[v0] | g->adj_mask[v1] | g->adj_mask[v2]) & ~tri_m;
            while (ext && res == 1) {
                int d = __builtin_ctz(ext);
                ext &= ext - 1U;
                if (contract_gram4_pair_mpfr(G, v0, v1, v2, d, &changed) == -1) { res = -1; break; }
                if (contract_gram4_pair_mpfr(G, v0, v2, v1, d, &changed) == -1) { res = -1; break; }
                if (contract_gram4_pair_mpfr(G, v1, v2, v0, d, &changed) == -1) { res = -1; break; }
            }
        }
        if (res != 1) break;

        /* 4a. Backward edge Gram -> u */
        int u_changed = 0;
        for (int i = 0; i < g->n && res == 1; ++i) {
            for (int j = i + 1; j < g->n; ++j) {
                if (!((g->adj_mask[i] >> j) & 1U)) continue;
                miv_inter(&nu, u_iv, &G[i][j]);
                if (miv_empty(&nu)) { res = -1; break; }
                if (miv_finite(&nu)) {
                    mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                    mpfr_sub(dl, nu.lo, u_iv->lo, MPFR_RNDN);
                    mpfr_sub(dh, u_iv->hi, nu.hi, MPFR_RNDN);
                    if (mpfr_cmp_d(dl, 1e-10) > 0 || mpfr_cmp_d(dh, 1e-10) > 0) { u_changed = 1; changed = 1; }
                    mpfr_clear(dl); mpfr_clear(dh);
                    miv_set(u_iv, &nu);
                }
            }
        }
        if (res != 1) break;
        if (u_changed) {
            miv_sqr(&u2, u_iv); miv_sub(&om_u2, &one, &u2);
            if (!miv_finite(&om_u2) || mpfr_cmp_d(om_u2.lo, 1e-9) <= 0) { res = 0; break; }
            for (int i = 0; i < g->n && res == 1; ++i) {
                for (int j = i + 1; j < g->n; ++j) {
                    if ((g->adj_mask[i] >> j) & 1U) miv_set(&bnd, u_iv);
                    else { mpfr_set_si(bnd.lo, -1, MPFR_RNDD); mpfr_set(bnd.hi, u_iv->hi, MPFR_RNDU); }
                    miv_inter(&G[i][j], &G[i][j], &bnd);
                    if (miv_empty(&G[i][j])) { res = -1; break; }
                    miv_set(&G[j][i], &G[i][j]);
                }
            }
        }
        if (res != 1) break;

        /* 4b. Backward 2-hop Gram -> face corner angle */
        int ang_changed = u_changed;
        for (int fid = 0; fid < g->f_total && res == 1; ++fid) {
            int L = g->flen[fid];
            if (L < 4) continue;
            for (int t = 0; t < L; ++t) {
                int w = g->fverts[fid][(t + L - 1) % L];
                int b = g->fverts[fid][(t + 1) % L];
                int vi = g->face_var_idx[fid][t];
                miv_sub(&num, &G[w][b], &u2);
                if (!miv_div(&cth, &num, &om_u2)) continue;
                int ac = miv_acos(&th, &cth);
                if (ac == -1) { res = -1; break; }
                if (ac != 1) continue;
                miv_inter(&nv, &box->var[vi], &th);
                if (miv_empty(&nv)) { res = -1; break; }
                if (miv_finite(&nv)) {
                    mpfr_t dl, dh; mpfr_init2(dl, PREC); mpfr_init2(dh, PREC);
                    mpfr_sub(dl, nv.lo, box->var[vi].lo, MPFR_RNDN);
                    mpfr_sub(dh, box->var[vi].hi, nv.hi, MPFR_RNDN);
                    if (mpfr_cmp_d(dl, 1e-10) > 0 || mpfr_cmp_d(dh, 1e-10) > 0) { ang_changed = 1; changed = 1; }
                    mpfr_clear(dl); mpfr_clear(dh);
                    miv_set(&box->var[vi], &nv);
                }
            }
        }
        if (res != 1) break;
        if (ang_changed) {
            int prc = propagate_mangles(g, u_iv, poly_flags, box);
            if (prc != 1) { res = prc; break; }
        }
        if (!changed) break;
    }

cleanup:
    if (G_out != NULL && res == 1) {
        for (int i = 0; i < g->n; ++i) {
            for (int j = 0; j < g->n; ++j) miv_set(&G_out[i][j], &G[i][j]);
        }
    }
    for (int i = 0; i < g->n; ++i) {
        for (int j = 0; j < g->n; ++j) miv_clear(&G[i][j]);
    }
    miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&dot); miv_clear(&init_iv);
    miv_clear(&cth); miv_clear(&prod); miv_clear(&gwb); miv_clear(&nv); miv_clear(&nu);
    miv_clear(&num); miv_clear(&th);
    miv_clear(&gab2); miv_clear(&sab2); miv_clear(&sab); miv_clear(&gbc2); miv_clear(&sbc2);
    miv_clear(&sbc); miv_clear(&base); miv_clear(&rad); miv_clear(&bnd);
    return res;
}

/* ---------------- M8a Track C: Exact GMP mpq_t Equilibrium Stress Farkas Verifier ---------------- */
#define MAX_STRESS_VARS 96

static int verify_stress_farkas_mpq(
    const Graph *g, const MIval *u_iv, MIval G[MAXN][MAXN],
    const YPair *yp, int n_yp)
{
    if (n_yp <= 0) return 0;
    int edge_id[MAXN][MAXN];
    for (int i = 0; i < g->n; ++i)
        for (int j = 0; j < g->n; ++j) edge_id[i][j] = -1;
    int n_edges = 0;
    for (int u = 0; u < g->n; ++u) {
        for (int v = u + 1; v < g->n; ++v) {
            if ((g->adj_mask[u] >> v) & 1U) {
                if (n_edges >= MAX_STRESS_VARS) return 0;
                edge_id[u][v] = n_edges;
                edge_id[v][u] = n_edges;
                n_edges++;
            }
        }
    }
    if (n_edges <= 0) return 0;

    MIval one, u2, one_m_u2, C, prod;
    miv_init(&one); miv_init(&u2); miv_init(&one_m_u2); miv_init(&C); miv_init(&prod);
    miv_set_pt_d(&one, 1.0);
    miv_sqr(&u2, u_iv);
    miv_sub(&one_m_u2, &one, &u2);

    mpq_t c_q[MAX_STRESS_VARS];
    for (int e = 0; e < n_edges; ++e) { mpq_init(c_q[e]); mpq_set_si(c_q[e], 0, 1); }
    mpq_t y_q, q_c, term;
    mpq_init(y_q); mpq_init(q_c); mpq_init(term);

    int ok = 1;
    int max_cr = 2 * g->n * g->n;
    for (int m = 0; m < n_yp; ++m) {
        int cr = yp[m].idx;
        double yv = yp[m].val;
        if (!isfinite(yv) || yv <= 0.0 || cr < 0 || cr >= max_cr) { ok = 0; break; }
        int s = cr & 1;
        int pair = cr >> 1;
        int i = pair / g->n;
        int k = pair % g->n;
        if (i == k || i < 0 || i >= g->n || k < 0 || k >= g->n) { ok = 0; break; }

        mpq_set_d(y_q, yv);
        int ik_edge = ((g->adj_mask[i] >> k) & 1U) ? 1 : 0;
        for (int idx = 0; idx < g->deg[i]; ++idx) {
            int j = g->nbr[i][idx];
            int eid = edge_id[i][j];
            if (eid < 0) { ok = 0; break; }
            if (ik_edge) {
                if (j == k) miv_set(&C, &one_m_u2);
                else miv_sub(&C, &G[j][k], &u2);
            } else {
                miv_mul(&prod, u_iv, &G[i][k]);
                miv_sub(&C, &G[j][k], &prod);
            }
            if (!miv_finite(&C)) { ok = 0; break; }
            if (s == 0) {
                mpfr_to_mpq_exact(q_c, C.lo);
            } else {
                mpfr_to_mpq_exact(q_c, C.hi);
                mpq_neg(q_c, q_c);
            }
            mpq_mul(term, y_q, q_c);
            mpq_add(c_q[eid], c_q[eid], term);
        }
        if (!ok) break;
    }

    if (ok) {
        for (int e = 0; e < n_edges; ++e) {
            if (mpq_sgn(c_q[e]) <= 0) { ok = 0; break; }
        }
    }

    mpq_clear(y_q); mpq_clear(q_c); mpq_clear(term);
    for (int e = 0; e < n_edges; ++e) mpq_clear(c_q[e]);
    miv_clear(&one); miv_clear(&u2); miv_clear(&one_m_u2); miv_clear(&C); miv_clear(&prod);
    return ok;
}

/* ---------------- M7c Track D: 128-bit MPFR Interval AD Mean-Value + Krawczyk ---------------- */
typedef struct {
    MIval val;
    MIval d[MAX_AD_DIM];
} DualMval;

typedef struct {
    DualMval x, y, z;
} DualMVec3;

static void dm_init(DualMval *a) {
    miv_init(&a->val);
    for (int k = 0; k < MAX_AD_DIM; ++k) miv_init(&a->d[k]);
}
static void dm_clear(DualMval *a) {
    miv_clear(&a->val);
    for (int k = 0; k < MAX_AD_DIM; ++k) miv_clear(&a->d[k]);
}
static void dm_set(DualMval *dst, const DualMval *src, int dim) {
    miv_set(&dst->val, &src->val);
    for (int k = 0; k < dim; ++k) miv_set(&dst->d[k], &src->d[k]);
}
static void dm_const(DualMval *r, double c, int dim) {
    miv_set_pt_d(&r->val, c);
    for (int k = 0; k < dim; ++k) miv_set_pt_d(&r->d[k], 0.0);
}
static void dm_var(DualMval *r, const MIval *v, int idx, int dim) {
    miv_set(&r->val, v);
    for (int k = 0; k < dim; ++k) miv_set_pt_d(&r->d[k], (k == idx) ? 1.0 : 0.0);
}
static int dm_finite(const DualMval *a, int dim) {
    if (!miv_finite(&a->val)) return 0;
    for (int k = 0; k < dim; ++k) if (!miv_finite(&a->d[k])) return 0;
    return 1;
}
static void dmv_init(DualMVec3 *v) { dm_init(&v->x); dm_init(&v->y); dm_init(&v->z); }
static void dmv_clear(DualMVec3 *v) { dm_clear(&v->x); dm_clear(&v->y); dm_clear(&v->z); }
static void dmv_set(DualMVec3 *d, const DualMVec3 *s, int dim) {
    dm_set(&d->x, &s->x, dim); dm_set(&d->y, &s->y, dim); dm_set(&d->z, &s->z, dim);
}
static int dmv_finite(const DualMVec3 *a, int dim) {
    return dm_finite(&a->x, dim) && dm_finite(&a->y, dim) && dm_finite(&a->z, dim);
}

static void dm_add(DualMval *o, const DualMval *a, const DualMval *b, int dim) {
    miv_add(&o->val, &a->val, &b->val);
    for (int k = 0; k < dim; ++k) miv_add(&o->d[k], &a->d[k], &b->d[k]);
}
static void dm_sub(DualMval *o, const DualMval *a, const DualMval *b, int dim) {
    miv_sub(&o->val, &a->val, &b->val);
    for (int k = 0; k < dim; ++k) miv_sub(&o->d[k], &a->d[k], &b->d[k]);
}
static void dm_mul(DualMval *o, const DualMval *a, const DualMval *b, int dim) {
    MIval p1, p2; miv_init(&p1); miv_init(&p2);
    DualMval tmp; dm_init(&tmp);
    miv_mul(&tmp.val, &a->val, &b->val);
    for (int k = 0; k < dim; ++k) {
        miv_mul(&p1, &a->d[k], &b->val);
        miv_mul(&p2, &a->val, &b->d[k]);
        miv_add(&tmp.d[k], &p1, &p2);
    }
    dm_set(o, &tmp, dim);
    dm_clear(&tmp); miv_clear(&p1); miv_clear(&p2);
}
static void dm_sqr(DualMval *o, const DualMval *a, int dim) {
    MIval two, two_a; miv_init(&two); miv_init(&two_a); miv_set_pt_d(&two, 2.0);
    DualMval tmp; dm_init(&tmp);
    miv_sqr(&tmp.val, &a->val);
    miv_mul(&two_a, &two, &a->val);
    for (int k = 0; k < dim; ++k) miv_mul(&tmp.d[k], &two_a, &a->d[k]);
    dm_set(o, &tmp, dim);
    dm_clear(&tmp); miv_clear(&two); miv_clear(&two_a);
}
static int dm_div(DualMval *o, const DualMval *a, const DualMval *b, int dim) {
    if (!dm_finite(a, dim) || !dm_finite(b, dim)) return 0;
    if (mpfr_sgn(b->val.lo) <= 0 && mpfr_sgn(b->val.hi) >= 0) return 0;
    MIval q, b2, p1, p2, num;
    miv_init(&q); miv_init(&b2); miv_init(&p1); miv_init(&p2); miv_init(&num);
    DualMval tmp; dm_init(&tmp);
    int ok = 0;
    if (!miv_div(&q, &a->val, &b->val)) goto done;
    miv_sqr(&b2, &b->val);
    if (!miv_finite(&b2) || mpfr_cmp_d(b2.lo, 1e-18) <= 0) goto done;
    miv_set(&tmp.val, &q);
    for (int k = 0; k < dim; ++k) {
        miv_mul(&p1, &a->d[k], &b->val);
        miv_mul(&p2, &a->val, &b->d[k]);
        miv_sub(&num, &p1, &p2);
        if (!miv_div(&tmp.d[k], &num, &b2)) goto done;
    }
    if (dm_finite(&tmp, dim)) { dm_set(o, &tmp, dim); ok = 1; }
done:
    dm_clear(&tmp); miv_clear(&q); miv_clear(&b2); miv_clear(&p1); miv_clear(&p2); miv_clear(&num);
    return ok;
}
/* Returns: 1 = ok, -1 = contradiction (a.val.hi < 0), 0 = inconclusive/singular */
static int dm_sqrt(DualMval *o, const DualMval *a, int dim) {
    if (!dm_finite(a, dim)) return 0;
    if (mpfr_sgn(a->val.hi) < 0) return -1;
    if (mpfr_cmp_d(a->val.lo, 1e-10) <= 0) return 0;
    MIval sq, two, two_sq; miv_init(&sq); miv_init(&two); miv_init(&two_sq); miv_set_pt_d(&two, 2.0);
    DualMval tmp; dm_init(&tmp);
    int rc = 0;
    if (miv_sqrt(&sq, &a->val) != 1) goto done;
    miv_mul(&two_sq, &two, &sq);
    miv_set(&tmp.val, &sq);
    for (int k = 0; k < dim; ++k) {
        if (!miv_div(&tmp.d[k], &a->d[k], &two_sq)) goto done;
    }
    if (dm_finite(&tmp, dim)) { dm_set(o, &tmp, dim); rc = 1; }
done:
    dm_clear(&tmp); miv_clear(&sq); miv_clear(&two); miv_clear(&two_sq);
    return rc;
}
static int dm_cos_0_pi(DualMval *o, const DualMval *a, int dim) {
    if (!dm_finite(a, dim)) return 0;
    MIval c, s, ms; miv_init(&c); miv_init(&s); miv_init(&ms);
    DualMval tmp; dm_init(&tmp);
    int rc = 0;
    if (miv_cos_0_pi(&c, &a->val) != 1 || miv_sin_0_pi(&s, &a->val) != 1) goto done;
    miv_neg(&ms, &s);
    miv_set(&tmp.val, &c);
    for (int k = 0; k < dim; ++k) miv_mul(&tmp.d[k], &ms, &a->d[k]);
    if (dm_finite(&tmp, dim)) { dm_set(o, &tmp, dim); rc = 1; }
done:
    dm_clear(&tmp); miv_clear(&c); miv_clear(&s); miv_clear(&ms);
    return rc;
}
static int dm_sin_0_pi(DualMval *o, const DualMval *a, int dim) {
    if (!dm_finite(a, dim)) return 0;
    MIval c, s; miv_init(&c); miv_init(&s);
    DualMval tmp; dm_init(&tmp);
    int rc = 0;
    if (miv_sin_0_pi(&s, &a->val) != 1 || miv_cos_0_pi(&c, &a->val) != 1) goto done;
    miv_set(&tmp.val, &s);
    for (int k = 0; k < dim; ++k) miv_mul(&tmp.d[k], &c, &a->d[k]);
    if (dm_finite(&tmp, dim)) { dm_set(o, &tmp, dim); rc = 1; }
done:
    dm_clear(&tmp); miv_clear(&c); miv_clear(&s);
    return rc;
}

static void dmv_add(DualMVec3 *o, const DualMVec3 *a, const DualMVec3 *b, int dim) {
    dm_add(&o->x, &a->x, &b->x, dim); dm_add(&o->y, &a->y, &b->y, dim); dm_add(&o->z, &a->z, &b->z, dim);
}
static void dmv_sub(DualMVec3 *o, const DualMVec3 *a, const DualMVec3 *b, int dim) {
    dm_sub(&o->x, &a->x, &b->x, dim); dm_sub(&o->y, &a->y, &b->y, dim); dm_sub(&o->z, &a->z, &b->z, dim);
}
static void dmv_scale(DualMVec3 *o, const DualMval *s, const DualMVec3 *a, int dim) {
    dm_mul(&o->x, s, &a->x, dim); dm_mul(&o->y, s, &a->y, dim); dm_mul(&o->z, s, &a->z, dim);
}
static void dmv_dot(DualMval *o, const DualMVec3 *a, const DualMVec3 *b, int dim) {
    DualMval t1, t2, t3, t12; dm_init(&t1); dm_init(&t2); dm_init(&t3); dm_init(&t12);
    dm_mul(&t1, &a->x, &b->x, dim); dm_mul(&t2, &a->y, &b->y, dim); dm_mul(&t3, &a->z, &b->z, dim);
    dm_add(&t12, &t1, &t2, dim); dm_add(o, &t12, &t3, dim);
    dm_clear(&t1); dm_clear(&t2); dm_clear(&t3); dm_clear(&t12);
}
static void dmv_cross(DualMVec3 *o, const DualMVec3 *a, const DualMVec3 *b, int dim) {
    DualMval p1, p2; dm_init(&p1); dm_init(&p2);
    DualMVec3 tmp; dmv_init(&tmp);
    dm_mul(&p1, &a->y, &b->z, dim); dm_mul(&p2, &a->z, &b->y, dim); dm_sub(&tmp.x, &p1, &p2, dim);
    dm_mul(&p1, &a->z, &b->x, dim); dm_mul(&p2, &a->x, &b->z, dim); dm_sub(&tmp.y, &p1, &p2, dim);
    dm_mul(&p1, &a->x, &b->y, dim); dm_mul(&p2, &a->y, &b->x, dim); dm_sub(&tmp.z, &p1, &p2, dim);
    dmv_set(o, &tmp, dim);
    dmv_clear(&tmp); dm_clear(&p1); dm_clear(&p2);
}
static void dmv_norm2(DualMval *o, const DualMVec3 *a, int dim) {
    DualMval sx, sy, sz, sxy; dm_init(&sx); dm_init(&sy); dm_init(&sz); dm_init(&sxy);
    dm_sqr(&sx, &a->x, dim); dm_sqr(&sy, &a->y, dim); dm_sqr(&sz, &a->z, dim);
    dm_add(&sxy, &sx, &sy, dim); dm_add(o, &sxy, &sz, dim);
    dm_clear(&sx); dm_clear(&sy); dm_clear(&sz); dm_clear(&sxy);
}

static int place_triangle_ad_mpfr(DualMVec3 *pc_out, const DualMval *u, const DualMVec3 *pa, const DualMVec3 *pb, int dim) {
    DualMval one, two, one_p_u, c1, two_u, one_p_2u, sq, c2;
    DualMVec3 sum, crs, t1, t2;
    dm_init(&one); dm_init(&two); dm_init(&one_p_u); dm_init(&c1);
    dm_init(&two_u); dm_init(&one_p_2u); dm_init(&sq); dm_init(&c2);
    dmv_init(&sum); dmv_init(&crs); dmv_init(&t1); dmv_init(&t2);
    dm_const(&one, 1.0, dim); dm_const(&two, 2.0, dim);
    int rc = 0;
    dm_add(&one_p_u, &one, u, dim);
    if (!dm_div(&c1, u, &one_p_u, dim)) goto done;
    dm_mul(&two_u, &two, u, dim); dm_add(&one_p_2u, &one, &two_u, dim);
    rc = dm_sqrt(&sq, &one_p_2u, dim);
    if (rc != 1) goto done;
    if (!dm_div(&c2, &sq, &one_p_u, dim)) { rc = 0; goto done; }
    dmv_add(&sum, pa, pb, dim); dmv_cross(&crs, pb, pa, dim);
    dmv_scale(&t1, &c1, &sum, dim); dmv_scale(&t2, &c2, &crs, dim);
    dmv_add(pc_out, &t1, &t2, dim);
    rc = dmv_finite(pc_out, dim) ? 1 : 0;
done:
    dm_clear(&one); dm_clear(&two); dm_clear(&one_p_u); dm_clear(&c1);
    dm_clear(&two_u); dm_clear(&one_p_2u); dm_clear(&sq); dm_clear(&c2);
    dmv_clear(&sum); dmv_clear(&crs); dmv_clear(&t1); dmv_clear(&t2);
    return rc;
}

static int place_rhombus_ad_mpfr(DualMVec3 *pe_out, const DualMVec3 *pa, const DualMVec3 *pb, const DualMVec3 *pc, int dim) {
    DualMVec3 n, scaled; DualMval n2, bn, two, two_bn, coef;
    dmv_init(&n); dmv_init(&scaled);
    dm_init(&n2); dm_init(&bn); dm_init(&two); dm_init(&two_bn); dm_init(&coef);
    dm_const(&two, 2.0, dim);
    int rc = 0;
    dmv_cross(&n, pa, pc, dim); dmv_norm2(&n2, &n, dim);
    if (!dm_finite(&n2, dim) || mpfr_cmp_d(n2.val.lo, 1e-10) <= 0) goto done;
    dmv_dot(&bn, pb, &n, dim); dm_mul(&two_bn, &two, &bn, dim);
    if (!dm_div(&coef, &two_bn, &n2, dim)) goto done;
    dmv_scale(&scaled, &coef, &n, dim); dmv_sub(pe_out, pb, &scaled, dim);
    rc = dmv_finite(pe_out, dim) ? 1 : 0;
done:
    dmv_clear(&n); dmv_clear(&scaled);
    dm_clear(&n2); dm_clear(&bn); dm_clear(&two); dm_clear(&two_bn); dm_clear(&coef);
    return rc;
}

static int place_hinge_ad_mpfr(DualMVec3 *pw_out, const DualMval *u, const DualMVec3 *pa, const DualMVec3 *pb, const DualMval *th, int dim) {
    DualMval one, u2, om_u2, s, inv_s, cth, sth;
    DualMVec3 upa, raw_e1, e1, e2, ce1, se2, tang, stang;
    dm_init(&one); dm_init(&u2); dm_init(&om_u2); dm_init(&s);
    dm_init(&inv_s); dm_init(&cth); dm_init(&sth);
    dmv_init(&upa); dmv_init(&raw_e1); dmv_init(&e1); dmv_init(&e2);
    dmv_init(&ce1); dmv_init(&se2); dmv_init(&tang); dmv_init(&stang);
    dm_const(&one, 1.0, dim);
    int rc = 0;
    dm_sqr(&u2, u, dim); dm_sub(&om_u2, &one, &u2, dim);
    rc = dm_sqrt(&s, &om_u2, dim);
    if (rc != 1) goto done;
    if (!dm_div(&inv_s, &one, &s, dim)) { rc = 0; goto done; }
    if (dm_cos_0_pi(&cth, th, dim) != 1 || dm_sin_0_pi(&sth, th, dim) != 1) { rc = 0; goto done; }
    dmv_scale(&upa, u, pa, dim); dmv_sub(&raw_e1, pb, &upa, dim);
    dmv_scale(&e1, &inv_s, &raw_e1, dim); dmv_cross(&e2, pa, &e1, dim);
    dmv_scale(&ce1, &cth, &e1, dim); dmv_scale(&se2, &sth, &e2, dim);
    dmv_sub(&tang, &ce1, &se2, dim); dmv_scale(&stang, &s, &tang, dim);
    dmv_add(pw_out, &upa, &stang, dim);
    rc = dmv_finite(pw_out, dim) ? 1 : 0;
done:
    dm_clear(&one); dm_clear(&u2); dm_clear(&om_u2); dm_clear(&s);
    dm_clear(&inv_s); dm_clear(&cth); dm_clear(&sth);
    dmv_clear(&upa); dmv_clear(&raw_e1); dmv_clear(&e1); dmv_clear(&e2);
    dmv_clear(&ce1); dmv_clear(&se2); dmv_clear(&tang); dmv_clear(&stang);
    return rc;
}

static int place_two_circle_ad_mpfr(DualMVec3 *pw_out, const DualMval *u, const DualMVec3 *pa, const DualMVec3 *pb, int sign, int dim) {
    DualMval one, two, c, one_p_c, u2, two_u2, rad_num, c2_iv, om_c2, rad_den, c1, ratio, c2_coef;
    DualMVec3 sum, crs, base, perp;
    dm_init(&one); dm_init(&two); dm_init(&c); dm_init(&one_p_c);
    dm_init(&u2); dm_init(&two_u2); dm_init(&rad_num); dm_init(&c2_iv);
    dm_init(&om_c2); dm_init(&rad_den); dm_init(&c1); dm_init(&ratio); dm_init(&c2_coef);
    dmv_init(&sum); dmv_init(&crs); dmv_init(&base); dmv_init(&perp);
    dm_const(&one, 1.0, dim); dm_const(&two, 2.0, dim);
    int rc = 0;

    dmv_dot(&c, pa, pb, dim);
    if (!dm_finite(&c, dim)) goto done;
    dm_add(&one_p_c, &one, &c, dim);
    dm_sqr(&u2, u, dim); dm_mul(&two_u2, &two, &u2, dim);
    dm_sub(&rad_num, &one_p_c, &two_u2, dim);
    if (!dm_finite(&rad_num, dim)) goto done;
    if (mpfr_sgn(rad_num.val.hi) < 0) { rc = -1; goto done; }
    dm_sqr(&c2_iv, &c, dim); dm_sub(&om_c2, &one, &c2_iv, dim);
    if (!dm_finite(&one_p_c, dim) || mpfr_cmp_d(one_p_c.val.lo, 1e-10) <= 0 ||
        !dm_finite(&om_c2, dim) || mpfr_cmp_d(om_c2.val.lo, 1e-10) <= 0) goto done;
    dm_mul(&rad_den, &one_p_c, &om_c2, dim);
    if (!dm_finite(&rad_den, dim) || mpfr_cmp_d(rad_den.val.lo, 1e-12) <= 0) goto done;
    if (!dm_div(&c1, u, &one_p_c, dim) || !dm_div(&ratio, &rad_num, &rad_den, dim)) goto done;
    rc = dm_sqrt(&c2_coef, &ratio, dim);
    if (rc != 1) goto done;
    dmv_add(&sum, pa, pb, dim); dmv_cross(&crs, pa, pb, dim);
    dmv_scale(&base, &c1, &sum, dim); dmv_scale(&perp, &c2_coef, &crs, dim);
    if (sign >= 0) dmv_add(pw_out, &base, &perp, dim); else dmv_sub(pw_out, &base, &perp, dim);
    rc = dmv_finite(pw_out, dim) ? 1 : 0;
done:
    dm_clear(&one); dm_clear(&two); dm_clear(&c); dm_clear(&one_p_c);
    dm_clear(&u2); dm_clear(&two_u2); dm_clear(&rad_num); dm_clear(&c2_iv);
    dm_clear(&om_c2); dm_clear(&rad_den); dm_clear(&c1); dm_clear(&ratio); dm_clear(&c2_coef);
    dmv_clear(&sum); dmv_clear(&crs); dmv_clear(&base); dmv_clear(&perp);
    return rc;
}

static int replay_tape_ad_mpfr(
    int sa, int sb, const TapeState *ts,
    const MIval *u_iv, const MAngleBox *abox, int dim,
    DualMVec3 pos_ad[MAXN], uint32_t *placed_out)
{
    DualMval u_ad, one, zero, u2, om_u2, s_u, th_ad;
    dm_init(&u_ad); dm_init(&one); dm_init(&zero); dm_init(&u2); dm_init(&om_u2); dm_init(&s_u); dm_init(&th_ad);
    dm_var(&u_ad, u_iv, 0, dim);
    dm_const(&one, 1.0, dim); dm_const(&zero, 0.0, dim);
    dm_sqr(&u2, &u_ad, dim); dm_sub(&om_u2, &one, &u2, dim);
    int rc = dm_sqrt(&s_u, &om_u2, dim);
    if (rc != 1) goto done;

    uint32_t pl = (1U << sa) | (1U << sb);
    dm_set(&pos_ad[sa].x, &zero, dim); dm_set(&pos_ad[sa].y, &zero, dim); dm_set(&pos_ad[sa].z, &one, dim);
    dm_set(&pos_ad[sb].x, &s_u, dim);  dm_set(&pos_ad[sb].y, &zero, dim); dm_set(&pos_ad[sb].z, &u_ad, dim);

    DualMVec3 pw; dmv_init(&pw);
    for (int s = 0; s < ts->tape_len; ++s) {
        const PlaceStep *ps = &ts->tape[s];
        if (ps->kind == PSTEP_TRI) {
            rc = place_triangle_ad_mpfr(&pw, &u_ad, &pos_ad[ps->a], &pos_ad[ps->b], dim);
        } else if (ps->kind == PSTEP_RHOMBUS) {
            rc = place_rhombus_ad_mpfr(&pw, &pos_ad[ps->a], &pos_ad[ps->b], &pos_ad[ps->c], dim);
        } else if (ps->kind == PSTEP_HINGE) {
            int vi = ps->c, h_idx = -1;
            for (int k = 0; k < ts->n_used_hinges; ++k) if (ts->used_hinges[k] == vi) { h_idx = k; break; }
            if (h_idx < 0 || 1 + h_idx >= dim) { rc = 0; break; }
            dm_var(&th_ad, &abox->var[vi], 1 + h_idx, dim);
            rc = place_hinge_ad_mpfr(&pw, &u_ad, &pos_ad[ps->a], &pos_ad[ps->b], &th_ad, dim);
        } else if (ps->kind == PSTEP_TWO_CIRCLE) {
            rc = place_two_circle_ad_mpfr(&pw, &u_ad, &pos_ad[ps->a], &pos_ad[ps->b], ps->c ? +1 : -1, dim);
        } else {
            rc = 0;
        }
        if (rc != 1) break;
        dmv_set(&pos_ad[ps->w], &pw, dim);
        pl |= (1U << ps->w);
    }
    dmv_clear(&pw);
    if (rc == 1) *placed_out = pl;
done:
    dm_clear(&u_ad); dm_clear(&one); dm_clear(&zero); dm_clear(&u2); dm_clear(&om_u2); dm_clear(&s_u); dm_clear(&th_ad);
    return rc;
}

static int invert_small_matrix_d(int d, const double A_in[MAX_AD_DIM][MAX_AD_DIM], double A_inv[MAX_AD_DIM][MAX_AD_DIM]) {
    double M[MAX_AD_DIM][2 * MAX_AD_DIM];
    for (int i = 0; i < d; ++i) {
        for (int j = 0; j < d; ++j) { M[i][j] = A_in[i][j]; M[i][d + j] = (i == j) ? 1.0 : 0.0; }
    }
    for (int col = 0; col < d; ++col) {
        int piv = col; double mx = fabs(M[col][col]);
        for (int r = col + 1; r < d; ++r) if (fabs(M[r][col]) > mx) { mx = fabs(M[r][col]); piv = r; }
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
        for (int j = 0; j < d; ++j) { if (!isfinite(M[i][d + j])) return 0; A_inv[i][j] = M[i][d + j]; }
    }
    return 1;
}

/* 128-bit MPFR Mean-Value + Multivariate Krawczyk Contraction.
 * Returns: 1 = feasible (tightening u_iv/abox in-place), -1 = CERTIFIED contradiction, 0 = inconclusive */
static int contract_krawczyk_mpfr(
    const Graph *g, int sa, int sb, MIval *u_iv, MAngleBox *abox,
    const TapeState *ts, int enable_mv_ineq, int enable_multi_krawczyk)
{
    int dim = 1 + ts->n_used_hinges;
    if (dim > MAX_AD_DIM || ts->tape_len == 0) return 1;

    MIval X[MAX_AD_DIM], z0[MAX_AD_DIM], dx[MAX_AD_DIM], X_new[MAX_AD_DIM];
    for (int k = 0; k < MAX_AD_DIM; ++k) {
        miv_init(&X[k]); miv_init(&z0[k]); miv_init(&dx[k]); miv_init(&X_new[k]);
    }
    miv_set(&X[0], u_iv);
    for (int k = 0; k < ts->n_used_hinges; ++k) miv_set(&X[1 + k], &abox->var[ts->used_hinges[k]]);
    for (int k = 0; k < dim; ++k) {
        mpfr_t mid; mpfr_init2(mid, PREC);
        mpfr_add(mid, X[k].lo, X[k].hi, MPFR_RNDN);
        mpfr_div_ui(mid, mid, 2, MPFR_RNDN);
        mpfr_set(z0[k].lo, mid, MPFR_RNDD); mpfr_set(z0[k].hi, mid, MPFR_RNDU);
        mpfr_clear(mid);
        miv_sub(&dx[k], &X[k], &z0[k]);
        miv_set(&X_new[k], &X[k]);
    }

    DualMVec3 pos_ad[MAXN], pos_mid[MAXN];
    for (int i = 0; i < MAXN; ++i) { dmv_init(&pos_ad[i]); dmv_init(&pos_mid[i]); }
    MAngleBox mid_abox; mab_init(&mid_abox, g->n_vars); mab_copy(&mid_abox, abox, g->n_vars);
    for (int k = 0; k < ts->n_used_hinges; ++k) miv_set(&mid_abox.var[ts->used_hinges[k]], &z0[1 + k]);

    #define MAX_EQS_MPFR 16
    MIval F0[MAX_EQS_MPFR], JF[MAX_EQS_MPFR][MAX_AD_DIM];
    for (int r = 0; r < MAX_EQS_MPFR; ++r) {
        miv_init(&F0[r]);
        for (int c = 0; c < MAX_AD_DIM; ++c) miv_init(&JF[r][c]);
    }
    int n_eqs = 0;

    DualMval u_ad, dot_ad, g_ad;
    dm_init(&u_ad); dm_init(&dot_ad); dm_init(&g_ad);
    MIval g0, p1, p2, p3, t12, E, term, Sk, negSk, delta_iv, cand, nv;
    miv_init(&g0); miv_init(&p1); miv_init(&p2); miv_init(&p3); miv_init(&t12);
    miv_init(&E); miv_init(&term); miv_init(&Sk); miv_init(&negSk);
    miv_init(&delta_iv); miv_init(&cand); miv_init(&nv);

    int res = 1;
    uint32_t pl_ad = 0, pl_mid = 0;
    int r1 = replay_tape_ad_mpfr(sa, sb, ts, u_iv, abox, dim, pos_ad, &pl_ad);
    if (r1 == -1) { res = -1; goto cleanup; }
    if (r1 != 1) { res = 1; goto cleanup; } /* fail-closed: skip contraction */

    int r2 = replay_tape_ad_mpfr(sa, sb, ts, &z0[0], &mid_abox, dim, pos_mid, &pl_mid);
    if (r2 != 1 || pl_mid != pl_ad) { res = 1; goto cleanup; }

    dm_var(&u_ad, &X[0], 0, dim);

    for (int i = 0; i < g->n && res == 1; ++i) {
        if (!((pl_ad >> i) & 1U)) continue;
        for (int j = i + 1; j < g->n && res == 1; ++j) {
            if (!((pl_ad >> j) & 1U)) continue;
            int is_edge = (int)((g->adj_mask[i] >> j) & 1U);

            dmv_dot(&dot_ad, &pos_ad[i], &pos_ad[j], dim);
            dm_sub(&g_ad, &dot_ad, &u_ad, dim);
            if (!dm_finite(&g_ad, dim)) continue;

            miv_mul(&p1, &pos_mid[i].x.val, &pos_mid[j].x.val);
            miv_mul(&p2, &pos_mid[i].y.val, &pos_mid[j].y.val);
            miv_mul(&p3, &pos_mid[i].z.val, &pos_mid[j].z.val);
            miv_add(&t12, &p1, &p2); miv_add(&t12, &t12, &p3);
            miv_sub(&g0, &t12, &z0[0]);
            if (!miv_finite(&g0)) continue;

            /* Centered-form zero-order refutation */
            miv_set(&E, &g0);
            for (int k = 0; k < dim; ++k) { miv_mul(&term, &g_ad.d[k], &dx[k]); miv_add(&E, &E, &term); }
            if (!miv_finite(&E)) continue;
            if (is_edge) {
                if (mpfr_sgn(E.lo) > 0 || mpfr_sgn(E.hi) < 0) { res = -1; break; }
            } else {
                if (mpfr_sgn(E.lo) > 0) { res = -1; break; }
            }

            if (is_edge && n_eqs < MAX_EQS_MPFR) {
                double gnorm = 0.0;
                for (int k = 0; k < dim; ++k) {
                    gnorm += fmax(fabs(mpfr_get_d(g_ad.d[k].lo, MPFR_RNDD)), fabs(mpfr_get_d(g_ad.d[k].hi, MPFR_RNDU)));
                }
                if (gnorm > 1e-6) {
                    miv_set(&F0[n_eqs], &g0);
                    for (int k = 0; k < dim; ++k) miv_set(&JF[n_eqs][k], &g_ad.d[k]);
                    n_eqs++;
                }
            }

            /* Coordinate-wise Mean-Value Contraction */
            if (is_edge || enable_mv_ineq) {
                for (int k = 0; k < dim && res == 1; ++k) {
                    const MIval *Gk = &g_ad.d[k];
                    if (mpfr_sgn(Gk->lo) <= 0 && mpfr_sgn(Gk->hi) >= 0) continue;
                    miv_set(&Sk, &g0);
                    for (int r = 0; r < dim; ++r) {
                        if (r == k) continue;
                        miv_mul(&term, &g_ad.d[r], &dx[r]);
                        miv_add(&Sk, &Sk, &term);
                    }
                    if (!miv_finite(&Sk)) continue;
                    if (is_edge) {
                        miv_neg(&negSk, &Sk);
                        if (!miv_div(&delta_iv, &negSk, Gk)) continue;
                        miv_add(&cand, &z0[k], &delta_iv);
                        miv_inter(&nv, &X_new[k], &cand);
                        if (miv_empty(&nv)) { res = -1; break; }
                        if (miv_finite(&nv)) miv_set(&X_new[k], &nv);
                    } else {
                        mpfr_t U, d_bnd, new_b;
                        mpfr_init2(U, PREC); mpfr_init2(d_bnd, PREC); mpfr_init2(new_b, PREC);
                        mpfr_neg(U, Sk.lo, MPFR_RNDU);
                        if (mpfr_sgn(Gk->lo) > 0) {
                            const mpfr_t *den = (mpfr_sgn(U) >= 0) ? &Gk->lo : &Gk->hi;
                            mpfr_div(d_bnd, U, *den, MPFR_RNDU);
                            mpfr_add(new_b, z0[k].hi, d_bnd, MPFR_RNDU);
                            if (mpfr_number_p(new_b) && mpfr_cmp(new_b, X_new[k].hi) < 0) {
                                if (mpfr_cmp(new_b, X_new[k].lo) < 0) res = -1;
                                else mpfr_set(X_new[k].hi, new_b, MPFR_RNDU);
                            }
                        } else if (mpfr_sgn(Gk->hi) < 0) {
                            const mpfr_t *den = (mpfr_sgn(U) >= 0) ? &Gk->hi : &Gk->lo;
                            mpfr_div(d_bnd, U, *den, MPFR_RNDD);
                            mpfr_add(new_b, z0[k].lo, d_bnd, MPFR_RNDD);
                            if (mpfr_number_p(new_b) && mpfr_cmp(new_b, X_new[k].lo) > 0) {
                                if (mpfr_cmp(new_b, X_new[k].hi) > 0) res = -1;
                                else mpfr_set(X_new[k].lo, new_b, MPFR_RNDD);
                            }
                        }
                        mpfr_clear(U); mpfr_clear(d_bnd); mpfr_clear(new_b);
                    }
                }
            }
        }
    }

    /* Multivariate d x d Interval Krawczyk in 128-bit MPFR */
    if (res == 1 && enable_multi_krawczyk && n_eqs >= dim && dim >= 1) {
        double J0[MAX_EQS_MPFR][MAX_AD_DIM], JTJ[MAX_AD_DIM][MAX_AD_DIM], JTJ_inv[MAX_AD_DIM][MAX_AD_DIM];
        for (int r = 0; r < n_eqs; ++r) {
            for (int c = 0; c < dim; ++c) {
                J0[r][c] = 0.5 * (mpfr_get_d(JF[r][c].lo, MPFR_RNDD) + mpfr_get_d(JF[r][c].hi, MPFR_RNDU));
            }
        }
        for (int i = 0; i < dim; ++i) {
            for (int j = 0; j < dim; ++j) {
                double s = 0.0;
                for (int r = 0; r < n_eqs; ++r) s += J0[r][i] * J0[r][j];
                JTJ[i][j] = s;
            }
        }
        if (invert_small_matrix_d(dim, JTJ, JTJ_inv)) {
            MIval C_iv, cf, m_dx, cjf, Mij, Ki, one_iv, zero_iv;
            miv_init(&C_iv); miv_init(&cf); miv_init(&m_dx); miv_init(&cjf);
            miv_init(&Mij); miv_init(&Ki); miv_init(&one_iv); miv_init(&zero_iv);
            miv_set_pt_d(&one_iv, 1.0); miv_set_pt_d(&zero_iv, 0.0);
            for (int i = 0; i < dim && res == 1; ++i) {
                double Crow[MAX_EQS_MPFR];
                for (int r = 0; r < n_eqs; ++r) {
                    double s = 0.0;
                    for (int j = 0; j < dim; ++j) s += JTJ_inv[i][j] * J0[r][j];
                    Crow[r] = s;
                }
                miv_set_pt_d(&cf, 0.0);
                for (int r = 0; r < n_eqs; ++r) {
                    miv_set_pt_d(&C_iv, Crow[r]);
                    miv_mul(&term, &C_iv, &F0[r]);
                    miv_add(&cf, &cf, &term);
                }
                miv_set_pt_d(&m_dx, 0.0);
                for (int j = 0; j < dim; ++j) {
                    miv_set_pt_d(&cjf, 0.0);
                    for (int r = 0; r < n_eqs; ++r) {
                        miv_set_pt_d(&C_iv, Crow[r]);
                        miv_mul(&term, &C_iv, &JF[r][j]);
                        miv_add(&cjf, &cjf, &term);
                    }
                    miv_sub(&Mij, (i == j) ? &one_iv : &zero_iv, &cjf);
                    miv_mul(&term, &Mij, &dx[j]);
                    miv_add(&m_dx, &m_dx, &term);
                }
                miv_sub(&t12, &z0[i], &cf);
                miv_add(&Ki, &t12, &m_dx);
                if (!miv_finite(&Ki)) continue;
                miv_inter(&nv, &X_new[i], &Ki);
                if (miv_empty(&nv)) { res = -1; break; }
                if (miv_finite(&nv)) miv_set(&X_new[i], &nv);
            }
            miv_clear(&C_iv); miv_clear(&cf); miv_clear(&m_dx); miv_clear(&cjf);
            miv_clear(&Mij); miv_clear(&Ki); miv_clear(&one_iv); miv_clear(&zero_iv);
        }
    }

    if (res == 1) {
        miv_set(u_iv, &X_new[0]);
        for (int k = 0; k < ts->n_used_hinges; ++k) miv_set(&abox->var[ts->used_hinges[k]], &X_new[1 + k]);
    }

cleanup:
    for (int k = 0; k < MAX_AD_DIM; ++k) {
        miv_clear(&X[k]); miv_clear(&z0[k]); miv_clear(&dx[k]); miv_clear(&X_new[k]);
    }
    for (int i = 0; i < MAXN; ++i) { dmv_clear(&pos_ad[i]); dmv_clear(&pos_mid[i]); }
    mab_clear(&mid_abox, g->n_vars);
    for (int r = 0; r < MAX_EQS_MPFR; ++r) {
        miv_clear(&F0[r]);
        for (int c = 0; c < MAX_AD_DIM; ++c) miv_clear(&JF[r][c]);
    }
    dm_clear(&u_ad); dm_clear(&dot_ad); dm_clear(&g_ad);
    miv_clear(&g0); miv_clear(&p1); miv_clear(&p2); miv_clear(&p3); miv_clear(&t12);
    miv_clear(&E); miv_clear(&term); miv_clear(&Sk); miv_clear(&negSk);
    miv_clear(&delta_iv); miv_clear(&cand); miv_clear(&nv);
    return res;
}

/* ---------------- Track C / M7c Track D: Nested JSON Explicit Split+Contraction Tree Parser & Verifier ---------------- */
#define MAX_TREE_NODES 32768
#define MAX_LP_LEAF_DUALS 65536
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

typedef struct {
    int kind;
    int var;
    int arg1;
    int arg2;
    int arg3;
    int r3_b;
    double mid;
    double bnd;
    int left;
    int right;
    uint8_t sigma[17];
} ParsedTreeNode;

typedef struct {
    ParsedTreeNode nodes[MAX_TREE_NODES];
    int count;
    YPair duals[MAX_LP_LEAF_DUALS];
    int dual_len;
} ParsedTree;

static void skip_ws(const char **p) {
    while (**p == ' ' || **p == '\t' || **p == '\n' || **p == '\r') (*p)++;
}

static int parse_tree_node(const char **p, ParsedTree *tr) {
    skip_ws(p);
    if (**p != '{') return -1;
    (*p)++;
    if (tr->count >= MAX_TREE_NODES) return -1;
    int idx = tr->count++;
    ParsedTreeNode *tn = &tr->nodes[idx];
    memset(tn, 0, sizeof(*tn));
    tn->kind = -1;
    tn->left = -1;
    tn->right = -1;
    tn->mid = NAN;
    tn->bnd = NAN;
    tn->arg3 = -1;

    while (1) {
        skip_ws(p);
        if (**p == '}') { (*p)++; break; }
        if (**p != '"') return -1;
        (*p)++;
        char key = **p;
        if (!key) return -1;
        (*p)++;
        if (**p != '"') return -1;
        (*p)++;
        skip_ws(p);
        if (**p != ':') return -1;
        (*p)++;
        skip_ws(p);

        if (key == 't') {
            if (**p != '"') return -1;
            (*p)++;
            char typ = **p;
            (*p)++;
            if (**p != '"') return -1;
            (*p)++;
            if (typ == 'L') tn->kind = TNODE_LEAF;
            else if (typ == 'U') tn->kind = TNODE_SPLIT_U;
            else if (typ == 'A') tn->kind = TNODE_SPLIT_ANG;
            else if (typ == 'R') tn->kind = TNODE_SPLIT_R3;
            else if (typ == 'H') tn->kind = TNODE_PLACE_HINGE;
            else if (typ == 'F') tn->kind = TNODE_LP_LEAF;
            else if (typ == 'D') tn->kind = TNODE_DANZER_BALL;
            else if (typ == 'B') tn->kind = TNODE_CONTRACT_LP_BOUND;
            else if (typ == 'G') tn->kind = TNODE_CONTRACT_GRAM;
            else if (typ == 'K') tn->kind = TNODE_CONTRACT_KRAWCZYK;
            else if (typ == 'E') tn->kind = TNODE_CONTRACT_EMPTY;
            else if (typ == 'S') tn->kind = TNODE_STRESS_LP_LEAF;
            else return -1;
        } else if (key == 'm') {
            char *end = NULL;
            tn->mid = strtod(*p, &end);
            if (end == *p) return -1;
            *p = end;
        } else if (key == 'v' || key == 'w' || key == 'f') {
            char *end = NULL;
            tn->var = (int)strtol(*p, &end, 10);
            if (end == *p) return -1;
            *p = end;
        } else if (key == 'a' || key == 'p' || key == 'z') {
            char *end = NULL;
            tn->arg1 = (int)strtol(*p, &end, 10);
            if (end == *p) return -1;
            *p = end;
        } else if (key == 'd') {
            char *end = NULL;
            tn->arg3 = (int)strtol(*p, &end, 10);
            if (end == *p) return -1;
            *p = end;
        } else if (key == 'k') {
            if (**p != '"') return -1;
            (*p)++;
            if (strncmp(*p, "gram\"", 5) == 0) { tn->var = 0; *p += 5; }
            else if (strncmp(*p, "krawczyk\"", 9) == 0) { tn->var = 1; *p += 9; }
            else return -1;
        } else if (key == 'y') {
            if (**p != '[') return -1;
            (*p)++;
            tn->arg1 = tr->dual_len;
            tn->arg2 = 0;
            while (1) {
                skip_ws(p);
                if (**p == ']') { (*p)++; break; }
                if (**p != '[') return -1;
                (*p)++;
                char *end = NULL;
                int r_idx = (int)strtol(*p, &end, 10);
                if (end == *p || *end != ',') return -1;
                *p = end + 1;
                double val = strtod(*p, &end);
                if (end == *p || *end != ']') return -1;
                *p = end + 1;
                if (tr->dual_len >= MAX_LP_LEAF_DUALS) return -1;
                tr->duals[tr->dual_len].idx = r_idx;
                tr->duals[tr->dual_len].val = val;
                tr->dual_len++;
                tn->arg2++;
                skip_ws(p);
                if (**p == ',') { (*p)++; continue; }
                if (**p == ']') { (*p)++; break; }
                return -1;
            }
        } else if (key == 's') {
            if (**p != '[') return -1;
            (*p)++;
            int sc = 0;
            while (sc < 17) {
                skip_ws(p);
                char *end = NULL;
                long sv = strtol(*p, &end, 10);
                if (end == *p || sv < 0 || sv >= 17) return -1;
                tn->sigma[sc++] = (uint8_t)sv;
                *p = end;
                skip_ws(p);
                if (sc < 17) { if (**p != ',') return -1; (*p)++; }
                else { if (**p != ']') return -1; (*p)++; }
            }
        } else if (key == 'b') {
            char *end = NULL;
            double v = strtod(*p, &end);
            if (end == *p) return -1;
            tn->bnd = v;
            tn->r3_b = (int)v;
            *p = end;
        } else if (key == 'l' || key == 'c') {
            int ch = parse_tree_node(p, tr);
            if (ch < 0) return -1;
            tr->nodes[idx].left = ch;
        } else if (key == 'r') {
            int ch = parse_tree_node(p, tr);
            if (ch < 0) return -1;
            tr->nodes[idx].right = ch;
        } else {
            return -1;
        }
        skip_ws(p);
        if (**p == ',') { (*p)++; continue; }
        if (**p == '}') { (*p)++; break; }
        return -1;
    }
    return (tr->nodes[idx].kind >= 0) ? idx : -1;
}

static const char *g_last_fail_reason = NULL;
static void set_fail_reason(const char *r) {
    if (!g_last_fail_reason) g_last_fail_reason = r;
}

static int verify_nested_tree_dfs(
    const Graph *g,
    int poly_flags,
    int enable_feedback,
    int enable_mv_ineq,
    int enable_krawczyk,
    int allow_danzer_ball,
    int allow_stress,
    int sa,
    int sb,
    const MIval *u_iv,
    const MAngleBox *abox_in,
    uint32_t placed_in,
    const MVec3 pos_in[MAXN],
    const TapeState *ts_in,
    int r3_w, int r3_a, int r3_b, int r3_sign,
    const ParsedTree *tr,
    int idx,
    int depth)
{
    if (idx < 0 || idx >= tr->count || depth > 64) return 0;
    const ParsedTreeNode *tn = &tr->nodes[idx];

    MIval u_cur;
    miv_init(&u_cur);
    miv_set(&u_cur, u_iv);

    MAngleBox abox;
    mab_init(&abox, g->n_vars);
    mab_copy(&abox, abox_in, g->n_vars);

    /* 1. Propagate angles in 128-bit MPFR */
    int pa_rc = propagate_mangles(g, &u_cur, poly_flags, &abox);
    if (pa_rc == -1) {
        miv_clear(&u_cur);
        mab_clear(&abox, g->n_vars);
        return 1;
    }
    if (pa_rc == 0) { miv_clear(&u_cur); mab_clear(&abox, g->n_vars); return 0; }

    /* 2. Prepare 3D state (seed v0, v1 if placed_in == 0) */
    MVec3 pos[MAXN];
    for (int i = 0; i < MAXN; ++i) {
        mvec_init(&pos[i]);
        if ((placed_in >> i) & 1U) mvec_set(&pos[i], &pos_in[i]);
    }
    uint32_t placed = placed_in;
    TapeState ts;
    if (placed == 0) memset(&ts, 0, sizeof(ts));
    else ts = *ts_in;
    int ok = 0;

    if (placed == 0) {
        MIval one, u2, om_u2, s_u;
        miv_init(&one); miv_init(&u2); miv_init(&om_u2); miv_init(&s_u);
        miv_set_pt_d(&one, 1.0);
        miv_sqr(&u2, &u_cur);
        miv_sub(&om_u2, &one, &u2);
        int sq_rc = miv_sqrt(&s_u, &om_u2);
        if (sq_rc == -1) {
            ok = 1;
            miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&s_u);
            goto cleanup;
        }
        if (sq_rc == 0) {
            miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&s_u);
            goto cleanup;
        }
        miv_set_pt_d(&pos[sa].x, 0.0); miv_set_pt_d(&pos[sa].y, 0.0); miv_set_pt_d(&pos[sa].z, 1.0);
        miv_set(&pos[sb].x, &s_u); miv_set_pt_d(&pos[sb].y, 0.0); miv_set(&pos[sb].z, &u_cur);
        placed = (1U << sa) | (1U << sb);
        miv_clear(&one); miv_clear(&u2); miv_clear(&om_u2); miv_clear(&s_u);
    }

    /* Apply R3 branch placement if arriving from TNODE_SPLIT_R3 */
    if (r3_w >= 0) {
        MVec3 pw; mvec_init(&pw);
        int r3_rc = place_two_circle_3d_mpfr(&pw, &u_cur, &pos[r3_a], &pos[r3_b], r3_sign);
        if (r3_rc == -1) {
            mvec_clear(&pw);
            ok = 1;
            goto cleanup;
        }
        if (r3_rc != 1) { mvec_clear(&pw); goto cleanup; }
        mvec_set(&pos[r3_w], &pw);
        placed |= (1U << r3_w);
        if (ts.tape_len < MAX_TAPE_STEPS) {
            PlaceStep ps = {PSTEP_TWO_CIRCLE, (uint8_t)r3_w, (uint8_t)r3_a, (uint8_t)r3_b, (uint8_t)(r3_sign >= 0 ? 1 : 0)};
            ts.tape[ts.tape_len++] = ps;
        }
        mvec_clear(&pw);
    }

    /* 3. Rigid 3D propagation (zero search!) */
    int p3_rc = propagate_3d_mpfr(g, &u_cur, poly_flags, &placed, pos, &ts);
    if (p3_rc == -1) {
        ok = 1;
        goto cleanup;
    }
    if (p3_rc == 0) goto cleanup;

    /* 3b. Track B2: 3D-to-angle feedback contraction (when enabled in cert) */
    if (enable_feedback) {
        int fb_rc = feedback_3d_to_angles_mpfr(g, &u_cur, poly_flags, placed, pos, &abox);
        if (fb_rc == -1) {
            ok = 1;
            goto cleanup;
        }
        if (fb_rc == 0) goto cleanup;
    }

    /* 4. Dispatch by explicit tree node kind (ZERO search!) */
    if (tn->kind == TNODE_LEAF) {
        ok = 0;
        set_fail_reason("leaf_not_refuted");
    } else if (tn->kind == TNODE_LP_LEAF) {
        ok = verify_s1_exact_mpq(g, &u_cur, &tr->duals[tn->arg1], tn->arg2, poly_flags, &abox);
        if (!ok) set_fail_reason("lp_leaf_farkas_failed");
    } else if (tn->kind == TNODE_STRESS_LP_LEAF) {
        if (!allow_stress) {
            ok = 0;
            set_fail_reason("stress_leaf_not_allowed");
        } else {
            MIval G_mpfr[MAXN][MAXN];
            for (int i = 0; i < g->n; ++i)
                for (int j = 0; j < g->n; ++j) miv_init(&G_mpfr[i][j]);
            int grc = contract_gram_mpfr(g, poly_flags, &u_cur, &abox, placed, pos, G_mpfr);
            if (grc == -1) {
                ok = 1;
            } else if (grc == 1) {
                ok = verify_stress_farkas_mpq(g, &u_cur, G_mpfr, &tr->duals[tn->arg1], tn->arg2);
                if (!ok) set_fail_reason("stress_leaf_farkas_failed");
            } else {
                ok = 0;
                set_fail_reason("stress_leaf_gram_inconclusive");
            }
            for (int i = 0; i < g->n; ++i)
                for (int j = 0; j < g->n; ++j) miv_clear(&G_mpfr[i][j]);
        }
    } else if (tn->kind == TNODE_DANZER_BALL) {
        if (!allow_danzer_ball) {
            ok = 0;
            set_fail_reason("danzer_ball_not_allowed");
        } else {
            ok = check_danzer_gram_ball_mpfr(g, placed, pos, tn->sigma);
            if (!ok) set_fail_reason("danzer_ball_check_failed");
        }
    } else if (tn->kind == TNODE_CONTRACT_LP_BOUND) {
        int vi = tn->var, dir = tn->arg3;
        if (vi >= 0 && vi < g->n_vars && (dir == 0 || dir == 1) && isfinite(tn->bnd) && tn->left >= 0) {
            mpfr_t bnd_mp; mpfr_init2(bnd_mp, PREC);
            mpfr_set_d(bnd_mp, tn->bnd, MPFR_RNDN);
            if (dir == 0) {
                /* Refute [lo, bnd], tighten lo -> bnd */
                if (mpfr_cmp(bnd_mp, abox.var[vi].lo) <= 0) {
                    ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                                sa, sb, &u_cur, &abox, placed, pos, &ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
                } else if (mpfr_cmp(bnd_mp, abox.var[vi].hi) >= 0) {
                    ok = verify_s1_exact_mpq(g, &u_cur, &tr->duals[tn->arg1], tn->arg2, poly_flags, &abox);
                    if (!ok) set_fail_reason("obbt_farkas_failed");
                } else {
                    MAngleBox probe, child;
                    mab_init(&probe, g->n_vars); mab_init(&child, g->n_vars);
                    mab_copy(&probe, &abox, g->n_vars); mab_copy(&child, &abox, g->n_vars);
                    mpfr_set(probe.var[vi].hi, bnd_mp, MPFR_RNDU);
                    mpfr_set(child.var[vi].lo, bnd_mp, MPFR_RNDD);
                    if (verify_s1_exact_mpq(g, &u_cur, &tr->duals[tn->arg1], tn->arg2, poly_flags, &probe)) {
                        ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                                    sa, sb, &u_cur, &child, placed, pos, &ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
                    } else {
                        set_fail_reason("obbt_farkas_failed");
                    }
                    mab_clear(&probe, g->n_vars); mab_clear(&child, g->n_vars);
                }
            } else {
                /* dir == 1: Refute [bnd, hi], tighten hi -> bnd */
                if (mpfr_cmp(bnd_mp, abox.var[vi].hi) >= 0) {
                    ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                                sa, sb, &u_cur, &abox, placed, pos, &ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
                } else if (mpfr_cmp(bnd_mp, abox.var[vi].lo) <= 0) {
                    ok = verify_s1_exact_mpq(g, &u_cur, &tr->duals[tn->arg1], tn->arg2, poly_flags, &abox);
                    if (!ok) set_fail_reason("obbt_farkas_failed");
                } else {
                    MAngleBox probe, child;
                    mab_init(&probe, g->n_vars); mab_init(&child, g->n_vars);
                    mab_copy(&probe, &abox, g->n_vars); mab_copy(&child, &abox, g->n_vars);
                    mpfr_set(probe.var[vi].lo, bnd_mp, MPFR_RNDD);
                    mpfr_set(child.var[vi].hi, bnd_mp, MPFR_RNDU);
                    if (verify_s1_exact_mpq(g, &u_cur, &tr->duals[tn->arg1], tn->arg2, poly_flags, &probe)) {
                        ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                                    sa, sb, &u_cur, &child, placed, pos, &ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
                    } else {
                        set_fail_reason("obbt_farkas_failed");
                    }
                    mab_clear(&probe, g->n_vars); mab_clear(&child, g->n_vars);
                }
            }
            mpfr_clear(bnd_mp);
        } else {
            set_fail_reason("obbt_invalid_params");
        }
    } else if (tn->kind == TNODE_CONTRACT_GRAM) {
        if (tn->left >= 0) {
            int grc = contract_gram_mpfr(g, poly_flags, &u_cur, &abox, placed, pos, NULL);
            if (grc == -1) ok = 1;
            else if (grc == 1) {
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &abox, placed, pos, &ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
            } else {
                set_fail_reason("gram_contraction_inconclusive");
            }
        } else {
            set_fail_reason("gram_contraction_invalid");
        }
    } else if (tn->kind == TNODE_CONTRACT_KRAWCZYK) {
        if (tn->left >= 0) {
            int krc = contract_krawczyk_mpfr(g, sa, sb, &u_cur, &abox, &ts, enable_mv_ineq, enable_krawczyk);
            if (krc == -1) ok = 1;
            else if (krc == 1) {
                TapeState empty_ts; memset(&empty_ts, 0, sizeof(empty_ts));
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &abox, 0, pos, &empty_ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
            } else {
                set_fail_reason("krawczyk_contraction_inconclusive");
            }
        } else {
            set_fail_reason("krawczyk_contraction_invalid");
        }
    } else if (tn->kind == TNODE_CONTRACT_EMPTY) {
        if (tn->var == 0) {
            ok = (contract_gram_mpfr(g, poly_flags, &u_cur, &abox, placed, pos, NULL) == -1) ? 1 : 0;
            if (!ok) set_fail_reason("contract_empty_gram_not_empty");
        } else if (tn->var == 1) {
            ok = (contract_krawczyk_mpfr(g, sa, sb, &u_cur, &abox, &ts, enable_mv_ineq, enable_krawczyk) == -1) ? 1 : 0;
            if (!ok) set_fail_reason("contract_empty_krawczyk_not_empty");
        } else {
            set_fail_reason("contract_empty_invalid_kind");
        }
    } else if (tn->kind == TNODE_SPLIT_U) {
        if (isfinite(tn->mid) && tn->left >= 0 && tn->right >= 0) {
            mpfr_t mid_mp; mpfr_init2(mid_mp, PREC);
            mpfr_set_d(mid_mp, tn->mid, MPFR_RNDN);
            TapeState empty_ts; memset(&empty_ts, 0, sizeof(empty_ts));
            if (mpfr_cmp(mid_mp, u_cur.lo) <= 0) {
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &abox, 0, pos, &empty_ts, -1, -1, -1, 0, tr, tn->right, depth + 1);
            } else if (mpfr_cmp(mid_mp, u_cur.hi) >= 0) {
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &abox, 0, pos, &empty_ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
            } else {
                MIval ul, ur; miv_init(&ul); miv_init(&ur);
                mpfr_set(ul.lo, u_cur.lo, MPFR_RNDD); mpfr_set(ul.hi, mid_mp, MPFR_RNDU);
                mpfr_set(ur.lo, mid_mp, MPFR_RNDD); mpfr_set(ur.hi, u_cur.hi, MPFR_RNDU);
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &ul, &abox, 0, pos, &empty_ts, -1, -1, -1, 0, tr, tn->left, depth + 1)
                  && verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &ur, &abox, 0, pos, &empty_ts, -1, -1, -1, 0, tr, tn->right, depth + 1);
                miv_clear(&ul); miv_clear(&ur);
            }
            mpfr_clear(mid_mp);
        } else {
            set_fail_reason("split_u_invalid");
        }
    } else if (tn->kind == TNODE_SPLIT_ANG) {
        if (tn->var >= 0 && tn->var < g->n_vars && isfinite(tn->mid) && tn->left >= 0 && tn->right >= 0) {
            mpfr_t mid_mp; mpfr_init2(mid_mp, PREC);
            mpfr_set_d(mid_mp, tn->mid, MPFR_RNDN);
            uint32_t child_placed = tn->arg1 ? 0 : placed;
            TapeState empty_ts; memset(&empty_ts, 0, sizeof(empty_ts));
            const TapeState *child_ts = tn->arg1 ? &empty_ts : &ts;
            if (mpfr_cmp(mid_mp, abox.var[tn->var].lo) <= 0) {
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &abox, child_placed, pos, child_ts, -1, -1, -1, 0, tr, tn->right, depth + 1);
            } else if (mpfr_cmp(mid_mp, abox.var[tn->var].hi) >= 0) {
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &abox, child_placed, pos, child_ts, -1, -1, -1, 0, tr, tn->left, depth + 1);
            } else {
                MAngleBox bl, br;
                mab_init(&bl, g->n_vars); mab_init(&br, g->n_vars);
                mab_copy(&bl, &abox, g->n_vars); mab_copy(&br, &abox, g->n_vars);
                mpfr_set(bl.var[tn->var].hi, mid_mp, MPFR_RNDU);
                mpfr_set(br.var[tn->var].lo, mid_mp, MPFR_RNDD);
                ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &bl, child_placed, pos, child_ts, -1, -1, -1, 0, tr, tn->left, depth + 1)
                  && verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                            sa, sb, &u_cur, &br, child_placed, pos, child_ts, -1, -1, -1, 0, tr, tn->right, depth + 1);
                mab_clear(&bl, g->n_vars); mab_clear(&br, g->n_vars);
            }
            mpfr_clear(mid_mp);
        } else {
            set_fail_reason("split_ang_invalid");
        }
    } else if (tn->kind == TNODE_SPLIT_R3) {
        int w = tn->var, a = tn->arg1, b = tn->r3_b;
        if ((poly_flags & PF_P3_R3_CLOSE) &&
            w >= 0 && w < g->n && a >= 0 && a < g->n && b >= 0 && b < g->n && a != b &&
            !((placed >> w) & 1U) && ((placed >> a) & 1U) && ((placed >> b) & 1U) &&
            ((g->adj_mask[w] >> a) & 1U) && ((g->adj_mask[w] >> b) & 1U) &&
            tn->left >= 0 && tn->right >= 0)
        {
            ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                        sa, sb, &u_cur, &abox, placed, pos, &ts, w, a, b, +1, tr, tn->left, depth + 1)
              && verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                        sa, sb, &u_cur, &abox, placed, pos, &ts, w, a, b, -1, tr, tn->right, depth + 1);
        } else {
            set_fail_reason("split_r3_invalid");
        }
    } else if (tn->kind == TNODE_PLACE_HINGE) {
        int fid = tn->var, t = tn->arg1;
        if (fid >= 0 && fid < g->f_total && g->flen[fid] >= 4 && t >= 0 && t < g->flen[fid] && tn->left >= 0) {
            int L = g->flen[fid];
            int w = g->fverts[fid][(t + L - 1) % L];
            int a = g->fverts[fid][t];
            int b = g->fverts[fid][(t + 1) % L];
            int vi = g->face_var_idx[fid][t];
            if (((placed >> a) & 1U) && ((placed >> b) & 1U) && !((placed >> w) & 1U) && vi >= 0) {
                MVec3 pw; mvec_init(&pw);
                if (place_hinge_3d_mpfr(&pw, &u_cur, &pos[a], &pos[b], &abox.var[vi])) {
                    mvec_set(&pos[w], &pw);
                    uint32_t pl2 = placed | (1U << w);
                    TapeState ts2 = ts;
                    if (ts2.tape_len < MAX_TAPE_STEPS) {
                        PlaceStep ps = {PSTEP_HINGE, (uint8_t)w, (uint8_t)a, (uint8_t)b, (uint8_t)vi};
                        ts2.tape[ts2.tape_len++] = ps;
                    }
                    int already = 0;
                    for (int k = 0; k < ts2.n_used_hinges; ++k) if (ts2.used_hinges[k] == vi) { already = 1; break; }
                    if (!already && ts2.n_used_hinges < MAX_AD_DIM - 1) ts2.used_hinges[ts2.n_used_hinges++] = vi;
                    ok = verify_nested_tree_dfs(g, poly_flags, enable_feedback, enable_mv_ineq, enable_krawczyk, allow_danzer_ball, allow_stress,
                                                sa, sb, &u_cur, &abox, pl2, pos, &ts2, -1, -1, -1, 0, tr, tn->left, depth + 1);
                } else {
                    set_fail_reason("place_hinge_failed");
                }
                mvec_clear(&pw);
            } else {
                set_fail_reason("place_hinge_invalid");
            }
        } else {
            set_fail_reason("place_hinge_invalid");
        }
    }

cleanup:
    for (int i = 0; i < MAXN; ++i) mvec_clear(&pos[i]);
    miv_clear(&u_cur);
    mab_clear(&abox, g->n_vars);
    return ok;
}

/* ---------------- Minimal JSONL Parser for Certificate Lines ---------------- */
static int extract_str_field(const char *line, const char *key, char *out, size_t out_sz) {
    char pat[64];
    snprintf(pat, sizeof(pat), "\"%s\":\"", key);
    const char *p = strstr(line, pat);
    if (!p) return 0;
    p += strlen(pat);
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < out_sz) out[i++] = *p++;
    out[i] = '\0';
    return (*p == '"');
}

static int extract_int_field(const char *line, const char *key, int *out) {
    char pat[64];
    snprintf(pat, sizeof(pat), "\"%s\":", key);
    const char *p = strstr(line, pat);
    if (!p) return 0;
    p += strlen(pat);
    char *end = NULL;
    long v = strtol(p, &end, 10);
    if (end == p) return 0;
    *out = (int)v;
    return 1;
}

static int extract_u_field(const char *line, double *ulo, double *uhi) {
    const char *p = strstr(line, "\"u\":[");
    if (!p) return 0;
    p += 5;
    char *end = NULL;
    *ulo = strtod(p, &end);
    if (!end || *end != ',') return 0;
    *uhi = strtod(end + 1, &end);
    return (end != NULL);
}

static int extract_seed_field(const char *line, int *sa, int *sb) {
    const char *p = strstr(line, "\"seed\":[");
    if (!p) return 0;
    p += 8;
    char *end = NULL;
    *sa = (int)strtol(p, &end, 10);
    if (!end || *end != ',') return 0;
    *sb = (int)strtol(end + 1, &end, 10);
    return (end != NULL);
}

static int extract_y_field(const char *line, YPair *yp, int max_yp) {
    const char *p = strstr(line, "\"y\":[");
    if (!p) return -1;
    p += 5;
    int cnt = 0;
    while (*p && *p != ']') {
        if (*p == '[') {
            if (cnt >= max_yp) return -1;
            char *end = NULL;
            int idx = (int)strtol(p + 1, &end, 10);
            if (!end || *end != ',') return -1;
            double val = strtod(end + 1, &end);
            if (!end || *end != ']') return -1;
            yp[cnt].idx = idx;
            yp[cnt].val = val;
            cnt++;
            p = end + 1;
        } else {
            p++;
        }
    }
    return cnt;
}

int main(int argc, char **argv) {
    init_global_constants();

    if (argc >= 2 && strcmp(argv[1], "--verify-5gon-lemmas") == 0) {
        return run_verify_5gon_lemmas();
    }
    if (argc >= 2 && strcmp(argv[1], "--verify-p5-chain-lemma") == 0) {
        return run_verify_p5_chain_lemma();
    }
    if (argc >= 2 && strcmp(argv[1], "--verify-6gon-lemmas") == 0) {
        return run_verify_6gon_lemmas();
    }
    if (argc >= 2 && strcmp(argv[1], "--verify-rattler-lemmas") == 0) {
        return run_verify_rattler_lemmas();
    }
    if (argc >= 2 && strcmp(argv[1], "--verify-danzer-gram") == 0) {
        return run_verify_danzer_gram();
    }

    if (argc < 2) {
        fprintf(stderr, "usage: %s <certs.jsonl> [--max-certs N]\n       %s --verify-5gon-lemmas | --verify-p5-chain-lemma | --verify-6gon-lemmas\n", argv[0], argv[0]);
        return 2;
    }
    const char *path = argv[1];
    int max_certs = 0;
    int allow_custom_u = 0;
    for (int i = 2; i < argc; ++i) {
        if (strcmp(argv[i], "--max-certs") == 0 && i + 1 < argc) max_certs = atoi(argv[++i]);
        else if (strcmp(argv[i], "--allow-custom-u") == 0) allow_custom_u = 1;
    }

    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "cannot open %s\n", path); return 2; }

    static char line[1 << 23];
    static YPair yp[MAX_LP_ROWS];
    static ParsedTree ptree;
    Graph g;

    #define MAX_FAIL_SAMPLES 100
    typedef struct {
        int cert_index;
        char stage[64];
        char pc_hex[256];
        const char *reason;
    } FailSample;
    static FailSample fail_samples[MAX_FAIL_SAMPLES];
    int n_fail_samples = 0;

    int total = 0, passed = 0, failed = 0;
    int st_tot[9] = {0}, st_pass[9] = {0}, st_fail[9] = {0};
    double st_ms[9] = {0};
    const char *st_names[9] = {
        "S0_rattler_cap", "S1_angle_lp", "S2_interval_prop",
        "S3_rigid_3d_ia", "S3_bnb_3d_ia", "S3_tree_3d_ia", "S3_danzer_ball_tree",
        "S4_optimality_stress_infeasible", "S3_optimality_tree_3d_ia"
    };
    double t_start = now_ms();

    while (fgets(line, sizeof(line), fp)) {
        if (line[0] != '{') continue;
        if (max_certs > 0 && total >= max_certs) break;
        double t0 = now_ms();
        total++;

        char stage[64] = "unknown", pc_hex[1024] = "";
        double ulo = 0, uhi = 0;
        int ok = 0, s_idx = 0;
        g_last_fail_reason = NULL;

        if (extract_str_field(line, "stage", stage, sizeof(stage)) &&
            extract_str_field(line, "pc_hex", pc_hex, sizeof(pc_hex)) &&
            decode_pc_hex(pc_hex, &g))
        {
            if (strcmp(stage, "S0_rattler_cap") == 0) {
                s_idx = 0;
                int k_rat = (g.n < 17) ? (17 - g.n) : 0;
                ok = (k_rat > 0 && g.f_cnt[7] == 0 && g.f_cnt[6] < k_rat) ? 1 : 0;
                if (!ok) set_fail_reason("s0_rattler_cap_failed");
            } else if (extract_u_field(line, &ulo, &uhi)) {
                MIval u_iv;
                miv_init(&u_iv);
                miv_set_d(&u_iv, ulo, uhi);
                int u_ok = allow_custom_u
                    ? (miv_finite(&u_iv) && !miv_empty(&u_iv) && mpfr_cmp_d(u_iv.lo, -1.0) > 0 && mpfr_cmp_d(u_iv.hi, 1.0) < 0)
                    : check_u_enclosure_strict(&g, &u_iv);
                if (u_ok) {
                    int poly_flags = 0, feedback = 0, mv_ineq = 0, krawczyk = 0;
                    extract_int_field(line, "poly_flags", &poly_flags);
                    extract_int_field(line, "feedback", &feedback);
                    extract_int_field(line, "mv_ineq", &mv_ineq);
                    extract_int_field(line, "krawczyk", &krawczyk);

                    if (strcmp(stage, "S1_angle_lp") == 0) {
                        s_idx = 1;
                        int n_yp = extract_y_field(line, yp, MAX_LP_ROWS);
                        if (n_yp >= 0) {
                            ok = verify_s1_exact_mpq(&g, &u_iv, yp, n_yp, poly_flags, NULL);
                            if (!ok) set_fail_reason("s1_farkas_failed");
                        } else {
                            set_fail_reason("s1_y_parse_failed");
                        }
                    } else if (strcmp(stage, "S2_interval_prop") == 0) {
                        s_idx = 2;
                        int us = 3;
                        if (extract_int_field(line, "u_splits", &us)) {
                            ok = verify_s2_mpfr(&g, &u_iv, poly_flags, us);
                            if (!ok) set_fail_reason("s2_prop_failed");
                        } else {
                            set_fail_reason("s2_missing_u_splits");
                        }
                    } else if (strcmp(stage, "S4_optimality_stress_infeasible") == 0) {
                        s_idx = 7;
                        const char *tp = strstr(line, "\"tree\":{");
                        int sa = 0, sb = 0;
                        if (tp && extract_seed_field(line, &sa, &sb) &&
                            sa >= 0 && sa < g.n && sb >= 0 && sb < g.n && ((g.adj_mask[sa] >> sb) & 1U))
                        {
                            const char *cur = tp + 7;
                            ptree.count = 0;
                            ptree.dual_len = 0;
                            int root_idx = parse_tree_node(&cur, &ptree);
                            if (root_idx >= 0) {
                                MAngleBox root_box;
                                mab_init(&root_box, g.n_vars);
                                init_mangle_box(&g, &u_iv, &root_box);
                                MVec3 dummy_pos[MAXN];
                                for (int i = 0; i < MAXN; ++i) mvec_init(&dummy_pos[i]);
                                TapeState empty_ts; memset(&empty_ts, 0, sizeof(empty_ts));
                                ok = verify_nested_tree_dfs(&g, poly_flags, feedback, mv_ineq, krawczyk, 0, 1, sa, sb, &u_iv, &root_box, 0, dummy_pos, &empty_ts,
                                                            -1, -1, -1, 0, &ptree, root_idx, 0);
                                for (int i = 0; i < MAXN; ++i) mvec_clear(&dummy_pos[i]);
                                mab_clear(&root_box, g.n_vars);
                                if (!ok) set_fail_reason("s4_tree_verification_failed");
                            } else {
                                set_fail_reason("s4_tree_parse_error");
                            }
                        } else {
                        int n_yp = extract_y_field(line, yp, MAX_LP_ROWS);
                        if (n_yp > 0) {
                            MAngleBox root_box;
                            mab_init(&root_box, g.n_vars);
                            init_mangle_box(&g, &u_iv, &root_box);
                            int prc = propagate_mangles(&g, &u_iv, poly_flags, &root_box);
                            if (prc == -1) {
                                ok = 1;
                            } else if (prc == 1) {
                                MVec3 dummy_pos[MAXN];
                                for (int i = 0; i < MAXN; ++i) mvec_init(&dummy_pos[i]);
                                MIval G_mpfr[MAXN][MAXN];
                                for (int i = 0; i < g.n; ++i)
                                    for (int j = 0; j < g.n; ++j) miv_init(&G_mpfr[i][j]);
                                int grc = contract_gram_mpfr(&g, poly_flags, &u_iv, &root_box, 0, dummy_pos, G_mpfr);
                                if (grc == -1) {
                                    ok = 1;
                                } else if (grc == 1) {
                                    ok = verify_stress_farkas_mpq(&g, &u_iv, G_mpfr, yp, n_yp);
                                    if (!ok) set_fail_reason("s4_stress_farkas_failed");
                                } else {
                                    set_fail_reason("s4_gram_inconclusive");
                                }
                                for (int i = 0; i < g.n; ++i)
                                    for (int j = 0; j < g.n; ++j) miv_clear(&G_mpfr[i][j]);
                                for (int i = 0; i < MAXN; ++i) mvec_clear(&dummy_pos[i]);
                            } else {
                                set_fail_reason("s4_prop_inconclusive");
                            }
                            mab_clear(&root_box, g.n_vars);
                        } else {
                            set_fail_reason("s4_y_parse_failed");
                        }
                        }
                    } else if (strcmp(stage, "S3_rigid_3d_ia") == 0 || strcmp(stage, "S3_bnb_3d_ia") == 0 ||
                               strcmp(stage, "S3_tree_3d_ia") == 0 || strcmp(stage, "S3_danzer_ball_tree") == 0 ||
                               strcmp(stage, "S3_optimality_tree_3d_ia") == 0) {
                        int allow_danzer = 0;
                        int allow_stress = 0;
                        if (strcmp(stage, "S3_rigid_3d_ia") == 0) s_idx = 3;
                        else if (strcmp(stage, "S3_bnb_3d_ia") == 0) s_idx = 4;
                        else if (strcmp(stage, "S3_tree_3d_ia") == 0) s_idx = 5;
                        else if (strcmp(stage, "S3_danzer_ball_tree") == 0) { s_idx = 6; allow_danzer = 1; }
                        else { s_idx = 8; allow_stress = 1; }

                        int sa = 0, sb = 0;
                        const char *tp = strstr(line, "\"tree\":{");
                        if (tp && extract_seed_field(line, &sa, &sb) &&
                            sa >= 0 && sa < g.n && sb >= 0 && sb < g.n && ((g.adj_mask[sa] >> sb) & 1U))
                        {
                            const char *cur = tp + 7;
                            ptree.count = 0;
                            ptree.dual_len = 0;
                            int root_idx = parse_tree_node(&cur, &ptree);
                            if (root_idx >= 0) {
                                MAngleBox root_box;
                                mab_init(&root_box, g.n_vars);
                                init_mangle_box(&g, &u_iv, &root_box);
                                MVec3 dummy_pos[MAXN];
                                for (int i = 0; i < MAXN; ++i) mvec_init(&dummy_pos[i]);
                                TapeState empty_ts; memset(&empty_ts, 0, sizeof(empty_ts));
                                ok = verify_nested_tree_dfs(&g, poly_flags, feedback, mv_ineq, krawczyk, allow_danzer, allow_stress, sa, sb, &u_iv, &root_box, 0, dummy_pos, &empty_ts,
                                                            -1, -1, -1, 0, &ptree, root_idx, 0);
                                for (int i = 0; i < MAXN; ++i) mvec_clear(&dummy_pos[i]);
                                mab_clear(&root_box, g.n_vars);
                                if (!ok) set_fail_reason("tree_verification_failed");
                            } else {
                                set_fail_reason("tree_parse_error");
                            }
                        } else if (strcmp(stage, "S3_tree_3d_ia") != 0 && strcmp(stage, "S3_danzer_ball_tree") != 0 &&
                                   strcmp(stage, "S3_optimality_tree_3d_ia") != 0) {
                            int nodes = 128;
                            extract_int_field(line, "nodes", &nodes);
                            if (extract_seed_field(line, &sa, &sb)) {
                                ok = verify_s3_v1_mpfr(&g, &u_iv, poly_flags, sa, sb, nodes);
                                if (!ok) set_fail_reason("s3_v1_failed");
                            } else {
                                set_fail_reason("s3_missing_seed");
                            }
                        } else {
                            set_fail_reason("s3_missing_tree_or_seed");
                        }
                    } else {
                        set_fail_reason("unknown_stage");
                    }
                } else {
                    set_fail_reason("u_enclosure_failed");
                }
                miv_clear(&u_iv);
            } else {
                set_fail_reason("u_field_parse_failed");
            }
        } else {
            set_fail_reason("header_or_pc_decode_failed");
        }

        if (ok) {
            char rkind[64] = "";
            if (extract_str_field(line, "refutation_kind", rkind, sizeof(rkind))) {
                int is_opt_stage = (strcmp(stage, "S4_optimality_stress_infeasible") == 0 ||
                                    strcmp(stage, "S3_optimality_tree_3d_ia") == 0);
                int is_danzer_stage = (strcmp(stage, "S3_danzer_ball_tree") == 0);
                if (strcmp(rkind, "geometrically_infeasible") == 0) {
                    if (is_opt_stage || is_danzer_stage) {
                        ok = 0;
                        set_fail_reason("refutation_kind_mismatch");
                    }
                } else if (strcmp(rkind, "optimality_infeasible") == 0) {
                    if (!is_opt_stage) {
                        ok = 0;
                        set_fail_reason("refutation_kind_mismatch");
                    }
                } else if (strcmp(rkind, "boundary_no_strict_improvement") == 0) {
                    if (!is_danzer_stage) {
                        ok = 0;
                        set_fail_reason("refutation_kind_mismatch");
                    }
                } else {
                    ok = 0;
                    set_fail_reason("unknown_refutation_kind");
                }
            }
        }

        double dt = now_ms() - t0;
        st_tot[s_idx]++;
        st_ms[s_idx] += dt;
        if (ok) { passed++; st_pass[s_idx]++; }
        else {
            failed++; st_fail[s_idx]++;
            if (n_fail_samples < MAX_FAIL_SAMPLES) {
                fail_samples[n_fail_samples].cert_index = total - 1;
                snprintf(fail_samples[n_fail_samples].stage, sizeof(fail_samples[n_fail_samples].stage), "%s", stage);
                snprintf(fail_samples[n_fail_samples].pc_hex, sizeof(fail_samples[n_fail_samples].pc_hex), "%.255s", pc_hex);
                fail_samples[n_fail_samples].reason = g_last_fail_reason ? g_last_fail_reason : "unspecified";
                n_fail_samples++;
            }
        }
    }
    fclose(fp);
    double wall_ms = now_ms() - t_start;

    printf("{\n");
    printf("  \"verifier\": \"strict_mpfr_128bit_and_exact_gmp_mpq\",\n");
    printf("  \"verifier_version\": \"m2-strict-mpfr-v5.0\",\n");
    printf("  \"total_checked\": %d,\n", total);
    printf("  \"passed\": %d,\n", passed);
    printf("  \"failed\": %d,\n", failed);
    printf("  \"pass_rate\": %.6f,\n", total ? (double)passed / (double)total : 1.0);
    printf("  \"total_verify_ms\": %.3f,\n", wall_ms);
    printf("  \"mean_ms_per_cert\": %.4f,\n", total ? wall_ms / (double)total : 0.0);
    printf("  \"by_stage\": {\n");
    int first = 1;
    for (int i = 0; i < 9; ++i) {
        if (st_tot[i] == 0) continue;
        printf("    %s\"%s\": {\"total\": %d, \"passed\": %d, \"failed\": %d, \"time_ms\": %.3f, \"mean_ms\": %.4f}\n",
               first ? "" : ",", st_names[i], st_tot[i], st_pass[i], st_fail[i],
               st_ms[i], st_ms[i] / (double)st_tot[i]);
        first = 0;
    }
    printf("  },\n");
    printf("  \"failures\": [");
    for (int i = 0; i < n_fail_samples; ++i) {
        printf("%s{\"cert_index\": %d, \"stage\": \"%s\", \"pc_hex\": \"%s\", \"reason\": \"%s\"}",
               i == 0 ? "" : ", ", fail_samples[i].cert_index, fail_samples[i].stage,
               fail_samples[i].pc_hex, fail_samples[i].reason);
    }
    printf("]\n");
    printf("}\n");
    return (failed == 0) ? 0 : 1;
}
