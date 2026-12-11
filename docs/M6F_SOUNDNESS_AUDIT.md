# M6f Track A — M2 Soundness Audit and Independent 128-Bit MPFR / Exact GMP Verification

**Mission**: `tammes-17-M6f` (Rigorous Geometric Refutation and Polygon Constraint Strengthening)  
**Scope**: Complete mathematical and numerical soundness audit of all `certified_refutation` pathways in `M2-v1` (`scripts/m2_geometric_refuter.c`) and `M2-v2` (`scripts/m2_geometric_refuter_v2.c`), verified by an independent reference verifier (`scripts/verify_m2_strict_mpfr.c`) built on **128-bit MPFR** (`MPFR_RNDD`/`MPFR_RNDU`) and **exact GMP rational arithmetic** (`mpq_t`).

---

## 1. Executive Summary of the Track A Gate

- **M2-v1 Historical Audit (Zero False Refutations Observed, Five Structural Defects Identified)**:
  - Re-verifying **2,018 / 2,018 (100.00%, 0 failures)** legacy M2-v1 certificates (`build/n12_certs.jsonl`: `1,060/1,060`; M6e pilot checkpoints `n=13..17`: `958/958`) with `build/verify_m2_strict_mpfr` confirmed that **zero** M2-v1 sampled certificates were mathematically invalid.
  - However, source-level audit of `scripts/m2_geometric_refuter.c` identified **five structural soundness defects (`A1-1` through `A1-5`)** that prevented `M2-v1` from serving as a proof-grade refuter without remediation.
- **M2-v2 Remediation & Mandatory Gate Status**:
  - All five defects (`A1-1` through `A1-5`) are eliminated in `scripts/m2_geometric_refuter_v2.c`.
  - Both `build/m2_geometric_refuter_v2` and `build/verify_m2_strict_mpfr` are compiled strictly with `-O2 -Wall -Wextra -ffp-contract=off -fno-fast-math` (disabling FMA contraction and fast-math reorderings).
  - Every `M2-v2` certificate across all strata (`n=13..17` dev sample + independent `n=17` holdout) passes `build/verify_m2_strict_mpfr` at **100.00% (0 failures)** with **zero search** in the verifier.
  - The Danzer $N=17$ contact graph (canonical + 5 random relabelings + mirror = 7 copies) passes as **7/7 `feasible_candidate` (`0` certified refutations)** under every `--poly-flags` setting (`0, 1, 2, 4, 8, 16, 32, 63`).
  - **Track A Gate Verdict**: **PASS**.

---

## 2. Audit Findings: Five Structural Soundness Defects in `M2-v1` and Their `M2-v2` Fixes

| ID | Component in `M2-v1` | Defect Description | Risk / Failure Mode | Fix in `M2-v2` (`scripts/m2_geometric_refuter_v2.c`) | Independent Check (`scripts/verify_m2_strict_mpfr.c`) |
|---|---|---|---|---|---|
| **A1-1** | Interval Arithmetic (`iv_add`, `iv_mul`, `iv_acos`, `iv_cos`, `iv_sin`, `iv_sqrt`) | Used fixed multiplicative rounding (`1 ± 1e-15`) without `-ffp-contract=off` and without ULP outward rounding for `libm` transcendentals. | Near-zero underflow/subnormals or FMA contraction could produce inward-rounded intervals that miss true endpoints by 1–3 ULPs. | Built with `-ffp-contract=off -fno-fast-math`; uses `nextafter(x, -INFINITY/+INFINITY)` for arithmetic and 4-ULP outward padding (`rd_down_trans`/`rd_up_trans`) for `acos`/`asin`/`cos`/`sin`/`sqrt`/`atan`. | 128-bit MPFR with exact `MPFR_RNDD` / `MPFR_RNDU` directed rounding for every operation and constant ($\pi$, $2\pi$, $3/5$, $\cos(2\pi/7)$, $u_D$). |
| **A1-2** | Stage 2 Girard Propagation (`propagate_angles`) | Computed `sum_lo`, `sum_hi`, `rest_hi` in raw `double` without outward rounding when enforcing $\sum \theta_i \ge (L-2)\pi$ on $L \ge 5$ faces. | Raw `double` accumulation drift could over-tighten an interval near the Girard boundary. | Rewritten entirely using outward-rounded `Ival` (`iv_add`, `iv_sub`, `iv_inter`) with outward-enclosed $\pi$. | Re-verified in 128-bit MPFR outward-rounded `MIval`. |
| **A1-3** | Empty Interval Predicate (`iv_empty`) | `iv_empty` did not explicitly guard against `NaN`/`Inf`; downstream comparisons on non-finite values could misclassify numerical exceptions. | A `NaN` or `Inf` intermediate could silently trigger a branch pruning or refutation. | `iv_empty(a)` returns `1` **if and only if** `isfinite(a.lo) && isfinite(a.hi) && (a.lo > a.hi)`. Non-finite intervals are never empty. | `miv_empty` checks `mpfr_number_p(lo) && mpfr_number_p(hi)` first; returns `0` on `NaN`/`Inf`. |
| **A1-4** | Stage 2 / Stage 3 Singularities (`iv_div`, `place_rhombus_3d`, `place_hinge_3d`) | Binary pass/fail return codes conflated mathematical contradiction with singular denominators (`0` in divisor, collinear `pa × pc`, `sin(t) ≈ 0`). | A degenerate geometric placement could be misinterpreted as a contradiction instead of `unresolved`. | Introduced strict 3-way status (`ST_OK = 0`, `ST_CONTRA = 1`, `ST_NUM_FAIL = -1`). Zero-straddling division, degenerate cross products, or non-finite values return `ST_NUM_FAIL` (never `ST_CONTRA`). | Strict 3-way return codes (`1 = ok`, `-1 = genuine contradiction`, `0 = inconclusive`) across `miv_div`, `miv_sqrt`, `miv_acos`, `propagate_mangles`, `propagate_3d_mpfr`. |
| **A1-5** | Stage 1 Farkas Certificate Verification (`verify_farkas_ia`) | Evaluated Farkas dual inequality $y^T A x \le y^T b$ in `double` IA with `1e-12` margin and relied on generator-side `double` constants. | Marginal dual vectors (`margin ~ 1e-12`) could be sensitive to binary-to-decimal conversion or rounding drift. | Tightened generator acceptance margin to `1e-9` with conservative outer enclosures on all LP bounds. | 100% **exact GMP rational (`mpq_t`)** Farkas verification: independently decodes `pc_hex`, converts MPFR outward bounds to exact dyadic rationals (`mpfr_to_mpq_exact`), checks $y_i \ge 0$ and $\sum_j (\min/\max r_j x_j) > \sum_i y_i b_i$ with zero rounding error. |

---

## 3. Independent Verification Architecture (`scripts/verify_m2_strict_mpfr.c`)

The strict reference verifier is intentionally decoupled from `m2_geometric_refuter_v2.c`:

1. **Zero Trust in Generator Metadata**: The verifier reads `pc_hex` directly, independently reconstructs the planar embedding, face lengths, vertex incidences, and Euler characteristic ($V - E + F = 2$), and independently checks that the certificate's `[u_lo, u_hi]` strictly encloses the Lean-proved interval:
   - `[3/5, 628094415071/10^12]` when `f_cnt[7] == 0` (from `Attainment.lean` and `Root.lean`),
   - `[cos(2*pi/7), 628094415071/10^12]` when `f_cnt[7] > 0` (from M6 `B1` and `Root.lean`).
2. **Exact Rational Stage 1 (`S1_angle_lp`)**: Converts all outward-rounded 128-bit MPFR LP coefficients and right-hand sides into exact GMP `mpq_t` rationals and verifies strict Farkas infeasibility ($r^T x_{\text{bound}} > y^T b$).
3. **128-Bit MPFR Stage 2 (`S2_interval_prop`)**: Independently partitions `u` into $2^{\text{u\_splits}}$ outward-rounded subintervals and confirms every subinterval yields `ST_CONTRA` (`-1`) under 128-bit MPFR angle propagation.
4. **Zero-Search Explicit Split-Tree Stage 3 (`S3_rigid_3d_ia` / `S3_tree_3d_ia`)**: Parses the certificate's explicit nested JSON split tree (`"tree":{"t":"L"|"U"|"A"|"R"|"H",...}`) and checks by pure DFS that:
   - Every `U` (edge-cosine) and `A` (angle) split midpoint lies strictly inside the current parent interval and covers both halves with zero gap;
   - Every `R` (two-neighbor circle intersection, Track B `P3`) split verifies both sign branches (`+1` and `-1`) on valid placed neighbors of `w`;
   - Every `H` (hinge placement) uses valid placed face neighbors;
   - Every `L` (leaf) yields a genuine mathematical contradiction (`-1`) in 128-bit MPFR angle or rigid 3D propagation.
   - No branching heuristic or search is performed during verification.
5. **128-Bit MPFR Proof of 5-Gon Lemmas (`--verify-5gon-lemmas`)**: Independently proves Track B lemmas `P2a` ($\sum_{i=0}^4 \theta_i \ge 1071/100$) and `P2b` ($359/100 \le \theta_i + \theta_{i+1} \le 484/100$) over the entire Lean-proved domain $u \in [3/5, 628094415071/10^{12}]$ (which strictly contains $[\cos(2\pi/7), u_D]$) via smooth $(u, \theta_1, \theta_4)$ branch-and-bound in 128-bit MPFR:
   - **Result**: `proved = true`, `103,063` boxes (`5,572` pruned, `45,960` certified), rigorous lower bound on $\sum \theta_i \ge 10.7100007828$, rigorous adjacent-pair range $[3.5900041892, 4.8399999339]$, runtime `~4.93 s`.

---

## 4. Negative-Control (Adversarial Tampering) Verification

In `tests/test_m6f_rigorous_refutation.py`, the strict verifier is explicitly tested against corrupted certificates and **rejects 100% of tampered inputs**:

- Negative or empty Stage 1 Farkas dual vectors (`y`) -> **REJECTED**
- Narrowed `u` interval failing to enclose `[3/5, u_D]` or `[cos(2*pi/7), u_D]` -> **REJECTED**
- Stage 3 certificate with invalid seed edge `[0, 0]` -> **REJECTED**
- Stage 3 split tree with midpoint outside parent interval -> **REJECTED**
- Stage 3 `R` (circle-intersection) split missing one sign branch (`+1` or `-1`) -> **REJECTED**

---

## 5. Observed Effect of Soundness Fixes Alone (`M2-v1` vs `M2-v2 pf=0`)

Fixing `A1-1` through `A1-5` without enabling any Track B polygon constraints (`--poly-flags 0`) slightly reduces the certified refutation rate by ~0.15–0.26 percentage points (e.g., `n=13`: `80.33% -> 80.07%`; `n=14`: `81.05% -> 80.83%`). This small reduction is expected and confirms that the stricter outward rounding, `1e-9` Farkas margin, and non-contradictory handling of near-singular placements work as intended—trading away marginal borderline rejections in favor of guaranteed 128-bit MPFR / exact GMP soundness.
