# M8a Track C/D — Certificate Schema (`m2-v5.0`), Independent MPFR+GMP Verification, and Soundness Controls

## 1. Certificate Schema (`m2-v5.0`) and Backward Compatibility

M8a extends the M7c `m2-v4.0` certificate schema to `m2-v5.0` while preserving **100% backward compatibility** with all existing `m2-v4.0` (and earlier) certificates:

- **`refutation_kind`** (explicit semantic separation, enforced by `verify_m2_strict_mpfr`):
  - `"geometrically_infeasible"`: no spherical realization exists for the contact graph (`S0_rattler_cap`, `S1_angle_lp`, `S2_interval_prop`, `S3_rigid_3d_ia`, `S3_bnb_3d_ia`, `S3_tree_3d_ia`).
  - `"optimality_infeasible"`: no global optimum has this *true* contact graph (`S4_optimality_stress_infeasible`, `S3_optimality_tree_3d_ia`).
  - `"boundary_no_strict_improvement"`: no strict improvement over Danzer's configuration inside the certified Gram ball (`S3_danzer_ball_tree`).
- **New tree node kind `TNODE_STRESS_LP_LEAF = 11`**:
  - Serialized as `{"t":"S","y":[[canon_row, y_val], ...]}`.
  - Strictly forbidden inside `S3_tree_3d_ia` (`stress_leaf_not_allowed`); permitted ONLY in `S4_optimality_stress_infeasible` and `S3_optimality_tree_3d_ia`.
- **New stages**:
  - `S4_optimality_stress_infeasible`: root-level Gram contraction + exact stress Farkas refutation.
  - `S3_optimality_tree_3d_ia`: BnB proof tree combining geometric/contraction leaves with `TNODE_STRESS_LP_LEAF` leaves.

## 2. Independent 128-bit MPFR + Exact GMP `mpq_t` Verification (`m2-strict-mpfr-v5.0`)

`scripts/verify_m2_strict_mpfr.c` performs zero-search independent verification:
1. Validates `pc_hex`, `u` enclosure (`uOpt17` bounds by default; `--allow-custom-u` strictly for small-$n$ Platonic/pyramid unit tests), and `refutation_kind` consistency.
2. Recomputes the interval angle box and 128-bit MPFR interval Gram matrix `G_mpfr` via `contract_gram_mpfr` (including step 1b cyclic 2-sector sum via `miv_cos_0_2pi`).
3. In `verify_stress_farkas_mpq`:
   - Rejects any empty `y`, non-finite or $\le 0$ weight `y_val`, out-of-range canonical row `cr`, or diagonal row `i == k`.
   - Converts each MPFR endpoint (`C.lo` for `s == 0`, `-C.hi` for `s == 1`) exactly via `mpfr_to_mpq_exact` and each dual weight via `mpq_set_d`.
   - Accumulates $c_e = \sum_r y_r \cdot \underline{C}^{\text{signed}}_{r, e}$ in exact GMP `mpq_t` and accepts **iff** `mpq_sgn(c_q[e]) > 0` for **every** contact edge $e \in E$.

`scripts/verify_m8a_full_certificates.py` wraps the binary with **zero sampling** and **fail-closed** corpus integrity checks (exact `idx` bounds, zero duplicates, exact `pc_hex` match against input `.pc` corpus, exact count match).

## 3. Track D — Positive & Adversarial Negative Controls (`tests/test_m8a_stress_refutation.py`)

All 18 unit tests in `tests/test_m8a_stress_refutation.py` pass deterministically (CI-integrated in `.github/workflows/c-mpfr-regression.yml`):

- **Positive Controls (0 false refutations)**:
  1. Danzer 17-point optimal configuration (`build/danzer17.pc`, $E=34$): `0/1` closed.
  2. Danzer 40 convex subgraphs (`build/danzer_40_convex.pc`): `0/40` closed.
  3. Regular Octahedron ($n=6, E=12, u \in [-0.02, 0.02]$): `0/1` closed.
  4. Regular Icosahedron ($n=12, E=30, u \in [0.44, 0.455]$): `0/1` closed.
  5. **Zero-Stress-Edge Square Pyramid** ($n=5, E=8, u \in [-0.02, 0.02]$): all 4 pole edges are mathematically forced to have $w_e = 0$ while the 4 equatorial edges carry $w_e = 1/4$; verified `0/1` closed (confirms zero-stress edges are never falsely refuted).
- **Adversarial Negative Controls (10/10 rejected by `m2-strict-mpfr-v5.0`)**:
  Negative dual weight, empty dual vector, out-of-range canonical row, diagonal row `i == k`, truncated/perturbed dual breaking $c_e > 0$, `refutation_kind` mismatch (`geometrically_infeasible` on `S4` and `optimality_infeasible` on `S3_tree_3d_ia`), narrowed `u` interval, corrupted `pc_hex`, and `TNODE_STRESS_LP_LEAF` smuggled into `S3_tree_3d_ia`.
- **Fail-Closed Integrity Controls (2/2 rejected by `verify_m8a_full_certificates.py`)**:
  Duplicate `idx` and `pc_hex` mismatch against input corpus both return `integrity_ok = False`, `verified_closed = None`.
- **Backward Compatibility**:
  Genuine `m2-v4.0` `S3_tree_3d_ia` fixture + genuine M8a `S4` and `S3_optimality_tree_3d_ia` fixtures pass 100%.
