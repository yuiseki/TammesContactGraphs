# M7a Soundness Repair: Track A (P3), Track B (P4), & Track C Paired Baseline

## 1. Track A — P3 Spherical Two-Circle Intersection Bug Repair

### 1.1 Root Cause
In M6f (`scripts/m2_geometric_refuter_v2.c` and `scripts/verify_m2_strict_mpfr.c`), the spherical two-circle intersection routine (`place_two_circle_3d` / `place_two_circle_3d_mpfr`) solved for a unit vector $w \in S^2$ with $\langle w, p_a \rangle = u$ and $\langle w, p_b \rangle = u$ where $\langle p_a, p_b \rangle = c \in (-1, 1)$.

The exact orthogonal decomposition is
$$w = \frac{u}{1+c}(p_a + p_b) \pm \sqrt{\frac{1 + c - 2u^2}{(1 + c)(1 - c^2)}}\,(p_a \times p_b).$$
Because $\|(u/(1+c))(p_a+p_b)\|^2 = \frac{2u^2}{1+c}$ and $\|p_a \times p_b\|^2 = 1 - c^2$, the perpendicular coefficient squared MUST include the factor $(1+c)$ in its denominator so that
$$\|w\|^2 = \frac{2u^2}{1+c} + \frac{1 + c - 2u^2}{(1 + c)(1 - c^2)}(1 - c^2) = \frac{2u^2 + 1 + c - 2u^2}{1 + c} = 1.$$
M6f omitted the $(1+c)$ factor in the denominator of the radical, computing $\sqrt{(1+c-2u^2)/(1-c^2)}$ instead.

### 1.2 Exact Rational Counterexample ($u = c = 3/5$)
At $u = c = 3/5$:
- Correct formula: $\|w\|^2 = \frac{2(9/25)}{8/5} + \frac{8/5 - 18/25}{(8/5)(16/25)} \cdot \frac{16}{25} = \frac{9}{20} + \frac{11}{20} = 1$.
- Pre-fix M6f formula: $\|w\|^2 = \frac{9}{20} + \frac{8/5 - 18/25}{16/25} \cdot \frac{16}{25} = \frac{9}{20} + \frac{22}{25} = \frac{133}{100} \ne 1$.

This inflated $\|w\|^2$ whenever $c > 0$, causing `check_placed_3d` (which checks $\|w\|^2 \in [1 - 10^{-9}, 1 + 10^{-9}]$) to fire spurious contradictions on valid two-circle placements. Because the same omission appeared in both `m2_geometric_refuter_v2.c` and `verify_m2_strict_mpfr.c`, the M6f verifier did not catch those spurious `S3_tree_3d_ia` certificates.

### 1.3 Fix & Formal Lean 4 Verification
1. **C Refuter & Strict MPFR Verifier**: Updated `place_two_circle_3d` (`scripts/m2_geometric_refuter_v2.c`) and `place_two_circle_3d_mpfr` (`scripts/verify_m2_strict_mpfr.c`) to compute `rad_den = (1 + c) * (1 - c^2)` with strict positivity guards (`1 + c > 0`, `1 - c^2 > 0`, returning `ST_NUM_FAIL` on degeneracy).
2. **Lean 4 Formal Proof (`TammesContactGraphs/GlobalOpt/M7SoundnessLemmas.lean`)**:
   - `twoCirclePoint_inner_left`, `twoCirclePoint_inner_right`: $\langle w_\pm, p_a \rangle = u$ and $\langle w_\pm, p_b \rangle = u$.
   - `twoCirclePoint_norm_sq`: $\|w_\pm\|^2 = 1$ (under $1 + c > 0$, $1 - c^2 > 0$, $1 + c - 2u^2 \ge 0$).
   - `twoCircle_necessary_and_branches`: Every $w \in S^2$ with $\langle w, p_a \rangle = \langle w, p_b \rangle = u$ satisfies $1 + c - 2u^2 \ge 0$ AND equals either $w_+$ or $w_-$ (branch exhaustiveness).
   - `twoCirclePoint_tangent_eq`: When $1 + c - 2u^2 = 0$, $w_+ = w_-$.
   - All verified in `scripts/AxiomsM7a.lean` using **only** standard axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `axiom`, zero `native_decide`.
3. **Regression Tests (`tests/test_m7a_soundness.py`)**: Exact rational $u=c=3/5$ counterexample (`1` vs `133/100`), both $\pm 1$ branches, and tangent collapse.

### 1.4 Historical M6f Certificate Re-Verification (Fixed MPFR Verifier)
Re-verifying all 8 historical `build/m6f_certs/*combined*.jsonl` files against the fixed 128-bit MPFR verifier:
- `pf=0` (567 certificates: `n13_full` 230, `n17_dev_sample` 337): **567 / 567 PASS (0 failed)**.
- `pf=63` (1,610 certificates): **1,601 / 1,610 PASS, 9 FAILED**:
  - `n13_full`: 269 / 269 PASS (0 failed)
  - `n14_full`: 317 / 319 PASS (**2 failed**)
  - `n15_sample`: 158 / 162 PASS (**4 failed**)
  - `n16_sample`: 151 / 152 PASS (**1 failed**)
  - `n17_dev_sample`: 394 / 395 PASS (**1 failed**)
  - `n17_holdout_sample`: 312 / 313 PASS (**1 failed**)
- **Failure breakdown**: All 9 failures occurred exclusively in `S3_tree_3d_ia` (0 failures in `S1_angle_lp`, `S2_interval_prop`, `S3_rigid_3d_ia`).

---

## 2. Track B — P4 Universal 3-Edge Chain Inequality (Rigorous Lean 4 Proof)

### 2.1 Why the M6f Proof Sketch Was Replaced
M6f stated $\theta_1 + \theta_2 \ge 3\alpha(u)$ from $\cot(\theta_1/2)\cot(\theta_2/2) \le u$ via an informal "log-convexity of $\cot(\theta/2)$" claim. In fact, $\log\cot(\theta/2)$ is **concave** on $(0, \pi/2)$ and **convex** on $(\pi/2, \pi)$ (inflection point at $\theta = \pi/2$), so global log-convexity is false.

### 2.2 Elementary Exact Proof (Formalized in Lean 4)
In `TammesContactGraphs/GlobalOpt/M7SoundnessLemmas.lean`:
1. **`threeEdgeChain_inner_sub_eq` & `threeEdgeChain_halfAngle_factor`**: For a 3-edge chain $v_0 - v_1 - v_2 - v_3$ on $S^2$ with edge cosine $u$ and interior angles $\theta_1, \theta_2 \in (0, \pi)$,
   $$\langle v_0, v_3 \rangle - u = 2(1 - u^2)\sin\tfrac{\theta_1}{2}\sin\tfrac{\theta_2}{2}\Big(\cot\tfrac{\theta_1}{2}\cot\tfrac{\theta_2}{2} - u\Big).$$
   Thus the non-edge separation condition $\langle v_0, v_3 \rangle \le u$ is equivalent to $\cot(\theta_1/2)\cot(\theta_2/2) \le u$.
2. **`p4_adjacent_angle_sum_ge_three_alpha` & `p4_adjacent_angle_sum_ge_three_alpha_of_cot`**: Using the elementary product-to-sum identity
   $$\cos\frac{\theta_1 - \theta_2}{2} - \cos\frac{\theta_1 + \theta_2}{2} = 2\sin\frac{\theta_1}{2}\sin\frac{\theta_2}{2}, \qquad \cos\frac{\theta_1 - \theta_2}{2} + \cos\frac{\theta_1 + \theta_2}{2} = 2\cos\frac{\theta_1}{2}\cos\frac{\theta_2}{2},$$
   the bound $\cot(\theta_1/2)\cot(\theta_2/2) \le u$ rearranges directly (with zero concavity/convexity assumptions!) to
   $$\cos\frac{\theta_1 + \theta_2}{2} \le -\frac{1 - u}{1 + u}\cos\frac{\theta_1 - \theta_2}{2}.$$
   Since $\theta_1, \theta_2 \in [\alpha(u), \pi)$ implies $|\theta_1 - \theta_2| \le \theta_1 + \theta_2 - 2\alpha(u)$, substituting $\frac{1-u}{1+u} = \frac{1 - \cos\alpha}{1 + \cos\alpha}$ and applying the exact triple-angle identity yields
   $$\theta_1 + \theta_2 \ge 3\alpha(u)$$
   for ALL $u \in (0, 1)$ and ALL $\theta_1, \theta_2 \in [\alpha(u), \pi)$ satisfying $\cot(\theta_1/2)\cot(\theta_2/2) \le u$.
3. **Axiom Audit**: `scripts/AxiomsM7a.lean` confirms all Track B theorems depend only on `[propext, Classical.choice, Quot.sound]`.

---

## 3. Track C — Paired Repaired Baseline & Exact Graph-Level Diff

Executed `scripts/run_m7a_track_cd.py` across 100% identical cached E2 survivor streams (`build/m6f_cache/`, **711,103 graphs** total, 39.77 s wall / 247.013 s CPU = 0.0686 CPU-h) comparing `hist_m6f_pf63`, `fixed_pf47_noP3`, `fixed_pf31_noP4`, and `fixed_pf63_repaired`:

| Stratum | E2 Graphs | `hist_m6f_pf63` | `fixed_pf47_noP3` | `fixed_pf31_noP4` | `fixed_pf63_repaired` | Revoked | Newly Refuted | Net Delta | Repaired MPFR Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `n13_full` | 14,271 | 93.46% | 93.43% | 93.42% | **93.45%** | 1 | 0 | -1 | 269 / 269 PASS |
| `n14_full` | 145,562 | 92.76% | 92.78% | 92.70% | **92.76%** | 5 | 0 | -5 | 319 / 319 PASS |
| `n15_sample` | 73,686 | 93.66% | 93.69% | 93.58% | **93.65%** | 3 | 0 | -3 | 161 / 161 PASS |
| `n16_sample` | 134,900 | 95.30% | 95.34% | 95.17% | **95.30%** | 2 | 0 | -2 | 151 / 151 PASS |
| `n17_dev_sample` | 192,610 | 97.05% | 97.06% | 96.82% | **97.05%** | 3 | 0 | -3 | 395 / 395 PASS |
| `n17_holdout_sample` | 150,074 | 97.18% | 97.19% | 97.00% | **97.18%** | 1 | 0 | -1 | 312 / 312 PASS |
| **Total** | **711,103** | — | — | — | — | **15** | **0** | **-15 (-0.0021%)** | **1,607 / 1,607 (100.0%)** |

Key conclusions from Track C:
- Fixing the P3 denominator bug revoked **exactly 15 graphs out of 711,103 (0.0021%)** across all 6 strata and introduced **0** spurious refutations.
- **100.0% (1,607 / 1,607)** of sampled repaired certificates pass the fixed 128-bit MPFR + exact GMP `mpq_t` verifier.
- Historical `results/m6f_geometric_pilot.json` is preserved untouched; all M7a comparisons use `fixed_pf63_repaired` as the sound baseline.
