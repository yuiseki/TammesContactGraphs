# M7c Track A — Residual Corpus v3 & Structural Analysis

## 1. Corpus v3 Construction & Fresh Disjoint Unseen Holdouts

Using M7b's certified solver (`build/m7b_residual_solver`, `m2-v3.0`, `--poly-flags 511 --max-bnb-nodes 1024 --max-depth 22 --max-graph-ms 50`), we extracted pure **M7b-unresolved residual corpora** across all 8 prior strata and generated **two brand-new, strictly disjoint M7c unseen holdouts** (`n16_unseen_holdout_m7c`, `n17_unseen_holdout_m7c`) *before* designing or tuning any M7c contraction solver.

Reproducibility command:
```bash
python3 scripts/build_m7c_residual_corpus_v3.py
```
Manifest with full SHA-256 hashes: `results/m7c_residual_corpus_v3_manifest.json` (Track A compute: `4618.50 s` CPU = `1.2829 CPU-h`, `594.32 s` wall).

| Stratum | `n` | `k` | Role | Shards | E2 Input | M7a `pf=255` Res. | M7b Closed | M7b Unresolved |
| --- | ---: | ---: | --- | --- | ---: | ---: | ---: | ---: |
| `n13_full` | 13 | 4 | dev | `0/1` | 10,858 | 818 | 711 | **107** |
| `n14_full` | 14 | 3 | dev | `0..19/20` | 290,023 | 9,726 | 8,136 | **1,590** |
| `n15_sample` | 15 | 2 | dev | `0,20..180/200` | 112,314 | 4,188 | 2,214 | **1,974** |
| `n16_sample` | 16 | 1 | dev | `0,100..900/1000` | 127,999 | 4,955 | 493 | **4,462** |
| `n17_dev_sample` | 17 | 0 | dev | `0,1000..9000/10000` | 155,709 | 3,175 | 555 | **2,620** |
| `n17_holdout_sample` | 17 | 0 | dev-holdout | `500,1500..9500/10000` | 129,517 | 2,496 | 445 | **2,051** |
| `n17_unseen_holdout_m7a` | 17 | 0 | m7a-unseen | `250,1250..9250/10000` | 168,365 | 3,228 | 510 | **2,718** |
| `n17_unseen_holdout_m7b` | 17 | 0 | m7b-unseen | `125,1125..9125/10000` | 166,775 | 3,038 | 498 | **2,540** |
| **`n16_unseen_holdout_m7c`** | **16** | **1** | **m7c-unseen (frozen)** | **`50,150..950/1000`** | **131,948** | **5,028** | **550** | **4,478** |
| **`n17_unseen_holdout_m7c`** | **17** | **0** | **m7c-unseen (frozen)** | **`375,1375..9375/10000`** | **189,357** | **3,832** | **630** | **3,202** |

Disjointness verification:
- `n16_unseen_holdout_m7c` (`50, 150, ..., 950 / 1000`) is 100% disjoint from `n16_sample` (`0, 100, ..., 900 / 1000`).
- `n17_unseen_holdout_m7c` (`375, 1375, ..., 9375 / 10000`) is 100% disjoint from `n17_dev_sample` (`0..9000`), `n17_holdout_sample` (`500..9500`), `n17_unseen_holdout_m7a` (`250..9250`), and `n17_unseen_holdout_m7b` (`125..9125`).

Fixed stratified benchmarks (from dev strata only, 300 graphs each, stratified by `min_hinges`):
- `build/m7c_residual_corpus_v3/n16_m7c_bench_300.pc` (`SHA-256: 38efc98689f2b88dff564db63f296a1a66b3929ad80468401a0ac8b3af151f21`)
- `build/m7c_residual_corpus_v3/n17_m7c_bench_300.pc` (`SHA-256: e076c38f3467b8c7b815f3d45f0226b7b9f3db8a4ba28440b1e42290ea5a7c47`)

## 2. Structural Anatomy of M7b Residuals (`n=16` & `n=17`)

| Metric | `n16_sample` (`4,462`) | `n17_dev_sample` (`2,620`) | `n17_holdout_sample` (`2,051`) |
| --- | ---: | ---: | ---: |
| Max face = 5 / 6 / 7 | 0.0% / 77.8% / 22.3% | 15.0% / 56.4% / 28.6% | 16.7% / 53.8% / 29.5% |
| `min_hinges` (R1+R2+R3) = 0 / 1 / 2 | 1.8% / 18.5% / 39.6% | 2.0% / 20.7% / 39.6% | 3.0% / 19.5% / 35.6% |
| `min_hinges` (R1+R2+R3) = 3 / 4 / 5+ | 29.3% / 10.0% / 0.9% | 28.4% / 8.2% / 1.2% | 29.3% / 11.2% / 1.4% |
| Median R1+R2+R3 placed (before hinge) | 5.0 (p90: 7.0) | 5.0 (p90: 7.0) | 5.0 (p90: 8.0) |
| Closure edge equations $q$ (mean / max) | 1.17 / 3 | 1.26 / 4 | 1.27 / 4 |
| `rough_dof = 2n - 3 - e` $\le 0$ (rigid/overdet) | 28.3% | 34.0% | 32.6% |
| `rough_dof = 2n - 3 - e` $\ge 1$ (underdet by edges) | 71.7% | 66.0% | 67.4% |
| M7a numerical outcome: `feasible` | **2.20%** (98) | **0.00%** (0) | **0.00%** (0) |
| M7a numerical outcome: `uncert` + `unresolved` | **97.80%** (4,364) | **100.00%** (2,620) | **100.00%** (2,051) |
| Jacobian probe full-column-rank ($q \ge d$) | 2.1% | 7.2% | 12.0% |

## 3. Core Diagnostic Findings Driving M7c Contraction Design

1. **Nearly all residuals are genuinely infeasible as active contact graphs**:
   - `100.0%` of `n=17` M7b residuals in both `n17_dev_sample` (2,620/2,620) and `n17_holdout_sample` (2,051/2,051) are numerically infeasible (`m7a_outcome` = `uncert` or `unresolved`, 0 `feasible`).
   - `97.8%` of `n=16` M7b residuals (4,364/4,462) are also active-graph infeasible; only `2.2%` (98/4,462) are active-feasible and require rattler-infeasibility refutation.
   - **Pre-Merge Repair note (P0)**: In the canonical M7b baseline (`results/m7b_residual_pilot.json`), `n=17` accounts for `2,374,629 / 2,856,316` (`83.14%`) of residuals and `n=16` accounts for `442,007 / 2,856,316` (`15.47%`). After M7c full independent verification (`results/m7c_residual_pilot_repaired.json`), `n=17` still dominates at `1,450,585 / 1,764,471` (`82.21%`) vs `n=16` at `274,206 / 1,764,471` (`15.54%`). Consequently, **n=17 active-infeasible closure**—not n=16 rattlers—is the dominant bottleneck.
2. **Low hinge dimension, but predominantly inequality-overdetermined rather than equality-square**:
   - `62.3%` of `n=17` and `59.8%` of `n=16` M7b residuals require `<= 2` hinges (`90.6%` / `89.1%` require `<= 3` hinges).
   - However, **only ~10.7%–13.1% have $q \ge d = 1 + m$ equality closure equations alone** (matching the Jacobian full-column-rank rate of 7.2%–12.0%). The remaining **~66%–72%** have $2n - 3 - e \ge 1$ continuous internal degrees of freedom under contact equalities alone, and become infeasible through the **interaction of contact equalities $\langle p_a, p_b \rangle = u$, non-edge separation inequalities $\langle p_i, p_j \rangle \le u$, and spherical face-convexity / angle-sum constraints**.
3. **Architectural implication for Tracks B & C**:
   - Pure square Interval Newton / Krawczyk on $F(z) = 0$ alone can only contract the ~10%–34% equality-constrained subset (and 1D hinge projections when one closure edge depends on one hinge).
   - To eliminate branching across the **majority** of M7b residuals, the contraction engine must combine **three complementary, independently verifiable contractors**:
     1. **Algebraic Gram Matrix & 4-Point Cayley-Menger Contraction (`CONTRACT_GRAM`)**: tightens $G_{ij}$ and face corner angles $\theta$ simultaneously via $G_{wb} = u^2 + (1-u^2)\cos\theta$, 3-point spherical triangle inequalities ($\det G_3 \ge 0$), and 4-point spherical embeddability ($\det G_4 = 0$).
     2. **LP Optimization-Based Bound Tightening (`CONTRACT_LP`)**: Farkas-certified variable bound contraction on the Stage 1 angle LP before and during search, shrinking wide hinge domains (`[1.06, 3.14]`) before any split.
     3. **Mean-Value Interval Krawczyk / Newton Equality & Inequality Contraction (`CONTRACT_KRAWCZYK`)**: uses rigorous forward-mode Interval Automatic Differentiation (`DualIval`) through `place_triangle`/`place_rhombus`/`place_hinge`/`place_two_circle` to contract BOTH equality closure constraints $g(z) = 0$ AND non-edge separation inequalities $g(z) \le 0$ (and convexity orientation constraints $\det(p_w, p_b, p_a) \ge 0$) directly on the active low-dimensional box $z = (u, h_1, \dots, h_m)$.
