# M7b Certified Residual Solver (`m7b_residual_solver.c` & `verify_m2_strict_mpfr.c`)

## 1. Purpose and Design Principles

M7a established a sound, independently verified first-pass geometric refuter (`--poly-flags 255`, Stages S1–S3) that closes **98.17%** of all E2 survivors across $n \in \{13,\dots,17\}$, leaving an estimated **3.41M** residual planar contact graphs. Track A (`docs/M7B_RESIDUAL_STRUCTURE.md`) showed that these residuals are not dominated by missing single-polygon inequalities, but rather by **coupled multi-face spherical linkages** (median 2–3 degrees of freedom) where a single polygon inequality is loose, and by **multi-rattler capacity violations** for $n \in \{13, 14, 15\}$.

M7b Track B introduces a dedicated second-pass certified residual solver (`scripts/m7b_residual_solver.c`) and extends the independent 128-bit MPFR + exact GMP `mpq_t` verifier (`scripts/verify_m2_strict_mpfr.c`) to verify the new `m2-v3.0` certificate format.

Every refutation emitted by `m7b_residual_solver` must satisfy three strict invariants:
1. **Zero Soundness Compromise**: No heuristic pruning, no unverified floating-point acceptance, and no Danzer-ball pruning without an explicit opt-in (`--danzer-ball`). Every closed graph emits a machine-checkable `m2-v3.0` certificate.
2. **Independent Re-Verification**: Every emitted certificate is re-checked from scratch by `verify_m2_strict_mpfr` using 128-bit MPFR outward-rounded interval arithmetic (`MPFR_RNDD` / `MPFR_RNDU`) and exact GMP arbitrary-precision rationals (`mpq_t`).
3. **Positive Control Preservation**: All 40 convex-at-$X_D$ spanning subgraphs of the Danzer 17-point contact graph (`build/danzer_36_convex.pc`, regenerated deterministically by `scripts/classify_danzer_subgraphs.py` via exact rational interval arithmetic) must produce **0 / 40** refutations when `--danzer-ball` is disabled.

---

## 2. Solver Architecture (`m2-v3.0`)

`scripts/m7b_residual_solver.c` preserves all M7a stages (S1 Angle LP, S2 Interval Propagation, S3 Rigid 3D-IA) and adds four coupled upgrades:

### 2.1 Stage S0 — Certified Rattler Capacity (`PF_RATTLER_OCC`, bit 8, `--poly-flags 511`)
- Uses the 128-bit MPFR-proved lemma `cap_6gon_le_1` (see `docs/M7B_RATTLER_CAPACITY.md`) that every spherical 6-gon face with edge length $t(u)$ on $u \in [3/5, u_D]$ can host at most **1** rattler.
- When a graph has $k = 17 - n \ge 1$ rattlers, $f_7 = 0$ (no 7-gons or larger faces, since 7-gons can host $\ge 3$ rattlers), and $f_6 < k$, Stage S0 immediately refutes the graph in $< 1\,\mu\text{s}$ and emits an `S0_rattler_cap` certificate.
- Because the $k$-rattler requirement is strictly combinatorial once `cap_6gon_le_1` is verified in 128-bit MPFR (`--verify-rattler-lemmas`), `verify_m2_strict_mpfr` verifies `S0_rattler_cap` certificates in $\approx 0.001\,\text{ms}$ each.

### 2.2 Optimal Seed Selection & Hinge Ordering (`--opt-seed`)
- M7a fixed the initial rigid seed triangle greedily. On 2–3 DOF linkages, a poor seed leaves floating vertices unplaced until late in the branch-and-bound tree, wasting splits on unconstrained dihedral angles.
- M7b scores candidate seed triangles / fan hubs by **immediate rigid-closure reach** (number of vertices deterministically fixed by 3D-IA triangulation from the seed) and **hinge fan density**, maximizing early non-edge distance clashes.

### 2.3 Dynamic 3D-IA ↔ Angle-LP Feedback (`--lp-leaf`)
- At each branch-and-bound node in Stage S3 (`S3_tree_3d_ia`), whenever a dihedral split or hinge placement narrows the interval of an incident polygon's corner angles, the solver propagates the tightened angle bounds directly into the dual angle-sum LP (Farkas infeasibility certificate).
- If the tightened angle-box is LP-infeasible, the node closes immediately as a **certified LP leaf** (`TNODE_LEAF_LP`), emitting exact rational Farkas multipliers $(y, \lambda)$ verified in GMP `mpq_t` by `verify_m2_strict_mpfr`.
- This breaks the decoupling between local 3D coordinate enclosures and global spherical-excess / vertex-angle-sum constraints.

### 2.4 Deeper Branch-and-Bound Tree & Danzer-Ball Boundary Leaf (`TNODE_LEAF_DANZER`)
- Raises default second-pass limits to `--max-bnb-nodes 1024`, `--max-depth 22`, `--max-graph-ms 50`.
- Adds an opt-in `--danzer-ball` mode that recognizes when a 3D-IA leaf box lies strictly inside the verified Gram-matrix ball around the Danzer 17-point configuration $X_D$ (see `docs/M7B_DANZER_BOUNDARY.md` and `TammesContactGraphs/GlobalOpt/M7bBoundaryAndCert.lean`), emitting `TNODE_LEAF_DANZER`. In all Track G pilot evaluations of non-Danzer closure, `--danzer-ball` is kept **OFF** to prevent any conflation of Danzer boundary exclusion with general infeasibility.

---

## 3. Independent 128-Bit MPFR Verifier (`verify_m2_strict_mpfr.c`)

`scripts/verify_m2_strict_mpfr.c` independently parses every `m2-v3.0` certificate and checks:
- **Stage S0 (`S0_rattler_cap`)**: Re-checks $n$, $k = 17 - n$, planar face counts $(f_6, f_{\ge 7})$, and confirms $f_{\ge 7} = 0 \land f_6 < k$, grounded in the standalone 128-bit MPFR lemma check `--verify-rattler-lemmas`.
- **Stage S1 (`S1_angle_lp`) & `TNODE_LEAF_LP`**: Re-evaluates all spherical polygon angle bounds in 128-bit outward-rounded MPFR, converts them to exact rational enclosures, and verifies the Farkas certificate $y^T A \ge 0, y^T b < 0$ in exact GMP `mpq_t`.
- **Stage S2 (`S2_interval_prop`) & Stage S3 (`S3_rigid_3d_ia`, `S3_tree_3d_ia`)**: Replays every vertex triangulation, hinge placement, dihedral bisection, and non-edge separation check in 128-bit outward-rounded MPFR.
  - **Soundness refinement discovered during Track G**: Because 128-bit MPFR intervals are strictly tighter than the solver's 64-bit IEEE-754 intervals, MPFR occasionally proves an internal tree node empty (`pa_rc == -1`, `p3_rc == -1`, or `fb_rc == -1`) before reaching the solver's leaves, or finds a split midpoint outside the tighter MPFR interval. `verify_m2_strict_mpfr.c` handles both cases soundly: an empty MPFR enclosure at any internal node vacuously proves all descendant sub-boxes empty, and a split midpoint outside $[a, b]$ means one child covers $[a, b]$ completely so verifying that child suffices.

---

## 4. Controlled 4-Way Ablation (`n=17`, 500 Stratified Residuals, 50 ms/graph)

To isolate algorithmic gains from raw search-budget increases, we ran a 4-way ablation on a fixed stratified sample of 500 M7a (`pf=255`) residuals from `n=17` (`results/m7b_residual_pilot.json`, `track_b_4way_ablation_n17_stratified_500`):

| Configuration | Closed / 500 | Closure Rate | Gain vs. Baseline | `lp_leaves` | Mean Solve (ms/graph) | Mean Verify (ms/cert) | 128-bit MPFR Pass |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1. `1_baseline_128n_d14` (M7a cap) | 4 | 0.8% | 1.0x | 0 | 6.49 | 131.51 | 4 / 4 (100%) |
| 2. `2_cap_only_1024n_d22` (budget only) | 9 | 1.8% | 2.25x | 0 | 35.40 | 342.17 | 9 / 9 (100%) |
| 3. `3_opt_seed_feedback_1024n_d22` (+seed/order) | 38 | 7.6% | 9.5x | 0 | 36.52 | 314.96 | 38 / 38 (100%) |
| 4. `4_combined_lp_leaf_1024n_d22` (+LP leaf) | **98** | **19.6%** | **24.5x** | **974** | **40.80** | **108.61** | **98 / 98 (100%)** |

Key takeaways from the ablation:
- Simply raising the BnB node/depth cap (`1 -> 2`) only yields `2.25x` (`0.8% -> 1.8%`) while multiplying runtime by `5.5x`.
- Optimal seed & hinge ordering (`2 -> 3`) multiplies closure by **`4.2x`** (`1.8% -> 7.6%`) at almost identical CPU cost (`35.4 -> 36.5 ms/graph`).
- Adding dynamic 3D-IA ↔ Angle-LP leaf closure (`3 -> 4`) adds another **`2.58x`** (`7.6% -> 19.6%`, **`10.9x`** over budget-only and **`24.5x`** over baseline), while simultaneously **cutting BnB nodes by 41%** (`438,447 -> 257,285`) and **cutting MPFR verification time per certificate by 3.1x** (`342.17 -> 108.61 ms/cert`).

---

## 5. Full 8-Strata Pilot & Unseen Holdout Results (`pf=511`, 50 ms/graph)

Across all 7 Track A strata plus a brand-new disjoint `n=17` unseen holdout (`n17_unseen_holdout_m7b`, shards `125, 1125, ..., 9125 / 10000`, never inspected during solver design):

| Stratum | E2 Input | M7a `pf=255` Residuals | M7b Newly Closed | Residual Reduction | Remaining Residuals | Overall Certified Rate | 128-bit MPFR Pass |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `n13_full` ($k=4$) | 14,271 | 818 | 711 | **-86.92%** | 107 | 99.25% | 711 / 711 (100%) |
| `n14_full` ($k=3$) | 145,562 | 9,726 | 8,136 | **-83.65%** | 1,590 | 98.91% | 8,136 / 8,136 (100%) |
| `n15_sample` ($k=2$) | 73,686 | 4,188 | 2,212 | **-52.82%** | 1,976 | 97.32% | 2,212 / 2,212 (100%) |
| `n16_sample` ($k=1$) | 134,900 | 4,955 | 486 | **-9.81%** | 4,469 | 96.69% | 486 / 486 (100%) |
| `n17_dev_sample` ($k=0$) | 192,610 | 3,175 | 549 | **-17.29%** | 2,626 | 98.64% | 549 / 549 (100%) |
| `n17_holdout_sample` ($k=0$) | 150,074 | 2,496 | 433 | **-17.35%** | 2,063 | 98.63% | 433 / 433 (100%) |
| `n17_unseen_holdout_m7a` ($k=0$) | 187,128 | 3,228 | 500 | **-15.49%** | 2,728 | 98.54% | 500 / 500 (100%) |
| **`n17_unseen_holdout_m7b`** ($k=0$, new) | 183,858 | 3,038 | 490 | **-16.13%** | 2,548 | **98.61%** | **490 / 490 (100%)** |
| **Total** | **1,082,089** | **31,624** | **13,517** | — | **18,107** | — | **13,517 / 13,517 (100%)** |

- **Zero generalization gap**: The brand-new unseen holdout (`-16.13%`, `98.61%` overall certified) matches `n17_dev_sample` (`-17.29%`) and `n17_unseen_holdout_m7a` (`-15.49%`) within sampling variance.
- **Positive control**: **0 / 40** of `build/danzer_36_convex.pc` (exact rational interval convexity, `results/m7b_danzer_subgraphs.json`) were refuted (`40 / 40` preserved as unresolved with `--danzer-ball` OFF).
- **Pre-merge soundness repair re-verification**: All **13,517 / 13,517** emitted M7b certificates across all 8 strata were independently re-verified by the repaired 128-bit MPFR + exact GMP `mpq_t` verifier (`results/m7b_residual_pilot_repaired.json`, preserving `results/m7b_residual_pilot.json` untouched as historical record).

---

## 6. Remaining Bottleneck for M7c

Projected to the full E2 survivor space (`186.26M` graphs) using `n17_unseen_holdout_m7b`:
- Total remaining residuals drop from `3.412M` to **`2.856M`** (`-16.30%`, `98.4665%` overall certified).
- `n=13` (`107` left) and `n=14` (`1,590` left) are nearly closed, and `n=15` is cut by more than half (`37,983` left).
- However, **`n=16` (`442,007` left) and `n=17` (`2,374,629` left)** still account for **98.6%** of all remaining residuals.
- The bottleneck on these remaining `n=16, 17` graphs is that pure dihedral bisection without **interval-Newton / Krawczyk contraction** or **global spherical triangle-inequality / 4-point Cayley-Menger propagation** stalls on 2–3 DOF flexible linkages within the 50 ms / 1024-node budget. Addressing this contraction gap (and closing the 40 Danzer spanning subgraphs globally into $\delta_{\mathrm{Gram}}$) is the exact target for M7c.
