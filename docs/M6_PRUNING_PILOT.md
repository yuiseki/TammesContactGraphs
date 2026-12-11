# Tammes N = 17 — M6c Mathematical Pruning Pilot Report

- **Mission**: `tammes-17-M6c` (Implement and Measure Proven M6 Mathematical Pruning Conditions)
- **Measured Date (UTC)**: `2026-12-11`
- **Host Environment**: macOS ARM64 (`Darwin arm64`, Apple clang `21.0.0`, Python `3.9.6`)
- **Generator**: `plantri 5.8` (source SHA-256 `e78a944116fec9f2c9f5e484206276cc2b0043bae803e9815f4b2683614629b8`) compiled with output-only `scripts/plantri_md5_plugin.c` (`-p -f7`)
- **Filter**: `scripts/independent_class_filter_m6.c` (single-pass streaming over `plantri_md5 -p -f7` simultaneously computing `max_face = 6` and `max_face = 7` strata)
- **Raw Machine-Readable Data**: `results/m6_pruning_pilot.json`
- **Total Pilot Compute**: `1066.67` CPU-seconds (`0.2963` CPU-hours, strictly within the `1.0` CPU-hour cap; all 6 strata `n = 9..14` `COMPLETED`, zero `BUDGET_TRUNCATED`)

---

## 1. Scope & Soundness Boundaries

1. **Filter Soundness vs. Enumerator Completeness**: Every pruning rule in `scripts/independent_class_filter_m6.c` corresponds 1-to-1 to a theorem kernel-verified in Lean 4 (`v4.35.0`) on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` custom axioms). By contrast, enumeration completeness of `plantri 5.8` itself is **not** formally proved in Lean.
2. **`plantri_md5_plugin.c` Completeness Assumption**: The plugin hooks **only** `#define FILTER` at output time (`degree[i] <= 5`) without modifying `PRE_FILTER_POLY` or the generation search tree. Exact parity with raw `plantri -p -f7` was verified on `n = 8, 9`, and exact parity with legacy `scripts/independent_class_filter.c` and `results/m1_stage0_controls.txt` (`151, 1006, 8150, 68728, 606838, 5447863, 49661857`) was verified across `n = 8..14`.
3. **M5 Rattler Stratification vs. Geometric Placeability**: For `k = 17 - n > 0`, the M5 baseline requires only `f6 + f7 >= 1` (`rattler_mem_unique_six_or_seven_face`). Because optional Track B3 (hexagon rattler capacity) is **not** proved in Lean, `f6 + f7 >= k` is **never** enforced. Combinatorial survival does not imply geometric placeability of `k` mutually separated rattlers.
4. **No `N = 17` Extrapolation**: This report records only measured `n = 9..14` pilot data and Danzer's single known `N = 17` regression graph. It makes **no** claim about unmeasured `n = 15..17` reduction rates or total compute budgets.

---

## 2. 1-to-1 Mapping: C Filter Predicates to Lean 4 Theorems

Zero unproved pruning rules are included in `scripts/independent_class_filter_m6.c`.

| Track | Role | C Filter Predicate (`scripts/independent_class_filter_m6.c`) | Lean 4 Theorem (`TammesContactGraphs.GlobalOpt`) | Lean Module |
|---|---|---|---|---|
| **A1(i)** | Pruning | For every `v` with `deg[v] == 3`, count of undirected edges among its 3 neighbors `<= 1` | `admissible_deg3_neighbor_at_most_one_edge` | `GlobalOpt/M6Pruning.lean` |
| **A1(ii)** | Pruning | For every `v` with `deg[v] == 3`, incident triangle count `inc_f[v][3] <= 1` (implied by A1(i); not double-counted) | `admissible_deg3_at_most_one_triangle` | `GlobalOpt/M6Pruning.lean` |
| **A3** | Pruning | On every 4-face boundary edge `(a, b)`, `!(deg[a] == 5 && deg[b] == 5)` (diagonal deg-5 pairs allowed) | `no_adjacent_deg5_in_rhombus` | `GlobalOpt/M6Pruning.lean` |
| **A4** | Pruning | For every `v` with `inc_f[v][3] + inc_f[v][4] == deg[v]`, require `inc_f[v][3] + 2 * inc_f[v][4] > 5` (skipped if any incident face has size `>= 5`) | `no_tri_quad_only_vertex_of_weight_le_five`, `forbidden_local_patterns_A4` | `GlobalOpt/M6Pruning.lean` |
| **B1** | Stratification | `--max-face 6` (upper distance regime `d >= 2π/7`) vs. `--max-face 7` (full M5 fallback; 7-gons never unconditionally excluded) | `tammes17_interval_split_two_pi_div_seven` | `GlobalOpt/M6IntervalAndEuler.lean` |
| **C1a** | Consistency Audit | Exact `int64_t` verification of all 8 `ℤ` Euler–degree–face identities + `Σ inc_f[v][L] == deg[v]` (anomalies treated as implementation errors, not pruning) | `activeMap_euler_degree_face_identities` | `GlobalOpt/M6IntervalAndEuler.lean` |

---

## 3. Verification & Danzer `N = 17` Regression

1. **Danzer `N = 17` Regression (`scripts/verify_danzer17_m6_regression.py`)**:
   - Constructed directly from M3 algebraic coordinates (`Danzer17/Root.lean`, `Danzer17/Coords.lean`) and 34 contact edges with tangent-plane rotation system.
   - Verified exact invariants: `n = 17, E = 34, F = 19, n3 = 4, n4 = 9, n5 = 4, f3 = 8, f4 = 11, f5 = f6 = f7 = 0`.
   - Passed M5 baseline, A1(i), A1(ii), A3, A4, and C1a (`0` anomalies) on both `--max-face 6` and `--max-face 7`, across the canonical labeling, 5 random vertex relabelings, and mirror-reversed cyclic orientation.
   - *Epistemic note*: This is a single-graph regression check, not `n = 17` enumeration and not a proof of global optimality of Danzer's configuration.
2. **Independent Cross-Check & Unit Tests (`tests/test_m6_pruning_filter.py`)**:
   - 6/6 tests pass (`0.55s`), including exact graph-by-graph agreement against an independent pure-Python implementation across all `1,008` graphs of `n = 9`, legacy `independent_class_filter.c` parity on `n = 8..10`, `plantri_md5` completeness parity on `n = 8, 9`, synthetic positive/negative local-structure checks (cube, octahedron, icosahedron, pentagonal prism, triangular prism, A3-fail vs. diagonal-deg-5 A3-pass), and vertex-relabeling invariance.
   - Across all **61,310,350** input graphs in `n = 9..14`, `c1a_anomalies = 0`, `inc_sum_anomalies = 0`, and `a1_implication_anomalies = 0`.

---

## 4. Pilot Results by `n` and Face-Size Bound (`n = 9..14`)

All 6 strata (`n = 9..14`) ran to **`COMPLETED`** status on identical `plantri_md5 -p -f7` streams.

### 4.1 Upper Regime (`--max-face 6`, valid on `d >= 2π/7` by B1)

| `n` | `k` | `baseline_geom` | `baseline` (M5) | A1 pass (red.) | A3 pass (red.) | A4 pass (red.) | **All M6 pass** | **Combined Red.** | **Factor** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 8 | 1,006 | 64 | 3 (95.31%) | 59 (7.81%) | 14 (78.12%) | **2** | **96.88%** | 32.0× |
| 10 | 7 | 8,150 | 999 | 49 (95.10%) | 803 (19.62%) | 148 (85.19%) | **13** | **98.70%** | 76.8× |
| 11 | 6 | 68,728 | 13,470 | 701 (94.80%) | 9,440 (29.92%) | 1,415 (89.50%) | **126** | **99.06%** | 106.9× |
| 12 | 5 | 606,838 | 165,568 | 9,442 (94.30%) | 102,984 (37.80%) | 14,923 (90.99%) | **1,172** | **99.29%** | 141.3× |
| 13 | 4 | 5,447,863 | 1,894,806 | 114,435 (93.96%) | 1,032,957 (45.48%) | 153,374 (91.91%) | **12,238** | **99.35%** | 154.8× |
| 14 | 3 | 49,661,857 | 20,763,166 | 1,302,273 (93.73%) | 9,815,386 (52.73%) | 1,544,972 (92.56%) | **120,808** | **99.42%** | 171.9× |

### 4.2 Full M5 Fallback (`--max-face 7`, valid on full interval `[d_D, arccos(3/5))`)

| `n` | `k` | `baseline_geom` | `baseline` (M5) | A1 pass (red.) | A3 pass (red.) | A4 pass (red.) | **All M6 pass** | **Combined Red.** | **Factor** |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 8 | 1,008 | 66 | 3 (95.45%) | 60 (9.09%) | 16 (75.76%) | **2** | **96.97%** | 33.0× |
| 10 | 7 | 8,211 | 1,060 | 50 (95.28%) | 851 (19.72%) | 168 (84.15%) | **13** | **98.77%** | 81.5× |
| 11 | 6 | 70,100 | 14,842 | 734 (95.05%) | 10,443 (29.64%) | 1,692 (88.60%) | **136** | **99.08%** | 109.1× |
| 12 | 5 | 631,492 | 190,222 | 10,226 (94.62%) | 119,447 (37.21%) | 18,356 (90.35%) | **1,313** | **99.31%** | 144.9× |
| 13 | 4 | 5,822,354 | 2,269,297 | 128,340 (94.34%) | 1,260,633 (44.45%) | 195,413 (91.39%) | **14,271** | **99.37%** | 159.0× |
| 14 | 3 | 54,777,185 | 25,878,494 | 1,509,786 (94.17%) | 12,618,533 (51.24%) | 2,037,948 (92.12%) | **145,562** | **99.44%** | 177.8× |

### 4.3 Individual vs. Overlap Effects (at `n = 14`)

- **A1(i) vs. A1(ii) exact coincidence**: Across all `61,310,350` 3-connected planar graphs in `n = 9..14`, `pass_a1_edge == pass_a1_tri` identically. Both must be treated as one combined A1 rule.
- **Strong overlap between A1, A3, and A4**: At `n = 14, max_face = 7` (`baseline = 25,878,494`):
  - Eliminated by **multiple rules simultaneously**: `23,469,043` (`90.69%` of baseline)
  - Eliminated **only by A1**: `1,400,273` (`5.41%`)
  - Eliminated **only by A4**: `848,763` (`3.28%`)
  - Eliminated **only by A3**: `14,853` (`0.06%` of baseline, but `9.26%` of the `160,415` A1+A4 survivors!)
- **7-gon overhead after M6 pruning**: At `n = 14`, including 7-gons (`max_face = 7` vs `6`) adds `24,754` survivors (`120,808 -> 145,562`, `+20.5%`), comparable to the raw `+24.6%` baseline expansion.

---

## 5. Generation CPU vs. Filter CPU & Bottleneck Analysis

| `n` | Input (`plantri_md5 -p -f7`) | Gen CPU (s) | Filter CPU (s) | Total CPU (s) | Wall (s) | Status |
|---:|---:|---:|---:|---:|---:|---|
| 9 | 1,008 | 0.00 | 0.004 | 0.005 | 0.11 | `COMPLETED` |
| 10 | 8,211 | 0.01 | 0.036 | 0.046 | 0.11 | `COMPLETED` |
| 11 | 70,100 | 0.15 | 0.364 | 0.514 | 0.42 | `COMPLETED` |
| 12 | 631,492 | 2.09 | 4.064 | 6.154 | 4.17 | `COMPLETED` |
| 13 | 5,822,354 | 31.07 | 46.663 | 77.733 | 49.63 | `COMPLETED` |
| 14 | 54,777,185 | 463.57 | 518.645 | 982.215 | 613.36 | `COMPLETED` |
| **Total** | **61,310,350** | **496.89** | **569.776** | **1,066.666** | **667.80** | **6/6 `COMPLETED`** |

### Bottlenecks Identified
1. **Post-generation filter does not reduce `plantri` generation time**: Although A1 + A3 + A4 eliminate **99.44%** of `n = 14` M5 baseline candidates (`25.88M -> 145.6k`), `plantri_md5 -p -f7 14` still had to generate and inspect all `54.78M` `deg <= 5` graphs (`463.57s` CPU, growing ~10–15× per vertex from `n = 12` to `n = 14`).
2. **Independent `O(n^3)` 3-connectivity re-check dominates filter CPU**: `independent_class_filter_m6.c` spent `518.65s` at `n = 14` — slightly exceeding generation CPU — primarily because it independently re-verifies 3-connectivity for every pair `(u, v)` on all `54.78M` graphs before checking fast local M6 conditions (which could be checked first in production pipelines, reserving full independent 3-connectivity verification for surviving graphs or audit runs).

---

## 6. Strategic Assessment (Before `M6d` Gate)

- **Downstream survivor count is already dramatically reduced**: The proved M6 conditions (`A1 + A3 + A4`) achieve a **171.9×–177.8×** reduction at `n = 14` (`120,808` for `max_face = 6`, `145,562` for `max_face = 7`). Adding further post-generation local rules alone will **not** address the dominant `plantri` generation CPU bottleneck when scaling beyond `n = 14`.
- **Priority next direction (for human decision at `M6d`)**:
  1. **Generation-time pruning** (e.g., sound search-tree pruning inside the generator or moving fast local checks before expensive graph operations) is the highest-leverage engineering/algorithmic step for reducing enumeration CPU time.
  2. **Further mathematical constraints** (such as optional Track B3 hexagon rattler capacity or Track C1b rhombus-area bound) are primarily valuable for cutting the *surviving* `k >= 2` candidate set fed into geometric branch-and-bound, rather than reducing `plantri` generation time itself.
