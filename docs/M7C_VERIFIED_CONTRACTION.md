# M7c Verified Interval Contraction: Empirical Evaluation & Gate Assessment

## 1. Executive Summary & Gate Decision

- **Gate Decision**: **NO-GO** for immediate N=17 production enumeration (`37.63%` overall residual reduction, below the `50%` CONDITIONAL GO and `90%` GO thresholds).
- **Soundness Verification**: **300 / 300 (100.00%)** sampled certificates across all three disjoint unseen holdouts passed independent 128-bit MPFR & exact GMP `mpq_t` zero-search verification (`verify_m2_strict_mpfr.c`), plus **2 / 2 (100.00%)** Danzer boundary closure certificates (`e=34`, `e=33` idx=1) and **0 / 40** false refutations on the 40 convex E2-eligible Danzer spanning subgraphs (`--danzer-ball` off).
- **Headline Finding**: Algebraic 3-point & 4-point Gram-matrix propagation (`CONTRACT_GRAM`, `"t":"G"`) delivers a **9×–12× closure jump** over M7b on the hardest M7b-surviving `n=16, 17` spherical linkages (`0.3%–5.0%` → `37.3%–46.7%`) while cutting solver CPU time by **~31%–45%** on the 300-graph benchmarks. However, a ~57%–62% residual tail remains (`~1,781,598` projected remaining graphs vs. M7b's `2,856,316`), demonstrating that local 4-point Gram propagation + root-level OBBT + local Krawczyk is not yet sufficient to cross the 50% / 90% closure gates without higher-order global rigidity / SDP / multi-face contraction.

---

## 2. Five-Way Paired Ablation (`n16_bench_300` & `n17_bench_300`)

All five configurations were executed on the exact same M7b-surviving 300-graph stratified benchmarks (`poly_flags=511`, `max_bnb_nodes=4096`, `max_depth=26`) at both `50 ms/graph` and `250 ms/graph`.

### 2.1 `n16_bench_300` (SHA-256: `38efc98689f2b88d...`)

| Budget | Variant | Closed / 300 | Closure Rate | `S3_rigid` | `S3_tree` | BnB Nodes | `gram` Nodes | `kraw` Nodes | `lp_obbt` Nodes | `c_empty` Leaves | CPU (s) | Mean (ms) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 50 ms | `M7b` (baseline) | 1 / 300 | 0.33% | 0 | 1 | 272,479 | — | — | — | — | 15.08 | 50.48 |
| 50 ms | `M7c_lp_obbt_only` | 1 / 300 | 0.33% | 0 | 1 | 270,122 | 0 | 0 | 1 | 0 | 15.05 | 50.37 |
| 50 ms | `M7c_gram_only` | **113 / 300** | **37.67%** | 43 | 70 | 101,940 | 660 | 0 | 0 | 764 | **10.36** | **34.64** |
| 50 ms | `M7c_kraw_only` | 1 / 300 | 0.33% | 0 | 1 | 243,271 | 0 | 0 | 0 | 16 | 15.05 | 50.35 |
| 50 ms | `M7c_full` | 112 / 300 | 37.33% | 43 | 69 | 93,590 | 699 | 0 | 10 | 762 | 10.43 | 34.99 |
| 250 ms | `M7b` (baseline) | 9 / 300 | 3.00% | 0 | 9 | 1,332,400 | — | — | — | — | 72.96 | 244.84 |
| 250 ms | `M7c_lp_obbt_only` | 8 / 300 | 2.67% | 0 | 8 | 1,329,188 | 0 | 0 | 1 | 0 | 73.20 | 245.61 |
| 250 ms | `M7c_gram_only` | **127 / 300** | **42.33%** | 43 | 84 | 507,082 | 1,664 | 0 | 0 | 1,419 | **40.11** | **134.31** |
| 250 ms | `M7c_kraw_only` | 13 / 300 | 4.33% | 0 | 13 | 1,206,417 | 0 | 50 | 0 | 619 | 72.58 | 243.59 |
| 250 ms | `M7c_full` | **127 / 300** | **42.33%** | 43 | 84 | 483,711 | 1,650 | 2 | 11 | 1,455 | 40.47 | 136.01 |

### 2.2 `n17_bench_300` (SHA-256: `e076c38f3467b8c7...`)

| Budget | Variant | Closed / 300 | Closure Rate | `S3_rigid` | `S3_tree` | BnB Nodes | `gram` Nodes | `kraw` Nodes | `lp_obbt` Nodes | `c_empty` Leaves | CPU (s) | Mean (ms) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 50 ms | `M7b` (baseline) | 2 / 300 | 0.67% | 0 | 2 | 210,763 | — | — | — | — | 15.09 | 50.54 |
| 50 ms | `M7c_lp_obbt_only` | 5 / 300 | 1.67% | 0 | 5 | 207,178 | 0 | 0 | 3 | 0 | 15.00 | 50.22 |
| 50 ms | `M7c_gram_only` | **121 / 300** | **40.33%** | 42 | 79 | 70,920 | 979 | 0 | 0 | 1,066 | **10.57** | **35.40** |
| 50 ms | `M7c_kraw_only` | 3 / 300 | 1.00% | 0 | 3 | 186,859 | 0 | 10 | 0 | 81 | 15.05 | 50.47 |
| 50 ms | `M7c_full` | 115 / 300 | 38.33% | 42 | 73 | 65,051 | 821 | 3 | 8 | 891 | 10.74 | 36.03 |
| 250 ms | `M7b` (baseline) | 15 / 300 | 5.00% | 0 | 15 | 972,668 | — | — | — | — | 72.84 | 243.82 |
| 250 ms | `M7c_lp_obbt_only` | 14 / 300 | 4.67% | 0 | 14 | 961,536 | 0 | 0 | 6 | 0 | 72.59 | 243.00 |
| 250 ms | `M7c_gram_only` | **140 / 300** | **46.67%** | 42 | 98 | 367,069 | 2,179 | 0 | 0 | 1,825 | **42.03** | **140.72** |
| 250 ms | `M7c_kraw_only` | 16 / 300 | 5.33% | 0 | 16 | 906,340 | 0 | 134 | 0 | 787 | 72.70 | 243.20 |
| 250 ms | `M7c_full` | 139 / 300 | 46.33% | 42 | 97 | 384,798 | 2,269 | 11 | 15 | 1,805 | 42.84 | 143.16 |

### 2.3 Operator-by-Operator Attribution

1. **`CONTRACT_GRAM` (`"t":"G"`, `"t":"E":"gram"`) is the dominant workhorse on random M7b residuals**:
   - Alone, it lifts `n=16` (250 ms) from `3.0%` to `42.3%` and `n=17` (250 ms) from `5.0%` to `46.7%`, with **43/300 (`n=16`) and 42/300 (`n=17`) graphs closed at the root (`S3_rigid_3d_ia`, zero branching)** purely via 4-point Cayley-Menger / spherical Gram contraction (`det G_{a,b,c,d} = 0`).
   - Total BnB nodes drop by **62%–66%** and CPU drops by **42%–45%**.
2. **`CONTRACT_KRAWCZYK` (`"t":"K"`, `"t":"E":"krawczyk"`) excels near isolated roots (Danzer boundary) but rarely triggers on wide boxes**:
   - On `n=16` / `n=17` residuals at 250 ms, `M7c_kraw_only` gives a modest `+1.3%` (`9 -> 13`) and `+0.3%` (`15 -> 16`) lift over M7b because wide initial angle intervals (`~1.0 rad`) cause Interval AD Jacobians to straddle zero or lose contractivity until boxes are already small.
   - Conversely, on the Danzer boundary pilot (`docs/M7C_DANZER_BOUNDARY_PILOT.md`), `CONTRACT_KRAWCZYK` is **essential**: it fires 6 times on `e=34` and 6 times on `e=33` (idx=1) to contract the root box directly into the Lean-certified $\delta_{\mathrm{Gram}} = 4.8 \times 10^{-7}$ ball with **1 single Danzer leaf** (vs. 1,001 uniform slices in M7b).
3. **`CONTRACT_LP` OBBT (`"t":"B"`) has minimal marginal lift**:
   - At root depth (`depth == 0`), the Stage-1 linear angle polytope is already slack enough that probing `[lo, cand]` / `[cand, hi]` rarely yields Farkas-certified bound tightening (`1–15` nodes across 300 graphs), adding small simplex overhead (`M7c_full` trails `M7c_gram_only` by `0–6` graphs at 50 ms due to OBBT/AD overhead).

---

## 3. Disjoint Unseen Holdout Evaluation & 128-bit MPFR Audit

Evaluated `M7c_full` (`max_graph_ms=100`, `max_bnb_nodes=8192`, `max_depth=26`, `poly_flags=511`) on three strictly disjoint unseen holdout corpora (zero overlap with `n16_bench_300` / `n17_bench_300`), and audited **100 certificates per holdout (300 total)** with the independent zero-search 128-bit MPFR & exact GMP `mpq_t` verifier (`build/verify_m2_strict_mpfr`):

| Disjoint Unseen Holdout | Input (M7b Residuals) | Closed | Closure Rate | `S3_rigid` | `S3_tree` | Solver CPU (s) | Mean (ms) | 128-bit MPFR Audit | MPFR Mean (ms/cert) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `n16_unseen_holdout_m7c` | 4,478 | 1,699 | **37.94%** | 511 | 1,188 | 298.10 | 66.80 | **100 / 100 (100.0%)** | 315.70 (`S3_rigid`: 8.03, `S3_tree`: 504.26) |
| `n17_unseen_holdout_m7c` | 3,202 | 1,244 | **38.85%** | 369 | 875 | 217.10 | 68.03 | **100 / 100 (100.0%)** | 295.02 (`S3_rigid`: 13.94, `S3_tree`: 433.45) |
| `n17_unseen_holdout_m7b` | 2,540 | 1,085 | **42.72%** | 351 | 734 | 162.04 | 63.98 | **100 / 100 (100.0%)** | 317.47 (`S3_rigid`: 13.49, `S3_tree`: 467.18) |
| **Total Audited** | **10,220** | **4,028** | **39.41%** | **1,231** | **2,797** | **677.24** | — | **300 / 300 (100.0%)** | **309.40** |

### Soundness Bug Caught & Fixed During MPFR Audit

During initial pilot auditing prior to the final run, the independent 128-bit MPFR verifier caught a `1%–5%` failure rate (`95/100`, `99/100`, `99/100`) on `S3_tree_3d_ia` certificates. Root-cause analysis on a minimal 10-node failing certificate (`idx=165, n=16`) revealed that `contract_gram()` in `scripts/m7c_contraction_solver.c` mutated `nd->u` and `nd->abox` in-place whenever any bound tightened by `> 1e-8`, even when `*did_tighten` remained `0` (below the `2%` width threshold required to emit a `TNODE_CONTRACT_GRAM` node). Consequently, child branches inherited silently tightened bounds absent from the certificate tree. Refactoring `contract_gram()` to operate on local copies (`u_cur`, `abox_cur`) and commit to `nd` **only** when `*did_tighten != 0` eliminated the divergence completely and restored **300 / 300 (100.0%)** MPFR verification pass rate.

---

## 4. Track F: `n=16` Rattler-Aware Assessment

In M7b's baseline residual pool (`2,856,316` total), **`n=16` accounts for 74.0% (`2,114,953` graphs)**. Under M7c:
- Every `n=16` graph in `n16_unseen_holdout_m7c` already survived M7b's `S0_rattler_cap` (`f7 == 0 && f6 < 1`) and `PF_RATTLER_OCC` (disjoint-cap face sum lower bound for single rattler-hosting 6-gon/7-gon faces), meaning all `n=16` M7b residuals contain at least one 6-gon or 7-gon capable of hosting the `k=1` rattler.
- `CONTRACT_GRAM` closes **37.94%** (`1,699 / 4,478`) of `n=16` M7b residuals (`2,114,953` → `1,312,519`), slightly below `n=17` (`38.85%–42.72%`).
- Why `n=16` remains the dominant bottleneck: when an `n=16` graph has **multiple** 6-gon/7-gon faces (`f6 + f7 >= 2`), `PF_RATTLER_OCC` cannot assign `r_min = 1` to any single face without branching on which face hosts the rattler (`f6 + f7` case split). Adding a certified **multi-face rattler disjunction node** (`TNODE_SPLIT_RATTLER_FACE`)—branching on which 6/7-gon hosts the rattler and enforcing the rattler-occupied lower bound + explicit 17th-point distance exclusion inside that face—is a high-leverage target for M8.

---

## 5. Full-Space Projections & Compute Budget Accounting

### 5.1 Projected Remaining Residuals (Conservative Unseen Holdout Rates)

Using the conservative `n16_unseen_holdout_m7c` (`37.941%`) and `n17_unseen_holdout_m7c` (`38.851%`) rates (and leaving `n=13..15` unchanged at M7b's already-small counts):

| $n$ | M7b Baseline Remaining | M7c Unseen Closure Rate | M7c Projected Remaining |
|---|---:|---:|---:|
| 13 | 107 | (unchanged) | 107 |
| 14 | 1,590 | (unchanged) | 1,590 |
| 15 | 38,820 | (unchanged) | 38,820 |
| 16 | 2,114,953 | 37.94% | 1,312,519 |
| 17 | 700,846 | 38.85% | 428,562 |
| **Total** | **2,856,316** | **37.63% overall** | **1,781,598** |

### 5.2 Projected Full-Space Compute Cost

| Pipeline Stage | Projected CPU-Hours |
|---|---:|
| E2 Enumeration (`plantri_m6` + filter) | 613.10 |
| M7a + M7b Generation & MPFR Verification | 85.40 |
| M7c Generation (`100 ms/graph` on `n=16, 17` residuals) | 52.49 |
| M7c Independent 128-bit MPFR Verification (~310 ms/cert) | 92.68 |
| **Total Estimated Full-Space CPU** | **843.67 CPU-hours** |

### 5.3 Actual M7c Pilot Compute Spend (Under 10.0 CPU-hour Cap)

| Activity | CPU-Hours |
|---|---:|
| Track A: Residual Corpus v3 construction (`build_m7c_residual_corpus_v3.py`) | 1.2829 |
| Track E: Danzer 40-class boundary pilot + MPFR verification | 0.0434 |
| Track G: Initial + Post-fix 5-way ablations, 3 unseen holdouts & 300-cert MPFR audits | 0.8360 |
| **Total M7c Additional Compute** | **2.1623 CPU-hours** (cap: 10.0 CPU-h) |
