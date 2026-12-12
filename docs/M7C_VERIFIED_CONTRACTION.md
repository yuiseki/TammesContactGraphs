# M7c Verified Interval Contraction: Empirical Evaluation & Gate Assessment

> **Canonical Repaired Artifacts**: This document reflects the pre-merge repaired evaluation in `results/m7c_residual_pilot_repaired.json` and `results/m7c_certificate_verification_manifest.json` (see `docs/M7C_PRE_MERGE_REPAIR.md`). Historical `results/m7c_residual_pilot.json` is retained untouched for auditability.

## 1. Executive Summary & Five Independent Judgments

- **Production Enumeration Readiness**: **NO-GO** (`38.23%` overall residual reduction from canonical M7b baseline, leaving `~1,764,471` projected unresolved candidates—`82.21%` at `n=17` and `15.54%` at `n=16`—and `38/40` Danzer boundary classes open).
- **Contraction Architecture Validity**: **VALIDATED** — **4,034 / 4,034 (100.00%)** emitted holdout certificates across all three corpora passed full, unsampled independent 128-bit MPFR & exact GMP `mpq_t` zero-search verification (`verify_m2_strict_mpfr.c`, `verifier_version: m2-strict-mpfr-v4.1`, 0 failed, 0 duplicates, 0 input mismatches), plus **2 / 2 (100.00%)** Danzer boundary closure certificates (`e=34`, `e=33` idx=1) and **0 / 40** false refutations on the 40 convex E2-eligible Danzer spanning subgraphs (`--danzer-ball` off).
- **Gram Propagation Research Continuation**: **CONDITIONAL GO** — Algebraic 3-point & 4-point Gram-matrix propagation (`CONTRACT_GRAM`, `"t":"G"`) delivers the primary closure jump over M7b on `n=16, 17` spherical linkages while cutting benchmark CPU time by `~31%–45%`.
- **Danzer Boundary Closure Status**: **PARTIAL PILOT (`2 / 40` classes, `3 / 141` labeled)** — independently verified as *no strict improvement over $u_D$* (distinct from ordinary infeasibility).
- **Remaining Proof Obligations**: **OPEN** (`~1,764,471` unresolved tail candidates, `38/40` Danzer classes, and external C/MPFR verifier TCB bridge).

## 2. Five-Way Paired Ablation (`n16_bench_300` & `n17_bench_300`) — Producer-Level Results

> **Verification-Level Notice**: The 5-way paired ablation below is a **producer-level result** (comparing solver variants on `bench_300` without 100% independent MPFR verification of every ablation run). All headline closure rates and full-space projections in Sections 3 and 5 use **only** 100% independently MPFR-verified holdout counts (`independently_verified_closed`).

All five configurations were executed on the exact same M7b-surviving 300-graph stratified benchmarks (`poly_flags=511`, `max_bnb_nodes=8192`, `max_depth=26`) at both `50 ms/graph` and `250 ms/graph`.

### 2.1 `n16_bench_300` (SHA-256: `38efc98689f2b88d...`)

| Budget | Variant | Producer Closed / 300 | Closure Rate | `S3_rigid` | `S3_tree` | BnB Nodes | `gram` Nodes | `kraw` Nodes | `lp_obbt` Nodes | `c_empty` Leaves | CPU (s) | Mean (ms) |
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

| Budget | Variant | Producer Closed / 300 | Closure Rate | `S3_rigid` | `S3_tree` | BnB Nodes | `gram` Nodes | `kraw` Nodes | `lp_obbt` Nodes | `c_empty` Leaves | CPU (s) | Mean (ms) |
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

1. **`CONTRACT_GRAM` (`"t":"G"`, `"t":"E":"gram"`) is the dominant workhorse on M7b residuals**:
   - Alone, it lifts `n=16` (250 ms) from `3.0%` to `42.3%` and `n=17` (250 ms) from `5.0%` to `46.7%`, with **43/300 (`n=16`) and 42/300 (`n=17`) graphs closed at the root (`S3_rigid_3d_ia`, zero branching)** purely via 4-point Cayley-Menger / spherical Gram contraction (`det G_{a,b,c,d} = 0`).
   - Total BnB nodes drop by **62%–66%** and CPU drops by **42%–45%**.
2. **`CONTRACT_KRAWCZYK` (`"t":"K"`, `"t":"E":"krawczyk"`) excels near isolated roots (Danzer boundary) and specific tight linkages**:
   - On `bench_300` at 250 ms, `M7c_kraw_only` gives a modest `+1.3%` (`9 -> 13`) and `+0.3%` (`15 -> 16`) lift over M7b because wide initial angle intervals (`~1.0 rad`) cause Interval AD Jacobians to straddle zero until boxes are already small.
   - Conversely, on the Danzer boundary pilot (`docs/M7C_DANZER_BOUNDARY_PILOT.md`), `CONTRACT_KRAWCZYK` is **essential**: it fires 6 times on `e=34` and 6 times on `e=33` (idx=1) to contract the root box directly into the Lean-certified $\delta_{\mathrm{Gram}} = 1/2{,}000{,}000$ ball with **1 single Danzer leaf**.
3. **`CONTRACT_LP` OBBT (`"t":"B"`) has minimal marginal lift**:
   - At root depth (`depth == 0`), the Stage-1 linear angle polytope is already slack enough that probing `[lo, cand]` / `[cand, hi]` rarely yields Farkas-certified bound tightening (`1–15` nodes across 300 graphs), adding small simplex overhead (`M7c_full` trails `M7c_gram_only` by `0–6` graphs at 50 ms).

## 3. Disjoint Unseen Holdouts vs. Retrospective Benchmark (100% Independent 128-bit MPFR Verification)

Frozen `M7c_full` (`max_graph_ms=100`, `max_bnb_nodes=8192`, `max_depth=26`, `poly_flags=511`) was executed on two **fresh unseen holdouts** (`n16_unseen_holdout_m7c`, `n17_unseen_holdout_m7c`, strictly disjoint from all dev/bench strata) and one **retrospective M7b benchmark** (`n17_unseen_holdout_m7b`). **100% of emitted certificates (no `--max-certs` sampling)** were independently verified by `build/verify_m2_strict_mpfr` (`m2-strict-mpfr-v4.1`) with 1-to-1 `pc_hex` integrity auditing (`results/m7c_certificate_verification_manifest.json`):

| Corpus | Role | Input | `producer_closed` | `independently_verified_closed` | `verification_failed` | `not_verified` | `unresolved` | Verified Rate | Solver CPU (s) | MPFR Full Verify (s) | MPFR Mean (ms/cert) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `n16_unseen_holdout_m7c` | Fresh unseen holdout | 4,478 | 1,700 | **1,700** | 0 | 0 | 2,778 | **37.96%** | 298.60 | 611.20 | 359.54 |
| `n17_unseen_holdout_m7c` | Fresh unseen holdout | 3,202 | 1,246 | **1,246** | 0 | 0 | 1,956 | **38.91%** | 217.50 | 472.90 | 379.55 |
| `n17_unseen_holdout_m7b` | Retrospective M7b bench | 2,540 | 1,088 | **1,088** | 0 | 0 | 1,452 | **42.83%** | 162.10 | 377.90 | 347.37 |
| **Total Verified** | — | **10,220** | **4,034** | **4,034 (100.00%)** | **0** | **0** | **6,186** | **39.47%** | **678.20** | **1,462.00** | **362.42** |

*(Note: Regenerating under the 100 ms wall-clock budget yielded 4,034 certs vs. 4,028 in the prior sampled run—+1 on `n16_m7c`, +2 on `n17_m7c`, +3 on `n17_m7b`—all 4,034 passed 128-bit MPFR verification with 0 failures, 0 duplicates, and 0 input mismatches.)*

### Soundness Bug Caught & Fixed During MPFR Audit

During initial pilot auditing prior to PR #20, the independent 128-bit MPFR verifier caught a `1%–5%` failure rate on `S3_tree_3d_ia` certificates because `contract_gram()` in `scripts/m7c_contraction_solver.c` mutated `nd->u` and `nd->abox` in-place even when `*did_tighten == 0` (no `TNODE_CONTRACT_GRAM` emitted). Refactoring `contract_gram()` to commit to `nd` **only** when `*did_tighten != 0` eliminated the divergence completely; this is now permanently covered by a dedicated `G`-strip regression test in `tests/test_m7c_contraction.py`.

## 4. Track F: `n=16` Rattler-Aware Assessment (Corrected Share)

In the canonical M7b baseline (`results/m7b_residual_pilot.json`), **`n=16` accounts for 15.47% (`442,007.0 / 2,856,315.5`)** of M7b residuals while **`n=17` accounts for 83.14% (`2,374,628.8 / 2,856,315.5`)**. Under M7c:
- `M7c_full` closes **37.96%** (`1,700 / 4,478`, 100% MPFR-verified) of `n=16` M7b residuals (`442,007` → `274,206`).
- Post-M7c, **`n=17` remains the dominant stratum at 82.21% (`1,450,585 / 1,764,471`)**, while `n=16` accounts for **15.54% (`274,206 / 1,764,471`)**.
- Multi-face rattler disjunction (`TNODE_SPLIT_RATTLER_FACE`) for `n=16` graphs with `f6 + f7 >= 2` remains valuable secondary work, but is **not** the top-priority bottleneck.

## 5. Full-Space Projections & 9-Stage Compute Pipeline (Repaired Canonical Values)

### 5.1 Projected Remaining Residuals (Loaded Dynamically from Canonical `results/m7b_residual_pilot.json`)

Using only the 100% independently MPFR-verified closure rates on the fresh unseen holdouts (`n16_unseen_holdout_m7c`: `37.9634%`, `n17_unseen_holdout_m7c`: `38.9132%`), preserving full floating-point precision during calculation and leaving unevaluated strata `n=13..15` at canonical M7b values:

| $n$ | Canonical M7b Baseline | M7c Verified Rate | M7c Projected Remaining (Exact) | Display Rounded | Remaining Share |
|---|---:|---:|---:|---:|---:|
| 13 | 107.0 | (unchanged) | 107.000 | 107 | 0.01% |
| 14 | 1,590.0 | (unchanged) | 1,590.000 | 1,590 | 0.09% |
| 15 | 37,982.7 | (unchanged) | 37,982.700 | 37,983 | 2.15% |
| 16 | 442,007.0 | 37.9634% | 274,206.218 | 274,206 | **15.54%** |
| 17 | 2,374,628.8 | 38.9132% | 1,450,585.238 | 1,450,585 | **82.21%** |
| **Total** | **2,856,315.5** | **38.2256% overall** | **1,764,471.157** | **1,764,471** | **100.00%** |

### 5.2 Nine-Stage Full-Space Compute Pipeline (Loaded Dynamically from Canonical JSONs)

| Stage | Description | Projected CPU-Hours | Canonical Source |
|---|---|---:|---|
| 1 | E2 Enumeration (`n=13..17`) | 613.090 | `results/m7b_residual_pilot.json` |
| 2 | Pass 1 (M7a `pf=255`) Generation | 5.617 | `results/m7b_residual_pilot.json` |
| 3 | Pass 1 (M7a) 128-bit MPFR Verification | 94.060 | `results/m7a_residual_pilot.json` |
| 4 | Pass 2 (M7b) Generation | 39.444 | `results/m7b_residual_pilot.json` |
| 5 | Pass 2 (M7b) 128-bit MPFR Verification | 16.646 | `results/m7b_residual_pilot.json` |
| 6 | Pass 3 (M7c `100ms/graph`, `n=16,17`) Generation | 53.068 | `results/m7c_residual_pilot_repaired.json` |
| 7 | Pass 3 (M7c, 100% verified rates) 128-bit MPFR Verification | 114.171 | `results/m7c_certificate_verification_manifest.json` |
| 8 | Danzer Boundary Closure (38 / 40 classes remaining) | **unknown** | Pilot closed 2/40 classes (`0.0177 CPU-h`) |
| 9 | Unresolved Tail Closure (`~1,764,471` candidates) | **unknown** | Never zero; requires new closure methods |
| — | **Current Pipeline Full-Space Run (Stages 1–7 only)** | **936.096 CPU-h** | Leaves `~1.76M` tail + `38/40` Danzer open |
| — | **Total Cost to Complete Tammes $N=17$ Proof** | **unknown** | Unbounded until Stages 8 & 9 are solved |

### 5.3 Actual M7c + Pre-Merge Repair Compute Spend (Recorded in `results/stage0_cpu_ledger.json`)

| Activity | CPU-Hours |
|---|---:|
| M7c Pilot (Tracks A, E, G original runs) | 2.1623 |
| Pre-Merge Repair P1 (Full 4,034 holdout + 2 Danzer cert regen & 100% 128-bit MPFR verification) | 0.6122 |
| **Total M7c + Repair Compute** | **2.7745 CPU-hours** (well under 10.0 CPU-h budget cap) |
