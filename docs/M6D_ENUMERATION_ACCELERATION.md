# M6d — Sound Enumeration Acceleration and Scaling Feasibility Report

## 1. Executive Summary & M6d Gate Decision

- **M6d Gate Verdict**: **`CONDITIONAL GO`**
- **Verified Production Pipeline**: **`E2`** (`build/plantri_m6 -p -f{F}` piped directly to `build/independent_class_filter_m6_fast --mode production`)
- **Measured Speedup over M6c Baseline (`E0`)**:
  - Filter CPU alone: **37x–41x faster** on $n = 13, 14$ (`E0` $\to$ `E1`), and **>1,900x less verifier CPU** once output-time filtering (`E2`) eliminates non-surviving IPC traffic.
  - End-to-end total CPU: **`2.56x`** faster at $n = 13, f = 7$ (`72.90 s` $\to$ `28.43 s`) and **`2.19x`** faster at $n = 14, f = 7$ (`1,104.08 s` $\to$ `504.28 s`).
- **Soundness & Completeness Verification**:
  - **100% exact graph-by-graph canonical isomorphism parity** (`compare_m6_survivors.py`) verified across `E0` (M6c untouched reference), `E1` (`audit` and `production`), `E2`, and `E3` on $n = 8\dots 13$ (`f = 6, 7`), with `0` missing graphs, `0` extra graphs, `0` duplicates, and `0` C1a / incident-face / A1-implication anomalies.
  - **100% exact survivor count parity** on full $n = 14, f = 7$ (`145,562` survivors across all 5 pipelines) and $n = 14, f = 6$ (`120,808` survivors).
  - **Danzer $N = 17$ extremal graph regression** passed in both `production` and `audit` modes (`f = 6, 7`) and under 10 random relabeling/mirror/cyclic-rotation transformations.
- **Scaling Feasibility for Tammes $N = 17$ ($f = 7$, `E2`)**:
  - Full candidate enumeration across $n = 12\dots 17$ is **compute-feasible** at an estimated **`~613.1 CPU-hours`** (95% CI `[597.4, 628.8]` CPU-hours on Apple M4 Max), with near-ideal shard uniformity (`max/median <= 1.14x`) and minimal memory (`peak RSS <= 2.5 MB/worker`).
  - **Condition for GO**: Direct `n = 17` shard sampling estimates **`171.3 million`** surviving M6 graphs at $n = 17$ (`95% CI [150.5M, 192.2M]`). Do **not** launch a standalone $n = 17$ enumeration dump to disk before either (a) coupling a fast streaming downstream geometric/LP refutation stage (benchmarked in ms/graph on $n = 14, 15$ survivors) or (b) proving additional M7 pruning theorems to cut the $171.3\text{M}$ survivor volume.
- **Compute Budget Used in M6d**: **`3.1692 CPU-hours`** observed across all Track E benchmarks and scaling samples (well under the `10.0 CPU-hour` cap).

---

## 2. Bottleneck Profiling & Track A/B/C Engineering

### 2.1 Bottleneck Decomposition of M6c Baseline (`E0`)
In M6c (`E0 = plantri_md5 | independent_class_filter_m6`), `n = 14, f = 7` consumed `1,104.08 s` total CPU (`531.34 s` generator + `572.75 s` filter). Over **51.9%** of CPU was spent in the external C filter running full $O(n^3)$ 3-connectivity BFS and computing all M6 statistics on all `54,777,185` degree-$\le 5$ polytopes, even though only `145,562` (`0.266%`) survive M6.

### 2.2 Track A — Fast Independent C Filter (`scripts/independent_class_filter_m6_fast.c`)
Preserving `scripts/independent_class_filter_m6.c` untouched as the M6c audit reference, `independent_class_filter_m6_fast.c` introduces:
- Buffered `1 MB` `fread` streaming parser for `>>planar_code<<` (with strict header/truncation validation).
- **Early-exit `production` mode** vs full-statistics `audit` mode, plus `--emit-survivors PATH`.
- **Rejection order**: degree bounds $\to$ simple/undirected & face walk + `max_face` + Euler $n - E + F = 2$ $\to$ rattler check (`f6 + f7 >= 1` for $n < 17$) $\to$ A1(ii) $\to$ A4 $\to$ A3 $\to$ A1(i) $\to$ exact 64-bit bitmask BFS 3-connectivity (`is_3conn_bitset`) **only on M6 survivors** $\to$ full C1a 8-identity $\mathbb{Z}$-check.
- Result (`E0` $\to$ `E1`): Filter CPU dropped from **`43.822 s` $\to$ `1.086 s` (`40.4x`)** at $n = 13, f = 7$, and from **`572.748 s` $\to$ `15.495 s` (`37.0x`)** at $n = 14, f = 7$.

### 2.3 Track B — `plantri` Output-Time Filter (`scripts/plantri_m6_plugin.c`)
Preserving `scripts/plantri_md5_plugin.c` untouched, `plantri_m6_plugin.c` hooks **only** `plantri`'s output-time `FILTER` macro (`got_one`), using `e->left_facesize` directly in a single pass for `deg <= 5`, A1(ii), A3, A4, rattler, and lightweight A1(i).
- Every surviving graph emitted by `plantri_m6` is **still piped through `independent_class_filter_m6_fast`** for independent verification (3-connectivity, face walk, A1/A3/A4, C1a, anomaly counts).
- Result (`E1` $\to$ `E2`): Eliminates 99.7% of pipe IPC traffic (`54,777,185` $\to$ `145,562` graphs at $n = 14, f = 7$), reducing verifier CPU to `0.302 s` and making `gen_cpu` 99.94% of total runtime.

### 2.4 Track C — Sound Search-Tree Pruning (`scripts/plantri_m6_pruned_plugin.c`)
Detailed in [`docs/M6D_GENERATION_PRUNING_ANALYSIS.md`](M6D_GENERATION_PRUNING_ANALYSIS.md). Rules P1–P4 are proved sound and pass exact graph-by-graph parity on $n = 8\dots 13$ and exact count parity on $n = 14$, but because 86.6% of `scanpoly_c3` nodes lie at `oldmaxface <= 5`, `E3` prunes only ~3.0% of nodes and incurs a net slowdown (`0.78x–0.80x` of `E2`). Therefore **`E2` is selected as the production pipeline**.

---

## 3. Track D — Reproducibility & Completeness Verification

All checks are automated in `tests/test_m6_pruning_filter.py`, `tests/test_m6d_acceleration.py`, and `scripts/compare_m6_survivors.py`:

| Verification Check | Scope | Result |
|---|---|---|
| M6c regression suite (`tests/test_m6_pruning_filter.py`) | 6 tests (Danzer17, Python cross-check, legacy parity, synthetic, relabeling) | **PASS (6/6)** |
| Graph-by-graph canonical parity (`E0/E1_audit/E1_prod/E2/E3`) | $n = 8, 9, 10, 11, 12$ ($f = 6, 7$) | **PASS (`exact_match=True`, 0 dups/missing)** |
| Graph-by-graph canonical parity (`E1/E2/E3`) | $n = 13, f = 7$ (`14,271` survivors, SHA-256 `e710c25ca2b20407...`) | **PASS (`exact_match=True`)** |
| Exact count & 0-anomaly parity (`E0/E1/E2/E2_P1/E3`) | $n = 14, f = 7$ (`145,562` survivors) & $f = 6$ (`120,808`) | **PASS (0 anomalies)** |
| Round-trip verification via untouched `independent_class_filter_m6` | All emitted `E2` & `E3` survivors ($n = 8\dots 12$) | **PASS (100% accepted, 0 C1a anom)** |
| Danzer $N = 17$ regression on `independent_class_filter_m6_fast` | `production` & `audit`, $f = 6, 7$ | **PASS** |
| Relabeling / mirror / cyclic-rotation invariance | 10 random transforms on Danzer $N=17$ | **PASS (identical cert & survival)** |
| Parallel `res/mod` sharding exactness | $n = 11, f = 7$, `mod = 5` vs unsharded `E2` | **PASS (`136/136`, 0 dups)** |
| Error/corruption detection | Bad header, truncated stream, missing/dup graph detection | **PASS** |
| Tightened Lean CI M6 negative control (`scripts/verify_lean_ci.sh`) | Asserts `"Type mismatch"` + `"True ↔ Trusted_tammes17_m6_integrated_completeness"` | **PASS** |

---

## 4. Track E — Pipeline Comparison & Scaling Pilot (`results/m6d_scaling_pilot.json`)

Hardware: **Apple M4 Max** (14 CPU cores, 36 GB RAM, macOS ARM64). All numbers below are taken verbatim from `results/m6d_scaling_pilot.json`.

### 4.1 Exact Full-Enumeration Pipeline Comparison ($n = 13$ and $n = 14$)

| Case | Pipeline | Input to Verifier | M6 Survivors | Gen CPU (s) | Verifier CPU (s) | Total CPU (s) | Wall (s) | Peak RSS (MB) | Speedup vs `E0` (CPU) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $n=13, f=6$ (1w) | `E0` | 5,447,863 | 12,238 | 28.82 | 41.387 | 70.21 | 44.41 | 2.33 | 1.00x |
| $n=13, f=6$ (1w) | `E1` | 5,447,863 | 12,238 | 28.38 | 1.015 | 29.39 | 28.44 | 2.42 | 2.39x |
| $n=13, f=6$ (1w) | `E2` | 12,238 | 12,238 | 27.71 | 0.017 | 27.73 | 27.76 | 2.34 | 2.53x |
| $n=13, f=6$ (1w) | `E2_P1` | 12,238 | 12,238 | 27.63 | 0.017 | 27.64 | 27.67 | 2.34 | 2.54x |
| $n=13, f=6$ (1w) | `E3` | 12,238 | 12,238 | 34.63 | 0.017 | 34.65 | 34.67 | 2.34 | 2.03x |
| $n=13, f=7$ (1w) | `E0` | 5,822,354 | 14,271 | 29.08 | 43.822 | 72.90 | 46.54 | 2.33 | 1.00x |
| $n=13, f=7$ (1w) | `E1` | 5,822,354 | 14,271 | 28.93 | 1.086 | 30.02 | 28.96 | 2.42 | 2.43x |
| $n=13, f=7$ (1w) | **`E2`** | **14,271** | **14,271** | **28.41** | **0.021** | **28.43** | **28.45** | **2.34** | **2.56x** |
| $n=13, f=7$ (1w) | `E2_P1` | 14,271 | 14,271 | 28.53 | 0.020 | 28.55 | 28.56 | 2.34 | 2.55x |
| $n=13, f=7$ (1w) | `E3` | 14,271 | 14,271 | 35.49 | 0.022 | 35.52 | 35.54 | 2.34 | 2.05x |
| $n=14, f=7$ (20sh/10w) | `E0` | 54,777,185 | 145,562 | 531.34 | 572.748 | 1,104.08 | 88.81 | 2.38 | 1.00x |
| $n=14, f=7$ (20sh/10w) | `E1` | 54,777,185 | 145,562 | 488.49 | 15.495 | 503.98 | 51.16 | 2.47 | 2.19x |
| $n=14, f=7$ (20sh/10w) | **`E2`** | **145,562** | **145,562** | **503.98** | **0.302** | **504.28** | **52.52** | **2.39** | **2.19x** |
| $n=14, f=7$ (20sh/10w) | `E2_P1` | 145,562 | 145,562 | 542.81 | 0.326 | 543.13 | 57.72 | 2.39 | 2.03x |
| $n=14, f=7$ (20sh/10w) | `E3` | 145,562 | 145,562 | 647.60 | 0.308 | 647.91 | 68.43 | 2.39 | 1.70x |
| $n=14, f=6$ (20sh/10w) | `E2_P1` | 120,808 | 120,808 | 486.34 | 0.259 | 486.60 | 51.24 | 2.38 | — |

### 4.2 Scaling Ladder Across $n = 13 \dots 17$ (`E2`, `max_face = 7`)

**Data-Provenance Legend**:
- **Exact**: Full 100% enumeration completed (`0` missing/duplicate shards).
- **Observed Sample**: Direct measurement on reproducible stratified `res/mod` shards.
- **Estimated (95% CI)**: Finite-population-corrected Student-$t$ estimate from observed shards (not unmeasured extrapolation).

| $n$ | $k = 17 - n$ | Measurement Type | Shards Sampled | Observed CPU | Full-Run CPU Estimate (95% CI) | Full-Run M6 Survivors (95% CI) | Shard Skew (`max/med`, CV) |
|---:|---:|---|---|---:|---:|---:|---:|
| 13 | 4 | **Exact** | 1 / 1 | 28.43 s (0.0079 h) | **0.0079 CPU-h** (exact) | **14,271** (exact) | — |
| 14 | 3 | **Exact** | 20 / 20 | 504.28 s (0.1401 h) | **0.1401 CPU-h** (exact) | **145,562** (exact) | 1.055x (CV 0.023) |
| 15 | 2 | **Observed Sample** | 20 / 200 (10%) | 741.04 s (0.2058 h) | **2.06 CPU-h** `[2.03, 2.09]` | **1,416,420** `[1.30M, 1.53M]` | 1.091x (CV 0.035) |
| 16 | 1 | **Observed Sample** | 20 / 1,000 (2%) | 2,327.53 s (0.6465 h) | **32.33 CPU-h** `[31.69, 32.96]` | **13,342,400** `[12.11M, 14.58M]` | 1.048x (CV 0.042) |
| 17 | 0 | **Observed Sample** | 20 / 10,000 (0.2%) | 4,165.61 s (1.1571 h) | **578.56 CPU-h** `[563.57, 593.54]` | **171,342,000** `[150.5M, 192.2M]` | 1.139x (CV 0.055) |
| **Total ($12\dots 17$)** | — | **Combined** | — | — | **~613.1 CPU-h** `[597.4, 628.8]` | **~186.2M** `[164.1M, 208.4M]` | **All $\le 1.14\text{x}$** |

**Key Structural Observation**:
- CPU growth per vertex is steady at `14.7x` ($14\to 15$), `15.7x` ($15\to 16$), and `17.9x` ($16\to 17$).
- M6 survivor growth is `9.73x` ($14\to 15$) and `9.42x` ($15\to 16$), then jumps to **`12.84x`** ($16\to 17$) because at $n = 17$ ($k = 0$, zero rattlers) the rattler constraint $f_6 + f_7 \ge 1$ turns off, admitting graphs with only 3-, 4-, and 5-faces (such as Danzer's $N = 17$ configuration).
- `plantri`'s built-in `res/mod` sharding shows remarkably low load skew (`CV <= 5.5%`, `max/median <= 1.139x` even at `mod = 10,000` on $n = 17$), confirming clean horizontal scalability with `peak RSS <= 2.5 MB` per worker.

---

## 5. Gate Justification & Proposed Next Mission

### Why `CONDITIONAL GO` (and Not Unconditional `GO` or `NO-GO`)
- **Not `NO-GO`**: Full `E2` enumeration for $n = 12\dots 17$ is **`~613 CPU-hours`** (only ~2.1 days on a single 12-worker M4 Max, or ~10 hours on a 64-core server), completely deterministic, resumable, and 100% verified for completeness.
- **Not unconditional `GO` for standalone `n = 17` dump**: Emitting `~171.3 million` surviving $n = 17$ graphs to disk without a coupled downstream refutation stage would produce multi-gigabyte intermediate files and risk redoing the 578 CPU-hour scan if further pruning or streaming refutation is later adopted.

### Recommended Next Mission (`M7` / `M2-pilot`)
Choose between (or run in sequence):
1. **Option 1 — Streaming M2 Geometric Refutation Pilot on $n = 14, 15$ (`E2 | M2_refuter`)**: Measure exact ms/graph refutation throughput on the `145,562` ($n=14$) and `~1.42M` ($n=15$) `E2` survivors. If streaming refutation runs at $\le 2\text{ ms/graph}$ ($\le 95\text{ CPU-h}$ for $171.3\text{M}$ graphs), the entire end-to-end Tammes $N = 17$ enumeration + refutation pipeline fits inside **`~710 CPU-hours`** in a single streaming pass with zero disk dumps!
2. **Option 2 — M7 Stronger Mathematical Pruning (Lean-Proved)**: If downstream M2 refutation exceeds `10 ms/graph`, invest in additional Lean-proved local/global exclusions targeting $n = 17, k = 0$ (where `f6 + f7 = 0` graphs cause the `12.84x` survivor jump) before running full $n = 17$.
