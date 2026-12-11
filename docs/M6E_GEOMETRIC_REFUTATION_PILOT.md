# M6e Geometric Refutation Pilot (`tammes-17-M6e`)

## 1. Track A — Audit of Existing M2 Status

Before writing any new code, we audited `TammesContactGraphs` (`scripts/`, `TammesContactGraphs/`, `docs/`, `vendor_upstream/`, `build/`) and the read-only governance specification in `LeanYuisekinLeftToSolve` (`problems/tammes-17/missions/M2-contact-graphs-17.md` and `reviews/M2-contact-graphs-17.md`).

- **Existing M2 code in `TammesContactGraphs`**: None. `vendor_upstream/` contains only `plantri/` (no `tfilter`, `tdeep`, or geometric refutation binaries).
- **Governance status**: `M2-contact-graphs-17.md` remains `DRAFT` (`REVISE` verdict), with no frozen trusted geometric-refutation Lean statements yet.
- **Local toolchain**: `Apple clang 21.0.0` (ARM64) and Python `3.9.6` (stdlib only; no `numpy`/`scipy`).
- **Implication**: M6e implements a standalone, zero-dependency C streaming geometric refutation cascade (`scripts/m2_geometric_refuter.c`) paired with an independent pure-Python outward-rounded interval-arithmetic certificate verifier (`scripts/verify_m2_certificates.py`) and regression suite (`tests/test_m6e_geometric_pilot.py`).

## 2. Track B & C — Streaming `E2 -> Independent Verifier -> M2` Architecture

The production streaming pipeline pipes candidates in memory with zero intermediate disk dumps of all input graphs:

```text
build/plantri_m6 -p -f7 N [res/mod]
  | build/independent_class_filter_m6_fast --mode production --emit-survivors -
  | build/m2_geometric_refuter [options]
```

### Soundness Boundary and Conservation Discipline

Every input graph is classified into exactly one of 5 disjoint outcome buckets, verified by an explicit conservation invariant (`total_input == total_accounted`):

1. **`certified_refutation`** — Mathematically sound refutation using outward-rounded IEEE-754 interval arithmetic (`ULP_PAD = 8 * DBL_EPSILON`, `MIN_PAD = 1e-300`) over M3/M5/M6 Lean-proved inner-product bounds:
   - `max_face <= 6` ($f_7 = 0$): $u \in [0.599999999999,\, 0.628094415072]$ (enclosing $(3/5, u_D]$ from `Attainment.lean` and `Root.lean`).
   - `max_face == 7` ($f_7 \ge 1$): $u \in [0.623489801857,\, 0.628094415072]$ (enclosing $(\cos(2\pi/7), u_D]$ from M6 Theorem B1 `tammes17_interval_split_two_pi_div_seven`).
2. **`uncertified_numerical_rejection`** — Stage 4 projected-gradient optimization on $S^2 \times [u_{\text{lo}}, u_{\text{hi}}]$ failed to find a low-residual embedding ($E > 10^{-3}$). **Never counted as a certified refutation.**
3. **`unresolved`** — Hit Stage 3 B&B node/time cap (when Stage 4 is disabled) or yielded borderline Stage 4 residual ($E \le 10^{-3}$ without meeting the feasible threshold). **Never counted as a certified refutation.**
4. **`feasible_candidate`** — Stage 4 found an approximate spherical embedding with max edge error $< 10^{-4}$ and max non-edge violation $< 10^{-4}$.
5. **`error`** — Parse or combinatorial-map invariant anomaly (hard-stop condition; observed `0` across all runs).

### Multi-Stage Refutation Cascade

- **Stage 1 (`S1_angle_lp`)**: Linear angle feasibility system using strictly M5/M6-proved constraints (3-gon $= \alpha$, 4-gon opposite angles equal with $\theta \in [\alpha, 2\alpha]$ and $\theta_1 + \theta_2 \in [3\alpha, 2\theta_{\text{sq}}(u_{\text{lo}})]$, 5/6/7-gon $\theta \in [\alpha, \pi]$ with Girard excess $\sum \theta \ge (L-2)\pi$, and vertex sum $= 2\pi$). When Phase-I simplex detects infeasibility, a non-negative Farkas dual $y \ge 0$ is extracted and certified via Neumaier–Shcherbina outward-rounded interval arithmetic ($\underline{(y^T A)[l, u]} > \overline{y^T b} + 10^{-12}$).
- **Stage 2 (`S2_interval_prop`)**: Exact nonlinear spherical rhombus coupling $(1+c_1)(1+c_2) = 4u^2$ (M6 Theorem A3(a)) combined with vertex-sum $= 2\pi$ and Girard propagation across $2^3 = 8$ subintervals of $u$. Certified only if every subinterval hits an empty-interval contradiction.
- **Stage 3 (`S3_3d_ia_bnb`)**: Outward-rounded 3D interval coordinate propagation seeded on the edge maximizing rigid propagation (R1 oriented triangle placement along $p_b \times p_a$, R2 rhombus reflection across $\operatorname{span}(p_a, p_c)$, narrow-hinge placement when angle width $\le 0.15\text{ rad}$, and pairwise edge/non-edge inner-product checks), with bounded branch-and-bound (`--max-bnb-nodes 128`, `--max-graph-ms 20.0`).
- **Stage 4 (`S4_numopt_screen`, strictly uncertified)**: Warm-started projected-gradient descent on $S^2 \times [u_{\text{lo}}, u_{\text{hi}}]$ initialized from the deepest surviving Stage 3 interval midpoint, used solely to separate genuinely realizable candidates (such as Danzer $N=17$) from likely-infeasible capped graphs.

## 3. Verification & Control Results

- **Regression suite (`tests/test_m6e_geometric_pilot.py`)**: `5/5` tests PASS (Danzer $N=17$ positive control across canonical + 5 random relabelings + mirror reflection; streaming `E2 | M2` on $n=11$ with 100% independent cert verification; cap discipline `--max-bnb-nodes 1 --no-s4`; tampered-certificate rejection; corrupt-stream rejection).
- **Danzer $N=17$ positive control (`results/m6e_geometric_pilot.json`)**: `7/7` copies (`canonical + 5 relabelings + mirror`) yielded `certified_refutation = 0`, `feasible_candidate = 7` ($u_{\text{est}} \approx 0.6280944148$, matching $u_D$), `error = 0`, `conservation_ok = true`, peak RSS `1.875 MB`.
- **Independent certificate verification (`scripts/verify_m2_certificates.py`)**: Across all 5 benchmark strata (`n=13..17`), **`852 / 852` (`100.0%`)** sampled certificates passed independent pure-Python outward-rounded IA verification (`0` failures) across all 4 certified stages (`S1_angle_lp`, `S2_interval_prop`, `S3_rigid_3d_ia`, `S3_bnb_3d_ia`).

## 4. Track D — Stratified Benchmark Measurements

All runs executed on Apple M4 Max (14 cores, macOS ARM64) with 10 parallel workers. Total pilot compute was **`1.2075 CPU-hours`** (`4,346.83 CPU-s`), strictly within the `10.0 CPU-hour` cap. Every stratum satisfied `conservation_ok = true` and `error = 0`.

### Summary by Stratum (Exact vs. Observed Shard Samples)

| Stratum | Type | Shards | Observed Inputs | Certified Refutation | S1 LP | S2 Prop | S3 Rigid | S3 B&B | S3 Capped (Uncertified) | Stage 4 Feasible | E2 CPU (s) | M2 CPU (s) | M2 / E2 | Peak RSS (MB) | Cert Verify Pass |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `n=13, k=4` | Exact full | 1 / 1 | 14,271 | 11,464 (80.33%) | 77.72% | 1.63% | 0.22% | 0.77% | 2,807 (19.67%) | 130 (0.91%) | 28.53 | 1.42 | 4.99% | 2.55 | 200 / 200 |
| `n=14, k=3` | Exact full | 20 / 20 | 145,562 | 117,975 (81.05%) | 78.43% | 1.76% | 0.23% | 0.64% | 27,587 (18.95%) | 2,123 (1.46%) | 479.33 | 16.84 | 3.51% | 2.61 | 200 / 200 |
| `n=15, k=2` | 5% sample | 10 / 200 | 73,686 | 59,043 (80.13%) | 76.86% | 2.35% | 0.27% | 0.65% | 14,643 (19.87%) | 592 (0.80%) | 378.29 | 9.06 | 2.40% | 2.67 | 139 / 139 |
| `n=16, k=1` | 1% sample | 10 / 1,000 | 134,900 | 113,081 (83.83%) | 81.20% | 2.02% | 0.16% | 0.45% | 21,819 (16.17%) | 103 (0.08%) | 1,195.83 | 15.26 | 1.28% | 2.86 | 134 / 134 |
| `n=17, k=0` | 0.1% sample | 10 / 10,000 | 192,610 | 160,530 (83.34%) | 79.81% | 2.97% | 0.14% | 0.42% | 32,080 (16.66%) | 0 (0.00%) | 2,072.85 | 25.88 | 1.25% | 2.92 | 179 / 179 |

*Notes*: For `n=17, k=0`, Stage 4 classified the `32,080` S3-capped graphs into `31,945` (`16.59%` of total) `uncertified_numerical_rejection`, `135` (`0.07%`) `unresolved`, and `0` `feasible_candidate`. None of those `32,080` graphs are counted as certified refutations.

### Per-Graph Latency Distribution (`m2_geometric_refuter`, ms/graph)

| Stratum | Mean | Median | p90 | p95 | p99 | Max | Python Cert Verify Mean (ms/cert) | Mean Cert Size (bytes) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `n=13, k=4` | 0.099 | 0.024 | 0.431 | 0.507 | 0.647 | 2.146 | 0.870 | 453.0 |
| `n=14, k=3` | 0.117 | 0.030 | 0.466 | 0.603 | 0.842 | 10.709 | 10.638 | 463.1 |
| `n=15, k=2` | 0.123 | 0.033 | 0.458 | 0.634 | 0.809 | 10.330 | 4.513 | 484.8 |
| `n=16, k=1` | 0.112 | 0.038 | 0.322 | 0.653 | 0.855 | 3.956 | 3.988 | 537.4 |
| `n=17, k=0` | 0.137 | 0.043 | 0.416 | 0.758 | 1.061 | 12.548 | 2.373 | 556.0 |

### Structural Stratification & Bottleneck Diagnosis (`n=17, k=0` observed sample, `192,610` graphs)

1. **`max_face == 7` vs. `max_face <= 6` (M6 Theorem B1 effect)**:
   - `max_face == 7` ($33,658$ graphs): **`88.21%` certified** (`29,689`), mean **`0.103 ms/graph`**, `11.79%` capped (`3,969`).
   - `max_face <= 6` ($158,952$ graphs): **`82.31%` certified** (`130,841`), mean **`0.145 ms/graph`**, `17.69%` capped (`28,111`).
   - The tighter M6 Theorem B1 interval $[\cos(2\pi/7), u_D]$ directly yields a +5.9 percentage point higher certified refutation rate and 29% lower per-graph cost.
2. **`triquad_only` ($f_5+f_6+f_7 = 0$) vs. `has_567_gon`**:
   - `triquad_only` ($19$ graphs in the $n=17$ sample): **`19 / 19` (`100.0%`) certified at Stage 1**, mean `0.028 ms/graph`, `0` capped.
   - `has_567_gon` ($192,591$ graphs): **`83.34%` certified**, `32,080` capped. **100% of all S3-capped graphs across all strata contain at least one 5-, 6-, or 7-gon.**

### Stage 3 B&B Node-Cap Sensitivity Ablation (Exact Full `n=13`, `14,271` Graphs)

| `--max-bnb-nodes` | Certified Refutation | Certified Rate | S3 B&B Certified | S3 Capped | S3 Capped Rate | M2 CPU (s) | Mean (ms/graph) | p99 (ms/graph) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 11,377 | 79.72% | 35 | 2,894 | 20.28% | 0.97 | 0.067 | 0.293 |
| 128 | 11,464 | 80.33% | 110 | 2,807 | 19.67% | 1.42 | 0.099 | 0.641 |
| 512 | 11,601 | 81.29% | 245 | 2,670 | 18.71% | 2.56 | 0.179 | 1.885 |
| 2,048 | 11,750 | 82.33% | 394 | 2,521 | 17.67% | 4.56 | 0.322 | 5.779 |

Increasing the Stage 3 B&B node cap **64×** (32 to 2,048) increases M2 CPU **4.7×** (`0.97s -> 4.56s`) while reducing the capped rate by only **2.61 percentage points** (`20.28% -> 17.67%`). This confirms a clear diminishing-returns plateau for naive hinge bisection on unconstrained 5/6/7-gons: closing the remaining `~16.6%` certification gap requires stronger mathematical constraints on 5/6/7-gons in Stages 1–3 rather than merely raising the B&B node cap.
