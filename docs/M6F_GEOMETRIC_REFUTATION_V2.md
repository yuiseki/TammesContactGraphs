# M6f Track C & D — Rigorous Geometric Refutation v2 (`M2-v2`) Benchmark, Independent Holdout, and Gate Verdict

**Mission**: `tammes-17-M6f` (Rigorous Geometric Refutation and Polygon Constraint Strengthening)  
**Data Source**: `results/m6f_geometric_pilot.json`  
**Total Additional Pilot Compute**: **`1.8508 CPU-hours`** (`6,662.82 CPU-s`, wall `773.6 s` on 10 cores; strictly within the `10.0 CPU-h` budget cap).  
**Production Enumeration Status**: **NOT started** (pilot and holdout evaluation only).

---

## 1. Track C — Certificate-First Explicit Split Trees (`m2-v2.0`)

In `M2-v1`, Stage 3 (`S3_bnb_3d_ia`) emitted only seed vertices and node counts, requiring the verifier to re-execute heuristic branch-and-bound search. In `M2-v2` (`scripts/m2_geometric_refuter_v2.c`), every Stage 3 certified refutation emits an **explicit nested JSON split tree** (`"ver":"m2-v2.0"`, `"tree":{...}`):

- `{"t":"L"}`: Leaf contradiction (verified directly by 128-bit MPFR angle propagation or rigid 3D propagation).
- `{"t":"U","m":mid,"l":...,"r":...}`: Exact edge-cosine split $[u_{\text{lo}}, \text{mid}] \cup [\text{mid}, u_{\text{hi}}]$.
- `{"t":"A","v":vi,"m":mid,"l":...,"r":...}`: Exact angle-variable split on corner variable `vi`.
- `{"t":"R","w":w,"a":a,"b":b,"l":...,"r":...}`: Exact two-neighbor circle intersection (`P3`) branching on both signs (`+1` and `-1`).
- `{"t":"H","f":fid,"p":pos,"c":...}`: Explicit hinge placement on face `fid` at corner `pos`.

`scripts/verify_m2_strict_mpfr.c` verifies these trees with **zero search** in 128-bit MPFR, cutting Stage 3 tree verification latency by **~5×** compared to legacy `M2-v1` replay (`~8.5 ms/cert` vs `~44.7 ms/cert` on `n=13` S3 trees).

---

## 2. Track D — Paired Benchmark (`M2-v1` vs `M2-v2 pf=0` vs `M2-v2 pf=63`) & Independent `n=17` Holdout

All variants within each stratum were executed on **100% identical cached E2 survivor streams** (`plantri_m6 -p -f7 | independent_class_filter_m6_fast --mode production`), with `conservation_ok = true` and `error = 0` on every single run.

### 2.1 Cross-Strata Paired Comparison (Dev Strata + Independent Disjoint Holdout)

| Stratum | Scope / Shards | Input Graphs | `M2-v1` Cert. Rate | `M2-v2 pf=0` (Sound) | **`M2-v2 pf=63` (ALL)** | `S3_capped` (`v1 -> v2`) | Reduction Factor | `M2-v2` CPU (s) | Strict MPFR+GMP Verify (`pf=63`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| `n13_full` | Exact full (`1/1`) | `14,271` | `80.33%` | `80.07%` | **`93.46%`** | `2,807 -> 934` | `3.01×` | `1.08 s` | `269/269 PASS` (`0.239 ms/cert`) |
| `n14_full` | Exact full (`20/20`) | `145,562` | `81.05%` | `80.83%` | **`92.76%`** | `27,587 -> 10,532` | `2.62×` | `14.58 s` | `319/319 PASS` (`2.584 ms/cert`) |
| `n15_sample` | Dev (`10/200`) | `73,686` | `80.13%` | `79.93%` | **`93.66%`** | `14,643 -> 4,674` | `3.13×` | `7.21 s` | `162/162 PASS` (`2.163 ms/cert`) |
| `n16_sample` | Dev (`10/1000`) | `134,900` | `83.83%` | `83.73%` | **`95.30%`** | `21,819 -> 6,339` | `3.44×` | `12.20 s` | `152/152 PASS` (`5.197 ms/cert`) |
| `n17_dev_sample` | Dev (`0,1000..9000/10000`) | `192,610` | `83.34%` | `83.23%` | **`97.05%`** | `32,080 -> 5,680` | **`5.65×`** | `16.31 s` | `395/395 PASS` (`1.745 ms/cert`) |
| **`n17_holdout_sample`** | **Disjoint unseen (`500,1500..9500/10000`)** | **`150,074`** | **`83.92%`** | **`83.82%`** | **`97.18%`** | **`24,131 -> 4,227`** | **`5.71×`** | **`12.67 s`** | **`313/313 PASS` (`3.467 ms/cert`)** |

- **Total Strict 128-Bit MPFR + Exact GMP Cross-Verification**:
  - `M2-v2 (pf=63)` across all 6 strata (incl. holdout): **`1,610 / 1,610 PASS (100.00%, 0 failures)`**.
  - Legacy `M2-v1` (`n=12` + M6e checkpoints): **`2,018 / 2,018 PASS (100.00%, 0 failures)`**.
  - Combined strict independent audit: **`3,628 / 3,628 PASS (100.00%, 0 failures)`**.
- **Zero Overfitting Confirmed**: The completely unseen `n=17` holdout (`97.18%`, `5.71×` reduction in uncertified survivors) matches and slightly exceeds the `n=17` dev sample (`97.05%`, `5.65×` reduction).

### 2.2 Complete Outcome Partition (`M2-v2 pf=63`)

| Stratum | Input | `certified_refutation` | `uncertified_numerical_rejection` | `unresolved` | `feasible_candidate` | `error` | `f<=6` Cert. Rate | `f==7` Cert. Rate |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `n13_full` | `14,271` | `13,337` (`93.46%`) | `590` (`4.13%`) | `227` (`1.59%`) | `117` (`0.82%`) | `0` | `93.27%` | `94.54%` |
| `n14_full` | `145,562` | `135,030` (`92.76%`) | `4,727` (`3.25%`) | `3,937` (`2.70%`) | `1,868` (`1.28%`) | `0` | `92.44%` | `94.36%` |
| `n15_sample` | `73,686` | `69,012` (`93.66%`) | `2,534` (`3.44%`) | `1,620` (`2.20%`) | `520` (`0.71%`) | `0` | `93.45%` | `94.56%` |
| `n16_sample` | `134,900` | `128,561` (`95.30%`) | `5,094` (`3.78%`) | `1,164` (`0.86%`) | `81` (`0.06%`) | `0` | `95.05%` | `96.10%` |
| `n17_dev_sample` | `192,610` | `186,930` (`97.05%`) | `5,567` (`2.89%`) | `113` (`0.06%`) | `0` (`0.00%`) | `0` | `97.18%` | `96.46%` |
| `n17_holdout_sample` | `150,074` | `145,847` (`97.18%`) | `4,154` (`2.77%`) | `72` (`0.05%`) | `1` (`0.00%`) | `0` | `97.35%` | `96.35%` |

*Note*: `uncertified_numerical_rejection` is strictly diagnostic (Stage 4 numerical screening) and is **never** counted as a certified refutation. In `n17_holdout_sample`, `1` graph was classified `feasible_candidate` by Stage 4 (within `1e-4` numerical tolerance); this demonstrates why `n=17` requires Track E tie/near-tie resolution (`u <= u_D` exact interval Newton/Krawczyk check) rather than assuming Danzer is the only numerically near-feasible graph.

---

## 3. Full-Space End-to-End Projections (`n=13..17` Combined, M6d E2 Baseline `186.26M` Survivors)

Dev sample and independent holdout projections are reported **separately** (never conflated):

| Metric | M6e Baseline (`M2-v1`) | `M2-v2 (pf=63)` — Dev Sample Basis | `M2-v2 (pf=63)` — Independent Holdout Basis |
|---|---:|---:|---:|
| Estimated Total E2 Survivors (`n=13..17`) | `186,260,653` | `186,260,653` | `186,260,653` |
| Estimated Certified Refutations | `154,539,864` (`82.97%`) | `180,479,507` (`96.90%`) | `180,706,364` (`97.02%`) |
| **Estimated Uncertified Remaining (`S3_capped`)** | **`31,720,789` (`17.03%`)** | **`5,781,146` (`3.10%`)** | **`5,554,289` (`2.98%`)** |
| Component 1: E2 Enumeration CPU | `613.09 CPU-h` | `613.09 CPU-h` | `613.09 CPU-h` |
| Component 2: M2 Refutation CPU | `13.48 CPU-h` | **`4.39 CPU-h`** | **`4.39 CPU-h`** |
| Component 4: Independent Strict 128-Bit MPFR+GMP Verify CPU | `~1,817 CPU-h` (Python) | **`99.87 CPU-h`** | **`179.63 CPU-h`** |
| Component 6: Certificate Storage (zstd est.) | `~27.6 GB` | `~35.03 GB` | `~35.71 GB` |

*Per-shard 95% CIs on `n=17` alone*:
- Dev sample (`10/10000` shards): total E2 input `192.61M` (`[156.59M, 228.63M]`), uncertified `S3_capped` `5.68M` (`[4.26M, 7.10M]`), M2-v2 CPU `4.53 CPU-h` (`[3.69, 5.37]`).
- Independent holdout (`10/10000` shards): total E2 input `150.07M` (`[131.77M, 168.38M]`), uncertified `S3_capped` `4.23M` (`[3.75M, 4.70M]`), M2-v2 CPU `3.52 CPU-h` (`[3.11, 3.93]`).

---

## 4. M6f Gate Verdict

- **Track A (Soundness Gate)**: **PASS** — All 5 `M2-v1` defects (`A1-1`..`A1-5`) are eliminated; `3,628 / 3,628` (`100.00%`) certificates pass independent 128-bit MPFR + exact GMP rational verification with zero search; Danzer $N=17$ passes 7/7 positive controls; 5-gon lemmas `P2a`/`P2b` are proved in 128-bit MPFR.
- **Track B/C/D (Strengthening & Holdout Generalization)**: **STRONG PASS ON SOUNDNESS & EFFICIENCY, BELOW 99.5% TARGET** — Certified refutation rate jumped from `83.34% -> 97.05%` (dev) and `83.92% -> 97.18%` (independent holdout), cutting uncertified survivors by **~5.6×** (`~31.7M -> ~5.55M–5.78M`) while cutting M2 CPU by **3×** (`13.48 -> 4.39 CPU-h`) and bringing full-space independent 128-bit MPFR+GMP verification down to `~100–180 CPU-h`.
- **Overall M6f Decision**: **CONDITIONAL GO (Proceed to M7 Residual Solver & 6/7-Gon Strengthening; Do NOT Start Full N=17 Production Enumeration Yet)**.
  - Remaining `~3%` (`~5.55M–5.78M` graphs) is still too large to leave unresolved before launching a `613 CPU-h` production enumeration, but is now small enough that a targeted M7 pass (6-gon adjacent-pair/area bounds, deeper Stage 3 B&B with higher node cap exclusively on the 3% tail, and exact Krawczyk/interval-Newton certification for near-feasible candidates) can plausibly push certified refutation above `99.5%`.
