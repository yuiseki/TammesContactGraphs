# M6e End-to-End Feasibility Assessment (`tammes-17-M6e`)

## 1. Executive Verdict — M6e Gate: `CONDITIONAL GO`

- **Verdict**: **`CONDITIONAL GO`** — Do **not** launch a full $N=17$ production proof run yet, and do **not** abandon the E2+M2 streaming architecture (`NO-GO` is rejected).
- **What is proven feasible today**:
  - The streaming `E2 -> Independent Verifier -> M2` architecture operates at `< 3 MB` peak RSS with zero disk dumping of input graphs, `100%` conservation across all `561,029` tested graphs, `0` false refutations on Danzer $N=17$ (`7/7` copies preserved and identified as feasible), and `852/852` (`100%`) independent certificate verification pass rate.
  - Across the entire M6d E2 survivor space (`~186.26M` graphs for $n=13\dots 17$), the current M2 refutation pass itself requires only **`~7.01 CPU-hours`** (`1.14%` of E2's `~613.09 CPU-hours`) and certifies **`83.35%`** (`~155.25M` graphs) on the first pass.
- **What blocks an immediate `GO` for full $N=17$ production**:
  - **`16.65%` (`~31.01M` graphs across $n=13\dots 17$, `~28.54M` at $n=17$)** survive the current S1+S2+S3(128-node) certified cascade and hit the Stage 3 B&B node cap.
  - Although uncertified Stage 4 numerical screening rejects `99.58%` of those capped $n=17$ graphs (`31,945 / 32,080`, `0` feasible candidates), **uncertified numerical rejections cannot be counted as certified proofs**.
  - The $n=13$ B&B ablation proves that scaling naive hinge B&B 64× (`32 -> 2048` nodes) only reduces the capped fraction by `2.61` percentage points (`20.28% -> 17.67%`). Closing the remaining `~16.6%` gap requires stronger 5/6/7-gon geometric constraints in Stages 1–3 (`M6f / M2-v2`) before launching the full 613-CPU-hour enumeration.

## 2. Track E — 6-Component End-to-End Compute & Storage Decomposition ($n=13\dots 17$)

All estimates below combine the M6d E2 (`max_face <= 7`) survivor baseline (`results/m6d_scaling_pilot.json`) with the M6e observed per-graph M2 timings, certified refutation rates, certificate byte sizes, and independent Python verification timings (`results/m6e_geometric_pilot.json`). Estimates for $n=13, 14$ use exact full-set E2+M2 measurements; $n=15, 16, 17$ are statistically extrapolated from reproducible `res/mod` shard samples (`5%`, `1%`, and `0.1%`, respectively).

### Per-$n$ Breakdown

| $n$ ($k=17-n$) | Data Basis | E2 Survivors | C1: E2 Enum (CPU-h) | C2: M2 Refute (CPU-h) | Certified (Current M2) | Uncertified S3-Capped | C3: Cert Gen (CPU-h) | C4a: Py Verify (CPU-h) | C4b: C Verify Est. (CPU-h) | C6: Cert Disk Raw (GB) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 ($k=4$) | Exact full | 14,271 | 0.01 | 0.00 | 11,464 | 2,807 | 0.00 | 0.00 | 0.00 | 0.01 |
| 14 ($k=3$) | Exact full | 145,562 | 0.14 | 0.00 | 117,975 | 27,587 | 0.00 | 0.35 | 0.02 | 0.05 |
| 15 ($k=2$) | 5% sample est. | 1,416,420 | 2.06 | 0.05 | 1,134,946 | 281,474 | 0.00 | 1.42 | 0.09 | 0.55 |
| 16 ($k=1$) | 1% sample est. | 13,342,400 | 32.33 | 0.42 | 11,184,374 | 2,158,027 | 0.05 | 12.39 | 0.83 | 6.01 |
| 17 ($k=0$) | 0.1% sample est. | 171,342,000 | 578.56 | 6.54 | 142,804,305 | 28,537,696 | 0.78 | 94.12 | 6.27 | 79.39 |
| **Total ($n=13\dots 17$)** | **Combined** | **186,260,653** | **613.09** | **7.01** | **155,253,063 (83.35%)** | **31,007,590 (16.65%)** | **0.83** | **108.29** | **7.22** | **86.02** |

*Notes*:
- `n=17` M6e 10-shard sample independently estimated `192.6M` survivors (`95% CI [156.6M, 228.6M]`) and `575.79 CPU-h` E2 (`95% CI [557.96, 593.63]`), fully consistent with M6d's `171.3M` (`95% CI [150.5M, 192.2M]`) and `578.56 CPU-h`.
- `C4b` (compiled C independent verifier) applies a conservative `15×` speedup over the pure-Python `math.ulp` verifier (`C4a`), reflecting standard C-vs-Python ratio for identical IEEE-754 interval loops.
- `C6` compressed storage with `zstd` is estimated at `~21.5 GB` (`~25%` of the `86.02 GB` raw JSONL size), and can be further reduced to `< 10 GB` using compact binary certificate encoding or streaming shard-level verification.

### Component 5 — Uncertified / S3-Capped Residual Sensitivity (`~31.01M` Graphs)

Because uncertified Stage 4 numerical rejections (`~16.59%` at $n=17$) and unresolved graphs (`~0.07%`) must still receive certified refutations in a complete proof, Component 5 dominates the remaining risk:

| Secondary Certified Solver Speed on Remaining `~31.01M` Capped Graphs | Additional CPU-hours (C5) | Total End-to-End CPU-hours (with C Verifier) |
| --- | ---: | ---: |
| `1 ms / graph` (e.g., upgraded S1/S2 5/6/7-gon cuts) | **8.61 CPU-h** | **~636.8 CPU-h** |
| `10 ms / graph` (e.g., tightened S3 interval contraction) | **86.13 CPU-h** | **~714.3 CPU-h** |
| `100 ms / graph` (e.g., heavy LP/SDP/deep B&B per graph) | **861.32 CPU-h** | **~1,489.5 CPU-h** |

Even in the `10 ms/graph` scenario, the entire Tammes $N=17$ global optimality proof (`E2 + M2 + Cert Gen + C Independent Verify + C5`) fits inside **`~714 CPU-hours`** — roughly **3 days wall-clock on a single 10-core Apple M4 Max** (or `< 8 hours` on a 96-core cloud/cluster node).

## 3. Recommended Next Mission (`tammes-17-M6f` — Closing the 16.6% 5/6/7-gon Certification Gap)

Every single S3-capped graph across `n=13..17` contains at least one 5-, 6-, or 7-gon face (`triquad_only` achieved `100%` Stage 1 certified refutation at $n=17$). The highest-leverage next step before any full $N=17$ enumeration is a focused `M6f` (M2-v2) sprint targeting **`>= 99.5%` certified refutation** (`< 1M` graphs remaining):

1. **Stronger Sound 5/6/7-gon Angle & Diagonal Cuts in Stage 1 / Stage 2**:
   - Incorporate proved spherical-polygon upper bounds on non-adjacent diagonals and corner angles of 5-, 6-, and 7-gons (every non-edge diagonal has spherical length $\ge t_D$, bounding consecutive corner angles strictly below $\pi$ and tightening the face angle sum upper bound).
   - Add exact 2-step vertex-star and adjacent-rhombus linearizations to the Stage 1 Farkas LP (keeping certificate verification `< 0.2 ms/cert`).
2. **Stronger Stage 3 3D Interval Contraction**:
   - Replace naive hinge bisection with interval-Newton / Krawczyk or trigonometric-closure contraction across 5/6/7-gon chains, plus explicit B&B split-tree logging in `S3_bnb_3d_ia` certificates so the verifier replays exact splits without search.
3. **Independent Compiled C Certificate Verifier (`scripts/verify_m2_certificates.c`)**:
   - Port `scripts/verify_m2_certificates.py` to an independent standalone C99 binary (with `-frounding-math` / outward rounding) and cross-validate against the Python verifier, bringing full-proof independent verification from `~108 CPU-h` down to **`~7 CPU-h`**.
4. **M6f Exit Gate for Full $N=17$ Production**:
   - Achieve `>= 99.5%` certified refutation on the same $n=17$ 10-shard sample (`<= 0.5%` capped), `0` false refutations on Danzer $N=17$, `100%` independent C + Python certificate verification pass rate, and projected total end-to-end compute `<= 700 CPU-hours`.
