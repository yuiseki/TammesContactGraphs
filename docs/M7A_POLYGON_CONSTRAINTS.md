# M7a Proved Polygon Constraints & Residual Resolution Pilot (Track E)

## 1. Selection & Mathematical Proof of P5 and P6

Guided by Track D (`docs/M7A_RESIDUAL_STRUCTURE.md`), **90.8%** of `n17_dev_sample` residuals (and **100.0%** of `n=13..16` residuals) contain at least one 6-gon or 7-gon, with `max_f = 6` alone accounting for **69.8%** of `n17_dev_sample` residuals.

We developed and rigorously proved two exact rational necessary conditions over the full Tammes $N=17$ interval $u \in [3/5,\; 628094415072/10^{12}]$ (strictly enclosing $u_D$) using **128-bit outward-rounded MPFR interval branch-and-bound** built directly into `scripts/verify_m2_strict_mpfr.c`:

### P5 (`PF_P5_4CHAIN_LB = 1 << 6`): Universal 4-Edge Chain Bound (Applies to ALL $L \ge 5$, including 6-gons & 7-gons)
- **Statement**: For any 4-edge chain $v_0 - v_1 - v_2 - v_3 - v_4$ on $S^2$ with equal edge cosines $\langle v_k, v_{k+1} \rangle = u$, interior angles $\theta_1, \theta_2, \theta_3 \in [\alpha(u), \pi)$, and non-edge separations $\langle v_i, v_j \rangle \le u$ for $|i - j| \ge 2$ (which holds as equality $\langle v_0, v_4 \rangle = u$ for $L=5$ and inequality $\langle v_0, v_4 \rangle \le u$ for $L \ge 6$):
  $$\theta_1 + \theta_2 + \theta_3 \ge \frac{587}{100} = 5.87.$$
- **Independent 128-bit MPFR Proof (`./build/verify_m2_strict_mpfr --verify-p5-chain-lemma`)**:
  - Parameterization: direct 3D 4-edge chain $(u, \theta_1, \theta_2, \theta_3)$.
  - Result: **`proved = true`**, 29,451 boxes (10,745 pruned, 3,981 certified), **827.0 ms**.

### P6 (`PF_P6_6GON_CERT = 1 << 7`): Closed Convex 6-Gon Bounds
- **Statement**: For any closed convex spherical 6-gon $v_0 - v_1 - v_2 - v_3 - v_4 - v_5 - v_0$ on $S^2$ with edge cosines $u \in [3/5,\; 628094415072/10^{12}]$, non-edge inner products $\le u$, and interior angles $\theta_0, \dots, \theta_5 \in [\alpha(u), \pi)$:
  1. $\sum_{i=0}^5 \theta_i \ge \frac{1420}{100} = 14.20$
  2. $\frac{395}{100} \le \theta_i + \theta_{i+1} \le \frac{605}{100}$ (for all 6 adjacent pairs)
  3. $\frac{680}{100} \le \theta_i + \theta_{i+1} + \theta_{i+2} \le \frac{830}{100}$ (for all 6 consecutive triples)
  4. $\theta_0 + \theta_2 + \theta_4 \ge \frac{550}{100}$ and $\theta_1 + \theta_3 + \theta_5 \ge \frac{550}{100}$ (both alternating triples)
- **Independent 128-bit MPFR Proof (`./build/verify_m2_strict_mpfr --verify-6gon-lemmas`)**:
  - Parameterization: smooth central-triangle triangulation $(v_0, v_2, v_4)$ indexed by $(u, \theta_1, \theta_3, \theta_5)$ with exact spherical law of cosines for all 6 angles and all 9 non-edge diagonals.
  - Result: **`proved = true`**, 13,401 boxes (1,789 pruned, 4,912 certified), **719.9 ms**.

### Why Closed 7-Gon Bounds Were NOT Included (Soundness-First Safeguard)
During exploration, local numerical optimization initially suggested tighter 7-gon bounds, but our global interval-arithmetic checker immediately exposed **genuine folded convex 7-gons at $u_D$** achieving $\sum \theta_i \approx 16.66$, $\theta_i + \theta_{i+1} \approx 3.524$, and $\theta_i + \theta_{i+1} + \theta_{i+2} \approx 6.136$, while full 5D 7-gon global IA exceeded 3M boxes. Strictly following the M7a soundness-first rule, we rejected all uncertified 7-gon heuristics and deployed **only** 128-bit MPFR-proved **P5** (which validly applies to 7-gons) and **P6**.

---

## 2. Positive Controls (`pf=255`, Zero False Refutations)

All positive controls passed under `m2_geometric_refuter_v2 --poly-flags 255` with **0 false refutations**:
- **Danzer $N=17$ (7 isomorphic/mirror copies)**: `certified_refutation = 0`, `feasible_candidate = 7`.
- **Danzer $N=17$ 31-edge spanning subgraph (`shard=8500, idx=5603`)**: `certified_refutation = 0`, `feasible_candidate = 1`.
- **Non-Danzer $n=13$ tight feasible spherical graphs (71 graphs, $E < 10^{-10}$)**: `certified_refutation = 0`.
- **Non-Danzer $n=16$ tight feasible spherical graphs (14 graphs, $E < 10^{-10}$)**: `certified_refutation = 0`.

---

## 3. Paired Ablation on Fixed `n17_dev_sample` Residual Corpus (5,683 Graphs)

| Variant | `poly_flags` | Newly Certified | Residual Reduction | Remaining Residuals | S1 | S2 | S3_rigid | S3_tree | Strict MPFR Verify |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Repaired Baseline | 63 | 0 / 5,683 | 0.00% | 5,683 | 0 | 0 | 0 | 0 | — |
| `+ P5` (4-chain) | 127 | 133 / 5,683 | **-2.34%** | 5,550 | 126 | 4 | 0 | 3 | — |
| `+ P6` (6-gon) | 191 | 2,475 / 5,683 | **-43.55%** | 3,208 | 2,377 | 92 | 1 | 5 | — |
| **`+ P5 + P6` (M7a)** | **255** | **2,509 / 5,683** | **-44.15%** | **3,174** | **2,414** | **88** | **1** | **6** | **2,509 / 2,509 (100.0%) PASS** |

---

## 4. Full E2 Stream Evaluation & Brand-New Unseen `n=17` Holdout

Evaluated on 100% identical E2 streams across all 6 cached strata **plus** a brand-new disjoint `n=17` holdout (`n17_unseen_holdout_m7a`, 10 fresh shards `250, 1250, ..., 9250 / 10000`, never seen during M6f or M7a development):

| Stratum | E2 Graphs | `pf=63` Certified (Resid) | `pf=255` Certified (Resid) | Residual Reduction | Sampled MPFR Verify |
|---|---:|---:|---:|---:|---:|
| `n13_full` | 14,271 | 93.45% (935) | **94.27% (818)** | **-12.51%** | 271 / 271 PASS |
| `n14_full` | 145,562 | 92.76% (10,537) | **93.32% (9,726)** | **-7.70%** | 320 / 320 PASS |
| `n15_sample` | 73,686 | 93.65% (4,677) | **94.32% (4,188)** | **-10.46%** | 161 / 161 PASS |
| `n16_sample` | 134,900 | 95.30% (6,341) | **96.33% (4,955)** | **-21.86%** | 150 / 150 PASS |
| `n17_dev_sample` | 192,610 | 97.05% (5,683) | **98.35% (3,175)** | **-44.13%** | 401 / 401 PASS |
| `n17_holdout_sample` (M6f) | 150,074 | 97.18% (4,228) | **98.34% (2,495)** | **-40.99%** | 317 / 317 PASS |
| **`n17_unseen_holdout_m7a`** (New) | **187,128** | **96.93% (5,742)** | **98.28% (3,228)** | **-43.78%** | **390 / 390 PASS** |

- **Zero overfitting**: The residual reduction on the brand-new unseen `n=17` holdout (**-43.78%**, 96.93% $\to$ 98.28%) matches `n17_dev_sample` (**-44.13%**) and `n17_holdout_sample` (**-40.99%**).
- **100.0% Independent Strict MPFR Verification**: All **2,010 / 2,010** sampled certificates across all 7 strata (plus all **2,509 / 2,509** dev residual certificates and **1,733 / 1,733** holdout residual certificates) passed `verify_m2_strict_mpfr` with **0 failures**.

---

## 5. Full-Space `N=17` Projections (`results/m7a_residual_pilot.json`)

Using the M6d E2 survivor baseline (~186.26M graphs across $n=13..17$; ~613.09 CPU-h E2 enumeration):
- **Using `n17_unseen_holdout_m7a`**:
  - Overall certified refutation rate: **98.10%**
  - Estimated total residual candidates: **5.99M (`pf=63`) $\to$ 3.54M (`pf=255`)** (**-40.92% overall**, **-43.78% on $n=17$**).
  - Estimated M2 (`pf=255`) CPU cost: **5.62 CPU-h** (negligible compared to 613.09 CPU-h E2 enumeration).
  - Estimated strict MPFR verification cost: **94.06 CPU-h** (65.79–191.65 CPU-h across the three $n=17$ samples depending on sampled `S3_tree` tail variance).
- **M7a Observed Compute**: **0.6861 CPU-h** total across Track C + Track E + Unseen Holdout (budget cap: 10.0 CPU-h).
