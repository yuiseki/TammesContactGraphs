# M7a Residual Structural Analysis (Track D)

## 1. Deep Audit of `n17_holdout_sample` `feasible_candidate`

Under the P3-repaired `pf=63` baseline, `n17_holdout_sample` (`500, 1500, ..., 9500 / 10000`) produced **exactly 1** `feasible_candidate` (out of 150,074 E2 graphs):
- **Location**: `shard = 8500`, `idx_in_shard = 5603`
- **Graph invariants**: $n = 17$, $e = 31$, faces $= \{3: 4,\; 4: 10,\; 5: 2\}$ (zero 6-gons, zero 7-gons), degree sequence $= [3^9, 4^5, 5^3]$.
- **Comparison with Danzer $N=17$**: Danzer's contact graph has $n = 17$, $e = 34$, faces $= \{3: 10,\; 4: 7,\; 5: 2\}$, degree sequence $= [3^6, 4^8, 5^3]$, so this candidate is **not** isomorphic to the full 34-edge Danzer graph.
- **High-precision spherical realization audit**:
  - Realized energy $E = 1.126 \times 10^{-28}$ at $u = 0.628094415070023$ ($\delta u = 0.0$ against exact Danzer $u_D \approx 0.628094415070023$; $d_D \approx 0.8918653810\text{ rad} \approx 51.10012084^\circ$).
  - Max edge error $= 3.886 \times 10^{-15}$; max non-edge inner product $= 0.628094415070$ ($\text{ne} - u = +3.109 \times 10^{-15}$).
  - Exactly **3 non-edges** are tight at inner product $u_D$: `(9, 15)`, `(10, 11)`, and `(13, 16)`.
  - **Exact isomorphism proof**: Adding those 3 edges produces a 34-edge graph that is **EXACTLY ISOMORPHIC to Danzer $N=17$** via bijection `[0, 1, 2, 4, 3, 7, 5, 8, 6, 11, 9, 13, 10, 12, 14, 15, 16]` (verified programmatically in `scripts/build_m7a_residual_corpus.py` and recorded in `results/m7a_residual_corpus_manifest.json`).

**Interpretation**: This candidate is **not** a new competing $N=17$ configuration beating Danzer, nor a soundness defect. It is a **31-edge spanning subgraph of Danzer $N=17$** that passes E2 because it has $\delta \ge 3$ and no isolated vertices, and achieves $u = u_D$ when embedded as Danzer's point configuration (where the 3 missing edges become tight non-edges with $\langle v_i, v_j \rangle = u_D$). For the global optimality proof, any spanning subgraph of Danzer $N=17$ is geometrically feasible at $u = u_D$ (and therefore must NEVER be falsely refuted on $[u_{\min}, u_D]$; see `docs/M7A_PROOF_OBLIGATIONS.md` for handling $u = u_D$ vs $u < u_D$).

---

## 2. Reproducible Fixed Residual Corpus (`build/m7a_residual_corpus/`)

Built deterministically from `fixed_pf63_repaired` by `scripts/build_m7a_residual_corpus.py`, with SHA-256 checksums recorded in `results/m7a_residual_corpus_manifest.json`:

| Stratum | Role | Total Residuals | Uncert. Num. | Unresolved | Feasible | `max_f = 6` | `max_f = 7` | Has 6/7-gon | Median 3D DoF |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `n13_full` | dev | 935 | 592 | 221 | 122 | 88.0% | 12.0% | 100.0% | 1 |
| `n14_full` | dev | 10,537 | 4,726 | 3,963 | 1,848 | 86.7% | 13.3% | 100.0% | 1 |
| `n15_sample` | dev | 4,677 | 2,529 | 1,592 | 556 | 84.0% | 16.0% | 100.0% | 1 |
| `n16_sample` | dev | 6,341 | 5,111 | 1,145 | 85 | 80.3% | 19.7% | 100.0% | 1 |
| `n17_dev_sample` | dev | 5,683 | 5,577 | 106 | 0 | 69.8% | 21.0% | 90.8% | 1 |
| **Combined Dev** | **dev** | **28,173** | **18,535** | **7,027** | **2,611** | — | — | — | — |
| `n17_holdout_sample` | M6f holdout | 4,228 | 4,156 | 71 | 1 | 67.7% | 22.0% | 89.7% | 1 |

---

## 3. Structural Bottlenecks Driving Track E Constraint Design

1. **6-gons dominate the residual corpus**: In `n17_dev_sample`, **69.8% (3,967 / 5,683)** of all residuals have `max_f = 6`, and another **21.0% (1,193 / 5,683)** have `max_f = 7` (**90.8%** contain at least one 6-gon or 7-gon). In `n=13..16`, **100.0%** of residuals contain a 6-gon or 7-gon.
2. **High incidence of degree-3 vertices on 6-gons**: **84.5%** of `n17_dev_sample` residuals (and **91.7%–93.6%** in `n=13..16`) have a 6-gon containing at least one degree-3 vertex. Because a degree-3 vertex fixes its angle sum to $2\pi$, tight lower/upper bounds on 6-gon angle sums, adjacent pairs, 3-consecutive sums, and alternating triples propagate immediately into Stage 1 LP infeasibility.
3. **Why Stage 3 B&B caps out despite median 3D DoF = 1**: Even though the global 3D DoF $2n - 3 - e$ has median 1, large 6/7-gon faces have 6 or 7 undetermined interior angles that are only weakly constrained by Girard ($\sum \theta_i \ge (L-2)\pi$) and P4 ($\theta_i + \theta_{i+1} \ge 3\alpha$). Adding MPFR-certified linear constraints on 4-edge chains (**P5**, universal for $L \ge 5$) and closed 6-gons (**P6**) directly targets the dominant 6-gon and 7-gon residual mass in Stage 1 LP at $< 0.1\text{ ms}$ per graph.
