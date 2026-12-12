# M7b Track A: Residual Corpus v2 (`pf=255` Baseline) & Deep Structural Analysis

## 1. Objective & Reproducibility

Following M7a (`pf=255`, P3 repaired + P4 Lean-proved + P5 4-edge chain + P6 closed 6-gon), Track A constructs **Residual Corpus v2** across all 7 E2 strata (`n13_full`, `n14_full`, `n15_sample`, `n16_sample`, `n17_dev_sample`, `n17_holdout_sample`, `n17_unseen_holdout_m7a`) while preserving M7a's `pf=63` corpus (`results/m7a_residual_corpus_manifest.json`) untouched.

- Generator script: `scripts/build_m7b_residual_corpus_v2.py`
- Output manifest: `results/m7b_residual_corpus_v2_manifest.json`
- Binary planar-code residual files: `build/m7b_residual_corpus_v2/*_pf255_residuals.pc`
- Fixed stratified 500-graph `n=17` Track B ablation benchmark: `build/m7b_residual_corpus_v2/n17_dev_pf255_stratified_500.pc`
- Track A compute cost: `103.65` CPU-seconds (`0.0288` CPU-hours)

## 2. Stratum-by-Stratum `pf=255` Residual Structure

| Stratum | $n$ | $k=17-n$ | E2 Input | `pf=255` Residuals | `uncert` | `unresolved` | `feasible` | Key Structural Bottleneck |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `n13_full` | 13 | 4 | 14,271 | 818 | 462 | 232 | 124 | `f7==0 && f6<4`: **706 / 818 (86.3%)** |
| `n14_full` | 14 | 3 | 145,562 | 9,726 | 3,951 | 3,929 | 1,846 | `f7==0 && f6<3`: **7,983 / 9,726 (82.1%)** |
| `n15_sample` | 15 | 2 | 73,686 | 4,188 | 2,086 | 1,577 | 525 | `f7==0 && f6<2`: **2,060 / 4,188 (49.2%)** |
| `n16_sample` | 16 | 1 | 134,900 | 4,955 | 3,794 | 1,059 | 102 | `f6+f7==1`: **2,474 / 4,955 (49.93%)** |
| `n17_dev_sample` | 17 | 0 | 192,610 | 3,175 | 3,094 | 81 | 0 | `min_hinges(R1+R2+R3) <= 2`: **64.94%** |
| `n17_holdout_sample` | 17 | 0 | 150,074 | 2,496 | 2,431 | 65 | 0 | `min_hinges(R1+R2+R3) <= 2`: **61.75%** |
| `n17_unseen_holdout_m7a` | 17 | 0 | 187,128 | 3,228 | 3,150 | 78 | 0 | `min_hinges(R1+R2+R3) <= 2`: **56.59%** |

## 3. Five-Category Classification

Across all 7 strata (28,586 total `pf=255` residuals):
1. **`n17_k0_uncertified`** ($n=17, k=0$, uncert/unresolved): 8,899 graphs — overwhelmingly low-dimensional flexible linkages (`min_hinges <= 2` in 56.6–64.9% of `n=17` residuals) that hit M7a's `max_bnb_nodes=128` cap because M7a lacked optimal seed selection, 3D-to-angle feedback contraction, and node-level LP Farkas pruning.
2. **`n17_numerically_feasible`** ($n=17, k=0$, feasible): 0 outside Danzer-related graphs in the 3 `n=17` samples (the 1 previously observed `n17_holdout_sample` feasible candidate at `shard=8500, idx=5603` is a 31-edge spanning subgraph of Danzer's $N=17$ contact graph).
3. **`n13_16_active_feasible`** ($n=13..16, k \ge 1$, feasible): 2,597 graphs — genuinely realizable as $n$-point active spherical contact graphs, which can ONLY be refuted by $k$-rattler capacity / occupancy constraints (Track D).
4. **`n13_16_active_unresolved`** ($n=13..16, k \ge 1$, uncert/unresolved): 17,090 graphs — dominated by graphs lacking sufficient rattler capacity (`f7==0 && f6 < k` accounts for 86.3% of `n13_full`, 82.1% of `n14_full`, and 49.2% of `n15_sample`).
5. **`danzer_related`**: Danzer $N=17$ and its 36 strictly convex-at-$X_D$ spanning subgraphs (analyzed exhaustively in Track C, `docs/M7B_DANZER_BOUNDARY.md`).

## 4. Why Track E (Ad-Hoc 7-Gon Inequalities) Was Deprioritized

Structural inspection of Residual Corpus v2 revealed two decisive facts:
- For $n=13..15$, **49.2% to 86.3%** of all `pf=255` residuals are immediately closed by a single mathematically rigorous rattler-capacity theorem (`cap(6-gon) <= 1`, Track D) at negligible cost, whereas ad-hoc 7-gon inequalities cannot refute realizable $n$-point active graphs at all.
- For $n=17$, **56.6% to 64.9%** of `pf=255` residuals require at most 2 hinge angles to place all 17 vertices under `R1+R2+R3`. Upgrading the generic low-dimensional certified solver (Track B: optimal seed, 3D-to-angle feedback, node-level exact LP Farkas leaves) directly attacks ALL `max_f ∈ {5, 6, 7}` residuals simultaneously, delivering an order-of-magnitude gain over isolated polygon inequalities.
