# M7c Pre-Merge Repair Report (PR #20)

- **Branch**: `gemini-task/m7c-contraction-based-closure`
- **Reviewed Base Commit**: `ed0c04dd3c29e1a0180874d36fdde5974418e856`
- **Historical Record (Untouched)**: `results/m7c_residual_pilot.json`
- **Canonical Repaired Outputs**:
  - `results/m7c_certificate_verification_manifest.json`
  - `results/m7c_residual_pilot_repaired.json`

## 1. Executive Summary of Pre-Merge Repairs (P0–P5)

This repair addresses every `REQUEST CHANGES` finding from the PR #20 pre-merge review without initiating new algorithm R&D:

1. **P0 (Projection Integrity)**: Removed the hardcoded `M7B_FULL_SPACE_REMAINING` dictionary (which swapped/corrupted `n=16` and `n=17` values) from `scripts/run_m7c_pilot.py`. All baseline numbers are now loaded dynamically from `results/m7b_residual_pilot.json` (`full_space_projections_m7b.using_n17_unseen_holdout_m7b.by_n.[n].estimated_residual_m7b`) in full floating-point precision, with rounding applied only at display time. Corrected the erroneous "74% at n=16" conclusion across all canonical M7c documents to the true post-M7c share (**82.21% at n=17**, **15.54% at n=16**). Added 8 invariant and negative-control unit tests in `tests/test_m7c_projection_invariants.py`.
2. **P1 (Full Independent Verification)**: Eliminated `max_certs=100` sampling. Regenerated and independently verified **100% (4,034 / 4,034)** of all holdout certificates plus **2 / 2** Danzer boundary closure certificates using 128-bit MPFR + exact GMP `mpq_t` (`build/verify_m2_strict_mpfr`, `verifier_version: m2-strict-mpfr-v4.1`). Zero failures, zero unverified certificates, zero duplicates, and 100% 1-to-1 `pc_hex` membership integrity.
3. **P2 (CI Regression Effectiveness)**: Eliminated the `if N17_BENCH_PC.is_file():` silent pass in `tests/test_m7c_contraction.py`. Added a compact deterministic formal regression corpus (`tests/fixtures/m7c_regression_fixtures.json`) covering `E`, `G`, `B`, `K` nodes, a Krawczyk-required instance, a feasible positive control, and a Danzer boundary instance. Strengthened adversarial negative controls so every tamper test modifies a genuine accepted certificate while preserving identical compact JSON serialization (`separators=(",", ":")`), including a regression test guarding against the `contract_gram()` unrecorded-contraction bug.
4. **P3 (Compute Cost & Evaluation Design)**: Replaced hardcoded compute figures with canonical JSON reads across all 9 pipeline stages, restoring the omitted M7a Pass 1 MPFR verification cost (`94.06 CPU-h`) from `results/m7a_residual_pilot.json` and marking Stage 8 (remaining 38/40 Danzer classes) and Stage 9 (unresolved ~1.76M tail) explicitly as `"unknown"` (never `0`). Separated fresh unseen holdouts from the retrospective M7b benchmark, labeled the 5-way ablation as `producer-level result`, and replaced the mechanical 50%/90% gate with 5 independent judgments separating PR mergeability from production enumeration readiness (`NO-GO`).
5. **P4 & P5 (Documentation & Next Mission)**: Updated all six `docs/M7C_*.md` documents, clearly separated abstract Lean 4 soundness theorems from the C/MPFR verifier TCB, preserved `results/m7c_residual_pilot.json` intact as historical record, and defined a focused post-repair next mission below.

## 2. P0 — Before vs. After Full-Space Residual Projection

Canonical M7b baseline source:
- Path: `results/m7b_residual_pilot.json`
- SHA-256: `329d7bb81dfce472769c506171d46db91eb029303515ba2783fbcd2ee83d9ffd`
- Scenario: `using_n17_unseen_holdout_m7b`

| Stratum `n` | Erroneous Hardcoded M7b Baseline (PR #20) | Canonical M7b Baseline (Exact Float) | Verified M7c Closure Rate | M7c Remaining (Exact Float) | M7c Remaining (Display Rounded) | Post-M7c Share |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 107 | `107.0` | `0.0000%` (not run) | `107.000` | `107` | `0.006%` |
| 14 | 1,590 | `1,590.0` | `0.0000%` (not run) | `1,590.000` | `1,590` | `0.090%` |
| 15 | 38,820 | `37,982.7` | `0.0000%` (not run) | `37,982.700` | `37,983` | `2.153%` |
| 16 | 2,114,953 | `442,007.0` | `37.9634%` (`1,700 / 4,478`) | `274,206.218` | `274,206` | **`15.540%`** |
| 17 | 700,846 | `2,374,628.8` | `38.9132%` (`1,246 / 3,202`) | `1,450,585.238` | `1,450,585` | **`82.211%`** |
| **Total** | 2,856,316 | `2,856,315.5` | **`38.2256%`** overall | `1,764,471.157` | **`1,764,471`** | `100.000%` |

**Corrected Research Conclusion**: The prior claim that "74% of remaining candidates are concentrated at n=16" was an artifact of the swapped baseline table. In reality, **82.21% (`1,450,585`) of remaining candidates lie at `n=17`** and only **15.54% (`274,206`) lie at `n=16`**. Rattler configurations remain a worthwhile secondary line of work, but `n=17` active-infeasible closure is unambiguously the primary bottleneck.

## 3. P1 — Full 100% Independent Certificate Verification

Reproducibility script: `python3 scripts/verify_m7c_full_certificates.py`
Verifier binary: `build/verify_m2_strict_mpfr` (`verifier_version: m2-strict-mpfr-v4.1`, SHA-256 `41dc622d8fbfa9c502cafaefbd121506152f48faed35a66527cb5f8e14a25bdf`).

### 3.1 Holdout Corpora (4,034 / 4,034 Verified — 0 Failed, 0 Unverified)

| Corpus | Role | Input Graphs | `producer_closed` | `independently_verified_closed` | `failed` | `not_verified` | `unresolved` | Integrity (`pc_hex` 1-to-1) | Cert File SHA-256 | Verifier Mean (ms/cert) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- | ---: |
| `n16_unseen_holdout_m7c` | Fresh unseen | 4,478 | 1,700 | **1,700** (`37.96%`) | 0 | 0 | 2,778 | PASS (`1700/1700` unique, 0 mismatch) | `af152bde...ae1bec` | 359.52 |
| `n17_unseen_holdout_m7c` | Fresh unseen | 3,202 | 1,246 | **1,246** (`38.91%`) | 0 | 0 | 1,956 | PASS (`1246/1246` unique, 0 mismatch) | `792b67d7...37c29` | 379.52 |
| `n17_unseen_holdout_m7b` | Retrospective | 2,540 | 1,088 | **1,088** (`42.83%`) | 0 | 0 | 1,452 | PASS (`1088/1088` unique, 0 mismatch) | `93602ec0...aa1e6c` | 347.35 |
| **Total** | — | **10,220** | **4,034** | **4,034 (100.00%)** | **0** | **0** | **6,186** | **ALL PASS (`rc=0`)** | Full hashes in manifest | — |

*Note on count difference (`4,034` vs prior `4,028`)*: Because the frozen solver budget uses a 100 ms wall-clock cap per graph, regenerating certificates under identical flags (`--poly-flags 511 --max-bnb-nodes 8192 --max-depth 26 --max-graph-ms 100`) yielded +6 closures (`+1` on `n16`, `+2` on `n17_m7c`, `+3` on `n17_m7b`) at the 100 ms boundary. All 4,034 regenerated certificates were independently verified.

### 3.2 Danzer Boundary Closure Re-Verification (`boundary_no_strict_improvement_over_uD`)

Tracked separately from ordinary active-graph infeasibility:

| Class | Edges | Status | Producer CPU (s) | Verifier Time (ms) | Exit Code | Cert SHA-256 |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| `idx=0` (full $G_D$) | 34 | `1/1 PASS` (`S3_danzer_ball_tree`) | 2.34 | 22,394.23 | 0 | `402bfed847ea14024f8172069b731e91dad63dad9a34753161f7cb571ec86f4f` |
| `idx=1` ($G_D - e$) | 33 | `1/1 PASS` (`S3_danzer_ball_tree`) | 3.37 | 35,597.29 | 0 | `a18de2cd8b6f9d8e992dbbe1826ef2e2fa14d7e8324123b9d587e33d4662d6f7` |

The committed fixture `tests/fixtures/danzer_34_ball_cert.jsonl` matches `idx=0` byte-for-byte (`SHA-256: 402bfed847ea14024f8172069b731e91dad63dad9a34753161f7cb571ec86f4f`).

## 4. P2 — CI Regression Suite & Adversarial Negative Controls

- **Formal Regression Corpus (`tests/fixtures/m7c_regression_fixtures.json`)**:
  1. `gram_root_n16` (`n=16`, `E` Gram root refutation, no branching)
  2. `gram_root_n17` (`n=17`, `E` Gram root refutation, no branching)
  3. `gram_node_n17` (`n=17`, tree with `G` contraction node; stripping `G` fails with `contract_empty_gram_not_empty`)
  4. `lp_obbt_n17` (`n=17`, tree with `B` LP OBBT node)
  5. `krawczyk_required_n16` (`n=16`, tree with `K` Krawczyk node; verified unresolved at 8192 nodes when `--no-krawczyk --no-mv-ineq` is passed)
  6. `danzer_34_feasible_positive_control` (`n=17`, 34-edge $G_D$ without `--danzer-ball`: asserted `certified_closed == 0`)
- **Zero Silent Pass**: `tests/test_m7c_contraction.py` fails immediately if fixtures or binaries are missing, runs clean-checkout round-trip (`fixture → m7c_contraction_solver → m2-v4.0 → verify_m2_strict_mpfr`), and uses deterministic node budgets rather than fragile tight wall-clock limits.
- **Compact-JSON Adversarial Controls**: Every negative control starts from a genuine accepted certificate, mutates exactly one field/node while preserving identical compact serialization (`separators=(",", ":")`), and verifies rejection with the expected mathematical failure reason.

## 5. P3 — 9-Stage Compute Pipeline & 5 Independent Judgments

| Stage | Scope | Estimated CPU-Hours | Canonical Provenance |
| --- | --- | ---: | --- |
| 1. E2 Enumeration | `n=13..17` plantri + E2 filter | `613.09` | `results/m7b_residual_pilot.json` |
| 2. Pass 1 (M7a) Generation | `n=13..17` `pf=255` | `5.62` | `results/m7b_residual_pilot.json` |
| 3. Pass 1 (M7a) MPFR Verify | `n=13..17` 128-bit MPFR (restored) | `94.06` | `results/m7a_residual_pilot.json` |
| 4. Pass 2 (M7b) Generation | `n=13..17` M7b residual solver | `39.44` | `results/m7b_residual_pilot.json` |
| 5. Pass 2 (M7b) MPFR Verify | `n=13..17` 128-bit MPFR | `16.65` | `results/m7b_residual_pilot.json` |
| 6. Pass 3 (M7c) Generation | `n=16,17` `M7c_full` (100ms/graph) | `53.07` | `results/m7c_certificate_verification_manifest.json` |
| 7. Pass 3 (M7c) MPFR Verify | `n=16,17` 128-bit MPFR (100% verified) | `114.17` | `results/m7c_certificate_verification_manifest.json` |
| 8. Danzer Boundary Closure | 2/40 pilot `0.0177 CPU-h`; 38/40 open | **`unknown`** | `results/m7c_certificate_verification_manifest.json` |
| 9. Unresolved Tail Closure | ~1.76M remaining candidates | **`unknown`** | Never 0; requires M8+ methods |
| **Current Pipeline Full-Space Run (Stages 1–7)** | Does **not** complete Tammes N=17 proof | **`936.10`** | Sum of Stages 1–7 |
| **Total Cost to Complete Tammes N=17 Proof** | Stages 1–9 | **`unknown`** | Dominated by Stages 8 & 9 |

### Five Independent Judgments (+ PR Merge Separation)
- **PR #20 Merge Readiness**: `READY_FOR_RE_REVIEW` (strictly separated from production enumeration readiness).
- **1. Production Enumeration Readiness**: `NO-GO` (`38.23%` reduction leaves `1,764,471` candidates; `38/40` Danzer classes open).
- **2. Contraction Architecture Validity**: `VALIDATED` (`4,034/4,034` holdout + `2/2` Danzer MPFR PASS; `0/40` Danzer false refutations).
- **3. Gram Propagation Research Continuation**: `CONDITIONAL GO` (primary driver of M7c closure gains).
- **4. Danzer Boundary Closure Status**: `PARTIAL_PILOT (2/40 classes)` (proves absence of strict improvement over $u_D$ on 2 classes; 38 open).
- **5. Remaining Proof Obligations**: `OPEN` (~1.76M residual tail, 38/40 Danzer classes, C/MPFR-to-Lean TCB gap, full-space execution).

## 6. P5 — Post-Repair Next Minimal Mission Proposal (M8a)

Based on the repaired data (`82.21%` of remaining residuals at `n=17`; `M7c_gram_only` matching or beating `M7c_full` in producer-level ablations; `359–380 ms/cert` MPFR verification dominating Pass 3 cost):

- **Proposed Next Mission (`M8a`: `n=17` Gram-First Closure & Verification Cost Reduction)**:
  1. **Default to Gram-only (`--no-lp-obbt --no-krawczyk`) on `n=17`**, evaluating higher-order algebraic Gram / Schur-complement PSD constraints (`det G_4 = 0` + 5-point PSD / triangle-face dihedral propagation) targeting the `1,450,585` remaining `n=17` active-infeasible candidates.
  2. **Profile and optimize `verify_m2_strict_mpfr.c` on `S3_tree_3d_ia` (`509–535 ms/cert`)** without relaxing 128-bit MPFR rigor, since Stage 7 verification (`114.17 CPU-h`) is currently >2x Stage 6 generation (`53.07 CPU-h`).
  3. **Targeted Danzer boundary analysis on `e=33` classes `idx=2,3`** (4-fold symmetry, 1-DOF deformation manifolds) using symmetry-breaking + Krawczyk/Gram hybrid leaves, strictly separate from the `n=17` active-infeasible closure track.
  4. **Strict Budget & Verification Gate**: Cap M8a pilot compute at `<= 5 CPU-h` and require 100% independent MPFR verification on all fresh unseen holdout certificates from day one.
