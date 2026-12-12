# M7c Track E — Danzer Boundary Contraction Pilot (`m2-v4.0`)

## 1. Objective and Fixed Mathematical Contract

In M7b, the 17-point Danzer configuration $P_D$ and its 34-edge contact graph $G_D$ were formally connected to the certificate pipeline via:
- `TammesContactGraphs/GlobalOpt/M7bBoundaryAndCert.lean` (`danzer_gram_ball_implies_non_strict`, `danzer_gram_ball_refutes_strict`), with fixed rational Gram-ball radius:
  $$\delta_{\mathrm{Danzer}} = \frac{1}{2{,}000{,}000} = 5 \times 10^{-7}.$$
- `results/m7b_danzer_subgraphs.json`: exact enumeration of all **40 convex E2 isomorphism classes** (representing **141 labeled subgraphs** of $G_D$ with edge counts $e \in \{29, 30, 31, 32, 33, 34\}$).

M7c preserves $\delta_{\mathrm{Danzer}} = 1/2{,}000{,}000$ verbatim without widening or relaxing any Lean theorem. The Track E goal is to test whether the `m2-v4.0` contraction engine (`LP-OBBT` + `Gram` + `Krawczyk` + `danzer_ball` leaf) can automatically contract and close the real Danzer contact graph $G_D$ and its convex E2 subgraphs, with independent 128-bit MPFR verification of every emitted certificate.

## 2. Positive Control (Soundness Check Without `--danzer-ball`)

Before enabling the Danzer ball leaf, all 40 convex E2 isomorphism classes in `build/danzer_40_convex.pc` (identical canonical copy of `build/danzer_36_convex.pc`) were run through `build/m7c_contraction_solver` with `--danzer-ball` **disabled** (50 ms/graph budget, full `LP-OBBT + Gram + Krawczyk` active):

- **Result**: **0 / 40 falsely closed** (`40 unresolved`, `0 error`).
- Every real Danzer subgraph is realizable at $d_{\min} = d_D$; zero false refutations confirm that none of the M7c contraction operators (`B`, `G`, `K`, `E`) discard valid realizations. This check is permanently enforced in `tests/test_m7c_contraction.py`.

## 3. End-to-End Contraction Pilot (`--danzer-ball` Enabled)

Each of the 40 convex E2 isomorphism classes was evaluated with `build/m7c_contraction_solver --danzer-ball` (Krawczyk active up to depth 44, node budget 32,768) and every emitted `m2-v4.0` proof tree was independently verified by `build/verify_m2_strict_mpfr` (128-bit MPFR + exact GMP `mpq_t`).

### Summary by Edge Count

| Edge Count $e$ | E2 Iso Classes | Closed Classes | Labeled Subgraphs | Closed Labeled | MPFR 128-bit Pass |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 34 ($G_D$) | 1 | **1** | 1 | **1** | **1 / 1 (100%)** |
| 33 | 3 | **1** | 10 | **2** | **1 / 1 (100%)** |
| 32 | 12 | 0 | 35 | 0 | — |
| 31 | 14 | 0 | 58 | 0 | — |
| 30 | 9 | 0 | 35 | 0 | — |
| 29 | 1 | 0 | 2 | 0 | — |
| **Total** | **40** | **2 (5.0%)** | **141** | **3 (2.1%)** | **2 / 2 (100%)** |

Total solver CPU time across all 40 classes: **98.05 s**. Total 128-bit MPFR verification time for the 2 closed certificates: **58.26 s** (`0` failures).

### Detailed Metrics & Reproducibility for Closed Boundary Classes (`boundary_no_strict_improvement_over_uD`)

> **Semantic Distinction (P1-4)**: Both closures below are **Danzer boundary closures** (`S3_danzer_ball_tree` with `"t":"D"` leaf) certifying *no strict improvement over $u_D$*, NOT ordinary geometric infeasibility (both graphs are realizable at $u = u_D$). Full SHA-256 hashes and reproduction commands are recorded in `results/m7c_certificate_verification_manifest.json`.

1. **Class `idx=0` — Full 34-edge Danzer graph $G_D$ (`e=34`, `labeled_count=1`)**:
   - Stage: `S3_danzer_ball_tree` (`boundary_no_strict_improvement_over_uD`)
   - Solver CPU: **2.34 s** (`21,171` BnB nodes, `2,502` LP leaves, `6` Krawczyk nodes `"t":"K"`, `3` contraction-empty leaves `"t":"E"`, **`1` Danzer ball leaf `"t":"D"`**)
   - Independent 128-bit MPFR verification (`m2-strict-mpfr-v4.1`): **PASS** (`22,390 ms`, exit code `0`)
   - Archived regression fixture: `tests/fixtures/danzer_34_ball_cert.jsonl` (`1.2 MB`), verified on every CI run (including stage-tamper rejection) in `tests/test_m7c_contraction.py`.
2. **Class `idx=1` — 33-edge Danzer subgraph (`e=33`, `labeled_count=2`)**:
   - Stage: `S3_danzer_ball_tree` (`boundary_no_strict_improvement_over_uD`)
   - Solver CPU: **3.37 s** (`30,606` BnB nodes, `3,630` LP leaves, `6` Krawczyk nodes `"t":"K"`, `4` contraction-empty leaves `"t":"E"`, **`1` Danzer ball leaf `"t":"D"`**)
   - Independent 128-bit MPFR verification (`m2-strict-mpfr-v4.1`): **PASS** (`35,600 ms`, exit code `0`)
   - Reproduction command & SHA-256 recorded in `results/m7c_certificate_verification_manifest.json`.

## 4. Technical Diagnosis of the Remaining 38 Classes

1. **First End-to-End Automated Closure of $G_D$**: In M7b, closing $G_D$ relied on a synthetic local-box fixture (`danzer_local_ball_cert.jsonl`). In M7c, `m7c_contraction_solver` closes the **full global configuration space** of 34-edge $G_D$ and one 33-edge subgraph from scratch in ~2.4–3.5 seconds, using Krawczyk contractions to shrink the unique Danzer realization box directly inside $\delta_{\mathrm{Danzer}} = 1/2{,}000{,}000$ without altering the Lean constant.
2. **Why `e=32..29` (and 2 of 3 `e=33` classes) Remain Unresolved**:
   - Deleting $k \in \{1, \dots, 5\}$ edges from $G_D$ removes equality constraints from the 34-edge system, introducing $k$ additional continuous hinge degrees of freedom (1D–5D curves/surfaces of non-Danzer deformations passing through $P_D$).
   - Near $P_D$, the current square Krawczyk operator requires a full-rank square subsystem $F: \mathbb{R}^d \to \mathbb{R}^d$ and cannot contract along a positive-dimensional solution manifold that exits the $\delta_{\mathrm{Danzer}} = 5 \times 10^{-7}$ ball. Consequently, all 38 remaining classes hit the 32,768-node budget (`unresolved`).
3. **Path to Closing All 40 Classes in M8**:
   - Combine **strict-improvement inequality** ($d_{\min} \ge d_D + \varepsilon$ or directional derivative / second-order optimality around $P_D$) with **non-square / underdetermined Krawczyk** or **symmetry-breaking + higher-order contact-slack propagation** so that deformations moving *away* from $P_D$ are refuted by the non-edge separation inequalities before exiting the Danzer ball.
   - Increase the MPFR verifier's streaming memory/line handling (already raised from 1 MB to 8 MB in M7c) or adopt binary/compact certificate encoding for trees exceeding 50,000 nodes.
