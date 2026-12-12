# M7c Track D — Certificate Schema (`m2-v4.0`), 128-bit MPFR Verification, and Lean 4 Soundness

## 1. End-to-End Trust Architecture

Every geometric refutation or Danzer-boundary closure emitted by `scripts/m7c_contraction_solver.c` (`m2-v4.0`) is checked by an independent, zero-search 128-bit MPFR + exact GMP `mpq_t` verifier (`scripts/verify_m2_strict_mpfr.c`) whose mathematical inference rules are formalized in Lean 4 without `sorry`, `native_decide`, or custom axioms.

### Trusted Computing Base (TCB) Boundary

1. **Untrusted Producer**: `scripts/m7c_contraction_solver.c` (IEEE-754 double-precision solver with `-ffp-contract=off -fno-fast-math`). It searches for proof trees and contraction witnesses; bugs in its search heuristics can only cause `unresolved` (incompleteness) or a certificate rejected by the verifier—never an accepted false refutation.
2. **Independent Verifier**: `scripts/verify_m2_strict_mpfr.c` (`m2-strict-mpfr-v4.1`, 128-bit MPFR outward-rounded interval arithmetic + exact GMP `mpq_t` Farkas verification, 8 MB JSONL line buffer). It replays every tree node from root to leaf without searching and reports structured failure reasons.
3. **Abstract Formal Mathematical Kernel (NOT a Lean-verified C/MPFR verifier)**: Lean 4 modules audited by `scripts/verify_lean_ci.sh` (`hygiene` + `axioms`):
   - `TammesContactGraphs/GlobalOpt/M7bBoundaryAndCert.lean` (M7b base primitives: `farkas_box_refutation`, `SplitTree.sound`, `danzer_gram_ball_refutes_strict`).
   - `TammesContactGraphs/GlobalOpt/M7cContractionSoundness.lean` (M7c abstract contraction primitives, audited by `scripts/AxiomsM7c.lean`).
   - *Important TCB distinction*: These Lean 4 theorems formally prove the abstract mathematical soundness of the inference rules (`B`, `G`, `K`, `E`, `D`), while the C/MPFR verifier `scripts/verify_m2_strict_mpfr.c` remains part of the TCB until formally verified or replaced by a verified checker.

## 2. `m2-v4.0` Proof-Tree Node Schema

`m2-v4.0` extends `m2-v3.0` (`L`, `F`, `D`, `U`, `A`, `R`, `H`) with four contraction node types:

| Tag | Internal Enum | JSON Format | Verifier Action (128-bit MPFR / exact `mpq_t`) |
| --- | --- | --- | --- |
| `"B"` | `TNODE_CONTRACT_LP_BOUND` | `{"t":"B","v":var,"d":0\|1,"b":val,"y":[[r,val],...],"c":child}` | Builds exact rational LP over current box with cut `[lo, b]` (`d=0`) or `[b, hi]` (`d=1`); checks `y >= 0` and strict Farkas infeasibility in exact GMP `mpq_t`, then narrows `var` to `[b, hi]` or `[lo, b]` and recurses on `c`. |
| `"G"` | `TNODE_CONTRACT_GRAM` | `{"t":"G","c":child}` | Replays outward-rounded 128-bit MPFR Gram matrix propagation (`det G_3 >= 0`, `det G_4 = 0`, 2-hop cosine-to-angle coupling, and `u` tightening) on the current node and recurses on `c`. |
| `"K"` | `TNODE_CONTRACT_KRAWCZYK` | `{"t":"K","c":child}` | Replays 128-bit MPFR forward-mode Interval AD (`DualIval`), Mean-Value equality/inequality contraction, and multivariate Krawczyk `K(X) = z0 - C F(z0) + (I - C J_F(X))(X - z0)`, intersects `X' = X ∩ K(X)`, resets 3D placement on `X'`, and recurses on `c`. |
| `"E"` | `TNODE_CONTRACT_EMPTY` | `{"t":"E","k":"gram"\|"krawczyk"}` | Replays the named 128-bit MPFR contraction operator (`"gram"` or `"krawczyk"`) and requires strict empty intersection (`lo > hi` or `0 ∉ E`); rejects if non-empty or numerically indeterminate (fail-closed). |

### Fail-Closed Soundness Rules
- Any NaN, Inf, zero-containing denominator, singular Jacobian `J_F`, `sqrt` domain below `1e-10` in AD, or non-empty `"E"` intersection returns `ST_NUM_FAIL` (never `ST_CONTRA`), causing the verifier to **reject** the certificate.
- `"D"` (`TNODE_DANZER_BALL`) leaves remain restricted to `n = 17` with `stage = "S3_danzer_ball_tree"`, requiring exact bijection `sigma : Fin 17 ≃ Fin 17` and all pairwise 128-bit MPFR inner products strictly inside `deltaGramDanzer = 1/2000000`.
- **Closure-status separation**: `"S3_danzer_ball_tree"` certifies *absence of strict improvement over $u_D$* (`boundary_no_strict_improvement_over_uD`), which is tracked separately from ordinary active-graph infeasibility (`S3_rigid_3d_ia`, `S3_tree_3d_ia`).

## 3. Lean 4 Formalization (`M7cContractionSoundness.lean`)

`TammesContactGraphs/GlobalOpt/M7cContractionSoundness.lean` builds cleanly with zero warnings (`lake build TammesContactGraphs.GlobalOpt.M7cContractionSoundness`) and proves six kernel-verified theorems:

1. `farkas_box_upper_bound`: Exact rational dual `y ≥ 0` with `r_{k0} > 0` certifies `x k0 ≤ B` for every real feasible point `x`.
2. `farkas_box_lower_bound`: Exact rational dual `y ≥ 0` with `r_{k0} < 0` certifies `B ≤ x k0` for every real feasible point `x`.
3. `krawczyk_preserves_zero`: For any `F(x) = 0` with mean-value slope `F(x) - F(c) = J (x - c)` and any real preconditioner `Y`, `c - Y F(c) + (I - Y J)(x - c) = x`, so any box `K` enclosing the Krawczyk image contains `x`.
4. `empty_intersection_refutes`: If a solution-preserving contraction maps `X` to `K` disjoint from `X` in some coordinate `i`, then `X` contains no solution.
5. `ContractSplitTree.sound`: Inductive soundness of finite proof trees combining exact bisection (`U`, `A`) and solution-preserving contractions (`B`, `G`, `K`, `E`).
6. `gram4_det_eq_zero`: For any four vectors `v : Fin 4 → E3`, the $4 \times 4$ Gram matrix `G i j = ⟪v i, v j⟫` satisfies `G.det = 0`.

### Axiom & Hygiene Audit
- `scripts/AxiomsM7c.lean` verifies all 6 theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
- `scripts/verify_lean_ci.sh` executes both `hygiene` and `axioms` (including `AxiomsM7c.lean`).

## 4. Full Independent Verification & Regression / Adversarial Verification (Pre-Merge Repair)

- **100% Holdout Independent Verification (`results/m7c_certificate_verification_manifest.json`)**:
  - Sampling (`max_certs=100`) has been completely removed. All **4,034 / 4,034 (100.00%)** holdout certificates (`1,700` on `n16_unseen_holdout_m7c`, `1,246` on `n17_unseen_holdout_m7c`, `1,088` on `n17_unseen_holdout_m7b`) plus **2 / 2** Danzer boundary closure certificates (`idx=0 e=34`, `idx=1 e=33`) passed 128-bit MPFR + exact GMP `mpq_t` verification (`verifier_version: m2-strict-mpfr-v4.1`, `failed = 0`, `not_verified = 0`, 1-to-1 `pc_hex` integrity verified).
- **MPFR Lemma Self-Checks** (all 5 pass with `exit_code: 0`):
  - `--verify-5gon-lemmas`
  - `--verify-p5-chain-lemma`
  - `--verify-6gon-lemmas`
  - `--verify-rattler-lemmas`
  - `--verify-danzer-gram`
- **Automated CI Regression Suite (`tests/test_m7c_contraction.py` + `tests/test_m7c_projection_invariants.py`, wired into `.github/workflows/c-mpfr-regression.yml`)**:
  1. Formal deterministic regression corpus (`tests/fixtures/m7c_regression_fixtures.json`): clean-checkout round-trip (`fixture → m7c_contraction_solver → m2-v4.0 cert → verify_m2_strict_mpfr`) with no silent pass; asserts presence of `E`, `G`, `B`, `K` nodes, asserts `krawczyk_required_n16` fails when Krawczyk is disabled, and asserts feasible positive control is never closed (`certified_closed == 0`).
  2. Real 34-edge Danzer fixture (`tests/fixtures/danzer_34_ball_cert.jsonl`): asserts 128-bit MPFR PASS and compact-JSON stage-tamper rejection (`S3_tree_3d_ia` with `"D"` leaf rejected).
  3. Adversarial negative controls built from genuine accepted certificates preserving identical compact JSON serialization (`separators=(",", ":")`), verifying each single-point tamper is rejected for its intended mathematical reason (including a regression test stripping `"G"` from `gram_node_n17` to guard against the unrecorded-contraction bug).
  4. Projection invariant & negative-control suite (`tests/test_m7c_projection_invariants.py`) and Lean hygiene check (`scripts/verify_lean_ci.sh hygiene`).
