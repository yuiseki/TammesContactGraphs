# M7c Proof Obligations, TCB Audit & M8 Roadmap

## 1. Kernel-Verified Lean 4 Additions in M7c

- **Module**: `TammesContactGraphs/GlobalOpt/M7cContractionSoundness.lean`
- **Axiom Audit**: `scripts/AxiomsM7c.lean` (integrated into `scripts/verify_lean_ci.sh`, passing both `hygiene` and `axioms` targets with exit code 0)
- **Hygiene**: Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms; all 6 theorems depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

| Theorem | Mathematical Statement | Certificate Node Formalized |
|---|---|---|
| `farkas_box_upper_bound` | If `y >= 0` refutes `A x <= b` on `[lb, ub]` with `x_j <= m`, then every feasible `x` satisfies `x_j > m` | `TNODE_CONTRACT_LP_BOUND` (`"t":"B"`, `d=0`) |
| `farkas_box_lower_bound` | If `y >= 0` refutes `A x <= b` on `[lb, ub]` with `x_j >= m`, then every feasible `x` satisfies `x_j < m` | `TNODE_CONTRACT_LP_BOUND` (`"t":"B"`, `d=1`) |
| `krawczyk_preserves_zero` | Mean-value / Krawczyk operator `K(X) = z0 - C F(z0) + (I - C J_F(X))(X - z0)` encloses every zero `z* in X` of `F(z) = 0` when `F(z*) - F(z0) = J (z* - z0)` with `J in J_F(X)` | `TNODE_CONTRACT_KRAWCZYK` (`"t":"K"`) |
| `empty_intersection_refutes` | If a sound contractor maps `X` to `K(X)` with `X ∩ K(X) = ∅`, then no feasible solution exists in `X` | `TNODE_CONTRACT_EMPTY` (`"t":"E"`) |
| `ContractSplitTree.sound` | Inductive soundness of arbitrary finite trees combining bisections (`U`, `A`, `R`), sound contractions (`B`, `G`, `K`), and refuted/boundary leaves (`L`, `F`, `D`, `E`) | Complete `m2-v4.0` certificate tree |
| `gram4_det_eq_zero` | For any 4 points $p_0, p_1, p_2, p_3 \in \mathbb{R}^3$, the $4 \times 4$ Gram matrix $G_{ij} = \langle p_i, p_j \rangle$ has $\det(G) = 0$ | `TNODE_CONTRACT_GRAM` (`"t":"G"`) |

---

## 2. Proof Obligations & Trusted Computing Base (TCB) Status

| Component | Formal Status | Verification / Audit Mechanism | Remaining Gap |
|---|---|---|---|
| M3–M4 Danzer $N=17$ local optimality ($\delta_{\mathrm{Gram}} = 1/2{,}000{,}000$) | **Lean 4 Kernel-Verified** | `Danzer17/LocalOpt.lean`, `AxiomsM3M4.lean` | None |
| M5 Completeness & Rattler Faces | **Lean 4 Kernel-Verified** | `GlobalOpt/Completeness.lean`, `AxiomsM5.lean` | None |
| M6 15/15 Combinatorial Pruning Theorems | **Lean 4 Kernel-Verified** | `GlobalOpt/M6Completeness.lean`, `AxiomsM6.lean` + statement-match CI | C implementation of `plantri_m6` & E2 filter remains external C TCB |
| M7a P3 (two-circle) & P4 (3-edge chain) | **Lean 4 Kernel-Verified** | `GlobalOpt/M7SoundnessLemmas.lean`, `AxiomsM7a.lean` | P2a/P2b (5-gon), P5 (4-chain), P6 (6-gon) verified in 128-bit MPFR (`--verify-*-lemmas`), not yet in Lean |
| M7b Danzer Gram-Ball Bridge, `SplitTree.sound`, `farkas_box_infeasible` | **Lean 4 Kernel-Verified** | `GlobalOpt/M7bBoundaryAndCert.lean`, `AxiomsM7b.lean` | Track D `cap(6-gon) <= 1` perimeter inequality verified in 128-bit MPFR (`--verify-rattler-lemmas`), not yet in Lean |
| M7c OBBT Farkas, Krawczyk, `ContractSplitTree.sound`, `gram4_det_eq_zero` | **Lean 4 Kernel-Verified** | `GlobalOpt/M7cContractionSoundness.lean`, `AxiomsM7c.lean` | Concrete 128-bit MPFR forward-mode AD & Gram-4 quadratic root arithmetic remain in `verify_m2_strict_mpfr.c` |
| Certificate Verifier (`scripts/verify_m2_strict_mpfr.c`) | **External Reference TCB (Zero Search)** | 128-bit outward-rounded MPFR + exact GMP `mpq_t` Farkas; **300/300 (100%)** unseen holdouts + **2/2** Danzer certs + adversarial tamper-rejection CI (`tests/test_m7b_closure.py`, `tests/test_m7c_contraction.py`, `.github/workflows/c-mpfr-regression.yml`) | Final machine-checked proof would eventually replace or translate `verify_m2_strict_mpfr.c` checks into Lean or a verified checker |
| Fast Contraction Solver (`scripts/m7c_contraction_solver.c`) | **Untrusted Hint Generator (Outside TCB)** | Every output certificate is independently re-verified by `verify_m2_strict_mpfr.c` | None for soundness; performance & closure rate drive remaining residual count |

---

## 3. Honest Gate Assessment: Why M7c Is `NO-GO`

The M7c mission set explicit quantitative gates:
- **GO**: $\ge 90\%$ overall residual reduction (`<= 285,632` remaining)
- **CONDITIONAL GO**: $\ge 50\%$ overall residual reduction (`<= 1,428,158` remaining)
- **NO-GO**: $< 50\%$ overall residual reduction

On disjoint unseen holdouts (`n16_unseen_holdout_m7c`, `n17_unseen_holdout_m7c`, `n17_unseen_holdout_m7b`), `m2-v4.0` achieves:
- **37.94%** closure on `n=16` M7b residuals (`2,114,953` → `1,312,519`),
- **38.85%** closure on `n=17` M7b residuals (`700,846` → `428,562`),
- **37.63%** overall reduction (`2,856,316` → `1,781,598`),
- **2 / 40** convex E2-eligible Danzer spanning subgraphs closed into the Lean-certified $\delta_{\mathrm{Gram}}$ ball (`e=34` and `e=33` idx=1, both 100% MPFR-verified).

Because `37.63% < 50%` and 38 of 40 Danzer convex spanning subgraphs still hit the 32,768-node budget, M7c is honestly assessed as **NO-GO** for production enumeration.

---

## 4. Technical Bottlenecks & Recommended M8 Directions

M7c clearly isolated what works and what is still missing:

1. **Gram-Matrix Contraction Proved the Core Thesis, But 4-Point Local Tuples Saturate Around ~45%**:
   - `CONTRACT_GRAM` alone closed `37%–47%` of the hardest M7b residuals and proved ~14% of them at the root with **zero branching**.
   - Unresolved residuals are predominantly **globally rigid or 1–2 DOF linkages** where every individual 4-point minor $\det G_{a,b,c,d} = 0$ is locally consistent on wide boxes, even though the full $n \times n$ Gram matrix has **no PSD rank-3 completion** (`G >= 0, rank(G) <= 3`).
   - **M8 Target A (Dual-Certified SDP / Eigenspace Gram Relaxation)**: Add a sound **semidefinite / Schur-complement / rank-3 witness** contractor (`TNODE_SDP_LEAF` with exact rational/MPFR Cholesky dual certificate $Y \succeq 0$ proving $\langle Y, G \rangle < 0$ for all feasible Gram matrices $G$). A dual PSD certificate is zero-search verifiable in 128-bit MPFR (via rigorous Cholesky / Gershgorin lower bound on $\lambda_{\min}(Y)$) and captures global multi-face inconsistency without branching.

2. **`n=16` Multi-Face Rattler Disjunction (74% of Remaining Pool)**:
   - `1,312,519` of the `1,781,598` remaining graphs are `n=16` (`k=1` rattler) with `f6 + f7 >= 2`, where `PF_RATTLER_OCC` is currently inactive.
   - **M8 Target B (`TNODE_SPLIT_RATTLER_FACE`)**: Branch on which 6-gon or 7-gon hosts the rattler (`f6 + f7` branches, typically 2–3), activating both the occupied-face angle-sum lower bound and explicit 17th-point Gram separation constraints inside the chosen face.

3. **Danzer 38 Remaining Convex Spanning Subgraphs (`e = 29..33`)**:
   - On `e=34` and `e=33` (idx=1), `CONTRACT_KRAWCZYK` collapsed the entire neighborhood of $X_D$ into **1 Danzer leaf**, while `2,502–3,630` LP leaves and `21k–31k` BnB nodes were spent refuting the **far-from-$X_D$** region of $[3/5, u_D]$.
   - For `e <= 32`, deleting 2–5 edges creates 1–3 additional continuous hinge DOFs, so the far-from-$X_D$ region exceeds 32,768 nodes before Krawczyk can even engage.
   - **M8 Target C (Exact Symmetry-Reduced Danzer Subgraph Closure)**: Exploit the $D_{2d}$ symmetry of $G_D$, stronger 6-gon/7-gon angle-sum / SDP cuts in the far-from-$X_D$ region, and multi-root Krawczyk / interval-Newton with higher node budgets specifically for the finite 38-graph Danzer boundary set (which is a fixed $O(1)$ set, not $O(10^6)$).
