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
| Certificate Verifier (`scripts/verify_m2_strict_mpfr.c`) | **External Reference TCB (Zero Search, NOT Lean-Verified)** | 128-bit outward-rounded MPFR + exact GMP `mpq_t` Farkas (`m2-strict-mpfr-v4.1`); **4,034/4,034 (100%)** full unsampled holdouts + **2/2** Danzer certs + clean-checkout CI round-trip & adversarial tamper-rejection (`tests/test_m7c_contraction.py`) | Abstract Lean theorems do not formally verify the C/MPFR verifier; final machine-checked proof requires bridging or translating checks into Lean |
| Fast Contraction Solver (`scripts/m7c_contraction_solver.c`) | **Untrusted Hint Generator (Outside TCB)** | Every output certificate is independently re-verified by `verify_m2_strict_mpfr.c` | None for soundness; performance & closure rate drive remaining residual count |

## 3. Five Independent Judgments (Replacing Single Mechanical Gate)

Canonical repaired results (`results/m7c_residual_pilot_repaired.json`, `results/m7c_certificate_verification_manifest.json`):
- **100% independently MPFR-verified closure on fresh unseen holdouts**:
  - `n16_unseen_holdout_m7c`: **37.96%** (`1,700 / 4,478`; canonical M7b `442,007` → `274,206`),
  - `n17_unseen_holdout_m7c`: **38.91%** (`1,246 / 3,202`; canonical M7b `2,374,629` → `1,450,585`),
  - Overall reduction: **38.23%** (`2,856,315.5` → `1,764,471.2`; **`82.21%` remaining at `n=17`**, **`15.54%` at `n=16`**).
- **Independent Judgments**:
  1. **Production Enumeration Readiness**: **NO-GO** (`~1,764,471` unresolved candidates and `38/40` Danzer classes remain open).
  2. **Contraction Architecture Validity**: **VALIDATED** (`4,034/4,034` holdouts + `2/2` Danzer certs 100% MPFR-verified; `0/40` false refutations).
  3. **Gram Propagation Research Continuation**: **CONDITIONAL GO** (`CONTRACT_GRAM` drives almost all M7c residual closure gains).
  4. **Danzer Boundary Closure Status**: **PARTIAL PILOT** (`2/40` classes, `3/141` labeled verified as *no strict improvement over $u_D$*).
  5. **Remaining Proof Obligations**: **OPEN** (unresolved tail, `38/40` Danzer classes, and C/MPFR verifier TCB bridge).

## 4. Technical Bottlenecks & Recommended Post-Repair Research Directions (P5)

1. **`n=17` Global Gram / Rigidity Tail (`82.21%` of Remaining Pool — Primary Priority)**:
   - `1,450,585` of the `1,764,471` remaining candidates are at `n=17` (`k=0`, no rattlers).
   - Local 4-point Gram propagation (`CONTRACT_GRAM`) saturates around `~39%–47%` because remaining `n=17` linkages are locally 4-point consistent while globally lacking a PSD rank-$\le 3$ Gram completion.
   - **Next Minimal Mission**: Make Gram-only the default fast path for general residuals (reserving Krawczyk for targeted low-DOF / boundary cases), and evaluate **higher-order global Gram / Schur-complement propagation** and **exact dual-certified PSD/SDP rank-$\le 3$ infeasibility witnesses** (`Y ≽ 0` verifiable in 128-bit MPFR).

2. **`n=16` Multi-Face Rattler Disjunction (`15.54%` of Remaining Pool — Secondary Priority)**:
   - `274,206` remaining candidates are at `n=16` (`k=1` rattler) with `f6 + f7 >= 2`, where `PF_RATTLER_OCC` is currently inactive.
   - `TNODE_SPLIT_RATTLER_FACE` remains a clean, worthwhile secondary improvement, but is no longer misclassified as 74% of the pool.

3. **Danzer 38 Remaining Convex Spanning Subgraphs (`e = 29..33`, Finite $O(1)$ Set)**:
   - Deleting 2–5 edges from $G_D$ creates 1–5 continuous deformation DOFs; closing the remaining 38 classes requires symmetry reduction ($D_{2d}$), stronger far-from-$X_D$ cuts, and strict-improvement / underdetermined-manifold contraction near $P_D$.
