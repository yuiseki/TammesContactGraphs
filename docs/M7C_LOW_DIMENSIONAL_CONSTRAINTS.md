# M7c Track B — Low-Dimensional Spherical Linkage Constraints & Gram Propagation

## 1. Motivation: Why Pure Bisection Stalls on M7b Residuals

Track A (`docs/M7C_RESIDUAL_STRUCTURE.md`) showed that M7b's unresolved residual corpus (`n=16` and `n=17`) is dominated by **low-dimensional spherical linkages**:
- **59.84%** of `n=16` residuals and **62.25%** of `n=17` residuals have `min_hinges <= 2` (1–2 active quadrilateral/pentagon/hexagon hinge parameters after placing the rigid triangulated seed).
- **97.80%** of `n=16` residuals and **100.00%** of `n=17` residuals are *angle-LP infeasible on the active seed*, yet the 3D interval box propagation in M7b (`m2-v3.2`) still fails to close them within 50 ms because pure bisection splits one hinge variable at a time without propagating nonlinear algebraic couplings across shared triangles and 4-point spherical simplices.

M7c introduces three mathematically sound, certificate-producing contraction layers in `scripts/m7c_contraction_solver.c` (`m2-v4.0`), each designed to eliminate branching rather than merely accelerate BnB node throughput.

## 2. Constraint Family 1 — Exact Farkas-Certified LP-OBBT (`CONTRACT_LP` / `"t":"B"`)

At any BnB node with active angle box $B_a = \prod_{k} [\ell_k, u_k]$ and face-sum / vertex-sum linear constraints $A a \le b$:
- For each candidate active hinge variable $a_{k_0}$, the solver computes a nonnegative dual multiplier vector $y \ge 0$ whose reduced cost $r_{k_0} = (A^\top y)_{k_0}$ is strictly positive (upper bound) or strictly negative (lower bound).
- By exact linear duality over $\mathbb{Q}$, any real feasible point $a \in B_a$ with $A a \le b$ satisfies:
  - Upper bound ($r_{k_0} > 0$):
    $$r_{k_0} \cdot a_{k_0} \le y^\top b - \sum_{j \ne k_0} \mathrm{farkasBoxTerm}(r_j, \ell_j, u_j),$$
  - Lower bound ($r_{k_0} < 0$):
    $$r_{k_0} \cdot a_{k_0} \le y^\top b - \sum_{j \ne k_0} \mathrm{farkasBoxTerm}(r_j, \ell_j, u_j) \implies a_{k_0} \ge \frac{y^\top b - \sum_{j \ne k_0} \mathrm{farkasBoxTerm}(r_j, \ell_j, u_j)}{r_{k_0}},$$
    where $\mathrm{farkasBoxTerm}(r, \ell, u) = r \ell$ if $r \ge 0$ and $r u$ if $r < 0$.
- The solver emits a `TNODE_CONTRACT_LP_BOUND` (`"t":"B"`) node carrying the exact sparse dual certificate `y`, variable index `dim`, bound direction `is_ub`, and tightened rational/dyadic bound `B`.
- **Lean 4 formalization**: `farkas_box_upper_bound` and `farkas_box_lower_bound` in `TammesContactGraphs/GlobalOpt/M7cContractionSoundness.lean`.

## 3. Constraint Family 2 — Exact 3-Point & 4-Point Spherical Gram Propagation (`CONTRACT_GRAM` / `"t":"G"`)

Every valid Tammes configuration on $S^2$ with minimum separation $d_{\min} \ge d_D$ ($u = \cos d_{\min} \le \cos d_D$) satisfies exact Euclidean Gram identities on $\mathbb{R}^3$:

1. **Unit-sphere & separation bounds**:
   - Contact edges $(i,j) \in E$: $\langle v_i, v_j \rangle = u$.
   - Non-edges $(i,j) \notin E$: $\langle v_i, v_j \rangle \le u$ (and $\ge -1$).
   - Every placed 3D interval box $v_i \in [x_i] \times [y_i] \times [z_i]$ encloses $\langle v_i, v_j \rangle \in [G_{ij}]$.
2. **3-Point Positive Semidefiniteness (Spherical Triangle Inequality)**:
   For every triple $(i, j, k)$ on $S^2$, the $3 \times 3$ Gram matrix satisfies:
   $$\det G(i,j,k) = 1 + 2 g_{ij} g_{jk} g_{ik} - g_{ij}^2 - g_{jk}^2 - g_{ik}^2 \ge 0.$$
   Solving the quadratic in $g_{ik}$ yields the exact spherical triangle interval:
   $$g_{ik} \in \left[\, g_{ij} g_{jk} - \sqrt{(1 - g_{ij}^2)(1 - g_{jk}^2)},\; g_{ij} g_{jk} + \sqrt{(1 - g_{ij}^2)(1 - g_{jk}^2)} \,\right].$$
   In particular, for a 4-cycle $(a, b, c, d)$ with diagonal $g_{ac}$, both triangles $(a,b,c)$ and $(a,d,c)$ intersect on $g_{ac}$, immediately tightening diagonal intervals and exposing empty intersections without branching.
3. **4-Point Rank-3 Gram Singularity (`gram4_det_eq_zero`)**:
   Because $v_0, v_1, v_2, v_3 \in \mathbb{R}^3$ are linearly dependent, their $4 \times 4$ Gram matrix is identically singular:
   $$\det G(i, j, k, l) = 0.$$
   Given interval enclosures on five of the six pairwise inner products (e.g., an edge-connected 4-vertex subgraph with five known/bounded pairs and one target pair $g_{kl}$), $\det G(i,j,k,l)$ is a quadratic polynomial $A g_{kl}^2 + B g_{kl} + C = 0$ with interval coefficients $[A], [B], [C]$:
   - If $0 \notin [A g_{kl}^2 + B g_{kl} + C]$ over the current interval $[g_{kl}]$, the box is **immediately refuted** (`TNODE_CONTRACT_EMPTY` / `"t":"E"`).
   - Otherwise, outward-rounded interval root enclosure contracts $[g_{kl}]$ (and maps tightened diagonal cosines back to hinge-angle intervals via outward-rounded spherical law of cosines), emitting `TNODE_CONTRACT_GRAM` (`"t":"G"`).
- **Lean 4 formalization**: `gram4_det_eq_zero` in `TammesContactGraphs/GlobalOpt/M7cContractionSoundness.lean` proves $\det G(v_0, v_1, v_2, v_3) = 0$ for all $v : \mathrm{Fin}\,4 \to \mathbb{R}^3$ without `sorry` or custom axioms.

## 4. Constraint Family 3 — Forward-Mode Interval AD & Multivariate Krawczyk (`CONTRACT_KRAWCZYK` / `"t":"K"`)

For closed spherical chains and overconstrained triangulated loops (including 34-edge $G_D$ and 33-edge subgraphs), the contact-distance closure equations form a smooth nonlinear system $F(x) = 0$ ($F: \mathbb{R}^d \to \mathbb{R}^d$) in the active parameters $x = (u, a_1, \dots, a_{d-1})$:
- **Forward-Mode Interval Automatic Differentiation (`DualIval`)**: Every elementary operation (`+`, `-`, `*`, `/`, `sqrt`, `sin`, `cos`, `acos`, 3D cross/dot products, spherical placement) propagates both outward-rounded value intervals and partial-derivative intervals $\partial F_i / \partial x_j$ simultaneously, yielding a rigorous interval Jacobian enclosure $[J] \supseteq \{ D F(\xi) : \xi \in X \}$.
- **Mean-Value + Krawczyk Operator**:
  $$K(X) = c - Y F(c) + (I - Y [J]) (X - c),$$
  where $c = \mathrm{mid}(X)$ and $Y \approx \mathrm{mid}([J])^{-1}$ is an approximate real preconditioner (any matrix $Y \in \mathbb{R}^{d \times d}$ preserves mathematical soundness; $Y$ does not need to be exact or invertible for soundness!).
- Every root $x \in X$ with $F(x) = 0$ satisfies $x \in K(X)$, so:
  - If $K(X) \cap X = \emptyset$, the node is **strictly refuted** (`TNODE_CONTRACT_EMPTY` / `"t":"E"`).
  - Otherwise, $X$ is contracted to $X' = X \cap K(X)$ (`TNODE_CONTRACT_KRAWCZYK` / `"t":"K"`), with quadratic convergence near isolated roots such as the Danzer configuration $P_D$.
- **Lean 4 formalization**: `krawczyk_preserves_zero` and `empty_intersection_refutes` in `TammesContactGraphs/GlobalOpt/M7cContractionSoundness.lean`.

## 5. Track F Assessment — `n=16` Rattler-Aware Contraction

In the canonical M7b baseline (`results/m7b_residual_pilot.json`, `using_n17_unseen_holdout_m7b`), `n=16` accounts for `442,007.0 / 2,856,315.5` (**15.47%**) of remaining M7b candidates, while `n=17` accounts for `2,374,628.8 / 2,856,315.5` (**83.14%**). (An earlier draft erroneously swapped `n=16` and `n=17` and claimed `n=16` was 74%; that error is corrected in `results/m7c_residual_pilot_repaired.json` and `docs/M7C_PRE_MERGE_REPAIR.md`.)

M7c preserves the exact M7b rattler capacity gate (`h(t) = acos(cos(t) / cos(t/2))` and the repaired spherical convex-hull perimeter formula in `docs/M7B_RATTLER_CAPACITY.md`) and applies the full M7c contraction stack (`LP-OBBT` + `Gram` + `Krawczyk`) directly to `n=16` residuals without weakening any rattler soundness condition. Track G (`docs/M7C_VERIFIED_CONTRACTION.md`, `results/m7c_residual_pilot_repaired.json`, and `results/m7c_certificate_verification_manifest.json`) measures the exact 100% independently MPFR-verified closure rate on `n16_unseen_holdout_m7c` (`1,700 / 4,478 = 37.96%`). While `n=16` multi-face rattler disjunction remains a worthwhile secondary research direction, `n=17` (`82.21%` of post-M7c remaining candidates) is the primary residual bottleneck.
