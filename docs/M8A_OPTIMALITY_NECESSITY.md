# M8a Track A — Necessary Optimality Conditions in Lean 4

## 1. Problem Formulation

For $N$ unit vectors $p = (p_1, \dots, p_N) \in (S^2)^N$, the Tammes problem minimizes the maximum pairwise inner product $u$:
$$\min u \quad \text{subject to} \quad p_i \in S^2, \quad \langle p_i, p_j \rangle \le u \;\; (\forall i \neq j).$$
Define the **true contact edge set** at level $u$:
$$E(p, u) = \bigl\{ \{i, j\} \;\big|\; i < j,\; \langle p_i, p_j \rangle = u \bigr\}.$$

## 2. Necessary Equilibrium Stress Theorem

In `TammesContactGraphs/GlobalOpt/M8aOptimalityStress.lean`, we prove without `sorry`, `admit`, or custom axioms:

- **`exists_normalized_nonneg_equilibrium_stress_of_isLocalOptimal`**:
  For any locally optimal spherical code $p : \mathrm{Fin}\,N \to S^2$ at contact level $u \in [0, 1)$, there exists a weight function $w : \mathrm{Fin}\,N \times \mathrm{Fin}\,N \to \mathbb{R}$ on $E(p, u)$ such that:
  1. $w_e \ge 0$ for every $e \in E(p, u)$,
  2. $\sum_{e \in E(p, u)} w_e = 1$,
  3. $\sum_{j : \{i, j\} \in E(p, u)} w_{ij} (p_j - u p_i) = 0$ for every vertex $i \in \mathrm{Fin}\,N$.
- **`isOptimal17_exists_equilibrium_stress`**:
  Specialization to any globally optimal 17-point Tammes configuration `IsOptimal17 p` at `uOpt17` (using `three_fifths_lt_uOpt17` and `uOpt17_bounds` from `Attainment.lean`).
- **`tammes17_m8a_integrated_completeness`**:
  Combines `tammes17_m6_integrated_completeness` with `isOptimal17_exists_equilibrium_stress`, proving the existence of a minimum-edge globally optimal 17-point spherical code satisfying BOTH M6's `AdmissibleL17Pruned` AND M8a's equilibrium stress necessity — without modifying any existing M6 trusted statement (`M6TrustedStatements.lean` SHA-256 unchanged).

## 3. Proof Method Chosen (Hahn-Banach Separation)

Rather than developing general nonsmooth Clarke subdifferential calculus or KKT constraint qualifications, we use finite-dimensional Hahn-Banach separation (`geometric_hahn_banach_point_closed` + `InnerProductSpace.toDual`) in `ConfigSpace N := EuclideanSpace ℝ (Fin N × Fin 3)`:
1. Each contact edge $e = (a, b) \in E(p, u)$ defines its tangential gradient vector `edgeGrad p u e` with block $p_b - u p_a$ at vertex $a$ and $p_a - u p_b$ at vertex $b$.
2. Because $\langle p_b - u p_a, p_a \rangle = u - u = 0$, the gradient is automatically orthogonal to $p_a$.
3. If $0 \notin \mathrm{conv}\{g_e \mid e \in E\}$, Hahn-Banach produces a strict separating direction $v$ with $\langle g_e, v \rangle < 0$ for all $e \in E$. Projecting $v_i$ tangentially to $t_i = v_i - \langle v_i, p_i \rangle p_i$ preserves $\langle p_b, t_a \rangle + \langle p_a, t_b \rangle = \langle g_e, v \rangle < 0$.
4. Moving along $q_i(\varepsilon) = (p_i + \varepsilon t_i)/\|p_i + \varepsilon t_i\|$ for sufficiently small $\varepsilon > 0$ strictly reduces all contact inner products below $u$ while keeping non-contact pairs below $u$ and staying within $\delta$ of $p$, contradicting local optimality.
5. Hence $0 \in \mathrm{conv}\{g_e \mid e \in E\}$; `convexHull_eq` and `Finset.sum_fiberwise_of_maps_to` extract $w_e \ge 0$ with $\sum_e w_e = 1$ and $\sum_e w_e g_e = 0$.

## 4. Strict Soundness Boundaries

- **Necessity only**: Existence of a nonnegative equilibrium stress is a *necessary* condition for optimality, never a sufficient condition.
- **Zero-stress edges & rattlers allowed**: Neither the Lean theorem nor the solver/verifier ever assumes $w_e > 0$ on every edge, imposes a uniform positive lower bound on $w_e$, or requires positive stress at every vertex.
- **True vs. relaxed contact graph**: The theorem applies to the *true* contact graph $E(p, u)$. Consequently, refuting a candidate graph $G$ via stress infeasibility proves `optimality_infeasible` ("no global optimum has true contact graph $G$"), strictly distinguished from `geometrically_infeasible`.

## 5. Axiom Audit

All 7 theorems in `TammesContactGraphs/GlobalOpt/M8aOptimalityStress.lean` are audited in `scripts/AxiomsM8a.lean` (integrated into `scripts/verify_lean_ci.sh`) and depend solely on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
