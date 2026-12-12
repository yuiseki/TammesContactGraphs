# M7b Track C: Danzer $N=17$ Boundary Resolution

## 1. Problem Statement

Danzer's optimal 17-point spherical code $X_D$ (edge cosine $u_D \approx 0.62809441507089$) has a 34-edge contact graph $G_D$ (`f3=8, f4=11`, `max_face_angle_at_XD = 129.5365°`). Any sound global-optimality refuter MUST NEVER refute $G_D$ or any spanning subgraph $H \subseteq G_D$ whose faces remain strictly convex at $X_D$, because $X_D$ itself is a valid feasible realization at $u = u_D$. Consequently, a complete global proof must:
1. Classify all spanning subgraphs of $G_D$ that can appear in the E2 enumeration stream;
2. Verify zero false refutations on all convex-at-$X_D$ spanning subgraphs; and
3. Connect the neighborhood of $X_D$ directly to M4's kernel-verified local optimality theorem (`TammesContactGraphs.Danzer17.danzer17_gram_bridge_local_optimality`) via a certified Gram-ball leaf (`TNODE_DANZER_BALL`).

## 2. Track C1 & C2: Finite Classification & Exact $X_D$-Convexity Audit

Script: `scripts/classify_danzer_subgraphs.py` -> `results/m7b_danzer_subgraphs.json`

- **Edge structure of $G_D$**: 34 edges total; **12 locked edges** (incident to degree-3 vertices, undeletable under $\delta(G) \ge 3$) and **22 deletable edges**.
- **Spanning subgraphs with $\delta(H) \ge 3$**:
  - 7,004 labeled spanning subgraphs
  - **1,610** non-isomorphic spanning subgraph classes
  - 1,038 pass the E2 combinatorial filter
  - 418 pass E2 + `pf=255`
- **Exact convexity at $X_D$** (`max_face_angle_at_XD < 180°`):
  - Exactly **36** isomorphism classes are strictly convex at $X_D$ (exported to `build/danzer_36_convex.pc`):
    - $e = 34$: 1 (full Danzer graph $G_D$)
    - $e = 33$: 3
    - $e = 32$: 12
    - $e = 31$: 12 (includes the `n17_holdout_sample` `shard=8500, idx=5603` feasible candidate observed in M6f/M7a)
    - $e = 30$: 7
    - $e = 29$: 1
- **Positive-control soundness check**: **0 / 36** convex-at-$X_D$ Danzer spanning subgraphs are refuted by M6f (`pf=0`), M7a (`pf=255`), or M7b (`m7b_residual_solver`, `pf=511`, `--danzer-ball` OFF).

## 3. Track C3: Quantitative Local Optimality Bridge (M4 -> M7b Lean 4)

In M4 (`TammesContactGraphs/Danzer17/LocalOpt.lean`), the kernel-verified theorem `danzer17_gram_bridge_local_optimality` establishes that for any 17-point unit-sphere code $q : \mathrm{Fin}\,17 \to \mathbb{R}^3$ with $\langle q_i, q_j \rangle \le u_D$ ($i \neq j$), if there exists a vertex permutation $\sigma \in S_{17}$ such that
$$\forall i, j \in \mathrm{Fin}\,17, \quad \bigl|\langle q_i, q_j \rangle - \langle X_D(\sigma(i)), X_D(\sigma(j)) \rangle\bigr| \le \delta_{\mathrm{Gram}} = \frac{1}{2{,}000{,}000},$$
then $q$ is rigidly congruent to $X_D$ (`SameO3Perm q X_D ∧ SameSO3Perm q X_D`).

In M7b Track F (`TammesContactGraphs/GlobalOpt/M7bBoundaryAndCert.lean`), we proved:
- `danzer17_inner_0_1`: $\langle X_D(0), X_D(1) \rangle = u_D$;
- `danzer17_gram_ball_equiv_XD`: direct bridge to M4;
- `danzer17_gram_ball_no_strict_improvement`: **no** 17-point unit-sphere code inside the $\delta_{\mathrm{Gram}}$ Gram ball around $X_D \circ \sigma$ can satisfy $\forall i \neq j,\; \langle q_i, q_j \rangle < u_D$.

All 3 theorems are kernel-checked in Lean 4 with `[propext, Classical.choice, Quot.sound]` only (audited by `scripts/AxiomsM7b.lean`).

## 4. Track C4: Certified `TNODE_DANZER_BALL` Leaf Protocol

Both `scripts/m7b_residual_solver.c` (`--danzer-ball`) and the independent 128-bit MPFR verifier `scripts/verify_m2_strict_mpfr.c` implement the explicit Danzer Gram-ball leaf:
- JSON encoding: `{"t":"D","s":[sigma_0,...,sigma_16]}` inside a certificate with `"stage":"S3_danzer_ball_tree"`.
- Verifier checks (`check_danzer_gram_ball_mpfr`):
  1. `stage == "S3_danzer_ball_tree"` (never permitted in ordinary refutation certificates);
  2. `g->n == 17` and all 17 vertices are placed in 128-bit MPFR (`placed == (1U << 17) - 1U`);
  3. `sigma` is a valid bijection on `0..16`;
  4. Exact 128-bit MPFR algebraic construction of $X_D$ from Danzer's minimal polynomial $P_{17}(u) = 0$ and exact Gram matrix enclosures $G_{X_D}[\sigma(i)][\sigma(j)]$;
  5. For every pair $i < j$, outward-rounded $\max |\mathrm{dot}(p_i, p_j) - G_{X_D}[\sigma(i)][\sigma(j)]| \le 1/2{,}000{,}000$ (`G_DELTA_GRAM_DANZER`, rounded downward in MPFR).
- **Current boundary status**: The algebraic/Lean bridge, 128-bit MPFR Gram-ball leaf verifier, and tamper-rejection tests are complete. Full automatic closure of all 36 convex-at-$X_D$ subgraphs over the full $[3/5, u_D]$ domain (splitting away from $X_D$ until every non-Danzer sub-box is refuted and every Danzer-adjacent sub-box contracts inside $\delta_{\mathrm{Gram}} = 1/2{,}000{,}000$) requires dedicated high-precision interval Newton contraction near $X_D$ and is scoped as a targeted follow-up task.
