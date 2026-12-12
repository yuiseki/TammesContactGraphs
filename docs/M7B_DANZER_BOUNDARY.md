# M7b Track C: Danzer $N=17$ Boundary Resolution

## 1. Problem Statement

Danzer's optimal 17-point spherical code $X_D$ (edge cosine $u_D \approx 0.6280944150700216$) has a 34-edge contact graph $G_D$ (`f3=8, f4=11`, `max_face_angle_at_XD = 129.5365°`). Any sound global-optimality refuter MUST NEVER refute $G_D$ or any spanning subgraph $H \subseteq G_D$ whose faces remain strictly convex at $X_D$, because $X_D$ itself is a valid feasible realization at $u = u_D$. Consequently, a complete global proof must:
1. Classify all spanning subgraphs of $G_D$ that can appear in the E2 enumeration stream using **exact rational interval arithmetic** (zero floating-point heuristics);
2. Verify zero false refutations on all convex-or-unknown-at-$X_D$ spanning subgraphs; and
3. Connect the neighborhood of $X_D$ directly to M4's kernel-verified local optimality theorem (`TammesContactGraphs.Danzer17.danzer17_gram_bridge_local_optimality`) via a fail-closed, 128-bit MPFR + exact GMP `mpq_t` verified Gram-ball leaf (`TNODE_DANZER_BALL`).

## 2. Track C1 & C2: Deterministic Exact-Rational Classification & Soundness Audit

Script: `scripts/classify_danzer_subgraphs.py` -> `results/m7b_danzer_subgraphs.json` + `build/danzer_36_convex.pc`

`scripts/classify_danzer_subgraphs.py` deterministically regenerates both `results/m7b_danzer_subgraphs.json` and `build/danzer_36_convex.pc` on a clean checkout (auto-building `independent_class_filter_m6_fast` and `m2_geometric_refuter_v2` if absent) and records every pipeline stage separately:

1. **Spanning-subgraph enumeration**:
   - $G_D$ has 34 edges total: **12 locked edges** (incident to degree-3 vertices, undeletable under $\delta(H) \ge 3$) and **22 deletable edges**.
   - Exact branch-and-bound (`27,562` nodes) yields **7,004** labeled 2-connected spanning subgraphs with $\delta(H) \ge 3$ and $\max f \le 7$.
2. **Isomorphism classification**:
   - Exact backtracking graph isomorphism partitions the 7,004 labeled subgraphs into **1,610** distinct isomorphism classes (canonically sorted by `(-e, pc_hex)`).
3. **E2 eligibility**:
   - **1,038** isomorphism classes (`4,708` labeled subgraphs) pass `independent_class_filter_m6_fast --mode production`; `572` are pruned by E2.
4. **Exact rational interval convexity proof at $X_D$** (`fractions.Fraction`, zero floating point):
   - Starts from Lean 4 `TammesContactGraphs/Danzer17/Root.lean` `J_D = [628094415070/10^12, 628094415071/10^12]`, performs 50 exact rational bisection steps of $P_{17}(u)$ (width $\approx 8.882 \times 10^{-28}$), and evaluates all 17 coordinates $X_D(0..16)$ matching `Coords.lean` 1-to-1 with 80-bit exact verified rational `sqrt` bounds.
   - For **every labeled member** of every isomorphism class and every face $F$ of $H$, evaluates the exact spherical turn determinant $\det(v_i, v_{i+1}, v_k)$ across all edges $(v_i, v_{i+1})$ and remaining vertices $v_k$ of $F$.
   - Classification rule (fail-closed): `"convex"` iff every determinant interval has `hi < 0`; `"nonconvex"` iff some determinant interval has `lo > 0`; `"unknown"` otherwise. Any `"unknown"` class is **never excluded** from `build/danzer_36_convex.pc`.
   - **Results on all 1,610 classes**: `40` convex, `1,570` nonconvex, `0` unknown.
   - **Results on the 1,038 E2-eligible classes**: **`40` convex**, `998` nonconvex, **`0` unknown** (all `40` retained in `build/danzer_36_convex.pc`, deterministic SHA-256 `c6a4fcd30178eb0edaa0211463c6eb64ad83a145b47111541ee69146c5fd3a4f`):
     - $e = 34$: 1 (full Danzer graph $G_D$)
     - $e = 33$: 3
     - $e = 32$: 12
     - $e = 31$: 14 (includes the `n17_holdout_sample` `shard=8500, idx=5603` feasible candidate observed in M6f/M7a)
     - $e = 30$: 9
     - $e = 29$: 1
   - **Soundness catch vs. earlier 36-class count**: Checking *every* labeled realization uncovered **5 mixed isomorphism classes** (2 at $e=31$, 3 at $e=30$) where two non-equivalent edge-deletion sets in $G_D$ yield isomorphic graphs—one strictly convex at $X_D$ (`min_margin = +0.0247908941`) and one non-convex at $X_D$. The earlier ad-hoc check inspected only the first representative of each isomorphism class, unsoundly dropping 4 genuinely convex classes. The repaired classifier aggregates conservatively across all labeled realizations and upgrades the stored representative in `build/danzer_36_convex.pc` to a strictly convex realization.
   - **Positive-control soundness check**: **0 / 40** convex-at-$X_D$ Danzer spanning subgraphs are refuted by M6f (`pf=0`), M7a (`pf=255`), or M7b (`m7b_residual_solver`, `pf=511`, `--danzer-ball` OFF).

## 3. Track C3: Quantitative Local Optimality Bridge (M4 -> M7b Lean 4)

In M4 (`TammesContactGraphs/Danzer17/LocalOpt.lean`), the kernel-verified theorem `danzer17_gram_bridge_local_optimality` establishes that for any 17-point unit-sphere code $q : \mathrm{Fin}\,17 \to \mathbb{R}^3$ with $\langle q_i, q_j \rangle \le u_D$ ($i \neq j$), if there exists a vertex permutation $\sigma \in S_{17}$ such that
$$\forall i, j \in \mathrm{Fin}\,17, \quad \bigl|\langle q_i, q_j \rangle - \langle X_D(\sigma(i)), X_D(\sigma(j)) \rangle\bigr| \le \delta_{\mathrm{Gram}} = \frac{1}{2{,}000{,}000},$$
then $q$ is rigidly congruent to $X_D$ (`SameO3Perm q X_D ∧ SameSO3Perm q X_D`).

In M7b Track F (`TammesContactGraphs/GlobalOpt/M7bBoundaryAndCert.lean`), we proved:
- `danzer17_inner_0_1`: $\langle X_D(0), X_D(1) \rangle = u_D$;
- `danzer17_gram_ball_equiv_XD`: direct bridge to M4;
- `danzer17_gram_ball_no_strict_improvement`: **no** 17-point unit-sphere code inside the $\delta_{\mathrm{Gram}}$ Gram ball around $X_D \circ \sigma$ can satisfy $\forall i \neq j,\; \langle q_i, q_j \rangle < u_D$.

All 3 theorems are kernel-checked in Lean 4 with `[propext, Classical.choice, Quot.sound]` only (audited by `scripts/AxiomsM7b.lean`).

## 4. Track C4: Fail-Closed `TNODE_DANZER_BALL` Verifier & Positive Acceptance

Both `scripts/m7b_residual_solver.c` (`--danzer-ball`) and the independent 128-bit MPFR verifier `scripts/verify_m2_strict_mpfr.c` implement the explicit Danzer Gram-ball leaf:
- JSON encoding: `{"t":"D","s":[sigma_0,...,sigma_16]}` inside a certificate with `"stage":"S3_danzer_ball_tree"`.
- **Exact GMP `mpq_t` root isolation & 128-bit MPFR Gram enclosure (`init_danzer_gram_mpfr`)**:
  1. Isolates $u_D$ via 80 exact GMP `mpq_t` bisection steps of $P_{17}(u)$ starting from Lean 4 `Root.lean` `J_D = [628094415070/10^12, 628094415071/10^12]` (verifying exact sign change $P_{17}(\text{lo}) < 0 < P_{17}(\text{hi})$ in `mpq_t`).
  2. Converts $[u_{\mathrm{lo}}, u_{\mathrm{hi}}]$ outward into 128-bit MPFR and evaluates all 17 coordinates matching `Coords.lean` 1-to-1 using fail-closed outward-rounded MPFR interval operations (explicitly rejecting NaN/Inf, division intervals straddling 0, or negative square-root lower bounds).
  3. Standalone self-check (`./build/verify_m2_strict_mpfr --verify-danzer-gram`, `1.193 ms`) certifies `ok: true`, `diag_encloses_1: true`, `gram_01_encloses_uD: true`, and `max_gram_interval_width = 3.222e-34` ($\ll \delta_{\mathrm{Gram}} = 5 \times 10^{-7}$).
- **Leaf verification (`check_danzer_gram_ball_mpfr`)**:
  1. Requires `stage == "S3_danzer_ball_tree"` (never permitted in ordinary refutation certificates);
  2. Requires `g->n == 17` and all 17 vertices placed with finite 128-bit MPFR intervals (`placed == (1U << 17) - 1U`);
  3. Requires `sigma` to be a valid bijection on `0..16`;
  4. Checks outward-rounded $\max_{i < j} |\mathrm{dot}(p_i, p_j) - G_{X_D}[\sigma(i)][\sigma(j)]| \le 1/2{,}000{,}000$ (with `delta` rounded downward in MPFR, and fail-closed on any NaN/Inf).
- **Verified positive `S3_danzer_ball_tree` acceptance**:
  - Tested end-to-end in `tests/test_m7b_closure.py`: a genuine `S3_danzer_ball_tree` certificate for the full Danzer contact graph $G_D$ (`seed = [6, 14]`, `sigma = [0..16]`) partitioning $[3/5, 628094415072/10^{12}]$ into non-Danzer refutation leaves (`"L"`) on $[3/5, u_D - 10^{-8}]$ and Danzer Gram-ball leaves (`"D"`) on $[u_D - 10^{-8}, u_{\mathrm{hi}}]$ is **accepted** (`passed: 1, failed: 0`, `rc = 0`, `~303 ms`) by `verify_m2_strict_mpfr`, while mutating `sigma` or changing `stage` to `S3_tree_3d_ia` is strictly rejected.
- **Current boundary status**: The algebraic/Lean bridge, fail-closed 128-bit MPFR Gram-ball verifier, exact 40-class convex classification, positive `S3_danzer_ball_tree` acceptance, and tamper-rejection tests are complete. Automatic solver closure of all 40 convex-at-$X_D$ subgraphs over $[3/5, u_D]$ requires dedicated high-precision interval Newton contraction near $X_D$ and is scoped as a targeted follow-up task.
