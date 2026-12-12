# M8a Track B — Gram-Space Equilibrium Stress Projection & Interval-Coefficient Stress LP

## 1. Gram-Space Projection of the Equilibrium Equations

Starting from the Track A equilibrium condition for every vertex $i \in \{0, \dots, N-1\}$,
$$\sum_{j : \{i, j\} \in E} w_{ij} (p_j - u p_i) = 0,$$
taking the inner product with every vertex $p_k$ ($k \neq i$) yields a family of $N(N-1)$ homogeneous linear equations in the edge stress vector $w \in \mathbb{R}_{\ge 0}^{|E|}$:
$$\sum_{j \in N(i)} w_{ij} \bigl( G_{jk} - u G_{ik} \bigr) = 0, \qquad G_{ab} := \langle p_a, p_b \rangle.$$
Because $G$ is rotationally invariant, this system eliminates all $SO(3)$ symmetry and depends **solely** on $u$ and the Gram matrix $G$.

### Exact Simplification for Contact Pairs $\{i, k\} \in E$

When $\{i, k\} \in E$, we know $G_{ik} = u$ and $G_{kk} = 1$, so the $(i, k)$ equation simplifies without interval dependency inflation to:
$$(1 - u^2) w_{ik} + \sum_{j \in N(i) \setminus \{k\}} (G_{jk} - u^2) w_{ij} = 0.$$
This exact algebraic simplification is formally proved in `TammesContactGraphs/GlobalOpt/M8aOptimalityStress.lean` (`gram_equilibrium_stress_necessary` and `gramStressCoeff_of_contact`).

## 2. Outward-Rounded Interval Gram Matrix Reuse

Rather than building a separate Gram enclosure, M8a directly reuses and strengthens M7c's outward-rounded interval Gram matrix `G[i][j]` inside `contract_gram` (both in `scripts/m8a_stress_solver.c` and in 128-bit MPFR in `scripts/verify_m2_strict_mpfr.c`):
1. Face corner angles $\theta \in [0, \pi]$ propagate to 2-hop Gram entries $G_{wb} = u^2 + (1 - u^2)\cos\theta$.
2. **Cyclic vertex-star 2-sector sum (`step 1b`)**: For any vertex $v$ of degree $\ge 4$ with consecutive sector angles $\theta_r, \theta_{r+1}$, the angle between neighbors $j_r$ and $j_{r+2}$ is enclosed by $\theta_r + \theta_{r+1} \in [0, 2\pi]$, tightening $G_{j_r, j_{r+2}}$ via outward-rounded `cos([0, 2\pi])`.
3. 3-point PSD triangle inequalities ($\det G_{a,b,c} \ge 0$), 4-point rank-3 determinant contractions ($\det G_{a,b,c,d} = 0$), and placed 3D interval dot products refine `G[i][j]`.

## 3. Interval-Coefficient Stress LP & Exact Rational Farkas Dual

For each ordered pair $(i, k)$ ($i \neq k$) and each sign $s \in \{0, 1\}$, we form the canonical row index `cr = 2 * (i * n + k) + s`:
- Let $C_{(i,k), e} \in [\underline{C}_{(i,k), e}, \overline{C}_{(i,k), e}]$ be the interval enclosure of edge $e$'s coefficient in row $(i, k)$.
- For $s = 0$ (positive sign), the worst-case lower bound is $\underline{C}_{(i,k), e}$.
- For $s = 1$ (negative sign), the worst-case lower bound is $-\overline{C}_{(i,k), e}$.

**Theorem (`interval_stress_lp_signed_sound` in Lean 4)**:
If there exists a nonnegative rational dual vector $y \ge 0$ supported on canonical rows $(i, k, s)$ such that for **every** edge $e \in E$,
$$c_e := \sum_{r} y_r \cdot \underline{C}^{\text{signed}}_{r, e} > 0,$$
then NO configuration in the interval Gram box can admit a normalized nonnegative equilibrium stress ($w \ge 0$, $\sum_{e \in E} w_e = 1$).

In `scripts/m8a_stress_solver.c`, the producer searches for such a dual via a lightweight Phase-I simplex / Farkas dual LP over the interval-enclosed matrix and **immediately self-verifies** the dual before emitting a certificate. In `scripts/verify_m2_strict_mpfr.c`, the independent verifier recomputes `G[i][j]` in 128-bit MPFR and checks $c_e > 0$ for all $e \in E$ in **100% exact GMP `mpq_t` rational arithmetic**.
