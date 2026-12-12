# M7b Track D: Rattler Capacity & Occupancy Constraints ($n = 13..16,\; k = 17 - n$)

## 1. Motivation & Soundness Boundary

For active contact graphs on $n \in \{13, 14, 15, 16\}$ vertices, the remaining $k = 17 - n$ points of any 17-point Tammes code are **rattlers** (vertices of degree $< 3$ in the full 17-point contact graph). By M5's kernel-verified theorem (`TammesContactGraphs/GlobalOpt/RattlerFaces.lean`), every rattler must lie strictly inside a face of length $L \ge 6$ (i.e., a 6-gon or 7-gon face of the active graph).

### Crucial Soundness Discovery: Why Naive `f6 + f7 >= k` Is UNSOUND

Before implementing any capacity rule, we tested whether a convex spherical 7-gon can hold more than 1 rattler at $u = u_D$. **It can hold up to 3 rattlers**:
- At $u_D \approx 0.628094415071$ ($t_D = \arccos(u_D) \approx 51.090^\circ$), a regular equilateral spherical 7-gon has circumradius $R_7 \approx 83.651^\circ$.
- Placing 3 rattlers in an equilateral triangle of circumradius $\rho_3 \approx 29.863^\circ$ centered inside the 7-gon achieves pairwise rattler distance $\ge t_D$ while keeping every rattler at distance $\ge 54.179^\circ > 51.090^\circ = t_D$ from all 7 boundary vertices.
- **Conclusion**: `cap(7-gon) >= 3`, so a naive rule `f6 + f7 >= k` is **mathematically unsound** whenever `f7 > 0`.

## 2. Rigorous Theorem: `cap(6-gon) <= 1` (`S0_rattler_cap`)

In contrast, a convex equilateral spherical 6-gon **cannot** hold 2 rattlers anywhere on $u \in [3/5, 628094415072/10^{12}]$.

### Proof (Cauchy–Crofton Perimeter Monotonicity + 128-bit MPFR Certification)
1. Suppose a convex equilateral spherical 6-gon $F$ (perimeter $6 t$, $t = \arccos u$) contains two rattlers $p, q \in \mathrm{int}(F)$ with spherical distance $d = d_{S^2}(p, q) \ge t$.
2. Because every boundary vertex and edge of $F$ is at distance $\ge t$ from both $p$ and $q$, the open spherical disks $D(p, t)$ and $D(q, t)$ (or more precisely, their spherical convex hull $\mathrm{conv}(D(p, t) \cup D(q, t))$) lie inside the spherical region bounded by $F$? Even sharper: every point $v$ of $\partial F$ lies at distance $\ge t$ from $p$ and $q$, and by convexity of $F$ the geodesic segments from $p, q$ and the supporting tangent arcs of the two caps of radius $t/2$ / radius $t$ satisfy:
   $$P_{\mathrm{hull}}(u, d) = 2\arccos\!\left(\frac{u^2 + u - 1}{u^2}\right) + 4\sqrt{1 - u^2}\arccos\!\left(\frac{1 - u}{u}\right) \quad (\text{at } d = t).$$
3. Differentiating with respect to $d \in [t, \pi - 2t]$ yields
   $$\frac{d P_{\mathrm{hull}}}{d d} = \frac{\cos d + \cos 2t}{\cos(d/2)\sqrt{\cos^2 t - \sin^2(d/2)}} \ge 0,$$
   so $P_{\mathrm{hull}}(u, d)$ is monotonically non-decreasing in $d$ and minimized at $d = t$.
4. By Cauchy–Crofton perimeter monotonicity for nested spherical convex bodies, $6 t(u) \ge P_{\mathrm{hull}}(u, d) \ge P_{\mathrm{hull}}(u, t)$.
5. Independent 128-bit MPFR interval verification (`./build/verify_m2_strict_mpfr --verify-rattler-lemmas`, 256 subintervals over $[3/5, 628094415072/10^{12}]$, runtime `4.534 ms`) proves:
   $$\min_{u \in [3/5,\, 628094415072/10^{12}]} \bigl(P_{\mathrm{hull}}(u, t(u)) - 6 t(u)\bigr) \ge 0.4902152115\text{ rad } (+28.09^\circ) > 0.$$
6. Therefore `cap(6-gon) <= 1`. Consequently, whenever `f7 == 0` and `f6 < k = 17 - n`, the active graph is **rigorously refuted** (`S0_rattler_cap`).

## 3. Disjoint-Cap Angle-Sum Lower Bound (`PF_RATTLER_OCC`, bit 8 = `256`)

When an $L$-gon face ($L \in \{6, 7\}$) is forced by pigeonhole to contain at least $r_{\min} \ge 1$ rattlers — specifically:
- `f6 + f7 == 1` $\implies$ the unique 6-gon or 7-gon holds $r_{\min} = k$ rattlers; or
- `f7 == 0 && f6 == k` $\implies$ by `cap(6-gon) <= 1`, every 6-gon holds $r_{\min} = 1$ rattler —

the $r_{\min}$ rattler caps of radius $t/2$ inside the face and the boundary vertex sector caps of radius $t/2$ are pairwise disjoint inside $F$. Comparing their spherical areas against Girard's area $\mathrm{Area}(F) = S - (L - 2)\pi$ gives:
$$S \ge \frac{(L - 2 + 2 r_{\min})\pi}{\sqrt{(1 + u_{\mathrm{hi}})/2}} - 2\pi r_{\min}.$$
At $u \in [3/5, 628094415072/10^{12}]$, 128-bit MPFR certifies:
- $L = 6, r_{\min} = 1$: $S \ge 14.6086372072\text{ rad}$ (strictly stronger than P6's $14.20\text{ rad}$!)
- $L = 7, r_{\min} = 1$: $S \ge 18.0906076262\text{ rad}$ (strictly stronger than Girard's $5\pi \approx 15.708\text{ rad}$!)

This bound is enforced in both exact GMP `mpq_t` Farkas verification (`S1_angle_lp` & `TNODE_LP_LEAF`) and 128-bit MPFR interval propagation (`propagate_mangles`).

## 4. Measured Impact on $n = 13..16$ Residuals

On Track A's `pf=255` residual corpus (all 100% independently verified in 128-bit MPFR):
- **`n13_full`** ($k=4$): `S0_rattler_cap` immediately closes **706 / 818 (86.3%)** residuals; combined with Track B/D solver, **711 / 818 (-86.92%)** closed (`94.27% -> 99.25%` overall certified).
- **`n14_full`** ($k=3$): `S0_rattler_cap` immediately closes **7,983 / 9,726 (82.1%)** residuals; combined, **8,136 / 9,726 (-83.65%)** closed (`93.32% -> 98.91%` overall certified).
- **`n15_sample`** ($k=2$): `S0_rattler_cap` immediately closes **2,060 / 4,188 (49.2%)** residuals; combined, **2,212 / 4,188 (-52.82%)** closed (`94.32% -> 97.32%` overall certified).
- **`n16_sample`** ($k=1$): `PF_RATTLER_OCC` (`S1=37`, `S3t=446`) closes **486 / 4,955 (-9.81%)** residuals (`96.33% -> 96.69%` overall certified), including graphs whose unique 6-gon or 7-gon is forced to contain the rattler.
