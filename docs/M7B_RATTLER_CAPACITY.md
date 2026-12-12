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

### Lemma 2.1 (Edge-Distance Lower Bound & Cap Inclusion)

Let $F \subset S^2$ be a convex equilateral spherical $L$-gon ($L \ge 3$) with side length $t = \arccos u \in (0, \pi/2)$. Define
$$h(t) := \arccos\!\left(\frac{\cos t}{\cos(t/2)}\right).$$
Then:
1. $0 < \frac{\cos t}{\cos(t/2)} < \cos(t/2) < 1$, so $h(t) \in (t/2, \pi/2)$ is well-defined and strictly satisfies $h(t) > t/2$.
2. For any point $x \in S^2$ and any boundary edge $e = \widehat{ab}$ of $F$ with $\langle x, a \rangle \le \cos t$ and $\langle x, b \rangle \le \cos t$, we have $d_{S^2}(x, e) \ge h(t)$.
3. Consequently, every rattler $p \in \mathrm{int}(F)$ satisfies $d_{S^2}(p, \partial F) \ge h(t)$, and the closed spherical cap $\overline{D}(p, h(t))$ is contained in $F$.

**Proof.**
1. Since $0 < t/2 < t < \pi/2$, we have $0 < \cos t < \cos(t/2) < 1$. Moreover,
   $$\frac{\cos t}{\cos(t/2)} = \frac{2\cos^2(t/2) - 1}{\cos(t/2)} = 2\cos(t/2) - \frac{1}{\cos(t/2)} < \cos(t/2)$$
   because $\cos(t/2) < 1 < 1/\cos(t/2)$. Since $\arccos$ is strictly decreasing on $[0, 1]$, $t/2 < h(t) < \pi/2$.
2. Parameterize the shortest geodesic arc $e = \widehat{ab}$ (length $t$) by signed angle $\theta \in [-t/2, t/2]$ from its midpoint:
   $$y(\theta) = \frac{\sin(t/2 - \theta)}{\sin t}\, a + \frac{\sin(t/2 + \theta)}{\sin t}\, b.$$
   For $\theta \in [-t/2, t/2]$ and $t \in (0, \pi/2)$, both coefficients are non-negative, and their sum is
   $$\frac{\sin(t/2 - \theta) + \sin(t/2 + \theta)}{\sin t} = \frac{2\sin(t/2)\cos\theta}{2\sin(t/2)\cos(t/2)} = \frac{\cos\theta}{\cos(t/2)}.$$
   Hence for every $y(\theta) \in e$,
   $$\langle x, y(\theta) \rangle = \frac{\sin(t/2 - \theta)}{\sin t}\langle x, a \rangle + \frac{\sin(t/2 + \theta)}{\sin t}\langle x, b \rangle \le \frac{\cos\theta}{\cos(t/2)}\cos t \le \frac{\cos t}{\cos(t/2)} = \cos h(t),$$
   so $d_{S^2}(x, y(\theta)) \ge h(t)$.
3. Since $p \in \mathrm{int}(F)$ satisfies $\langle p, v \rangle \le \cos t$ for every vertex $v$ of $F$, part (2) gives $d_{S^2}(p, \partial F) \ge h(t)$. Therefore the open cap $D(p, h(t))$ is a connected subset of $S^2 \setminus \partial F$ containing $p \in \mathrm{int}(F)$, whence $D(p, h(t)) \subseteq \mathrm{int}(F)$ and $\overline{D}(p, h(t)) \subseteq F$. $\square$

### Lemma 2.2 (Spherical Convex Hull Perimeter of Two Equal Caps)

Let $h \in (0, \pi/2)$ and $d \in (0, \pi - 2h)$, and let $p, q \in S^2$ satisfy $d_{S^2}(p, q) = d$. Then the spherical convex hull $K = \mathrm{conv}_{S^2}(\overline{D}(p, h) \cup \overline{D}(q, h))$ is a proper spherical convex body with exact perimeter
$$P(h, d) = 2\arccos\!\left(\frac{\cos d - \sin^2 h}{\cos^2 h}\right) + 4\sin h \arccos\!\bigl(\tan h \tan(d/2)\bigr),$$
and $P(h, d)$ is strictly increasing in $d$ on $(0, \pi - 2h)$:
$$\frac{\partial P}{\partial d}(h, d) = \frac{2\sqrt{\cos^2 h - \sin^2(d/2)}}{\cos(d/2)} > 0.$$

**Proof.**
1. **Domain and existence**: By rotational symmetry, place $p = (\cos(d/2), \sin(d/2), 0)$ and $q = (\cos(d/2), -\sin(d/2), 0)$ on the equator. Because $d + 2h < \pi$, we have $d/2 < \pi/2 - h$, so $\sin h < \cos(d/2)$ and $0 < \tan h \tan(d/2) < 1$. The northern common supporting great circle tangent to both $\partial D(p, h)$ and $\partial D(q, h)$ has unit pole $n = (n_x, 0, n_z)$ with
   $$n_x = \frac{\sin h}{\cos(d/2)} \in (0, 1), \qquad n_z = \sqrt{1 - n_x^2} = \frac{\sqrt{\cos^2 h - \sin^2(d/2)}}{\cos(d/2)} > 0,$$
   satisfying $\langle n, p \rangle = \langle n, q \rangle = \sin h$. Thus $K$ lies strictly inside an open hemisphere and is bounded by two symmetric common tangent geodesic arcs (north and south) and two outer circular arcs on $\partial D(p, h)$ and $\partial D(q, h)$.
2. **Tangent arc length**: The tangency points on the northern supporting great circle $n^\perp$ are the spherical projections of $p, q$ onto $n^\perp$:
   $$T_p = \frac{p - (\sin h)\, n}{\cos h}, \qquad T_q = \frac{q - (\sin h)\, n}{\cos h}.$$
   The length $L_{\mathrm{tan}}$ of $\widehat{T_p T_q}$ satisfies
   $$\cos L_{\mathrm{tan}} = \langle T_p, T_q \rangle = \frac{\langle p, q \rangle - \sin^2 h}{\cos^2 h} = \frac{\cos d - \sin^2 h}{\cos^2 h}.$$
   Since $0 < d < \pi - 2h$, we have $-\cos(2h) = 2\sin^2 h - 1 < \cos d < 1$, so $\frac{\cos d - \sin^2 h}{\cos^2 h} \in (-1, 1)$ and $L_{\mathrm{tan}} = \arccos\!\left(\frac{\cos d - \sin^2 h}{\cos^2 h}\right) \in (0, \pi)$.
3. **Cap arc length**: In the tangent plane $T_p S^2$, the unit direction pointing from $p$ towards $q$ is $e_{p \to q} = (\sin(d/2), -\cos(d/2), 0)$, and the unit direction pointing from $p$ towards $T_p$ is $e_{p \to T_p} = \frac{(\sin h)\,p - n}{\cos h}$. Thus the angle $\phi \in (0, \pi/2)$ between the outward direction $-e_{p \to q}$ and $e_{p \to T_p}$ satisfies
   $$\cos\phi = \langle -e_{p \to q},\, e_{p \to T_p} \rangle = \frac{\langle n, e_{p \to q} \rangle}{\cos h} = \frac{n_x \sin(d/2)}{\cos h} = \tan h \tan(d/2).$$
   By north–south symmetry, the outer arc on $\partial D(p, h)$ subtends central angle $2\phi$ on a small circle of Euclidean radius $\sin h$, contributing arc length $2\sin h \cdot \phi$. Summing both tangent arcs and both cap arcs yields $P(h, d)$.
4. **Strict monotonicity in $d$**: Set $S := \sqrt{\cos^2 h - \sin^2(d/2)} > 0$. Using the algebraic identities
   $$\cos^4 h - (\cos d - \sin^2 h)^2 = 4\sin^2(d/2) S^2, \qquad 1 - \tan^2 h \tan^2(d/2) = \frac{S^2}{\cos^2 h \cos^2(d/2)},$$
   differentiation with respect to $d \in (0, \pi - 2h)$ gives
   $$\frac{\partial P}{\partial d} = \frac{2\sin d}{2\sin(d/2) S} - \frac{2\sin^2 h}{\cos h \cos^2(d/2) \cdot \frac{S}{\cos h \cos(d/2)}} = \frac{2\bigl(\cos^2(d/2) - \sin^2 h\bigr)}{\cos(d/2)\, S} = \frac{2\sqrt{\cos^2 h - \sin^2(d/2)}}{\cos(d/2)} > 0.$$
   $\square$

### Theorem 2.3 (`cap(6-gon) <= 1` on $u \in [3/5, 628094415072/10^{12}]$)

Suppose a convex equilateral spherical 6-gon $F$ of side length $t = \arccos u$ contains two rattlers $p, q \in \mathrm{int}(F)$ with $d = d_{S^2}(p, q) \ge t$.
1. By Lemma 2.1, $\overline{D}(p, h(t)) \subseteq F$ and $\overline{D}(q, h(t)) \subseteq F$, so by convexity of $F$, $K = \mathrm{conv}_{S^2}(\overline{D}(p, h(t)) \cup \overline{D}(q, h(t))) \subseteq F$.
2. If $d \ge \pi - 2h(t)$, then $K$ (and hence $F$) contains a pair of antipodal points, contradicting strict convexity of $F$ (and $\mathrm{Perim}(F) = 6t \le 6\arccos(3/5) < 5.57 < 2\pi$).
3. Hence $t \le d < \pi - 2h(t)$. By Cauchy–Crofton perimeter monotonicity for nested spherical convex bodies $K \subseteq F$ and Lemma 2.2 ($\partial P / \partial d > 0$),
   $$6t = \mathrm{Perim}(F) \ge \mathrm{Perim}(K) = P(h(t), d) \ge P(h(t), t).$$
4. Independent 128-bit MPFR interval verification (`./build/verify_m2_strict_mpfr --verify-rattler-lemmas`, 256 subintervals over $[3/5, 628094415072/10^{12}]$, runtime `15.091 ms`) certifies both domain validity and strict perimeter contradiction across the entire interval:
   - $\max_{u} \bigl(t(u) + 2h(t(u))\bigr) \le 2.5983210038 < \pi$,
   - $\min_{u \in [3/5,\, 628094415072/10^{12}]} \bigl(P(h(t(u)), t(u)) - 6 t(u)\bigr) \ge 0.2756475771\text{ rad } (+15.79^\circ) > 0$.
5. Contradiction. Therefore `cap(6-gon) <= 1`. Consequently, whenever `f7 == 0` and `f6 < k = 17 - n`, the active graph is **rigorously refuted** (`S0_rattler_cap`).

## 3. Disjoint-Cap Angle-Sum Lower Bound (`PF_RATTLER_OCC`, bit 8 = `256`)

When an $L$-gon face ($L \in \{6, 7\}$) is forced by pigeonhole to contain at least $r_{\min} \ge 1$ rattlers — specifically:
- `f6 + f7 == 1` $\implies$ the unique 6-gon or 7-gon holds $r_{\min} = k$ rattlers; or
- `f7 == 0 && f6 == k` $\implies$ by Theorem 2.3 (`cap(6-gon) <= 1`), every 6-gon holds $r_{\min} = 1$ rattler —

we prove that the $r_{\min}$ rattler caps of radius $t/2$ and the $L$ boundary vertex sectors of radius $t/2$ are **both contained in $F$ and pairwise disjoint**:
1. **Rattler cap inclusion**: By Lemma 2.1, every rattler $p_j \in \mathrm{int}(F)$ satisfies $d_{S^2}(p_j, \partial F) \ge h(t) > t/2$, so $D(p_j, t/2) \subset D(p_j, h(t)) \subseteq F$, with $\mathrm{Area}(D(p_j, t/2)) = 2\pi(1 - \cos(t/2))$.
2. **Boundary vertex sector inclusion**: Let $v_i$ be any boundary vertex of $F$ with interior angle $\alpha_i$. For every *non-incident* boundary edge $e = \widehat{ab}$ of $F$, both endpoints $a, b$ are distinct code points from $v_i$, so $\langle v_i, a \rangle \le \cos t$ and $\langle v_i, b \rangle \le \cos t$. Applying Lemma 2.1(2) to $x = v_i$ yields $d_{S^2}(v_i, e) \ge h(t) > t/2$. Hence $D(v_i, t/2)$ intersects $\partial F$ *only* along the two edges of length $t > t/2$ incident to $v_i$. Therefore $W_i := D(v_i, t/2) \cap F$ is an exact spherical circular sector of radius $t/2$ and central angle $\alpha_i$ contained in $F$, with $\mathrm{Area}(W_i) = \alpha_i(1 - \cos(t/2))$.
3. **Pairwise disjointness**: Every pair of distinct points in $\{v_1, \dots, v_L, p_1, \dots, p_{r_{\min}}\}$ has spherical distance $\ge t$, so their open caps of radius $t/2$ are pairwise disjoint.
4. **Area inequality**: Summing areas inside $F$ against Girard's area $\mathrm{Area}(F) = S - (L - 2)\pi$ (where $S = \sum_{i=1}^L \alpha_i$) gives
   $$\bigl(S + 2\pi r_{\min}\bigr)\bigl(1 - \cos(t/2)\bigr) \le S - (L - 2)\pi \implies S \ge \frac{(L - 2 + 2 r_{\min})\pi}{\cos(t/2)} - 2\pi r_{\min}.$$
   Since $\cos(t/2) = \sqrt{(1 + u)/2} \le \sqrt{(1 + u_{\mathrm{hi}})/2}$ on $u \in [u_{\mathrm{lo}}, u_{\mathrm{hi}}]$,
   $$S \ge \frac{(L - 2 + 2 r_{\min})\pi}{\sqrt{(1 + u_{\mathrm{hi}})/2}} - 2\pi r_{\min}.$$

On $u \in [3/5, 628094415072/10^{12}]$, 128-bit MPFR certifies:
- $L = 6, r_{\min} = 1$: $S \ge 14.6086372072\text{ rad}$ (strictly stronger than P6's $14.20\text{ rad}$).
- $L = 7, r_{\min} = 1$: $S \ge 18.0906076262\text{ rad}$ (strictly stronger than Girard's $5\pi \approx 15.708\text{ rad}$).

This bound is enforced in both exact GMP `mpq_t` Farkas verification (`S1_angle_lp` & `TNODE_LP_LEAF`) and 128-bit MPFR interval propagation (`propagate_mangles`).

## 4. Measured Impact on $n = 13..16$ Residuals (Independently Re-Verified)

All certificates across the affected $n = 13..16$ residual strata were independently re-verified by the repaired 128-bit MPFR verifier (`results/m7b_residual_pilot_repaired.json`, preserving `results/m7b_residual_pilot.json` untouched as historical record):
- **`n13_full`** ($k=4$): `S0_rattler_cap` immediately closes **706 / 818 (86.3%)** residuals; combined with Track B/D solver, **711 / 818 (-86.92%)** closed (`94.27% -> 99.25%` overall certified).
- **`n14_full`** ($k=3$): `S0_rattler_cap` immediately closes **7,983 / 9,726 (82.1%)** residuals; combined, **8,136 / 9,726 (-83.65%)** closed (`93.32% -> 98.91%` overall certified).
- **`n15_sample`** ($k=2$): `S0_rattler_cap` immediately closes **2,060 / 4,188 (49.2%)** residuals; combined, **2,212 / 4,188 (-52.82%)** closed (`94.32% -> 97.32%` overall certified).
- **`n16_sample`** ($k=1$): `PF_RATTLER_OCC` (`S1=37`, `S3t=446`) closes **486 / 4,955 (-9.81%)** residuals (`96.33% -> 96.69%` overall certified), including graphs whose unique 6-gon or 7-gon is forced to contain the rattler.
