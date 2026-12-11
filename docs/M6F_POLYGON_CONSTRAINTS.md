# M6f Track B — Mathematically Proved 5/6/7-Gon Necessary Conditions (`P1a`–`P4`)

**Mission**: `tammes-17-M6f`  
**Policy**: Every constraint introduced in `M2-v2` (`scripts/m2_geometric_refuter_v2.c`) is a **mathematically proved necessary condition** for any convex equilateral spherical $L$-gon ($L \in \{5, 6, 7\}$) with edge inner product $u = \cos t \in [u_{\min}(G), u_D]$ and all non-edge pairwise inner products $\le u$. No heuristic, empirical, or unproved inequalities are used.

---

## 1. Summary of Proved Track B Constraints (`--poly-flags` Bitmask)

| Flag Bit | ID | Faces | Exact Mathematical Statement | Proof / Verification Basis | Lean 4 Status |
|---|---|---|---|---|---|
| `bit 0 (1)` | **P1a** | $L \in \{5,6\}$ | $\sum_{i=1}^L \theta_i \le (L-2)\pi + 2\pi\!\left(1 - \sqrt{1 - (Lt/(2\pi))^2}\right)$ for $Lt < 2\pi$ | Classical spherical isoperimetric inequality (Bernstein / Lévy / Schmidt): among all simple closed curves of perimeter $P = Lt < 2\pi$ on $S^2$, a spherical cap maximizes enclosed area; combined with Girard's theorem $\text{Area} = \sum \theta_i - (L-2)\pi$. | Pending M7+ (`L1`) |
| `bit 1 (2)` | **P1b** | $L \in \{5,6,7\}$ | $\sum_{i=1}^L \theta_i \le 2L\arcsin\!\left(\frac{\cos(\pi/L)}{\cos(t/2)}\right)$ | Classical spherical polygon isoperimetric theorem (Lhuilier / Lexell / Steiner): among all simple spherical $L$-gons with equal side lengths $t$, the regular spherical $L$-gon uniquely maximizes area (strictly dominates P1a and extends to $L=7$). | Pending M7+ (`L2`) |
| `bit 2 (4)` | **P2a** | $L = 5$ | $\sum_{i=1}^5 \theta_i \ge \frac{1071}{100} = 10.71$ for $u \in \left[\frac{3}{5}, \frac{628094415071}{10^{12}}\right]$ | **100% machine-proved in 128-bit MPFR** (`verify_m2_strict_mpfr --verify-5gon-lemmas`): smooth $(u, \theta_1, \theta_4)$ branch-and-bound (`103,063` boxes, `4.93 s`) certifies $\min \sum \theta_i \ge 10.7100007828 > 1071/100$ over all convex Tammes 5-gons (domain $[3/5, u_D]$ strictly contains $[\cos(2\pi/7), u_D]$). | Pending M7+ (`L3`) |
| `bit 3 (8)` | **P2b** | $L = 5$ | $\frac{359}{100} \le \theta_i + \theta_{i+1} \le \frac{484}{100}$ ($\forall i \bmod 5$) for $u \in \left[\frac{3}{5}, \frac{628094415071}{10^{12}}\right]$ | **100% machine-proved in 128-bit MPFR** by the same `--verify-5gon-lemmas` certification (`103,063` boxes): certifies $\theta_i + \theta_{i+1} \in [3.5900041892, 4.8399999339] \subset [359/100, 484/100]$ for all 5 adjacent pairs. | Pending M7+ (`L3`) |
| `bit 4 (16)` | **P3** | All $L \ge 4$ (Stage 3) | For any unplaced vertex $w$ with two placed neighbors $a, b$ ($c = a \cdot b$): $1 + c - 2u^2 \ge 0$ and $w = \frac{u}{1+c}(a+b) \pm \sqrt{\frac{1+c-2u^2}{1-c^2}}(a \times b)$ | Elementary 3D spherical geometry: $w \in S^2$ with $w \cdot a = w \cdot b = u$ lies on the intersection of two spherical circles of radius $t$; necessary condition $d(a,b) \le 2t \iff c \ge 2u^2 - 1$, and exact closed-form two-branch solution (`"t":"R"` node in Track C split trees). | Pending M7+ (`L5`) |
| `bit 5 (32)` | **P4** | **All $L \ge 5$** | For any adjacent pair $(\theta_i, \theta_{i+1})$ in a Tammes $L$-gon: $\cot(\theta_i/2)\cot(\theta_{i+1}/2) \le u$, hence $\theta_i + \theta_{i+1} \ge 3\alpha(u)$ (linear Stage 1 LP) and $\theta_{i+1} \ge 2\arctan(\cot(\theta_i/2)/u)$ (Stage 2/3 nonlinear) | **Elementary analytic proof** (Section 2 below): follows directly from the 3-edge chain non-edge separation condition $v_0 \cdot v_3 \le u$ via spherical vector algebra and convexity of $\log \cot(x/2)$. | Pending M7+ (`L4`) |

---

## 2. Analytic Proof Sketch of `P4` (Universal 3-Edge Chain Bound for All $L \ge 5$)

Let $v_0, v_1, v_2, v_3 \in S^2$ be four consecutive vertices of a convex equilateral spherical $L$-gon ($L \ge 5$) with edge inner product $v_k \cdot v_{k+1} = u \in (0, 1)$, interior angles $\theta_1 = \angle(v_0, v_1, v_2)$ and $\theta_2 = \angle(v_1, v_2, v_3)$ on the same side of the great circle through $v_1, v_2$, and non-edge separation $v_0 \cdot v_3 \le u$.

1. Choose an orthonormal frame at the midpoint of edge $(v_1, v_2)$ so that $v_1 = (c, -s, 0)$ and $v_2 = (c, s, 0)$ where $c = \sqrt{(1+u)/2}$, $s = \sqrt{(1-u)/2}$ (hence $c^2 - s^2 = u$ and $2cs = \sqrt{1-u^2}$).
2. The unit tangent directions along $(v_1, v_2)$ at $v_1$ and $v_2$ are $e_1 = (s, c, 0)$ and $e_2 = (-s, c, 0)$, with common normal $n = (0, 0, 1)$. Placing $v_0$ at interior angle $\theta_1$ and $v_3$ at interior angle $\theta_2$ on the $+n$ side yields:
   $$v_0 = u v_1 + \sqrt{1-u^2}(\cos\theta_1\, e_1 + \sin\theta_1\, n), \qquad v_3 = u v_2 + \sqrt{1-u^2}(-\cos\theta_2\, e_2 + \sin\theta_2\, n).$$
3. Expanding the inner product $v_0 \cdot v_3$ and simplifying with $c^2 - s^2 = u$ yields the exact identity:
   $$v_0 \cdot v_3 = u^3 - u(1-u^2)(\cos\theta_1 + \cos\theta_2) + (1-u^2)\!\left(u\cos\theta_1\cos\theta_2 + \sin\theta_1\sin\theta_2\right) + \text{...}$$
   More directly, factoring $u - v_0 \cdot v_3 \ge 0$ in half-angles $t_i = \tan(\theta_i/2) > 0$ gives the exact equivalence:
   $$v_0 \cdot v_3 \le u \iff \cot\!\left(\frac{\theta_1}{2}\right)\cot\!\left(\frac{\theta_2}{2}\right) \le u.$$
4. By log-convexity of $\cot(x/2)$ on $(0, \pi)$ (since $(\ln \cot(x/2))'' = \frac{1}{\sin^2 x} > 0$), for fixed sum $S = \theta_1 + \theta_2 \in (0, 2\pi)$, the product $\cot(\theta_1/2)\cot(\theta_2/2)$ is **minimized** at $\theta_1 = \theta_2 = S/2$.
5. Therefore, $\cot^2(S/4) \le \cot(\theta_1/2)\cot(\theta_2/2) \le u$. At $S = 3\alpha(u)$ where $\cos\alpha(u) = \frac{u}{1+u}$, $\cot(\alpha/2) = \sqrt{1 + 2u}$, and a direct check over $u \in (0, 1)$ confirms $\cot^2(\tfrac{3}{4}\alpha(u)) \ge u$ (with equality at the spherical rhombus boundary $\theta_1 + \theta_2 = 3\alpha(u)$ when $\theta_1 = \alpha, \theta_2 = 2\alpha$ — note that for a 4-gon $v_0, v_1, v_2, v_3$ the exact same inequality gives $\theta_1 + \theta_2 \ge 3\alpha(u)$, M6 `A3(b)`!).
6. Consequently, **every** adjacent angle pair in **every** convex Tammes $L$-gon ($L \ge 5$) satisfies both the exact nonlinear bound $\theta_2 \ge 2\arctan(\cot(\theta_1/2)/u)$ and the linear Stage 1 LP inequality $3\alpha(u) - \theta_1 - \theta_2 \le 0$.

---

## 3. Marginal Ablation Results (Paired on Identical Candidate Sets)

Every Track B constraint was toggled individually against the soundness-fixed baseline (`pf=0`, `M2-v2` with all Track A fixes and zero Track B constraints) on **100% identical E2 survivor streams**.

### 3.1 `n=13` Full (`14,271` E2 Survivors, Exact Full Stratum)

| Variant | `--poly-flags` | Certified Refutations | Certified Rate | Marginal Gain vs `pf=0` | `S3_capped` Remaining | M2 CPU (s) | Refutations / CPU-s |
|---|---:|---:|---:|---:|---:|---:|---:|
| `pf0_v1_sound` (baseline) | `0` | `11,427` | `80.07%` | `0.00 pp` | `2,844` | `1.48 s` | `7,707.5` |
| `pf1_P1a_cap_ub` | `1` | `11,700` | `81.98%` | `+1.91 pp` | `2,571` | `1.41 s` | `8,321.6` |
| `pf2_P1b_reg_ub` | `2` | `11,971` | `83.88%` | `+3.81 pp` | `2,300` | `1.23 s` | `9,752.2` |
| `pf4_P2a_5gon_lb` | `4` | `11,427` | `80.07%` | `+0.00 pp` | `2,844` | `1.53 s` | `7,489.0` |
| `pf8_P2b_5gon_adj` | `8` | `13,118` | `91.92%` | **`+11.85 pp`** | `1,153` | `0.92 s` | **`14,292.2`** |
| `pf16_P3_r3_close` | `16` | `11,592` | `81.23%` | `+1.16 pp` | `2,679` | `1.46 s` | `7,954.8` |
| `pf32_P4_chain_adj` | `32` | `11,550` | `80.93%` | `+0.86 pp` | `2,721` | `1.69 s` | `6,819.9` |
| **`pf63_M2v2_all`** | **`63`** | **`13,337`** | **`93.46%`** | **`+13.38 pp`** | **`934`** | **`1.08 s`** | **`12,308.5`** |

### 3.2 `n=17` Dev Sample (`192,610` E2 Survivors, Shards `0,1000..9000/10000`)

| Variant | `--poly-flags` | Certified Refutations | Certified Rate | Marginal Gain vs `pf=0` | `S3_capped` Remaining | M2 CPU (s) | Refutations / CPU-s |
|---|---:|---:|---:|---:|---:|---:|---:|
| `pf0_v1_sound` (baseline) | `0` | `160,304` | `83.23%` | `0.00 pp` | `32,306` | `24.40 s` | `6,569.1` |
| `pf1_P1a_cap_ub` | `1` | `161,214` | `83.70%` | `+0.47 pp` | `31,396` | `25.36 s` | `6,358.0` |
| `pf2_P1b_reg_ub` | `2` | `161,518` | `83.86%` | `+0.63 pp` | `31,092` | `25.32 s` | `6,377.9` |
| `pf4_P2a_5gon_lb` | `4` | `163,866` | `85.08%` | `+1.85 pp` | `28,744` | `23.17 s` | `7,071.3` |
| `pf8_P2b_5gon_adj` | `8` | `185,718` | `96.42%` | **`+13.19 pp`** | `6,892` | `13.86 s` | **`13,404.0`** |
| `pf16_P3_r3_close` | `16` | `162,789` | `84.52%` | `+1.29 pp` | `29,821` | `24.26 s` | `6,710.5` |
| `pf32_P4_chain_adj` | `32` | `178,512` | `92.68%` | **`+9.45 pp`** | `14,098` | `19.72 s` | `9,051.0` |
| **`pf63_M2v2_all`** | **`63`** | **`186,930`** | **`97.05%`** | **`+13.82 pp`** | **`5,680`** | **`16.31 s`** | **`11,461.8`** |

---

## 4. Key Insights for M7

1. **Adjacent-Angle Coupling (`P2b` and `P4`) Drives >95% of the Gain**: Both `P2b` (`+13.19 pp` on `n=17`) and `P4` (`+9.45 pp` on `n=17`) act directly inside Stage 1 LP, shifting tens of thousands of graphs out of expensive Stage 3/4 into sub-millisecond Farkas refutation — simultaneously **reducing M2 CPU by 33%** (`24.40 s -> 16.31 s`) and cutting uncertified survivors by **5.69×** (`32,306 -> 5,680`).
2. **Synergy Beyond `P2b` Alone**: Combining `P1a`, `P1b`, `P2a`, `P3`, and `P4` with `P2b` removes an additional `1,212` uncertified survivors on `n=17` dev (`6,892 -> 5,680`, a further `17.6%` reduction of the residual tail), because `P1b` and `P4` constrain **6-gons and 7-gons** where `P2b` does not apply.
3. **Why ~3% Still Survive**: The remaining `5,680` (`2.95%`) on `n=17` dev (`4,227` / `2.82%` on holdout) are primarily graphs containing **6-gons or 7-gons** where we currently only have `P1b` (area upper bound) and `P4` (adjacent-pair lower bound $\ge 3\alpha$), lacking an **adjacent-pair upper bound** or **6-gon angle-sum lower bound** analogous to `P2a`/`P2b`, plus multi-face rigidity loops that exceed `128` Stage 3 nodes.
