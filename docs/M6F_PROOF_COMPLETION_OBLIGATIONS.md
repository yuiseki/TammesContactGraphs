# M6f Track E — Global Optimality Proof Completion Obligations (Tammes $N=17$)

**Mission**: `tammes-17-M6f`  
**Purpose**: Explicitly separate the logical obligations required to complete a machine-checked global optimality proof for Tammes $N=17$ (Danzer's configuration), distinguishing **non-better-than-Danzer** from **uniqueness**, and cataloging all remaining Lean 4 formalization obligations.

---

## 1. Taxonomic Separation of Candidate Outcomes

For any E2-surviving candidate contact graph $G$ on $n \in \{13, 14, 15, 16, 17\}$ active vertices (with $k = 17 - n$ rattlers), the geometric refutation pipeline must strictly distinguish five mutually exclusive proof states:

1. **Strictly Better-than-Danzer Refutation (`u < u_D` vs `u <= u_D`)**:
   - The Lean-proved upper bound `u_D <= 628094415071 / 10^12` (`Root.lean`) allows checking whether a graph admits any spherical realization with $u \in [u_{\min}(G), u_D]$.
   - If a graph is **certified refuted** over $[u_{\min}(G), u_D]$ (with a verified certificate), then no configuration with contact graph $G$ can achieve $\cos(d_{\min}) \le u_D$, i.e., it is **strictly worse than Danzer** (not even a tie).
2. **Danzer's Configuration ($G = G_{\text{Danzer}}$, $n=17, k=0$)**:
   - Must **never** be refuted (positive control verified across 7 isomorphic/mirror copies under all `poly_flags`).
   - Already certified in Lean (`Root.lean` / `Danzer`) to achieve $u = u_D$.
3. **Potential Ties ($G \not\cong G_{\text{Danzer}}$ realizing $u = u_D$ or $u \in [u_D - \varepsilon, u_D]$)**:
   - Any graph that is **not** refuted on $[u_{\min}(G), u_D]$ (classified as `feasible_candidate` by Stage 4, or surviving a stronger Stage 3/4 solver) must be analyzed individually:
     - Either refuted on the strict-improvement domain $[u_{\min}(G), u_D - \delta]$ (proving *non-better-than-Danzer* without necessarily ruling out ties), or
     - Shown to have a strictly larger maximum inner product $u^*(G) > u_D$ via a high-precision interval Newton / Krawczyk / SOS / SDP certificate on the exact realization manifold.
   - Notably, **weak global optimality** ("no 17-point packing beats Danzer's distance") only requires refuting $[u_{\min}(G), u_D - \delta]$ plus ruling out local maxima at $u_D$, whereas **uniqueness** requires certifying $u^*(G) > u_D$ for every $G \not\cong G_{\text{Danzer}}$.
4. **Unresolved / Capped Candidates (`uncertified_numerical_rejection` + `unresolved`)**:
   - Stage 4 numerical optimization (`uncertified_numerical_rejection`) is **strictly diagnostic** and provides **zero** proof value.
   - Every graph remaining uncertified after M2-v2 (`S3_capped`) is an **open proof obligation** that must be discharged by a stronger certified solver (Track B/C extensions: 6/7-gon area/diagonal bounds, deeper B&B, or interval Krawczyk / SDP dual certificates) before any global optimality claim can be made.
5. **Rattler Strata ($k = 17 - n \in \{1, 2, 3, 4\}$, i.e. $n \in \{13, 14, 15, 16\}$)**:
   - By M5/M6 completeness theorems (`AdmissibleL17Pruned`), an optimal 17-point configuration with $k$ rattlers yields a contact graph $G$ on $n = 17 - k$ active vertices **plus** the geometric requirement that $k$ additional points can be placed on $S^2$ at inner product $\le u$ from all active vertices and from each other.
   - **Critical asymmetry**:
     - If $G$ is **certified refuted** on $n$ active vertices alone (ignoring rattlers), then *no* 17-point extension with $k$ rattlers can exist either — the obligation is completely discharged.
     - If an $n$-vertex graph $G$ ($n \le 16$) is **feasible** on $n$ vertices (e.g., a known good $n$-point packing), it is **NOT** a counterexample to Danzer $N=17$: it triggers the **rattler placement obligation**, requiring a certified proof that the spherical cap covering complement $S^2 \setminus \bigcup_{v \in V(G)} B(v, t)$ cannot pack $k = 17 - n$ mutually $t$-separated points (e.g., via an explicit spherical covering net or face-capacity bound).
   - Because `n=13..16` combined contain only `~13.1M` E2 survivors (7.0% of the `~186.2M` total), any remaining feasible $n \le 16$ contact graphs are far more tractable to discharge via rattler-capacity certificates than the `n=17` stratum.

---

## 2. Remaining Lean 4 Formalization Obligations (Trusted Statement Bridge)

To connect the C/MPFR certificate pipeline to the existing M3–M6 Lean 4 proof base (`TammesContactGraphs/GlobalOpt/M6TrustedStatements.lean`) with **zero** unverified axioms, the following Lean 4 theorems remain to be formalized (not implemented in M6f; documented as M7+ obligations):

| Obligation ID | Mathematical Statement | Current Verification Status in M6f | Required Lean 4 Role |
|---|---|---|---|
| **L1** | **P1a (Spherical Cap Isoperimetric Bound, $L=5,6$)**: For any simple spherical $L$-gon of edge length $t = \arccos(u)$ with perimeter $Lt < 2\pi$, $\text{Area}(P) \le 2\pi(1 - \sqrt{1 - (Lt/(2\pi))^2})$. | Classical theorem (Bernstein / Lévy / Schmidt); checked in 128-bit MPFR. | Justify P1a LP/Stage 2 upper bound rows. |
| **L2** | **P1b (Regular Spherical $L$-gon Isoperimetric Bound, $L=5,6,7$)**: Among all simple spherical $L$-gons of edge length $t$, the regular $L$-gon maximizes area: $\sum \theta_i \le 2L\arcsin(\cos(\pi/L)/\cos(t/2))$. | Classical theorem (Lhuilier / Lexell / Steiner); checked in 128-bit MPFR. | Justify P1b LP/Stage 2 upper bound rows (subsumes P1a). |
| **L3** | **P2a & P2b (5-gon Angle Sum & Adjacent Pair Bounds)**: For every convex equilateral spherical 5-gon with $u \in [3/5, u_D]$ and all angles $\theta_i \in [\alpha(u), \pi]$, $\sum \theta_i \ge 1071/100$ and $359/100 \le \theta_i + \theta_{i+1} \le 484/100$. | **100% machine-proved in 128-bit MPFR** (`103,063` boxes, `~4.93 s`, zero search heuristics). | Formalize via `native_decide` / Lean interval arithmetic or import certified dyadic partition tree. |
| **L4** | **P4 (Universal 3-Edge Chain Bound, all $L \ge 5$)**: For any 4 consecutive vertices $v_0, v_1, v_2, v_3$ of a Tammes $L$-gon with $v_0 \cdot v_3 \le u$, $\cot(\theta_1/2)\cot(\theta_2/2) \le u$, hence $\theta_1 + \theta_2 \ge 3\alpha(u)$. | **Short elementary analytic proof** (spherical law of cosines + AM-GM / log-convexity of $\cot$, ~25 lines). | Highest-ROI Lean lemma: elementary proof, applies to all $L \ge 5$ with zero casework. |
| **L5** | **P3 (Exact 3D Two-Circle Intersection & 2-Edge Reachability)**: Any $w \in S^2$ with $w \cdot a = w \cdot b = u$ satisfies $a \cdot b \ge 2u^2 - 1$ and $w = \frac{u}{1+c}(a+b) \pm \sqrt{\frac{1+c-2u^2}{1-c^2}}(a \times b)$. | Elementary vector algebra on $S^2$ (~15 lines). | Justifies `R` split nodes in Track C explicit split trees. |
| **L6** | **Certified Checker Soundness**: Soundness theorem for a Lean-verified (or formally audited) Farkas + explicit split-tree checker consuming `m2-v2.0` JSONL certificates. | Implemented in C + 128-bit MPFR + exact GMP (`verify_m2_strict_mpfr.c`). | Final bridge from enumerator + refutation certificates to `Tammes17_GlobalOpt`. |
| **L7** | **Rattler Capacity Lemmas ($k=1..4$)**: For any $n \le 16$ surviving feasible contact graph, certified exclusion of $k = 17 - n$ additional points at distance $\ge t_D$. | Not yet triggered in M6f (pending M7 resolution of remaining `~3%` unresolved candidates). | Discharges any feasible $n \le 16$ contact graphs. |

---

## 3. Summary of Remaining Bottleneck After M6f

M6f's Track A–C upgrades eliminate all five M2-v1 soundness defects and cut the uncertified `S3_capped` survivor rate by **~4–6×** (see `docs/M6F_GEOMETRIC_REFUTATION_V2.md` for exact dev and independent holdout numbers). The remaining **~3%** uncertified candidates are predominantly graphs with **multiple 6-gons / 7-gons or coupled 5-gons** where local adjacent-angle bounds (`P2b`, `P4`) and `128`-node 3D B&B do not yet close the global rigidity loop. Discharging those remaining ~3% (~5.5–6.5M graphs across all `n=13..17`, or ~0.18M/core on a 32-core machine) is the primary algorithmic target for M7 before any full-space production run is authorized.
