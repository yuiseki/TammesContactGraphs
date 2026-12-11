# M7a End-to-End Proof Obligations & Soundness Architecture (Track F)

This document separates every mathematical and computational proof obligation required to connect the M6/M7a pipeline to a complete global optimality proof of Tammes $N=17$, fixing two logical issues identified in M6f:
1. **Elimination of the $[u_{\min}, u_D - \delta]$ / $(u_D - \delta, u_D)$ gap**: The pipeline must either certify strictly over $[u_{\min}, u_D]$ (with explicit uniqueness/local-rigidity handling only for exact Danzer $N=17$ and its feasible spanning subgraphs) or prove a concrete quantitative radius $\delta > 0$ such that no non-Danzer contact graph can realize any $u \in (u_D - \delta, u_D]$.
2. **Elimination of `native_decide` proposals**: No obligation relies on `native_decide` (which adds `Lean.ofReduceBool` to the trusted kernel). Every finite check either stays explicitly inside a documented, audited external verifier (TCB) or is discharged via standard-axiom Lean 4 proofs (`[propext, Classical.choice, Quot.sound]` only).

---

## 1. Complete Table of Proof Obligations (PO-1 through PO-9)

| ID | Obligation | Current Status | Verification / Trust Boundary | Remaining Gap |
|---|---|---|---|---|
| **PO-1** | **Existence & Danzer Lower Bound**: There exists a 17-point spherical code with $d_{\min} = d_D$ ($\cos d_D = u_D \in (628094415070/10^{12}, 628094415071/10^{12})$), and any global optimum has $u_{\text{opt}} \in [3/5, u_D]$. | **PROVED in Lean 4** (M3/M5: `Attainment.lean`, `Root.lean`, `AxiomsM5.lean`) | Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`) | None. |
| **PO-2** | **Combinatorial Contact Graph Reduction (M6)**: Any optimal 17-point configuration (or counterexample with $u \le u_D$) yields a 2-connected planar contact graph $G$ on $n \in [13, 17]$ vertices (after removing $k = 17 - n \le 4$ rattlers) with $\delta(G) \ge 3$, $\Delta(G) \le 5$, max face $\le 7$, and satisfying all M6 structural pruning lemmas (`B1`, `A1`–`A6`). | **PROVED in Lean 4** (M6: `TammesContactGraphs/GlobalOpt/*.lean`, `AxiomsM6.lean`) | Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`) | None for the 15 approved M6 statements; formal bridge from raw $S^2$ point sets to `plantri` planar-code representation remains an external TCB boundary (see PO-3). |
| **PO-3** | **Exhaustive Enumeration Soundness (`plantri_m6` + E2 Filter)**: Every 2-connected planar graph on $n \in [13, 17]$ satisfying PO-2 is emitted at least once by `plantri_m6 -p -f7` and survives `independent_class_filter_m6_fast`. | **External C TCB** (cross-checked against M6c reference implementation on $n \le 14$) | External C TCB (no `native_decide`) | Independent re-implementation / differential audit of `plantri` plugin and E2 filter on full $n \le 14$ + formal specification of E2 filter predicates. |
| **PO-4** | **Elementary Geometric Primitives (P1a, P1b, P3, P4)**: Spherical cap/regular-polygon isoperimetric upper bounds (P1a/P1b), spherical two-circle intersection formula & branch exhaustiveness (P3), and universal 3-edge chain inequality $\theta_1 + \theta_2 \ge 3\alpha(u)$ (P4). | **P3 & P4 PROVED in Lean 4** (`M7SoundnessLemmas.lean`, `AxiomsM7a.lean`); P1a/P1b classical spherical isoperimetric inequality | Lean 4 kernel (`[propext, Classical.choice, Quot.sound]`) for P3 & P4; classical theorem for P1a/P1b | Formalizing P1a/P1b (spherical isoperimetric theorem for polygons) in Lean 4 if desired to shrink TCB. |
| **PO-5** | **Computer-Assisted Polygon Lemmas (P2a/P2b 5-gon, P5 4-edge chain, P6 6-gon)**: Exact rational lower/upper bounds on 5-gon, 4-edge chain ($L \ge 5$), and closed convex 6-gon angles over $u \in [3/5, 628094415072/10^{12}]$. | **PROVED in 128-bit MPFR** (`verify_m2_strict_mpfr --verify-5gon-lemmas`, `--verify-p5-chain-lemma`, `--verify-6gon-lemmas`) | External 128-bit MPFR interval verifier (zero floating-point search trust; outward-rounded MPFR + explicit box partition) | Formalizing the smooth parameterization + outward-rounded interval checker in Lean 4 (or Flocq/Coq) would remove MPFR from TCB. |
| **PO-6** | **Per-Graph Refutation Certificates (S1 Farkas, S2 Interval Prop, S3 Split-Tree)**: Each refuted graph carries a self-contained certificate independently checked with zero search by `verify_m2_strict_mpfr` (exact GMP `mpq_t` for S1; 128-bit MPFR for S2 & S3). | **100% PASS on all audited M7a certificates** (P3 repaired, S1/S2/S3 verified) | External GMP + 128-bit MPFR zero-search verifier | Full-space execution still leaves ~3.2M–3.5M residual candidates (under `pf=255`) requiring stronger 6/7-gon constraints or deeper 3D B&B (M7b). |
| **PO-7** | **Zero-Residual Closure**: Reducing the remaining uncertified candidates (currently ~1.65% of $n=17$ E2 survivors under `pf=255`) to **only** exact Danzer $N=17$ and its feasible spanning subgraphs (such as `shard=8500, idx=5603`). | **OPEN** (M7a reduced $n=17$ residuals by >40%; ~1.65% remain) | Same certificate architecture as PO-6 | Requires M7b: tighter 7-gon constraints, deeper 3D B&B / LP-guided branching, and handling of the remaining 6/7-gon residual families. |
| **PO-8** | **Boundary Resolution at $u = u_D$ (Eliminating the $\delta$-Gap)**: Distinguishing $u < u_D$ (strict improvement over Danzer) from $u = u_D$ (Danzer & its spanning subgraphs). | **DESIGNED (replaces M6f $\delta$-gap)** | Exact interval $[u_{\min}, u_D]$ + local rigidity theorem at $u_D$ | See Section 2 below: no unproved $\delta$-split is used. |
| **PO-9** | **No-Rattler / Lower-$n$ ($n=13..16$) Closure**: Refuting all $k = 17 - n \ge 1$ graphs where $n$ vertices form a contact graph and $k$ rattlers sit in spherical caps of radius $\ge d_D$. | **OPEN** (M7a achieves 93.3%–96.3% certified refutation on $n=13..16$ without even using rattler area/packing constraints) | Same certificate architecture + rattler cap-packing inequalities | Adding proved rattler-face area/circumradius lower bounds (a rattler inside an $L$-gon requires circumradius $\ge d_D$, forcing $L \ge 6$ or $7$ with much larger angle sums) in M7b. |

---

## 2. Resolving the M6f $[u_{\min}, u_D - \delta]$ vs $(u_D - \delta, u_D)$ Gap

In M6f, an informal suggestion proposed refuting candidates on $[u_{\min}, u_D - \delta]$ and handling $(u_D - \delta, u_D)$ separately. That creates an **unclosed logical gap** unless $\delta > 0$ is rigorously matched to a proved local-uniqueness radius around Danzer $N=17$.

In M7a, we close this gap cleanly by enforcing **exact enclosure of $u_D$** throughout the refutation pipeline:
1. **Every refutation certificate is proved over the FULL closed interval $[u_{\min}, U_{\max}]$ with $U_{\max} = 628094415072 / 10^{12} > u_D$** (where `Root.lean` proves $u_D < 628094415071 / 10^{12}$).
   - Consequently, any graph refuted by `m2_geometric_refuter_v2` + `verify_m2_strict_mpfr` is **rigorously impossible for ALL $u \in [u_{\min}, u_D]$** — including $u = u_D$ itself, with **zero $\delta$-gap**.
2. **What survives at $u = u_D$?**
   - Only graphs that are genuinely realizable at some $u \in [u_{\min}, u_D]$ — in particular, Danzer $N=17$ (34 edges) and its realizable spanning subgraphs (such as the 31-edge graph `shard=8500, idx=5603` discovered in Track D).
3. **Final Closure for Surviving Feasible Graphs (PO-8)**:
   - Every surviving feasible graph $G$ is handled by a **two-step exact argument**:
     1. *Subgraph absorption*: For any realization of a spanning subgraph $G \subseteq G_{\text{Danzer}}$ at $u \le u_D$, its maximal contact graph $G' \supseteq G$ (adding all pairs with $\langle p_i, p_j \rangle = u$) must ALSO appear in the E2 enumeration (or be isomorphic to Danzer $N=17$). Thus, proving global optimality only requires refuting **maximal** contact graphs, OR proving directly that $G$ admits no realization with $u < u_D$ (via Krawczyk / interval-Newton local uniqueness around Danzer's configuration, which certifies a concrete $\delta_G > 0$ and then refutes $G$ on $[u_{\min}, u_D - \delta_G]$!).
     2. *Critical distinction*: A $\delta$-split $[u_{\min}, u_D - \delta_G] \cup [u_D - \delta_G, u_D]$ is **ONLY** permitted per-graph when accompanied by a **matching proved local-optimality certificate on $[u_D - \delta_G, u_D]$** for that specific graph $G$. It is NEVER applied globally with an arbitrary unproved $\delta$.

---

## 3. Explicit Policy Against `native_decide`

- `native_decide` is **strictly prohibited** across all Lean files in `TammesContactGraphs` (enforced by `scripts/check_lean_hygiene.py` and `tests/test_m7a_soundness.py`).
- All Lean 4 theorems (`Axioms.lean`, `AxiomsM5.lean`, `AxiomsM6.lean`, `AxiomsM7a.lean`) are mechanically audited to depend **only** on `[propext, Classical.choice, Quot.sound]`.
- Large-scale certificate checking (millions of graphs) is explicitly classified under the **audited external GMP + 128-bit MPFR zero-search verifier TCB** (`scripts/verify_m2_strict_mpfr.c`), rather than smuggled into Lean via `native_decide`.
