# M7b Track F: Proof Architecture & Trusted Computing Base (TCB) Audit

## 1. Kernel-Verified Lean 4 Additions in M7b

Module: `TammesContactGraphs/GlobalOpt/M7bBoundaryAndCert.lean`
Axiom audit script: `scripts/AxiomsM7b.lean` (integrated into `scripts/verify_lean_ci.sh`)

All 6 new theorems compile with **zero `sorry`**, **zero `native_decide`**, and depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

| Theorem | Role in Global Optimality Proof | TCB Reduction |
|---|---|---|
| `danzer17_inner_0_1` | Proves $\langle X_D(0), X_D(1) \rangle = u_D$ | Exact contact witness for Danzer $N=17$ |
| `danzer17_gram_ball_equiv_XD` | Bridges M4's `danzer17_gram_bridge_local_optimality` ($\delta_{\mathrm{Gram}} = 1/2{,}000{,}000$) to `TNODE_DANZER_BALL` | Connects certificate verifier directly to M4 |
| `danzer17_gram_ball_no_strict_improvement` | Proves NO 17-point unit-sphere code in the $\delta_{\mathrm{Gram}}$ Gram ball around $X_D \circ \sigma$ satisfies $\forall i \neq j,\; \langle q_i, q_j \rangle < u_D$ | Formally closes the Danzer boundary obligation |
| `RatInterval.mem_bisect` | Unconditional bisection coverage of `[I.lo, I.hi]` at any rational `m` | Soundness of `TNODE_SPLIT_U` / `TNODE_SPLIT_ANG` |
| `SplitTree.sound` | Inductive soundness of finite zero-search explicit binary split trees over rational boxes | Eliminates split-tree logic from informal trust |
| `farkas_box_infeasible` | Exact rational box-LP Farkas dual soundness for `A x <= b` & `lb <= x <= ub` | Directly formalizes exact GMP `mpq_t` check in `S1_angle_lp` & `TNODE_LP_LEAF` |

## 2. Explicit Remaining TCB Inventory

To maintain strict mathematical honesty, every component still outside the Lean 4 kernel is catalogued below:

1. **Combinatorial Enumeration (`plantri_m6` + `independent_class_filter_m6_fast`)**:
   - The mathematical pruning rules are 100% kernel-verified in M6 (`M6Pruning.lean`, `M6Completeness.lean`), but the C implementation of `plantri` isomorphism-free generation and the E2 streaming filter remain external C code (mitigated by independent cross-checks on $n \le 14$ and differential testing).
2. **Independent 128-bit MPFR & Exact GMP `mpq_t` Certificate Verifier (`scripts/verify_m2_strict_mpfr.c`)**:
   - All certificates emitted by the 64-bit solver (`m7b_residual_solver.c`) are **untrusted hints**; soundness depends ONLY on `verify_m2_strict_mpfr.c` (zero search, outward-rounded 128-bit MPFR, exact GMP `mpq_t` Farkas checks).
   - Remaining verification-time lemmas proved in 128-bit MPFR rather than Lean 4:
     - P2a/P2b (5-gon bounds, `--verify-5gon-lemmas`)
     - P5 (4-edge chain bound, `--verify-p5-chain-lemma`)
     - P6 (closed 6-gon bounds, `--verify-6gon-lemmas`)
     - Track D (`cap(6-gon) <= 1` perimeter monotonicity inequality + disjoint-cap area lower bound, `--verify-rattler-lemmas`)
   - Note: P3 (two-circle intersection) and P4 (3-edge chain bound) are already kernel-verified in Lean 4 (`M7SoundnessLemmas.lean`), and Danzer Gram-ball closure, rational split-tree coverage, and rational box-LP Farkas soundness are now kernel-verified in Lean 4 (`M7bBoundaryAndCert.lean`).
3. **Unresolved Residual Tail & Danzer 36-Subgraph Global Enclosure**:
   - M7b dramatically reduces $n=13..15$ residuals (by 52.8–86.9%) and closes ~18–20% of `n=17` `pf=255` residuals at `50 ms/graph`, but a finite residual tail remains (especially high-DOF $n=16, 17$ graphs and full $[3/5, u_D]$ interval-Newton closure of the 36 Danzer convex spanning subgraphs into the $\delta_{\mathrm{Gram}}$ ball).

## 3. Verification Architecture Diagram

```
[Untrusted Fast C Solver: m7b_residual_solver.c (64-bit IEEE-754)]
        │  emits zero-search explicit certificates (JSONL):
        │  S0_rattler_cap | S1_angle_lp | S2_interval_prop |
        │  S3_rigid_3d_ia | S3_tree_3d_ia (with TNODE_LP_LEAF) |
        │  S3_danzer_ball_tree (with TNODE_DANZER_BALL)
        ▼
[Independent Reference Verifier: verify_m2_strict_mpfr.c]
        │  • 128-bit MPFR outward-rounded interval arithmetic
        │  • 100% exact GMP mpq_t Farkas dual checks
        │  • Zero search / zero solver heuristics
        ▼
[Lean 4 Kernel-Verified Proof Foundation (zero sorry, standard axioms)]
        • M4: Danzer17/LocalOpt.lean (danzer17_gram_bridge_local_optimality)
        • M5: GlobalOpt/Completeness.lean & RattlerFaces.lean
        • M6: GlobalOpt/M6Completeness.lean (15/15 pruning theorems)
        • M7a: GlobalOpt/M7SoundnessLemmas.lean (P3 & P4)
        • M7b: GlobalOpt/M7bBoundaryAndCert.lean (Danzer Gram-ball bridge,
               SplitTree.sound, farkas_box_infeasible)
```
