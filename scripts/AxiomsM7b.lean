import TammesContactGraphs.GlobalOpt.M7bBoundaryAndCert

/-!
# M7b Axiom Audit

Verifies that all 6 M7b Track F theorems (Danzer boundary Gram-ball closure,
rational interval bisection & explicit split-tree soundness, and exact rational
box-LP Farkas dual soundness) depend solely on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, or a subset thereof).
-/

open TammesContactGraphs.GlobalOpt

/-- info: 'TammesContactGraphs.GlobalOpt.danzer17_inner_0_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_inner_0_1

/-- info: 'TammesContactGraphs.GlobalOpt.danzer17_gram_ball_equiv_XD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_gram_ball_equiv_XD

/-- info: 'TammesContactGraphs.GlobalOpt.danzer17_gram_ball_no_strict_improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms danzer17_gram_ball_no_strict_improvement

/-- info: 'TammesContactGraphs.GlobalOpt.RatInterval.mem_bisect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RatInterval.mem_bisect

/-- info: 'TammesContactGraphs.GlobalOpt.SplitTree.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SplitTree.sound

/-- info: 'TammesContactGraphs.GlobalOpt.farkas_box_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farkas_box_infeasible
