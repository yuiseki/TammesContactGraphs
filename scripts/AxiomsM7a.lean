import TammesContactGraphs.GlobalOpt.M7SoundnessLemmas

/-!
# M7a Axiom Audit

Verifies that all 9 M7a Track A (P3 spherical two-circle intersection) and Track B
(P4 universal 3-edge chain inequality) theorems depend solely on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, or a subset thereof), with zero `sorryAx`,
zero `Lean.ofReduceBool` / `native_decide`, and zero custom axioms.
-/

open TammesContactGraphs.GlobalOpt

/-- info: 'TammesContactGraphs.GlobalOpt.twoCirclePoint_inner_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoCirclePoint_inner_left

/-- info: 'TammesContactGraphs.GlobalOpt.twoCirclePoint_inner_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoCirclePoint_inner_right

/-- info: 'TammesContactGraphs.GlobalOpt.twoCirclePoint_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoCirclePoint_norm_sq

/-- info: 'TammesContactGraphs.GlobalOpt.twoCircle_necessary_and_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoCircle_necessary_and_branches

/-- info: 'TammesContactGraphs.GlobalOpt.twoCirclePoint_tangent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoCirclePoint_tangent_eq

/-- info: 'TammesContactGraphs.GlobalOpt.threeEdgeChain_inner_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms threeEdgeChain_inner_sub_eq

/-- info: 'TammesContactGraphs.GlobalOpt.threeEdgeChain_halfAngle_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms threeEdgeChain_halfAngle_factor

/-- info: 'TammesContactGraphs.GlobalOpt.p4_adjacent_angle_sum_ge_three_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p4_adjacent_angle_sum_ge_three_alpha

/-- info: 'TammesContactGraphs.GlobalOpt.p4_adjacent_angle_sum_ge_three_alpha_of_cot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms p4_adjacent_angle_sum_ge_three_alpha_of_cot
