import TammesContactGraphs.GlobalOpt.M7cContractionSoundness

/-!
# M7c Axiom Audit

Verifies that all 6 M7c Track D theorems (LP-OBBT upper/lower bound soundness,
Krawczyk zero preservation, empty intersection refutation, mixed split+contraction
proof-tree soundness, and 4-point Gram determinant necessity in R^3) depend solely
on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, or a subset thereof).
-/

open TammesContactGraphs.GlobalOpt

/-- info: 'TammesContactGraphs.GlobalOpt.farkas_box_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farkas_box_upper_bound

/-- info: 'TammesContactGraphs.GlobalOpt.farkas_box_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms farkas_box_lower_bound

/-- info: 'TammesContactGraphs.GlobalOpt.krawczyk_preserves_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms krawczyk_preserves_zero

/-- info: 'TammesContactGraphs.GlobalOpt.empty_intersection_refutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms empty_intersection_refutes

/-- info: 'TammesContactGraphs.GlobalOpt.ContractSplitTree.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContractSplitTree.sound

/-- info: 'TammesContactGraphs.GlobalOpt.gram4_det_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gram4_det_eq_zero
