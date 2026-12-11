import TammesContactGraphs.GlobalOpt.M6CommonMap
import TammesContactGraphs.GlobalOpt.M6IntervalAndEuler
import TammesContactGraphs.GlobalOpt.M6Pruning
import TammesContactGraphs.GlobalOpt.M6Completeness

/-!
# M6 Axiom Audit

Verifies that all 15 locked M6 theorems depend solely on standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`, or a subset thereof), with zero `sorryAx`,
zero `Lean.ofReduceBool` / `native_decide`, and zero custom axioms.
-/

open TammesContactGraphs.GlobalOpt

/-! ## M6CommonMap.lean (Tracks A0, A2) -/

/-- info: 'TammesContactGraphs.GlobalOpt.exists_activeMap_with_rotPolarOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_activeMap_with_rotPolarOrdered

/-- info: 'TammesContactGraphs.GlobalOpt.activeMap_vertex_angle_sum_eq_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeMap_vertex_angle_sum_eq_two_pi

/-! ## M6Pruning.lean (Tracks A1, A3, A4) -/

/-- info: 'TammesContactGraphs.GlobalOpt.admissible_deg3_neighbor_at_most_one_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissible_deg3_neighbor_at_most_one_edge

/-- info: 'TammesContactGraphs.GlobalOpt.admissible_deg3_at_most_one_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissible_deg3_at_most_one_triangle

/-- info: 'TammesContactGraphs.GlobalOpt.spherical_rhombus_gram_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms spherical_rhombus_gram_eq

/-- info: 'TammesContactGraphs.GlobalOpt.rhombus_corner_angle_le_two_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rhombus_corner_angle_le_two_alpha

/-- info: 'TammesContactGraphs.GlobalOpt.cos_two_pi_sub_four_alpha_gt_neg_one_ninth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cos_two_pi_sub_four_alpha_gt_neg_one_ninth

/-- info: 'TammesContactGraphs.GlobalOpt.no_adjacent_deg5_in_rhombus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_adjacent_deg5_in_rhombus

/-- info: 'TammesContactGraphs.GlobalOpt.no_tri_quad_only_vertex_of_weight_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_tri_quad_only_vertex_of_weight_le_five

/-- info: 'TammesContactGraphs.GlobalOpt.forbidden_local_patterns_A4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forbidden_local_patterns_A4

/-! ## M6IntervalAndEuler.lean (Tracks B1, C1a) -/

/-- info: 'TammesContactGraphs.GlobalOpt.tammes17_interval_split_two_pi_div_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tammes17_interval_split_two_pi_div_seven

/-- info: 'TammesContactGraphs.GlobalOpt.activeMap_euler_degree_face_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeMap_euler_degree_face_identities

/-! ## M6Completeness.lean (Integrated Completeness) -/

/-- info: 'TammesContactGraphs.GlobalOpt.admissibleL17Pruned_of_minEdgeOptimal17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissibleL17Pruned_of_minEdgeOptimal17

/-- info: 'TammesContactGraphs.GlobalOpt.admissibleL17Pruned_implies_admissibleL17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissibleL17Pruned_implies_admissibleL17

/-- info: 'TammesContactGraphs.GlobalOpt.tammes17_m6_integrated_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tammes17_m6_integrated_completeness
