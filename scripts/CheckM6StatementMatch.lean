import TammesContactGraphs.GlobalOpt.M6TrustedStatements
import TammesContactGraphs.GlobalOpt.M6CommonMap
import TammesContactGraphs.GlobalOpt.M6IntervalAndEuler
import TammesContactGraphs.GlobalOpt.M6Pruning
import TammesContactGraphs.GlobalOpt.M6Completeness

/-!
# M6 Mechanical Statement-Match Check

Mechanically verifies via `Iff.rfl` (definitional type identity) and `@`-uninstantiated theorem
terms that every one of the 15 proved M6 theorems has the exact locked type declared in
`TammesContactGraphs.GlobalOpt.M6TrustedStatements`.
-/

namespace M6StatementMatchCheck

open TammesContactGraphs.GlobalOpt

private theorem checkPropMatch {P : Prop} (hP : P) (Q : Prop) (h : P ↔ Q) : Q := h.mp hP

-- 1. exists_activeMap_with_rotPolarOrdered
example : Trusted_exists_activeMap_with_rotPolarOrdered :=
  checkPropMatch @exists_activeMap_with_rotPolarOrdered
    Trusted_exists_activeMap_with_rotPolarOrdered Iff.rfl

-- 2. admissible_deg3_neighbor_at_most_one_edge
example : Trusted_admissible_deg3_neighbor_at_most_one_edge :=
  checkPropMatch @admissible_deg3_neighbor_at_most_one_edge
    Trusted_admissible_deg3_neighbor_at_most_one_edge Iff.rfl

-- 3. admissible_deg3_at_most_one_triangle
example : Trusted_admissible_deg3_at_most_one_triangle :=
  checkPropMatch @admissible_deg3_at_most_one_triangle
    Trusted_admissible_deg3_at_most_one_triangle Iff.rfl

-- 4. activeMap_vertex_angle_sum_eq_two_pi
example : Trusted_activeMap_vertex_angle_sum_eq_two_pi :=
  checkPropMatch @activeMap_vertex_angle_sum_eq_two_pi
    Trusted_activeMap_vertex_angle_sum_eq_two_pi Iff.rfl

-- 5. spherical_rhombus_gram_eq
example : Trusted_spherical_rhombus_gram_eq :=
  checkPropMatch @spherical_rhombus_gram_eq
    Trusted_spherical_rhombus_gram_eq Iff.rfl

-- 6. rhombus_corner_angle_le_two_alpha
example : Trusted_rhombus_corner_angle_le_two_alpha :=
  checkPropMatch @rhombus_corner_angle_le_two_alpha
    Trusted_rhombus_corner_angle_le_two_alpha Iff.rfl

-- 7. cos_two_pi_sub_four_alpha_gt_neg_one_ninth
example : Trusted_cos_two_pi_sub_four_alpha_gt_neg_one_ninth :=
  checkPropMatch @cos_two_pi_sub_four_alpha_gt_neg_one_ninth
    Trusted_cos_two_pi_sub_four_alpha_gt_neg_one_ninth Iff.rfl

-- 8. no_adjacent_deg5_in_rhombus
example : Trusted_no_adjacent_deg5_in_rhombus :=
  checkPropMatch @no_adjacent_deg5_in_rhombus
    Trusted_no_adjacent_deg5_in_rhombus Iff.rfl

-- 9. no_tri_quad_only_vertex_of_weight_le_five
example : Trusted_no_tri_quad_only_vertex_of_weight_le_five :=
  checkPropMatch @no_tri_quad_only_vertex_of_weight_le_five
    Trusted_no_tri_quad_only_vertex_of_weight_le_five Iff.rfl

-- 10. forbidden_local_patterns_A4
example : Trusted_forbidden_local_patterns_A4 :=
  checkPropMatch @forbidden_local_patterns_A4
    Trusted_forbidden_local_patterns_A4 Iff.rfl

-- 11. tammes17_interval_split_two_pi_div_seven
example : Trusted_tammes17_interval_split_two_pi_div_seven :=
  checkPropMatch @tammes17_interval_split_two_pi_div_seven
    Trusted_tammes17_interval_split_two_pi_div_seven Iff.rfl

-- 12. activeMap_euler_degree_face_identities
example : Trusted_activeMap_euler_degree_face_identities :=
  checkPropMatch @activeMap_euler_degree_face_identities
    Trusted_activeMap_euler_degree_face_identities Iff.rfl

-- 13. admissibleL17Pruned_of_minEdgeOptimal17
example : Trusted_admissibleL17Pruned_of_minEdgeOptimal17 :=
  checkPropMatch @admissibleL17Pruned_of_minEdgeOptimal17
    Trusted_admissibleL17Pruned_of_minEdgeOptimal17 Iff.rfl

-- 14. admissibleL17Pruned_implies_admissibleL17
example : Trusted_admissibleL17Pruned_implies_admissibleL17 :=
  checkPropMatch @admissibleL17Pruned_implies_admissibleL17
    Trusted_admissibleL17Pruned_implies_admissibleL17 Iff.rfl

-- 15. tammes17_m6_integrated_completeness
example : Trusted_tammes17_m6_integrated_completeness :=
  checkPropMatch @tammes17_m6_integrated_completeness
    Trusted_tammes17_m6_integrated_completeness Iff.rfl

end M6StatementMatchCheck
