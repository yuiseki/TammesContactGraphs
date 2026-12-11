import TammesContactGraphs.GlobalOpt.M6CommonMap
import TammesContactGraphs.GlobalOpt.M6IntervalAndEuler
import TammesContactGraphs.GlobalOpt.M6Pruning

/-!
# M6 Integrated Completeness Theorems

Assembles all mandatory M6 tracks (A1–A4, B1, C1a) on a single common active contact combinatorial
map `M` to prove the three locked integrated completeness theorems:

1. `admissibleL17Pruned_of_minEdgeOptimal17` (`Trusted_admissibleL17Pruned_of_minEdgeOptimal17`)
2. `admissibleL17Pruned_implies_admissibleL17` (`Trusted_admissibleL17Pruned_implies_admissibleL17`)
3. `tammes17_m6_integrated_completeness` (`Trusted_tammes17_m6_integrated_completeness`)
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-- **M6 Integrated Completeness 1**: Every minimum-edge optimal 17-point spherical code satisfies
`AdmissibleL17Pruned`. -/
theorem admissibleL17Pruned_of_minEdgeOptimal17 :
    Trusted_admissibleL17Pruned_of_minEdgeOptimal17 := by
  intro p hp
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hu0 : 0 < uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  obtain ⟨D, hfin, hdec, M, hM⟩ := exists_activeMap_with_rotPolarOrdered hp
  refine ⟨hp.1,
    minEdge_optimal17_active_card_ge_nine hp,
    minEdge_optimal17_rattlers_le_eight hp,
    active_card_add_rattlers_card p uOpt17,
    minEdge_optimal17_unshiftable hp,
    fun i hi => unshiftable_deg_ge_three hu0 hu1 hcode (mem_activeVertices_iff.mp hi)
      (minEdge_optimal17_unshiftable hp i hi),
    D, hfin, hdec, M, hM,
    admissible_deg3_neighbor_at_most_one_edge hp M hM,
    admissible_deg3_at_most_one_triangle hp M hM,
    activeMap_vertex_angle_sum_eq_two_pi hp M hM,
    no_adjacent_deg5_in_rhombus hp M hM,
    no_tri_quad_only_vertex_of_weight_le_five hp M hM,
    forbidden_local_patterns_A4 hp M hM,
    tammes17_interval_split_two_pi_div_seven hp M hM,
    activeMap_euler_degree_face_identities hp M hM⟩

/-- **M6 Integrated Completeness 2**: `AdmissibleL17Pruned` strictly refines M5's `AdmissibleL17`. -/
theorem admissibleL17Pruned_implies_admissibleL17 :
    Trusted_admissibleL17Pruned_implies_admissibleL17 := by
  intro p hp
  rcases hp with ⟨hopt, hact_card, hratt_card, hsum17, hunshift, hdeg_act,
    D, hfin, hdec, M, hM, _⟩
  rcases hM with ⟨hedge, hdeg, hconn, h2conn, h3conn, heuler, hsimple, hconv, hcover, hdisj,
    hperim, hflen, hratt_uniq, hratt_small, _hrot⟩
  exact ⟨hopt, hact_card, hratt_card, hsum17, hunshift, hdeg_act,
    D, hfin, hdec, M, hedge, hdeg, hconn, h2conn, h3conn, heuler, hsimple, hconv, hcover, hdisj,
    hperim, hflen, hratt_uniq, hratt_small⟩

/-- **M6 Integrated Completeness 3**: Existence of a minimum-edge globally optimal 17-point spherical
code satisfying `AdmissibleL17Pruned` on one common active contact map `M`. -/
theorem tammes17_m6_integrated_completeness :
    Trusted_tammes17_m6_integrated_completeness := by
  obtain ⟨p, hp⟩ := exists_minEdge_optimal17
  exact ⟨p, hp, admissibleL17Pruned_of_minEdgeOptimal17 p hp⟩

end

end TammesContactGraphs.GlobalOpt
