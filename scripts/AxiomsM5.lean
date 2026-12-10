import TammesContactGraphs.GlobalOpt.Attainment
import TammesContactGraphs.GlobalOpt.ContactGeom
import TammesContactGraphs.GlobalOpt.Normalization
import TammesContactGraphs.GlobalOpt.CombinatorialMap
import TammesContactGraphs.GlobalOpt.ConvexHullTriangulation
import TammesContactGraphs.GlobalOpt.SphericalFaces
import TammesContactGraphs.GlobalOpt.ActiveMapConnectivity
import TammesContactGraphs.GlobalOpt.SphericalPerimeter
import TammesContactGraphs.GlobalOpt.RattlerFaces
import TammesContactGraphs.GlobalOpt.Completeness

/-!
# M5 Axiom Audit (Completed Modules)

Verifies that every headline proved theorem in the completed M5 modules (`Attainment`,
`ContactGeom`, `Normalization`, `CombinatorialMap`, and `ConvexHullTriangulation` Sections 1–4b-1)
depends solely on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, or a subset
thereof), with zero `sorryAx` and zero `Lean.ofReduceBool` / `native_decide`.
-/

open TammesContactGraphs.GlobalOpt

/-! ## Attainment.lean -/

/-- info: 'TammesContactGraphs.GlobalOpt.exists_optimal_tammes17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_optimal_tammes17

/-- info: 'TammesContactGraphs.GlobalOpt.arccos_uD_le_tammes17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arccos_uD_le_tammes17

/-- info: 'TammesContactGraphs.GlobalOpt.uOpt17_le_uD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOpt17_le_uD

/-- info: 'TammesContactGraphs.GlobalOpt.ultimate_goal_iff_tammes17_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ultimate_goal_iff_tammes17_eq

/-- info: 'TammesContactGraphs.GlobalOpt.cap_area_upper_bound_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_area_upper_bound_17

/-- info: 'TammesContactGraphs.GlobalOpt.delsarte11_no_code_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms delsarte11_no_code_17

/-- info: 'TammesContactGraphs.GlobalOpt.tammes17_lt_arccos_three_fifths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tammes17_lt_arccos_three_fifths

/-- info: 'TammesContactGraphs.GlobalOpt.three_fifths_lt_uOpt17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms three_fifths_lt_uOpt17

/-- info: 'TammesContactGraphs.GlobalOpt.uOpt17_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uOpt17_bounds

/-- info: 'TammesContactGraphs.GlobalOpt.pi_div_four_lt_tammes17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_div_four_lt_tammes17

/-- info: 'TammesContactGraphs.GlobalOpt.tammes17_lt_pi_div_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tammes17_lt_pi_div_three

/-! ## ContactGeom.lean -/

/-- info: 'TammesContactGraphs.GlobalOpt.universal_contact_deg_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms universal_contact_deg_le_five

/-- info: 'TammesContactGraphs.GlobalOpt.cramer_triple_E3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cramer_triple_E3

/-- info: 'TammesContactGraphs.GlobalOpt.exists_rightHanded_tangent_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_rightHanded_tangent_frame

/-- info: 'TammesContactGraphs.GlobalOpt.contact_edge_exposed_1face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contact_edge_exposed_1face

/-- info: 'TammesContactGraphs.GlobalOpt.contact_edges_noncrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contact_edges_noncrossing

/-- info: 'TammesContactGraphs.GlobalOpt.in_strictlyConvexSphPoly_iff_fan_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms in_strictlyConvexSphPoly_iff_fan_cone

/-- info: 'TammesContactGraphs.GlobalOpt.ear_no_rattler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ear_no_rattler

/-- info: 'TammesContactGraphs.GlobalOpt.triangle_no_rattler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangle_no_rattler

/-- info: 'TammesContactGraphs.GlobalOpt.convex_quad_no_rattler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms convex_quad_no_rattler

/-- info: 'TammesContactGraphs.GlobalOpt.convex_pentagon_no_rattler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms convex_pentagon_no_rattler

/-- info: 'TammesContactGraphs.GlobalOpt.rattler_dist_to_contact_edge_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rattler_dist_to_contact_edge_gt_half

/-! ## Normalization.lean -/

/-- info: 'TammesContactGraphs.GlobalOpt.exists_minEdge_optimal17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_minEdge_optimal17

/-- info: 'TammesContactGraphs.GlobalOpt.minEdge_optimal17_unshiftable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minEdge_optimal17_unshiftable

/-- info: 'TammesContactGraphs.GlobalOpt.unshiftable_deg_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unshiftable_deg_ge_three

/-- info: 'TammesContactGraphs.GlobalOpt.unshiftable_consecutive_angle_lt_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unshiftable_consecutive_angle_lt_pi

/-- info: 'TammesContactGraphs.GlobalOpt.hemisphere_escape_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hemisphere_escape_uniform

/-- info: 'TammesContactGraphs.GlobalOpt.ball_subset_convexHull_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ball_subset_convexHull_of_component

/-- info: 'TammesContactGraphs.GlobalOpt.zero_mem_convexHull_of_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_mem_convexHull_of_component

/-- info: 'TammesContactGraphs.GlobalOpt.minEdge_optimal17_active_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minEdge_optimal17_active_nonempty

/-- info: 'TammesContactGraphs.GlobalOpt.minEdge_optimal17_active_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minEdge_optimal17_active_connected

/-- info: 'TammesContactGraphs.GlobalOpt.minEdge_optimal17_active_card_ge_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minEdge_optimal17_active_card_ge_nine

/-- info: 'TammesContactGraphs.GlobalOpt.minEdge_optimal17_rattlers_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms minEdge_optimal17_rattlers_le_eight

/-! ## CombinatorialMap.lean -/

/-- info: 'TammesContactGraphs.GlobalOpt.ribbon_euler_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ribbon_euler_le

/-- info: 'TammesContactGraphs.GlobalOpt.CombMap.combMap_euler_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CombMap.combMap_euler_le

/-- info: 'TammesContactGraphs.GlobalOpt.CombMap.isConnected_of_vertex_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CombMap.isConnected_of_vertex_connected

/-- info: 'TammesContactGraphs.GlobalOpt.CombMap.deleteEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CombMap.deleteEdge

/-- info: 'TammesContactGraphs.GlobalOpt.two_connected_of_vertex_simple_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_connected_of_vertex_simple_faces

/-! ## ConvexHullTriangulation.lean (Sections 1–4b-1) -/

/-- info: 'TammesContactGraphs.GlobalOpt.facetCycle_strictlyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms facetCycle_strictlyConvex

/-- info: 'TammesContactGraphs.GlobalOpt.facetNormal_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms facetNormal_unique

/-- info: 'TammesContactGraphs.GlobalOpt.exists_unique_adjacent_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_adjacent_facet

/-- info: 'TammesContactGraphs.GlobalOpt.vertex_mem_some_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vertex_mem_some_facet

/-- info: 'TammesContactGraphs.GlobalOpt.contact_edge_is_facet_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contact_edge_is_facet_boundary

/-- info: 'TammesContactGraphs.GlobalOpt.tri_isPositiveSphericalTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tri_isPositiveSphericalTriangle

/-- info: 'TammesContactGraphs.GlobalOpt.pairwise_disjoint_openTriangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairwise_disjoint_openTriangles

/-- info: 'TammesContactGraphs.GlobalOpt.surfaceAreaMeasure_hullBadSet_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms surfaceAreaMeasure_hullBadSet_zero

/-- info: 'TammesContactGraphs.GlobalOpt.univ_diff_badSet_subset_iUnion_openTriangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms univ_diff_badSet_subset_iUnion_openTriangles

/-- info: 'TammesContactGraphs.GlobalOpt.hullDart_inj_of_src_dst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullDart_inj_of_src_dst

/-- info: 'TammesContactGraphs.GlobalOpt.exists_unique_twin_hullDart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_twin_hullDart

/-- info: 'TammesContactGraphs.GlobalOpt.hullInvFun_invol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullInvFun_invol

/-- info: 'TammesContactGraphs.GlobalOpt.hullSrc_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullSrc_rot

/-- info: 'TammesContactGraphs.GlobalOpt.hullDst_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullDst_rot

/-- info: 'TammesContactGraphs.GlobalOpt.hullFacePerm_eq_nextTri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullFacePerm_eq_nextTri

/-- info: 'TammesContactGraphs.GlobalOpt.hullSrc_surj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullSrc_surj

/-- info: 'TammesContactGraphs.GlobalOpt.perm_orbit_pos_angle_sum_eq_mul_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perm_orbit_pos_angle_sum_eq_mul_two_pi

/-- info: 'TammesContactGraphs.GlobalOpt.sum_disjoint_openCircleArc_le_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_disjoint_openCircleArc_le_two_pi

/-- info: 'TammesContactGraphs.GlobalOpt.perm_single_orbit_and_angle_sum_eq_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perm_single_orbit_and_angle_sum_eq_two_pi

/-- info: 'TammesContactGraphs.GlobalOpt.positiveSphericalTriangle_interiorAngle_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms positiveSphericalTriangle_interiorAngle_step

/-- info: 'TammesContactGraphs.GlobalOpt.openCircleArc_nudge_mem_openVertexSphericalTriangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openCircleArc_nudge_mem_openVertexSphericalTriangle

/-- info: 'TammesContactGraphs.GlobalOpt.hullDart_openCircleArc_pairwiseDisjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullDart_openCircleArc_pairwiseDisjoint

/-- info: 'TammesContactGraphs.GlobalOpt.exists_tangent_polarAngle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_tangent_polarAngle

/-- info: 'TammesContactGraphs.GlobalOpt.hullTriMap_rot_transitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullTriMap_rot_transitive

/-- info: 'TammesContactGraphs.GlobalOpt.hullTriMap_vertex_angle_sum_eq_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullTriMap_vertex_angle_sum_eq_two_pi

/-- info: 'TammesContactGraphs.GlobalOpt.hullTriMap_faceCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullTriMap_faceCount_eq

/-- info: 'TammesContactGraphs.GlobalOpt.isClosed_triClosedSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_triClosedSet

/-- info: 'TammesContactGraphs.GlobalOpt.iUnion_triClosedSet_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iUnion_triClosedSet_eq_univ

/-- info: 'TammesContactGraphs.GlobalOpt.triClosedSet_inter_nonempty_implies_facet_inter_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triClosedSet_inter_nonempty_implies_facet_inter_nonempty

/-- info: 'TammesContactGraphs.GlobalOpt.hullTriMap_facet_vertex_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullTriMap_facet_vertex_connected

/-- info: 'TammesContactGraphs.GlobalOpt.hullTriMap_isConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullTriMap_isConnected

/-- info: 'TammesContactGraphs.GlobalOpt.sum_surfaceAreaMeasure_triOpenSet_eq_four_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_surfaceAreaMeasure_triOpenSet_eq_four_pi

/-- info: 'TammesContactGraphs.GlobalOpt.hullTriMap_area_angle_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullTriMap_area_angle_sum_eq

/-- info: 'TammesContactGraphs.GlobalOpt.hullTriMap_euler_eq_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hullTriMap_euler_eq_two

/-! ## SphericalFaces.lean -/

/-- info: 'TammesContactGraphs.GlobalOpt.glue_endpoint_support_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_endpoint_support_pos

/-- info: 'TammesContactGraphs.GlobalOpt.glue_endpoint_support_pos_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_endpoint_support_pos_left

/-- info: 'TammesContactGraphs.GlobalOpt.glue_shared_edge_last_support_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_shared_edge_last_support_pos

/-- info: 'TammesContactGraphs.GlobalOpt.glue_shared_edge_first_support_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_shared_edge_first_support_pos

/-- info: 'TammesContactGraphs.GlobalOpt.glue_crossing_vec_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_crossing_vec_span

/-- info: 'TammesContactGraphs.GlobalOpt.glue_crossing_cone_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_crossing_cone_pos

/-- info: 'TammesContactGraphs.GlobalOpt.glue_shared_edge_crossing_cone_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_shared_edge_crossing_cone_pos

/-- info: 'TammesContactGraphs.GlobalOpt.glue_edge_v1_pos_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_edge_v1_pos_v2

/-- info: 'TammesContactGraphs.GlobalOpt.glue_strictlyConvexSphPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_strictlyConvexSphPoly

/-- info: 'TammesContactGraphs.GlobalOpt.glue_sphericalPolygon_closedSet_eq_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms glue_sphericalPolygon_closedSet_eq_union

-- Unit B-2a: Active Core & Initial Convex-Hull Map
/-- info: 'TammesContactGraphs.GlobalOpt.dense_univ_diff_hullBadSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dense_univ_diff_hullBadSet

/-- info: 'TammesContactGraphs.GlobalOpt.activeCorePts_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeCorePts_injective

/-- info: 'TammesContactGraphs.GlobalOpt.activeCore_ball_subset_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeCore_ball_subset_convexHull

/-- info: 'TammesContactGraphs.GlobalOpt.activeCore_not_isShiftable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeCore_not_isShiftable

/-- info: 'TammesContactGraphs.GlobalOpt.activeCore_contactDeg_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeCore_contactDeg_bounds

/-- info: 'TammesContactGraphs.GlobalOpt.activeCore_contact_edge_has_dart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeCore_contact_edge_has_dart

-- Unit B-2b: Open Spherical Polygons & Persistent Map Invariants
/-- info: 'TammesContactGraphs.GlobalOpt.isOpen_openSphericalPolygon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOpen_openSphericalPolygon

/-- info: 'TammesContactGraphs.GlobalOpt.faceCyclePoly_sameCycle_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faceCyclePoly_sameCycle_props

/-- info: 'TammesContactGraphs.GlobalOpt.initialGeometricFaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms initialGeometricFaceMap

-- Unit B-2c: Rotation Polar Order & Merged Corner Positivity
/-- info: 'TammesContactGraphs.GlobalOpt.initial_rotPolarOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms initial_rotPolarOrdered

/-- info: 'TammesContactGraphs.GlobalOpt.deleteEdge_rotPolarOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deleteEdge_rotPolarOrdered

/-- info: 'TammesContactGraphs.GlobalOpt.merged_corner_pos_of_rotPolarOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms merged_corner_pos_of_rotPolarOrdered

-- Unit B-2d/e/f: Non-Contact Edge Deletion & Active Contact Map Construction
/-- info: 'TammesContactGraphs.GlobalOpt.faceClosedSet_subset_open_of_not_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms faceClosedSet_subset_open_of_not_bad

/-- info: 'TammesContactGraphs.GlobalOpt.deleteEdge_geometricFaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deleteEdge_geometricFaceMap

/-- info: 'TammesContactGraphs.GlobalOpt.exists_activeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_activeMap

/-! ## ActiveMapConnectivity.lean (M5 Unit B-3) -/

/-- info: 'TammesContactGraphs.GlobalOpt.strictlyConvexSphPoly_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictlyConvexSphPoly_injective

/-- info: 'TammesContactGraphs.GlobalOpt.vertex_simple_faces_of_strictlyConvex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vertex_simple_faces_of_strictlyConvex

/-- info: 'TammesContactGraphs.GlobalOpt.activeMap_two_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeMap_two_connected

/-- info: 'TammesContactGraphs.GlobalOpt.sphericalDiagonalMidpoint_mem_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sphericalDiagonalMidpoint_mem_closed

/-- info: 'TammesContactGraphs.GlobalOpt.sphericalDiagonalMidpoint_mem_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sphericalDiagonalMidpoint_mem_open

/-- info: 'TammesContactGraphs.GlobalOpt.closedSphericalPolygon_subset_closure_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedSphericalPolygon_subset_closure_open

/-- info: 'TammesContactGraphs.GlobalOpt.face_sameCycle_of_nonadj_shared_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_sameCycle_of_nonadj_shared_vertices

/-- info: 'TammesContactGraphs.GlobalOpt.face_sameCycle_of_adj_shared_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_sameCycle_of_adj_shared_vertices

/-- info: 'TammesContactGraphs.GlobalOpt.face_boundary_avoid2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_boundary_avoid2

/-- info: 'TammesContactGraphs.GlobalOpt.neighbors_connected_avoid2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms neighbors_connected_avoid2

/-- info: 'TammesContactGraphs.GlobalOpt.activeMap_three_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeMap_three_connected

/-- info: 'TammesContactGraphs.GlobalOpt.exists_activeMap_three_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_activeMap_three_connected

/-! ## SphericalPerimeter.lean (M5 Unit B-4 / B-5a) -/

/-- info: 'TammesContactGraphs.GlobalOpt.exists_open_hemisphere_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_open_hemisphere_center

/-- info: 'TammesContactGraphs.GlobalOpt.pairwise_disjoint_hemisphereDisagreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairwise_disjoint_hemisphereDisagreement

/-- info: 'TammesContactGraphs.GlobalOpt.openHemisphereIntersection_pos_measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms openHemisphereIntersection_pos_measure

/-- info: 'TammesContactGraphs.GlobalOpt.face_perimeter_lt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms face_perimeter_lt_two_pi

/-- info: 'TammesContactGraphs.GlobalOpt.activeMap_face_edge_geoDist_eq_tammes17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeMap_face_edge_geoDist_eq_tammes17

/-- info: 'TammesContactGraphs.GlobalOpt.activeMap_face_size_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeMap_face_size_bounds

/-- info: 'TammesContactGraphs.GlobalOpt.exists_activeMap_face_size_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_activeMap_face_size_bounds

/-! ## RattlerFaces.lean (M5 Unit B-5b / B-5c) -/

/-- info: 'TammesContactGraphs.GlobalOpt.closedSphericalPolygon_diff_open_onGeodesicArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms closedSphericalPolygon_diff_open_onGeodesicArc

/-- info: 'TammesContactGraphs.GlobalOpt.rattler_not_on_activeMap_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rattler_not_on_activeMap_edge

/-- info: 'TammesContactGraphs.GlobalOpt.rattler_mem_unique_open_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rattler_mem_unique_open_face

/-- info: 'TammesContactGraphs.GlobalOpt.rattler_not_mem_small_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rattler_not_mem_small_face

/-- info: 'TammesContactGraphs.GlobalOpt.rattler_mem_unique_six_or_seven_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rattler_mem_unique_six_or_seven_face

/-! ## Completeness.lean (M5 Unit C) -/

/-- info: 'TammesContactGraphs.GlobalOpt.tammes17_m5_universal_baseline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tammes17_m5_universal_baseline

/-- info: 'TammesContactGraphs.GlobalOpt.activeMap_vertexDeg_eq_contactDeg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeMap_vertexDeg_eq_contactDeg

/-- info: 'TammesContactGraphs.GlobalOpt.admissibleL17_of_minEdgeOptimal17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admissibleL17_of_minEdgeOptimal17

/-- info: 'TammesContactGraphs.GlobalOpt.tammes17_m5_integrated_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tammes17_m5_integrated_completeness
