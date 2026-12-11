# TammesContactGraphs — Resumption Index & M5 Technical Handoff

**Repository**: `yuiseki/TammesContactGraphs` (`main` branch)  
**Target Milestone**: `tammes-17-M5` (`Status: READY`, canonical SHA-256 `3c0dc8ad26931fcc6c928c927a5b6110469eae17dc5d06553e84c57dd6d78416`)  
**Governance Repo**: `yuiseki/LeanYuisekinLeftToSolve` (branch `agy/tammes-17-plan-and-m1-pilot`, PR #9 — **DO NOT MERGE**)  
**Latest M5 Checkpoint**: **M5 mathematical proof COMPLETE** — Unit A (`ConvexHullTriangulation.lean`), Unit B-1/B-2 (`SphericalFaces.lean`), Unit B-3 (`ActiveMapConnectivity.lean`), Unit B-4/B-5a (`SphericalPerimeter.lean`), **Unit B-5b/c (`TammesContactGraphs/GlobalOpt/RattlerFaces.lean`: `rattler_mem_unique_open_face`, `rattler_not_mem_small_face`, `rattler_mem_unique_six_or_seven_face`)**, and **Unit C (`TammesContactGraphs/GlobalOpt/Completeness.lean`: `tammes17_m5_universal_baseline`, `activeMap_vertexDeg_eq_contactDeg`, `AdmissibleL17`, `admissibleL17_of_minEdgeOptimal17`, `tammes17_m5_integrated_completeness`)** are complete, built with `0` warnings, added to CI `BUILD_TARGETS`, and axiom-audited (`[propext, Classical.choice, Quot.sound]`, `23` M3/M4 + `125` M5 = `148` checks; `0` hygiene violations across `22` files). Note: M5 Task 4 numerical screening (`scripts/screen_tammes17_counterexamples.py`) remains unexecuted, and global optimality of Tammes `N = 17` (`tammes17 = Real.arccos uD`) is not yet proved.

---

## 1. Immediate Resumption Protocol (No Repo Re-Exploration Needed)

### Hard Rules & Prohibitions
1. **Do NOT weaken M5 success criteria** or treat any unproved module (`ConvexHullTriangulation` Section 4b-2, `SphericalFaces`, `Completeness`) or unexecuted script (`scripts/screen_tammes17_counterexamples.py`) as complete.
2. **Do NOT delete/prune any search candidate** using an unproved condition (Fallbacks 1, 2, 3 are mandatory unless proved in Lean on the common witness `X_opt`).
3. **Do NOT modify**:
   - M3/M4 Lean files: `TammesContactGraphs/Danzer17/*`, `TammesContactGraphs/LocalOpt/*`, `TammesContactGraphs.lean`, `scripts/Axioms.lean`.
   - External sibling repos (`.lake/packages/lean-geodesy` is read-only; no extensions to `LeanStateEstimation`, etc.).
   - `M1`, `M2`, `README.md`, or the body of `M5-global-necessary-conditions.md` in `LeanYuisekinLeftToSolve.agy`.
4. **Path Hygiene**: Never commit local home-directory or workspace absolute paths in any tracked file.
5. **Resource Isolation & Portable CPU Accounting**: Execute ALL Lean builds, Lean checks, Python scripts, and tests **serially** (never overlap heavy jobs; never use `pgrep -f`, `pkill -f`, `du`, or `|| true`), using environment-appropriate measurement/enforcement and recording into the Git-tracked portable ledger (`results/stage0_cpu_ledger.json`, see `docs/COMPUTE_ACCOUNTING.md`):
   - **Linux host** (kernel-enforced shared cgroup slice):
     ```bash
     ./scripts/run_in_shared_cgroup.sh --telemetry-out results/<name>_telemetry.json -- \
       taskset -c 0,1 <command>
     ```
   - **macOS host** (advisory `LEAN_NUM_THREADS=2` + `RUSAGE_CHILDREN` measurement into the portable ledger; no Linux cgroup hard kill):
     ```bash
     LEAN_NUM_THREADS=2 python3 scripts/run_measured.py \
       --step <step> --mission <mission> --ledger results/stage0_cpu_ledger.json -- <command>
     ```

### Exact Build & Axiom Verification Commands
```bash
# Build all currently proved M3, M4, and M5 modules (9093 jobs, exits 0 cleanly):
./scripts/run_in_shared_cgroup.sh --telemetry-out results/m5_build_check_telemetry.json -- \
  taskset -c 0,1 lake build \
  TammesContactGraphs \
  TammesContactGraphs.GlobalOpt.Attainment \
  TammesContactGraphs.GlobalOpt.ContactGeom \
  TammesContactGraphs.GlobalOpt.Normalization \
  TammesContactGraphs.GlobalOpt.CombinatorialMap \
  TammesContactGraphs.GlobalOpt.ConvexHullTriangulation

# Audit standard axioms ([propext, Classical.choice, Quot.sound], 0 sorryAx, 0 native_decide):
./scripts/run_in_shared_cgroup.sh --telemetry-out results/axioms_m3m4_telemetry.json -- \
  taskset -c 0,1 lake env lean scripts/Axioms.lean
./scripts/run_in_shared_cgroup.sh --telemetry-out results/axioms_m5_telemetry.json -- \
  taskset -c 0,1 lake env lean scripts/AxiomsM5.lean
```

*(Note on external dependency warning during `lake build`: replaying `.lake/packages/lean-geometric-rigidity/.../Goal.lean` emits `declaration uses sorry` warnings from that external package. Neither M3/M4 nor M5 theorems depend on `Goal.lean`; `scripts/Axioms.lean` and `scripts/AxiomsM5.lean` verify via `#guard_msgs` that all 148 headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.)*

---

## 2. M5 Success Criteria Attainment Matrix (Strictly Honest)

| M5 Deliverable / Criterion | Quantifier | Status | Verified Artifacts | Remaining Work / Gaps |
|---|---|---|---|---|
| **Task 1a**: Audit existing verified `LeanGeodesy` bounds (`BVCert8` etc.) without requiring `d=13` SDP checker | `∀` | **PROVED & AUDITED** | `.lake/packages/lean-geodesy/LeanGeodesy/Spherical/Tammes18BV8.lean`; `Attainment.lean` (`delsarte11_no_code_17`, `cap_area_upper_bound_17`) | Audit showed `Tammes18BV8.lean` certifies `N = 18` (`< 50.655°`), not `N = 17`; `Attainment.lean` instead proves a 100% kernel-verified exact rational Delsarte deg-11 bound `T(17) < arccos(3/5) < π/3` (`0` `native_decide`). |
| **SC1**: Universal (`∀`) baseline (`T(17) ≤ d_hi`, `deg(v) ≤ 5` for `t ≥ t_D`, no `m ≤ 7` in `∀`) | `∀` | **PROVED & AUDITED** | `Attainment.lean:284-354`, `ContactGeom.lean:735-770`, `Completeness.lean` (`tammes17_m5_universal_baseline`), `scripts/AxiomsM5.lean` | Complete and bundled in `tammes17_m5_universal_baseline`. |
| **SC2**: Global optimum attainment & unshiftable minimal-edge normalization | `∃ X_opt` | **PROVED & AUDITED** | `Attainment.lean:50-154`, `Normalization.lean:59-1464`, `scripts/AxiomsM5.lean:20-34,114-154` | Complete (`exists_minEdge_optimal17`, `minEdge_optimal17_unshiftable`, `deg ∈ [3,5]`, active graph connected with `9 ≤ n ≤ 17`, `k ≤ 8` rattlers). |
| **Subcomponents for SC3**: Abstract combinatorial map, Euler inequality, edge deletion, 2/3-connectivity; convex hull triangulation; active contact map; face perimeter `< 2π` & `3 ≤ L ≤ 7`; rattler face assignment (`6/7`-gon only) | Helper / `∃ X_opt` | **PROVED & AUDITED** | `CombinatorialMap.lean` (`2055`), `ContactGeom.lean` (`1408`), `ConvexHullTriangulation.lean` (`3811`), `SphericalFaces.lean` (`2758`), `ActiveMapConnectivity.lean` (`851`), `SphericalPerimeter.lean` (`379`), `RattlerFaces.lean` (`321`) | All build with `0` errors / `0` warnings and pass `#print axioms`. |
| **SC3**: Integrated completeness theorem (`2/3`-conn, `n - E + F = 2`, convex faces w/ perimeter `< 2π`, `3 ≤ m ≤ 7`, rattlers in unique `6/7`-gon, Fallbacks 1–3 on ONE `X_opt`) | Joint `∃ X_opt` | **PROVED & AUDITED** | `Completeness.lean` (`200` lines: `activeMap_vertexDeg_eq_contactDeg`, `AdmissibleL17`, `admissibleL17_of_minEdgeOptimal17`, `tammes17_m5_integrated_completeness`), `scripts/AxiomsM5.lean` (`125` checks) | Mathematical proof complete on a single common witness `X_opt` and single common active map `M` with Fallbacks 1–3 enforced. Global optimality of Tammes `N = 17` is not yet proved; GitHub Actions CI run pending PR push. |
| **Task 4**: Bounded numerical counterexample screening (`≤ 1` CPU-h) | `Numerical` | **NOT YET EXECUTED** | `scripts/screen_tammes17_counterexamples.py` (commit `b393e77`, AST-checked) | Script written; execution deferred to preserve quota/budget until resumed. |

---

## 3. Verified File, Theorem & Line-Number Map

### 3.1 M5 Proved Modules (`TammesContactGraphs/GlobalOpt/`)

| File (Lines) | Key Definitions & Proved Theorems | Line | Axiom Status |
|---|---|---|---|
| `GlobalOpt/Attainment.lean` (`358`) | `XDUnit`, `optimalPacking17_exists`, `tammes17`, `uOpt17`, `IsOptimal17` | `47–69` | Verified (`scripts/AxiomsM5.lean`) |
| | `exists_optimal_tammes17`, `isOptimal17_iff_minGeoDist_ge`, `isOptimal17_iff_isSeparated` | `75–85` | `[propext, Classical.choice, Quot.sound]` |
| | `arccos_uD_le_tammes17`, `arccos_uOpt17`, `uOpt17_le_uD`, `ultimate_goal_iff_tammes17_eq` | `92–154` | `[propext, Classical.choice, Quot.sound]` |
| | `cap_area_upper_bound_17`, `delsarte16_bound`, `delsarte11_no_code_17` | `180–297` | `[propext, Classical.choice, Quot.sound]` |
| | `tammes17_lt_arccos_three_fifths`, `three_fifths_lt_uOpt17`, `uOpt17_bounds`, `pi_div_four_lt_tammes17`, `tammes17_lt_pi_div_three` | `299–354` | `[propext, Classical.choice, Quot.sound]` |
| `GlobalOpt/ContactGeom.lean` (`1408`) | `contactNeighbors`, `contactDeg`, `cycNext`, `cycPrev`, `StrictlyConvexSphPoly`, `InSphericalCone3`, `OnGeodesicArc` | `42–108` | Verified (`scripts/AxiomsM5.lean`) |
| | `cramer_triple_E3`, `inSphericalCone3_of_triple_signs`, `in_strictlyConvexSphPoly_iff_fan_cone` | `151–364` | `[propext, Classical.choice, Quot.sound]` |
| | `cos_sphericalInteriorAngle_eq`, `cos_contact_corner_angle_le`, `contact_corner_angle_gt_pi_div_three`, `contact_corner_angle_ge_alphaD` | `396–465` | Internal helpers |
| | `exists_polarAngle_of_sq_add_sq_eq_one`, `exists_pair_tangent_cos_ge`, `exists_rightHanded_tangent_frame` | `467–730` | `[propext, Classical.choice, Quot.sound]` |
| | `universal_contact_deg_le_five` (`∀` degree `≤ 5` without `m ≤ 7`), `contact_edge_exposed_1face`, `contact_edges_noncrossing` | `735–851` | `[propext, Classical.choice, Quot.sound]` |
| | `ear_no_rattler`, `triangle_no_rattler`, `convex_quad_no_rattler`, `convex_pentagon_no_rattler`, `rattler_dist_to_contact_edge_gt_half` | `853–1406` | `[propext, Classical.choice, Quot.sound]` |
| `GlobalOpt/Normalization.lean` (`1467`) | `activeVertices`, `rattlerVertices`, `contactEdgeCount`, `IsMinEdgeOptimal17`, `IsShiftable` | `45–67` | Verified (`scripts/AxiomsM5.lean`) |
| | `exists_minEdge_optimal17`, `exists_nudge_strictly_fewer_edges`, `minEdge_optimal17_unshiftable` | `98–356` | `[propext, Classical.choice, Quot.sound]` |
| | `unshiftable_deg_ge_three`, `unshiftable_consecutive_angle_lt_pi`, `unshiftable_deg3_neighbor_at_most_one_edge` | `358–566` | `[propext, Classical.choice, Quot.sound]` |
| | `ContactReachable`, `IsContactComponent`, `hemisphere_escape_of_component`, `hemisphere_escape_uniform` | `568–976` | `[propext, Classical.choice, Quot.sound]` |
| | `ball_subset_convexHull_of_component`, `zero_mem_convexHull_of_component`, `active_component_card_ge_nine` | `978–1394` | `[propext, Classical.choice, Quot.sound]` |
| | `minEdge_optimal17_active_nonempty`, `minEdge_optimal17_active_connected`, `minEdge_optimal17_active_card_ge_nine`, `minEdge_optimal17_rattlers_le_eight` | `1396–1465` | `[propext, Classical.choice, Quot.sound]` |
| `GlobalOpt/CombinatorialMap.lean` (`2055`) | `cycleCount`, `compSetoid`, `compCount`, rotation-system swap lemmas, `ribbon_euler_le` | `30–1320` | `[propext, Classical.choice, Quot.sound]` |
| | `structure CombMap`, `facePerm`, `edgeCount`, `faceCount`, `isConnected`, `vertexDeg`, `eulerChar`, `combMap_euler_le` | `1325–1385` | `[propext, Classical.choice, Quot.sound]` |
| | `delRot`, `delInv`, `isConnected_of_vertex_connected`, `deleteEdge` | `1440–1856` | `[propext, Classical.choice, Quot.sound]` |
| | `two_connected_of_vertex_simple_faces` (`\|V\| ≥ 3`, vertex-simple faces ⇒ 2-connected) | `1861–2054` | `[propext, Classical.choice, Quot.sound]` |
| `GlobalOpt/ConvexHullTriangulation.lean` (`3811`) | **Sec 1**: Cross-product algebra (`sphericalCross_0/1/2`, `inner_E3_eq`, `sphericalCross_bac_cab`, `norm_sq_sphericalCross`, `perp_cross_eq_smul`, `sin_sum_triple_eq`, `coplanar_circle_triple_pos`) | `37–300` | Internal helpers |
| | **Sec 2**: `IsFacet`, `facetNormal`, `facetHeight`, `facetAngle`, `facetCycle`, `facetCycle_strictlyConvex`, `facetNormal_unique`, `facet_boundary_edge_char` | `302–762` | Audited (`facetCycle_strictlyConvex`, `facetNormal_unique`) |
| | **Sec 3**: `giftWrap_unique`, `exists_unique_adjacent_facet`, `vertex_mem_some_facet`, `contact_edge_is_facet_boundary` | `764–1286` | Audited (`exists_unique_adjacent_facet`, `vertex_mem_some_facet`, `contact_edge_is_facet_boundary`) |
| | **Sec 4a**: `mem_openVertexSphericalTriangle_iff`, `mem_vertexSphericalTriangle_iff`, `openVertexSphericalTriangle_eq_cone`, `HullTriangle`, `HullDart`, `card_hullDart`, `triV0/1/2`, `tri_isPositiveSphericalTriangle`, `pairwise_disjoint_openTriangles`, `hullBadSet`, `surfaceAreaMeasure_hullBadSet_zero`, `univ_diff_badSet_subset_iUnion_openTriangles` | `1288–2112` | Audited (`tri_isPositiveSphericalTriangle`, `pairwise_disjoint_openTriangles`, `surfaceAreaMeasure_hullBadSet_zero`, `univ_diff_badSet_subset_iUnion_openTriangles`) |
| | **Sec 4b-1**: `hullSrc`, `hullDst`, `hullThird`, `nextTriPerm`, `hullDart_tri_positive`, `hullDart_src_ne_dst`, `mem_triOpen_iff_dart`, `hullDart_inj_of_src_dst`, `exists_unique_twin_hullDart`, `hullInvPerm`, `hullRotPerm`, `hullSrc_rot`, `hullDst_rot`, `hullFacePerm_eq_nextTri`, `hullSrc_surj` | `2115–2491` | Audited (`hullDart_inj_of_src_dst`, `exists_unique_twin_hullDart`, `hullInvFun_invol`, `hullSrc_rot`, `hullDst_rot`, `hullFacePerm_eq_nextTri`, `hullSrc_surj`) |
| | **Sec 4b-2 (step 1)**: `perm_orbit_pos_angle_sum_eq_mul_two_pi`, `sum_disjoint_openCircleArc_le_two_pi`, `perm_single_orbit_and_angle_sum_eq_two_pi`, `positiveSphericalTriangle_interiorAngle_step`, `openCircleArc_nudge_mem_openVertexSphericalTriangle`, `hullDart_openCircleArc_pairwiseDisjoint`, `exists_tangent_polarAngle`, `hullTriMap_rot_transitive`, `hullTriMap_vertex_angle_sum_eq_two_pi` | `2500–3205` | Audited (all `9` theorems in `scripts/AxiomsM5.lean`) |
| | **Sec 4b-2 (step 2)**: `hullTriMap`, `hullTriMap_faceCount_eq` | `3208–3299` | Audited (`hullTriMap_faceCount_eq` in `scripts/AxiomsM5.lean`) |
| | **Sec 4b-2 (step 3a)**: `isClosed_triClosedSet`, `iUnion_triClosedSet_eq_univ` | `3302–3377` | Audited (both in `scripts/AxiomsM5.lean`) |
| | **Sec 4b-2 (step 3b-1)**: `triClosedSet_inter_nonempty_implies_facet_inter_nonempty` | `3381–3489` | Audited (in `scripts/AxiomsM5.lean`) |
| | **Sec 4b-2 (step 3b-2)**: `hullTriMap_facet_vertex_connected` | `3491–3550` | Audited (in `scripts/AxiomsM5.lean`) |
| | **Sec 4b-2 (step 3c)**: `hullTriMap_isConnected` | `3552–3654` | Audited (in `scripts/AxiomsM5.lean`) |
| | **Sec 4b-2 (step 4)**: `sum_surfaceAreaMeasure_triOpenSet_eq_four_pi`, `hullTriMap_area_angle_sum_eq`, `hullTriMap_euler_eq_two` | `3657–3811` | Audited (all `3` in `scripts/AxiomsM5.lean`) |
| `GlobalOpt/SphericalFaces.lean` (`2758`) | **Unit B-1a (Endpoint Support)**: `glue_endpoint_support_pos`, `glue_endpoint_support_pos_left`, `glue_shared_edge_last_support_pos`, `glue_shared_edge_first_support_pos` | `32–176` | Audited (all `4` in `scripts/AxiomsM5.lean`) |
| | **Unit B-1b (Positive Crossing Cone)**: `glue_crossing_vec_span`, `glue_crossing_cone_pos`, `glue_shared_edge_crossing_cone_pos` | `182–333` | Audited (all `3` in `scripts/AxiomsM5.lean`) |
| | **Unit B-1c (Global Strict Convexity)**: `gluePolyVertices`, `gluePolyVertices_edge_left`, `gluePolyVertices_edge_right`, `glue_edge_v1_pos_v2`, `glue_strictlyConvexSphPoly` | `340–578` | Audited (`glue_edge_v1_pos_v2`, `glue_strictlyConvexSphPoly`) |
| | **Unit B-1d (Closed Region Equality)**: `closedSphericalPolygon`, `strictlyConvexSphPoly_vertex_mem_closed`, `closedSphericalPolygon_cone_subset`, `exists_gluePolyVertices_eq_v1`, `exists_gluePolyVertices_eq_v2`, `glue_sphericalPolygon_closedSet_eq_union` | `584–714` | Audited (`glue_sphericalPolygon_closedSet_eq_union`) |
| | **Unit B-2a (Active Core & Initial Hull Map)**: `activeCoreEquiv`, `activeCorePts`, `activeCoreHullMap`, `activeCore_contact_edge_has_dart` | `720–930` | Audited (in `scripts/AxiomsM5.lean`) |
| | **Unit B-2b (Open Polygons & GeometricFaceMap)**: `openSphericalPolygon`, `faceCyclePoly`, `faceClosedSet`, `faceOpenSet`, `GeometricFaceMap`, `initialGeometricFaceMap` | `932–1354` | Audited (in `scripts/AxiomsM5.lean`) |
| | **Unit B-2c (Rotation Polar Order)**: `RotPolarOrdered`, `initial_rotPolarOrdered`, `deleteEdge_rot_eq`, `deleteEdge_rotPolarOrdered`, `merged_corner_pos_of_rotPolarOrdered` | `1356–2150` | Audited (in `scripts/AxiomsM5.lean`) |
| | **Unit B-2d/e/f (Non-Contact Edge Deletion & `exists_activeMap`)**: `faceClosedSet_subset_open_of_not_bad`, `deleteEdge_geometricFaceMap`, `exists_activeMap` | `2152–2758` | Audited (all `3` in `scripts/AxiomsM5.lean`) |
| `GlobalOpt/ActiveMapConnectivity.lean` (`851`) | **Unit B-3a (Vertex Simplicity & 2-Connectivity)**: `CombMap.isTwoConnected`, `CombMap.isThreeConnected`, `strictlyConvexSphPoly_injective`, `vertex_simple_faces_of_strictlyConvex`, `activeMap_two_connected` | `23–115` | Audited (all `3` theorems in `scripts/AxiomsM5.lean`) |
| | **Unit B-3b/c (Spherical Diagonals & Face Intersection Restrictions)**: `unitNormalize`, `strictlyConvexSphPoly_vertex_add_ne_zero`, `sphericalDiagonalMidpoint_mem_closed`, `sphericalDiagonalMidpoint_mem_open`, `closedSphericalPolygon_subset_closure_open`, `face_sameCycle_of_nonadj_shared_vertices`, `face_sameCycle_of_adj_shared_vertices` | `117–455` | Audited (all `5` theorems in `scripts/AxiomsM5.lean`) |
| | **Unit B-3d/e (Two-Vertex Cut & 3-Connectivity)**: `Avoid2`, `reflTransGen_fin_cycle_omit_one_edge`, `reflTransGen_fin_cycle_omit_one_vertex`, `face_boundary_avoid2`, `neighbors_connected_avoid2`, `activeMap_three_connected`, `exists_activeMap_three_connected` | `457–851` | Audited (all `4` theorems in `scripts/AxiomsM5.lean`) |
| `GlobalOpt/SphericalPerimeter.lean` (`379`) | **Unit B-4a/b (Hemisphere Containment & Disjoint Disagreement Regions)**: `exists_open_hemisphere_center`, `sphericalCross_crossing_vec_eq`, `pairwise_disjoint_hemisphereDisagreement` | `23–160` | Audited (`2` theorems in `scripts/AxiomsM5.lean`; uses `LeanGeodesy.Spherical.Lune` instead of polar duals) |
| | **Unit B-4c/d (Spherical Polygon Perimeter `< 2π`)**: `openHemisphereIntersection`, `openHemisphereIntersection_pos_measure`, `face_perimeter_lt_two_pi` | `162–287` | Audited (`2` theorems in `scripts/AxiomsM5.lean`) |
| | **Unit B-5a (Active Face Size Bounds `3 ≤ L ≤ 7`)**: `activeMap_face_edge_geoDist_eq_tammes17`, `activeMap_face_size_bounds`, `exists_activeMap_face_size_bounds` | `289–379` | Audited (all `3` theorems in `scripts/AxiomsM5.lean`) |
| `GlobalOpt/RattlerFaces.lean` (`321`) | **Unit B-5b/c (Rattler Face Assignment & Small-Face Exclusion)**: `closedSphericalPolygon_diff_open_onGeodesicArc`, `rattler_not_on_activeMap_edge`, `rattler_mem_unique_open_face`, `rattler_not_mem_small_face`, `rattler_mem_unique_six_or_seven_face` | `20–321` | Audited (all `5` theorems in `scripts/AxiomsM5.lean`) |
| `GlobalOpt/Completeness.lean` (`200`) | **Unit C (Integrated M5 Completeness & Fallbacks 1–3)**: `tammes17_m5_universal_baseline`, `activeMap_vertexDeg_eq_contactDeg`, `AdmissibleL17`, `admissibleL17_of_minEdgeOptimal17`, `tammes17_m5_integrated_completeness` | `22–200` | Audited (all `4` theorems in `scripts/AxiomsM5.lean`) |

### 3.2 Read-Only M3 & M4 Modules (Immutable)

| File (Lines) | Headline Declarations | Line | Notes |
|---|---|---|---|
| `Danzer17/Root.lean` (`153`) | `P17`, `I_D`, `existsUnique_root_P17_in_ID`, `uD`, `uD_mem_JD` | `22–140` | M3 root uniqueness `[propext, Classical.choice, Quot.sound]` |
| `Danzer17/Coords.lean` (`475`) | `X_D`, `Ival`, `iv_uD`..`iv_ryG` | `81–471` | Exact `C2v` Danzer coordinates & interval arithmetic |
| `Danzer17/Identities.lean` (`552`) | `X_D_norm`, `danzerContactPairs`, `X_D_contact_eq` | `351–542` | 17 unit norms & 34 contacts |
| `Danzer17/Separation.lean` (`800`) | `X_D_noncontact_le`, `X_D_inner_le`, `X_D_angle_ge_arccos`, `arccos_uD_gt_51_09032855_deg`, `danzer17_achievable`, `danzer17_isSeparated_deg`, `danzer17_m3_complete` | `490–776` | 102 non-contacts & M3 completion |
| `LocalOpt/SO3Slice.lean` (`741`) | `orthSlice`, `SameSO3`, `SameO3`, `SO3_minimizer_mem_slice`, `contact_inner_quadratic_lower_bound` | `59–685` | M4 `SO(3)` orthogonal slice |
| `LocalOpt/Jamming.lean` (`464`) | `residual_soundness_jamming`, `exact_stress_jamming`, `quantitative_SO3_local_isolation`, `left_inverse_spectral_bound` | `105–428` | M4 quantitative jamming & spectral bound |
| `Danzer17/LocalOptCert.lean` (`2192`) | `wOrbitHat`, `danzerEdgesFinset`, `res_uD_le_eta`, `danzer17_spectral_lower_bound`, `kappaDanzer_le` | `22–2174` | Rational stress & left-inverse matrix certificate |
| `Danzer17/LocalOpt.lean` (`664`) | `danzer17_sameO3Perm_iff_sameSO3Perm`, `danzer17_fixed_label_O3_not_SO3`, `danzer17_SO3_local_optimality`, `danzer17_O3_local_optimality`, `danzer17_gram_to_O3_ball`, `danzer17_gram_bridge_local_optimality`, `danzer17_m4_complete` | `106–642` | M4 headline completion |

### 3.3 Read-Only `LeanGeodesy` APIs (`.lake/packages/lean-geodesy/LeanGeodesy/Spherical/`)

| File | Key Symbols & Line Numbers |
|---|---|
| `Packing.lean` | `geoDist` (`51`), `IsSphericalCode` (`169`), `IsSeparated` (`173`), `isSeparated_iff_isSphericalCode` (`184`), `IsSeparated.injective` (`190`) |
| `Topology.lean` | `minGeoDist` (`133`), `le_minGeoDist_iff` (`143`), `exists_optimal_packing` (`170`) |
| `SurfaceMeasure.lean` | `surfaceAreaMeasure` (`26`), `surfaceAreaMeasure_univ` (`44` — `4 * π`), `measurableSet_openCap` (`109`), `surfaceAreaMeasure_apply_lt_top` (`80`) |
| `TriangleAngle.lean` | `sphericalCross` (`18`), `sphericalTangent` (`22`), `inwardEdgeNormal` (`26`), `sphericalInteriorAngle` (`31`), `sphericalInteriorAngle_eq_pi_sub_normalGeoDist` (`152`), `IsPositiveSphericalTriangle` (`169`), `vertexSphericalTriangle` (`177`), `openVertexSphericalTriangle` (`185`), `vertexInteriorAngleA/B/C` (`209–215`), `surfaceAreaMeasure_vertexSphericalTriangle_girard` (`335`) |
| `HemisphereIntersection.lean` | `hemisphereTripleIntersection` (`15`), `openHemisphereTripleIntersection` (`19`), `surfaceAreaMeasure_hemisphereTripleIntersection_sdiff_open_zero` (`54`) |
| `CapAreaAll.lean` | `openCap_subset_closedCap` (`33`), `surfaceAreaMeasure_openCap` (`398`), `surfaceAreaMeasure_greatCircle_zero` (`406`) |
| `Tammes18BV8.lean` | `tammes_18_strict_upper_317_500` (`76`), `tammes_18_lt_50_655_deg` (`213`) — strictly `N = 18` |

### 3.4 Scripts, Audits & Docs

| Path (Lines) | Purpose | Line Highlights |
|---|---|---|
| `scripts/Axioms.lean` (`112`) | M3 (`10`) & M4 (`13`) `#guard_msgs` axiom checks | `#print axioms` on lines `22..112` |
| `scripts/AxiomsM5.lean` (`545`) | M5 (`125`) `#guard_msgs` axiom checks across 10 `GlobalOpt` modules | `#print axioms` on lines `22..545` |
| `scripts/verify_m5_certificates.py` (`187`) | Rational generator/checker for M5 deg-11 Delsarte & geometric margins | `build_delsarte17_factored_poly` (`73`), `check_delsarte_certificate` (`98`) |
| `scripts/screen_tammes17_counterexamples.py` (`212`) | Bounded Riesz + SLSQP counterexample screening (**NOT YET EXECUTED**) | `riesz_lbfgs_polish` (`69`), `slsqp_polish` (`107`), `main` (`142`) |
| `scripts/run_in_shared_cgroup.sh` (`404`) | Linux locked cgroup wrapper (`MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=400%`, `10h` watchdog) | `BASELINE_PRIOR_CPU_SECONDS` (`123`) |
| `scripts/stage0_ledger.py`, `results/stage0_cpu_ledger.json`, `docs/COMPUTE_ACCOUNTING.md`, `tests/test_stage0_accounting.py` | Platform-independent Stage 0 CPU ledger, reconciliation/reporting/preflight CLI, accounting specification, and test suite | Authoritative project-wide ledger (`schema_version: 1`) |
| `docs/M1_PROVENANCE.md`, `M1_STAGE0_AUDIT.md`, `M3_VERIFICATION.md`, `M4_VERIFICATION.md` | Verification reports for M1, M3, M4 | — |
| `.github/workflows/lean-verification.yml`, `scripts/verify_lean_ci.sh`, `scripts/check_lean_hygiene.py`, `scripts/run_measured.py`, `docs/CI.md` | Independent GitHub Actions Lean verification CI, shared local/CI measurement & hygiene scripts, and CI operations guide | Required check: `Lean Verification` |

---

## 4. Minimal Unproved Lemmas & Proof Blueprints

Resume in strict order below (total estimated remaining code: 3 units):

### Unit A — `TammesContactGraphs/GlobalOpt/ConvexHullTriangulation.lean` (Section 4b-2) **[COMPLETE]**
All 4 items are proved, built, and axiom-audited (`3811` lines):
1. **[PROVED & AUDITED]** `hullTriMap_rot_transitive` (`:3187`) & `hullTriMap_vertex_angle_sum_eq_two_pi` (`:3198`) (proved together via `hullTriMap_rot_orbit_and_angle_sum`):
   - *Blueprint*: Fix `v : Fin n`, set `D_v = {d : HullDart q | hullSrc hq_inj d = v}`, and equip `(q v)` with `exists_rightHanded_tangent_frame (q v)` `(e₁, e₂)`. Assign each `d ∈ D_v` its polar angle `φ d ∈ [0, 2π)` of `sphericalTangent (q v) (q (hullDst d))` and interior angle `α d = sphericalInteriorAngle (q v) (q (hullDst d)) (q (hullThird d)) ∈ (0, π)` (since `IsPositiveSphericalTriangle` holds by `hullDart_tri_positive`). Show open angular wedges `arcSet d ⊆ [0, 2π)` of length `α d` are pairwise disjoint (if `θ ∈ arcSet d₁ ∩ arcSet d₂`, a small uniform spherical nudge of `q v` at angle `θ` lands in `triOpenSet d₁.tri ∩ triOpenSet d₂.tri`, contradicting `pairwise_disjoint_openTriangles`, forcing `d₁.tri = d₂.tri` and hence `d₁ = d₂` by `hullSrc`/`hullDart_inj_of_src_dst`). Thus 1D Lebesgue `volume` gives `∑_{d ∈ D_v} α d ≤ 2π`. Next, for `d' := hullRotPerm hq_inj hball d`, `hullDst d' = hullThird d`, so `(φ d' - φ d)` shifts mod `2π` by `+α d`. Summing over ANY finite `hullRotPerm`-orbit `C ⊆ D_v` via `Finset.sum_bij` cancels the `φ` telescoping terms modulo `2π` (`∃ k ≥ 1, ∑_{d ∈ C} α d = 2π * k`). Comparing `2π ≤ ∑_{d ∈ C} α d ≤ ∑_{d ∈ D_v} α d ≤ 2π` forces `C = D_v` (single orbit ⇒ `rot_transitive`!) AND `∑_{d ∈ D_v} α d = 2π`!
2. **[PROVED & AUDITED]** `hullTriMap` (`:3208`, `noncomputable def hullTriMap : CombMap (Fin n) (HullDart q)`) and `hullTriMap_faceCount_eq` (`:3241`):
   - *Blueprint*: Prove `(hullTriMap).facePerm = nextTriPerm q` (`hullFacePerm_eq_nextTri`), then `(nextTriPerm q).SameCycle d₁ d₂ ↔ d₁.tri = d₂.tri`, giving a `Quotient ≃ HullTriangle q` bijection and `faceCount = Fintype.card (HullTriangle q)`.
3. **[PROVED & AUDITED]** `hullTriMap_isConnected` (`:3553`; **step 3a**: `isClosed_triClosedSet` `:3302`, `iUnion_triClosedSet_eq_univ` `:3319`; **step 3b-1**: `triClosedSet_inter_nonempty_implies_facet_inter_nonempty` `:3381`; **step 3b-2**: `hullTriMap_facet_vertex_connected` `:3493`; **step 3c**: `hullTriMap_isConnected` `:3553`):
   - *Updated Blueprint (finite closed-triangle cover + sphere connectedness)*: Instead of constructing a 2-segment spherical path avoiding a finite bad set, partition the finite set of fan triangles `HullTriangle q` by graph-connected component of their vertices in `hullTriMap`. Since each `triClosedSet hq_inj t` is closed (`isClosed_triClosedSet`), their finite union covers `UnitSphere` (`iUnion_triClosedSet_eq_univ`, proved via `surfaceAreaMeasure_openCap_ennreal` + `surfaceAreaMeasure_hullBadSet_zero` ⇒ density of `Set.univ \ hullBadSet q`), intersecting closed triangles share a facet vertex (`triClosedSet_inter_nonempty_implies_facet_inter_nonempty`), and all vertices of a facet are connected in `hullTriMap` (`hullTriMap_facet_vertex_connected`), intersecting triangles lie in the same component. By topological connectedness of `UnitSphere`, a partition into two nonempty disjoint closed unions is impossible, yielding vertex-reachability and `CombMap.isConnected_of_vertex_connected`.
4. **[PROVED & AUDITED]** `hullTriMap_euler_eq_two` (`:3793`, with helpers `sum_surfaceAreaMeasure_triOpenSet_eq_four_pi` `:3657` and `hullTriMap_area_angle_sum_eq` `:3712`):
   - *Blueprint*: Sum `(surfaceAreaMeasure (triOpenSet hq_inj t)).toReal` over all `t : HullTriangle q` via `measure_biUnion_finset`, `pairwise_disjoint_openTriangles`, `surfaceAreaMeasure_hullBadSet_zero`, and `univ_diff_badSet_subset_iUnion_openTriangles` to get `4 * π = ∑ t, (surfaceAreaMeasure (triOpenSet hq_inj t)).toReal`. Substitute `surfaceAreaMeasure_vertexSphericalTriangle_eq_open` + `surfaceAreaMeasure_vertexSphericalTriangle_girard` on each `t`, regroup inner angles via `HullDart q ≃ HullTriangle q × Fin 3` and `Finset.sum_fiberwise` over `hullSrc hq_inj` + `hullTriMap_vertex_angle_sum_eq_two_pi`, obtaining `4 * π = 2 * π * n - π * F`, hence `F + 4 = 2 * n`. With `2 * E = 3 * F` (`CombMap.card_darts_eq_two_mul_edgeCount`, `card_hullDart`, `hullTriMap_faceCount_eq`), `(hullTriMap hq_inj hball).eulerChar = 2`.

### Unit B — New Module `TammesContactGraphs/GlobalOpt/SphericalFaces.lean`
1. **[PROVED & AUDITED] Purely Algebraic Spherical Polygon Gluing (`glue_strictlyConvexSphPoly`, `glue_sphericalPolygon_closedSet_eq_union`)**:
   - *Implemented strategy (B-1a–B-1d)*: Given two `StrictlyConvexSphPoly` cycles sharing an oppositely oriented edge `(a, b)` with strictly positive merged-corner triple products (`hcorner_a`, `hcorner_b`), B-1a proves strict endpoint support (`glue_endpoint_support_pos`, `glue_endpoint_support_pos_left`, `glue_shared_edge_last_support_pos`, `glue_shared_edge_first_support_pos`) via 3D triple-product / `cramer_triple_E3` expansions; B-1b establishes the positive crossing cone (`glue_crossing_vec_span`, `glue_crossing_cone_pos`, `glue_shared_edge_crossing_cone_pos`) without any hemisphere precondition; B-1c defines `gluePolyVertices` and proves `glue_strictlyConvexSphPoly`; B-1d defines `closedSphericalPolygon` and proves `glue_sphericalPolygon_closedSet_eq_union` (equality with the union of the two closed polygons).
2. **Non-Contact Edge Deletion to Active Contact Map (`exists_activeMap`)**:
   - Start from `(hullTriMap q_act h_inj hball)` on the active core `q_act : activeVertices p uOpt17 → UnitSphere` (`zero_mem_convexHull_of_component` + `ball_subset_convexHull_of_component` from `Normalization.lean`), using `contact_edge_is_facet_boundary` to confirm every contact edge is an undirected hull edge. Delete non-contact edges iteratively via `CombMap.deleteEdge` (`hnot_same` holds automatically when deleting a non-contact edge because if the two darts were in the same face of size `< ...`, wait — wait: two faces are merged precisely because the edge is non-contact and strictly convex face invariants keep faces simple until contact boundary, actually `hnot_same` follows if we delete chordless/non-bridge or prove the 2-cell open region `OpenSphPoly` on `S²` separates distinct faces!). At termination, EVERY map edge is a contact edge, `eulerChar = 2`, `isConnected`, and every face cyclic walk is a `StrictlyConvexSphPoly`.
3. **3-Connectedness (`activeMap_three_connected`)**:
   - By `two_connected_of_vertex_simple_faces`, vertex-simple `StrictlyConvexSphPoly` faces already force 2-connectivity (`|V| ≥ 9 ≥ 4`). For any 2-vertex cut `{u, v}`, removing `{u, v}` leaves a non-adjacent face `F₁` containing `u, v`; its bisector `m = normalize (q u + q v)` lies in `OpenSphPoly F₁`, colliding either with contact edge `(u, v)` (`+s • (q u × q v)`) or with a second face `F₂ ≠ F₁` separating the components.
4. **Polar-Girard Face Perimeter Bound (`face_perimeter_lt_two_pi`)**:
   - For any `StrictlyConvexSphPoly v`, prove `0 ∉ convexHull ℝ (Set.range (fun i => (v i).1))` (8 lines: any positive combination against `(v 0 × v 1)` etc. strictly positive? Wait: if `0 = ∑ w_i v_i`, take dot with `v₀ × v₁` (`≥ 0` for `i ∉ {0,1}`, `0` for `{0,1}`) ⇒ all `w_i = 0` for `i ∉ {0,1}`, then `w₀ v₀ + w₁ v₁ = 0` contradicts `v₀ × v₁ ≠ 0`). Apply `geometric_hahn_banach_point_closed` (`hpop`) to obtain `p₀ : UnitSphere` with `∀ i, 0 < ⟪p₀, v i⟫`. Define the polar polygon `P* = ⋂_i {x | 0 ≤ ⟪v i, x⟫}`; `p₀` lies in its interior (`∃ δ > 0, openCap p₀ δ ⊆ P*`, so `0 < surfaceAreaMeasure.real P*`), and its vertices `u_i = inwardEdgeNormal (v i) (v (cycNext i))` form a `StrictlyConvexSphPoly` with interior angles `π - geoDist (v i) (v (cycNext i))` (`sphericalInteriorAngle_eq_pi_sub_normalGeoDist`). Fan-triangulating `P*` via `in_strictlyConvexSphPoly_iff_fan_cone` + `surfaceAreaMeasure_vertexSphericalTriangle_girard` yields:
     $$0 < \text{Area}(P^*) = 2\pi - \sum_{i} \text{geoDist}(v_i, v_{\text{cycNext } i})$$
5. **Face-Size Bounds & Rattler Containment (`activeMap_face_size_bounds`, `rattler_mem_unique_six_or_seven_face`)**:
   - Since `π / 4 < tammes17` (`pi_div_four_lt_tammes17`) and every face edge has length `tammes17`, `L * (π / 4) < L * tammes17 < 2 * π` forces `L ≤ 7`. With `ear_no_rattler` / `triangle_no_rattler` / `convex_quad_no_rattler` / `convex_pentagon_no_rattler` from `ContactGeom.lean`, every rattler lies in a unique open `6`- or `7`-gon face of `activeMap`.

### Unit C — New Module `TammesContactGraphs/GlobalOpt/Completeness.lean` (+ `scripts/run_screen` later)
- Bundle `tammes17_m5_universal_baseline` (`∀` quantifier: `T(17) < arccos(3/5) < π/3`, `deg ≤ 5`).
- Define `AdmissibleL17 (X_opt : Fin 17 → UnitSphere)` with explicit **Fallbacks 1–3**:
  - **Proved Baseline**: `IsMinEdgeOptimal17 X_opt`, `9 ≤ n ≤ 17`, `k ≤ 8`, `3 ≤ deg v ≤ 5` on `activeVertices`, connected, 2-connected, 3-connected (`4 ≤ n`), planar `CombMap` with `eulerChar = 2`, all faces `StrictlyConvexSphPoly` with perimeter `< 2π` hence `3 ≤ m ≤ 7`, and every rattler strictly inside a unique `6`-gon or `7`-gon face (`0` in `3/4/5`-gons).
  - **Fallback 1 (Heptagons)**: retain `m = 7` for ALL `n ∈ [9, 17]` unless excluded by a proved theorem.
  - **Fallback 2 (Rattler capacities)**: retain all `(n, k)` up to proved `k ≤ 8` and `5`-gon `= 0` rule unless sharper `6`-gon/`k_max` bounds are proved.
  - **Fallback 3 (Local patterns)**: **zero** local-pattern deletion unless proved on `X_opt`.
- Prove `tammes17_m5_integrated_completeness : ∃ X_opt, IsMinEdgeOptimal17 X_opt ∧ AdmissibleL17 X_opt` and import `Attainment`, `ContactGeom`, `Normalization`, `CombinatorialMap`, `ConvexHullTriangulation`, `SphericalFaces`, `Completeness` cleanly.

---

## 5. Attempted Proof Paths, Abandoned Approaches & Lean 4.35 / Mathlib Pitfalls

### Mathematical / Strategy Pivots
1. **BANNED Triangle-Area Bound**: `Area(Δ) ≥ A₃(t_D)` for arbitrary side-`≥ t_D` spherical triangles was refuted (`0.20039 < 0.38262` at `(t_D, t_D, 100°)`); permanently banned per M5 governance.
2. **`LeanGeodesy` `BVCert8` Coverage**: `Tammes18BV8.lean` certifies `N = 18`, not `N = 17`. Replaced (for `N = 17`) with 100% kernel-verified rational Delsarte deg-11 (`delsarte11_no_code_17`, `0` `native_decide`) + `cap_area_upper_bound_17` in `Attainment.lean`, already giving `π / 4 < tammes17 < π / 3`.
3. **Naive Angle-Chasing Polygon Gluing vs Algebraic `cramer_triple_E3`**: Angle chasing failed to rule out wrap-around past the antipode when gluing two convex polygons on `S²`. Replaced by direct 3-step `cramer_triple_E3` positive linear combination on edge normals (needs zero hemisphere assumption).
4. **`Fin 3` `% 3` Permutation vs `if-then-else`**: Defining `nextTriFun` / `prevTriFun` with `(d.side.1 + 1) % 3` broke `fin_cases s <;> rfl` in Lean 4.35 because `fin_cases` introduces `(fun i => i) ⟨k, _⟩`. Replaced with `if d.side = 0 then ...` + `fin_cases s <;> simp [...]`.

### Concrete Lean 4.35 / Mathlib Gotchas Encountered
1. `Mathlib.Analysis.Convex.Normed` does NOT exist in Mathlib 4.35 — import `Mathlib.Analysis.Normed.Module.HahnBanach` + `Mathlib.Analysis.InnerProductSpace.Dual`.
2. `EuclideanSpace.inner_eq_star_dotProduct` + `cross_apply` leaves unreduced `Matrix.vecHead (Matrix.vecTail ...)`. Fix: use `sphericalCross_0/1/2` (`:= rfl`) and `inner_E3_eq`, then `fin_cases i <;> simp [...] <;> ring`.
3. `real_inner_comm x y` rewrites `inner ℝ y x = inner ℝ x y` (right-to-left). Add directed helpers (`inner_sphericalCross_self_left'`, `inner_sphericalCross_self_right'`).
4. `geometric_hahn_banach_point_closed` yields `f p_out < c < f x` for `x ∈ K` (note sign convention). Flip with `v := -((InnerProductSpace.toDual ℝ E3).symm f)` and `rw [InnerProductSpace.toDual_symm_apply]` (do NOT apply `toDual_symm_apply` to arguments).
5. `openVertexSphericalTriangle` / `vertexSphericalTriangle` unfold to `openHemisphereTripleIntersection` / `hemisphereTripleIntersection`, and `normalizeUnitSphere` uses `‖w‖⁻¹ • w` (not `(1 / ‖w‖) • w`). Use `inv_pos.mpr` and `change ((0 < ... ∧ 0 < ...) ∧ 0 < ...) ↔ _`.
6. `Set.mem_setOf_eq` is deprecated in Lean 4.35 — use `Set.mem_ofPred_eq`.
7. `Finset.orderEmbOfFin_strictMono` does not exist — use `(...orderEmbOfFin ...).strictMono`.
8. `Equiv.Perm.symm_apply_apply` does not exist — use `Equiv.symm_apply_apply`.
9. `Finset.sum_subset (Finset.subset_univ S)` proves `∑ i ∈ S, f i = ∑ i, f i`; use `sum_inner` (not `inner_sum`) for left-argument sum linearity.
10. `open Topology` is required for `𝓝` notation (`ConvexHullTriangulation.lean:33`).
11. `sin_sum_triple_eq` requires `ring_nf` before rewriting `Real.cos x ^ 2 = 1 - Real.sin x ^ 2`, then `ring`.
12. Inside `hullDart_inj_of_src_dst` (`ConvexHullTriangulation.lean:2192`), `let` + `change ...; rw [hsrc, hdst]` works cleanly where `set` + `dsimp` failed to expose `hullSrc`/`hullDst` redexes. Also remember to re-order quantifiers with `(fun c hc h1 h2 => hside1 c hc h2 h1)` when matching `facet_boundary_edge_char` against reversed twin edges.

---

## 6. Concrete Lean Type Signatures for Next Propositions

All types below match exact declarations in `Attainment`, `ContactGeom`, `Normalization`, `CombinatorialMap`, and `ConvexHullTriangulation`:

```lean
-- === ConvexHullTriangulation.lean (Section 4b-2) ===

lemma hullTriMap_rot_transitive {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    ∀ d₁ d₂ : HullDart q, hullSrc hq_inj d₁ = hullSrc hq_inj d₂ →
      (hullRotPerm hq_inj hball).SameCycle d₁ d₂

lemma hullTriMap_vertex_angle_sum_eq_two_pi {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (v : Fin n) :
    (∑ d ∈ Finset.univ.filter (fun d : HullDart q => hullSrc hq_inj d = v),
      sphericalInteriorAngle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d))) =
      2 * Real.pi

noncomputable def hullTriMap {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    CombMap (Fin n) (HullDart q)

lemma hullTriMap_faceCount_eq {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (hullTriMap hq_inj hball).faceCount = Fintype.card (HullTriangle q)

lemma hullTriMap_isConnected {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (hullTriMap hq_inj hball).isConnected

lemma hullTriMap_euler_eq_two {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (hullTriMap hq_inj hball).eulerChar = 2

-- === SphericalFaces.lean (new module) ===

lemma glue_strictlyConvexSphPoly {r s : ℕ} {a b : UnitSphere}
    {p : Fin r → UnitSphere} {q : Fin s → UnitSphere}
    -- with F₁ = [a, b, p₀..pᵣ₋₁], F₂ = [b, a, q₀..qₛ₋₁],
    -- StrictlyConvexSphPoly F₁, StrictlyConvexSphPoly F₂, and both merged corners < π:
    (h1 : StrictlyConvexSphPoly F₁) (h2 : StrictlyConvexSphPoly F₂)
    (hc1 : 0 < inner ℝ (F₂_next_after_b).1 (sphericalCross (F₁_last).1 a.1))
    (hc2 : 0 < inner ℝ (F₂_last).1 (sphericalCross b.1 (F₁_next_after_b).1)) :
    StrictlyConvexSphPoly (mergedCycle a b p q)

theorem exists_activeMap {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∃ (M : CombMap (activeVertices p uOpt17) D), -- for finite dart subtype D ⊆ HullDart q_act
      M.isConnected ∧ M.eulerChar = 2 ∧
      (∀ d : D, inner ℝ (p (M.src d).1).1 (p (M.src (M.inv d)).1).1 = uOpt17) ∧
      (∀ d : D, StrictlyConvexSphPoly (faceCycle M d))

theorem activeMap_three_connected {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    (M : ActiveContactMap p) : IsThreeConnected M

theorem face_perimeter_lt_two_pi {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) :
    (∑ i : Fin L, geoDist (v i) (v (cycNext i))) < 2 * Real.pi

theorem activeMap_face_size_bounds {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {L : ℕ} {v : Fin L → UnitSphere} (hface : IsActiveFace p v) :
    3 ≤ L ∧ L ≤ 7

theorem rattler_mem_unique_six_or_seven_face {p : Fin 17 → UnitSphere}
    (hp : IsMinEdgeOptimal17 p) {r : Fin 17} (hr : r ∈ rattlerVertices p uOpt17) :
    ∃! F : ActiveFace p, (F.len = 6 ∨ F.len = 7) ∧ (p r) ∈ OpenSphPoly F.verts

-- === Completeness.lean (new module) ===

theorem tammes17_m5_universal_baseline :
    tammes17 < Real.arccos (3 / 5) ∧ Real.pi / 4 < tammes17 ∧ tammes17 < Real.pi / 3 ∧
    (∀ (n : ℕ) (p : Fin n → UnitSphere) {u : ℝ},
      0 < u → u < 1 → IsSphericalCode p u → ∀ i : Fin n, contactDeg p u i ≤ 5)

def AdmissibleL17 (X_opt : Fin 17 → UnitSphere) : Prop

theorem tammes17_m5_integrated_completeness :
    ∃ X_opt : Fin 17 → UnitSphere, IsMinEdgeOptimal17 X_opt ∧ AdmissibleL17 X_opt
```

---

## 7. Cumulative CPU Consumption & Shared-Cgroup Telemetry

> **Authoritative Project-Wide Stage 0 Ledger**: `results/stage0_cpu_ledger.json` (managed via `scripts/stage0_ledger.py` and documented in `docs/COMPUTE_ACCOUNTING.md`) reconciles Linux, macOS, and separate GitHub Actions CI records without requiring access to the Linux host's `outputs/raw/stage0_cpu_ledger.json`. The historical Linux shared-cgroup telemetry and macOS `/usr/bin/time -l` logs below are preserved verbatim as provenance.

Locked Linux slice: `app-tammes17research.slice` (`MemoryMax=8G`, `MemorySwapMax=0`, `CPUQuota=400%`, watchdog cap `35400.0 s` `< 10.0 CPU-h = 36000 s`).

- **Historical Linux Stage 0 Cumulative Ledger** (`outputs/raw/stage0_cpu_ledger.json`, Linux host; last reported cumulative total prior to `hullTriMap_rot_transitive` / `hullTriMap_vertex_angle_sum_eq_two_pi`: `5092.570875 s`; baseline snapshot below is through `113` tracked runs as of `2026-12-08T05:15:54Z`; note: `hullTriMap_rot_transitive` and `hullTriMap_vertex_angle_sum_eq_two_pi` were built and axiom-audited on macOS without `systemd` cgroup or modifying the Linux CPU ledger):
  - `BASELINE_PRIOR_CPU_SECONDS` (pre-ledger M1 Stage 0 + hardening regression): `907.120000 s` (`0.251978 h`)
  - Tracked ledger delta (`113` runs): `3682.227602 s` (`1.022841 h`)
  - **Total Cumulative Stage 0 CPU (handoff snapshot)**: **`4589.347602 s` (`1.274818778 CPU-h`)**
  - **Remaining Stage 0 Budget** (to `35400 s` watchdog / `36000 s` hard cap): **`30810.652 s` (`8.5585 CPU-h` to watchdog; `8.7252 CPU-h` to `10h` cap)**
- **Live systemd Kernel Accounting** (`systemctl --user show app-tammes17research.slice`):
  - `CPUUsageNSec`: `3812337952000 ns` (`3812.338 s` = `1.0590 CPU-h` within the slice since `stage0_small_run`)
  - `MemoryPeak`: `8589934592 bytes` (`8.00 GiB` ceiling touched transiently during early M3 `lake exe cache get` `memory.max` events; **OOM detected = `false`**, zero `oom`/`oom_kill`/`oom_group_kill` across all `113` runs)
- **Tracked Disk Footprint** (from `results/m5_handoff_axioms_m5_telemetry.json`): `2,139,134 bytes` (`outputs/raw`: `2,102,844`, `build`: `16,352`, `results`: `19,938`).

### Milestone Telemetry Highlights

| Milestone / Step | Telemetry File | Exit | Wall (s) | Run CPU (s) | Cumul. CPU (h) | Peak Mem (MiB) | OOM |
|---|---|---|---|---|---|---|---|
| M1 Stage 0 initial + hardening baseline | (`scripts/run_in_shared_cgroup.sh:123`) | `0` | — | `907.120` | `0.25198` | — | `false` |
| M3 Lean full build (`lake build`) | `results/m3_lean_build_telemetry.json` | `0` | `23.93` | `51.873` | `0.38633` | `984.4` | `false` |
| M1 Stage 0 regression suite (`unittest`) | `results/m1_stage0_regression_telemetry.json` | `0` | `5.22` | `4.026` | `0.39428` | `82.1` | `false` |
| M4 Lean build (`taskset -c 0,1 lake build`) | `results/m4_lean_build_telemetry.json` | `0` | `22.72` | `21.663` | `0.83435` | `957.8` | `false` |
| M4 Python certificate regression (`unittest`) | `results/m4_regression_telemetry.json` | `0` | `7.60` | `7.350` | `0.84164` | `113.7` | `false` |
| M5 Handoff build (M3 + M4 + 5 M5 modules, `9093` jobs) | `results/m5_handoff_build_telemetry.json` | `0` | `46.10` | `58.859` | `1.26726` | `1658.3` | `false` |
| M3 & M4 Axiom Audit (`scripts/Axioms.lean`) | `results/m5_handoff_axioms_m3m4_telemetry.json` | `0` | `43.95` | `18.759` | `1.27247` | `4242.4` | `false` |
| M5 Axiom Audit (`scripts/AxiomsM5.lean`) | `results/m5_handoff_axioms_m5_telemetry.json` | `0` | `12.40` | `8.464` | **`1.27482`** | `510.2` | `false` |

### Ledger Breakdown by Development Phase (`113` Runs)
- **M3 Lean build & Mathlib cache**: `41` runs, `1105.287 s` (`0.3070 h`)
- **M3/M4 SymPy & interval cross-checks**: `9` runs, `118.317 s` (`0.0329 h`)
- **M4 Lean build & M1 regression checks**: `31` runs, `1509.581 s` (`0.4193 h`)
- **M5 Lean development & handoff audits**: `32` runs, `949.043 s` (`0.2636 h`)

### macOS Host Measurements (Separate from Linux Shared-Cgroup Ledger)
Measured via `/usr/bin/time -l` (macOS ARM64, Lean `4.35.0`, `-j 2`):
- **Unit A item 2 (`hullTriMap`, `hullTriMap_faceCount_eq`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `1`): wall `78.13 s`, CPU `31.60 s` (`20.41 s` user + `11.19 s` sys), max RSS `3,654,713,344 B` (`3485.4 MiB`), peak memory footprint `206,071,808 B` (`196.5 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`): wall `35.64 s`, CPU `26.51 s` (`19.94 s` user + `6.57 s` sys), max RSS `3,691,200,512 B` (`3520.2 MiB`), peak memory footprint `205,055,880 B` (`195.6 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `64` checks): wall `16.61 s`, CPU `5.28 s` (`1.54 s` user + `3.74 s` sys), max RSS `3,283,042,304 B` (`3130.9 MiB`), peak memory footprint `133,489,968 B` (`127.3 MiB`).
- **Unit A item 3a (`isClosed_triClosedSet`, `iUnion_triClosedSet_eq_univ`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `1`): wall `66.60 s`, CPU `29.95 s` (`19.98 s` user + `9.97 s` sys), max RSS `3,671,031,808 B` (`3501.0 MiB`), peak memory footprint `205,727,744 B` (`196.2 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`): wall `59.14 s`, CPU `31.22 s` (`21.99 s` user + `9.23 s` sys), max RSS `3,705,667,584 B` (`3534.0 MiB`), peak memory footprint `203,450,272 B` (`194.0 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `66` checks): wall `42.34 s`, CPU `8.30 s` (`1.88 s` user + `6.42 s` sys), max RSS `3,282,550,784 B` (`3130.4 MiB`), peak memory footprint `135,767,344 B` (`129.5 MiB`).
- **Unit A item 3b-1 (`triClosedSet_inter_nonempty_implies_facet_inter_nonempty`, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`, `3660/3660`): wall `77.51 s`, CPU `33.39 s` (`22.43 s` user + `10.96 s` sys), max RSS `3,714,809,856 B` (`3542.7 MiB`), peak memory footprint `198,862,488 B` (`189.6 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `67` checks): wall `16.38 s`, CPU `5.08 s` (`1.48 s` user + `3.60 s` sys), max RSS `3,282,862,080 B` (`3130.8 MiB`), peak memory footprint `133,588,296 B` (`127.4 MiB`).
- **Unit A item 3b-2 (`hullTriMap_facet_vertex_connected`, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`, `3660/3660`): wall `95.76 s`, CPU `35.55 s` (`23.15 s` user + `12.40 s` sys), max RSS `3,713,368,064 B` (`3541.3 MiB`), peak memory footprint `195,012,320 B` (`186.0 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `68` checks): wall `44.32 s`, CPU `8.63 s` (`1.88 s` user + `6.75 s` sys), max RSS `3,284,828,160 B` (`3132.7 MiB`), peak memory footprint `133,997,848 B` (`127.8 MiB`).
- **Unit A item 3c (`hullTriMap_isConnected`, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`, `3660/3660`, 3 linter warnings): wall `84.13 s`, CPU `35.10 s` (`23.27 s` user + `11.83 s` sys), max RSS `3,705,716,736 B` (`3534.0 MiB`), peak memory footprint `200,025,776 B` (`190.8 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`, `3660/3660`, 2 unused-simp warnings): wall `69.46 s`, CPU `33.18 s` (`23.00 s` user + `10.18 s` sys), max RSS `3,724,804,096 B` (`3552.3 MiB`), peak memory footprint `197,797,648 B` (`188.6 MiB`).
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`, `3660/3660`, 0 warnings): wall `63.14 s`, CPU `32.46 s` (`22.81 s` user + `9.65 s` sys), max RSS `3,714,334,720 B` (`3542.3 MiB`), peak memory footprint `198,452,864 B` (`189.3 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `69` checks): wall `31.69 s`, CPU `7.06 s` (`1.75 s` user + `5.31 s` sys), max RSS `3,283,697,664 B` (`3131.6 MiB`), peak memory footprint `134,440,384 B` (`128.2 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `17` Lean files): wall `0.30 s`, CPU `0.21 s` (`0.20 s` user + `0.01 s` sys), max RSS `17,809,408 B` (`17.0 MiB`).
- **Unit A item 4 (`sum_surfaceAreaMeasure_triOpenSet_eq_four_pi`, `hullTriMap_area_angle_sum_eq`, `hullTriMap_euler_eq_two`, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `1`): wall `84.09 s`, CPU `36.28 s` (`23.17 s` user + `13.11 s` sys), max RSS `3,697,147,904 B` (`3525.9 MiB`), peak memory footprint `199,943,928 B` (`190.7 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation` (exit `0`, `3660/3660`, 0 warnings): wall `62.52 s`, CPU `35.04 s` (`24.15 s` user + `10.89 s` sys), max RSS `3,732,881,408 B` (`3560.0 MiB`), peak memory footprint `197,371,592 B` (`188.2 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `72` checks): wall `7.56 s`, CPU `4.54 s` (`1.49 s` user + `3.05 s` sys), max RSS `3,283,664,896 B` (`3131.5 MiB`), peak memory footprint `133,997,968 B` (`127.8 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `17` Lean files): wall `0.58 s` (script-reported `0.26 s`), CPU `0.28 s` (`0.24 s` user + `0.04 s` sys), max RSS `17,629,184 B` (`16.8 MiB`).
- **Unit B-1a (`SphericalFaces.lean`: endpoint support, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `2977/2977`, 0 warnings): wall `74.80 s`, CPU `14.95 s` (`3.49 s` user + `11.46 s` sys), max RSS `2,886,057,984 B` (`2752.4 MiB`), peak memory footprint `184,084,120 B` (`175.6 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `76` checks): wall `16.99 s`, CPU `4.60 s` (`1.41 s` user + `3.19 s` sys), max RSS `3,283,779,584 B` (`3131.7 MiB`), peak memory footprint `133,702,960 B` (`127.5 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.83 s` (script-reported `0.37 s`), CPU `0.35 s` (`0.28 s` user + `0.07 s` sys), max RSS `19,431,424 B` (`18.5 MiB`).
- **Unit B-1b (`SphericalFaces.lean`: positive crossing cone, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `16.20 s`, CPU `7.57 s` (`3.17 s` user + `4.40 s` sys), max RSS `2,896,953,344 B` (`2762.8 MiB`), peak memory footprint `185,018,032 B` (`176.4 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `2977/2977`, 0 warnings): wall `37.32 s`, CPU `11.02 s` (`3.84 s` user + `7.18 s` sys), max RSS `2,911,076,352 B` (`2776.2 MiB`), peak memory footprint `183,658,160 B` (`175.1 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `79` checks): wall `15.62 s`, CPU `4.90 s` (`1.48 s` user + `3.42 s` sys), max RSS `3,283,812,352 B` (`3131.7 MiB`), peak memory footprint `133,506,328 B` (`127.3 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.28 s` (script-reported `0.21 s`), CPU `0.23 s` (`0.21 s` user + `0.02 s` sys), max RSS `17,612,800 B` (`16.8 MiB`).
- **Unit B-1c (`SphericalFaces.lean`: global strict convexity, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `15.41 s`, CPU `8.27 s` (`4.10 s` user + `4.17 s` sys), max RSS `2,938,486,784 B` (`2802.4 MiB`), peak memory footprint `184,575,544 B` (`176.0 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `2977/2977`, 0 warnings): wall `18.48 s`, CPU `9.08 s` (`4.67 s` user + `4.41 s` sys), max RSS `2,968,387,584 B` (`2830.9 MiB`), peak memory footprint `185,001,672 B` (`176.4 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `81` checks): wall `9.79 s`, CPU `4.22 s` (`1.41 s` user + `2.81 s` sys), max RSS `3,283,992,576 B` (`3131.9 MiB`), peak memory footprint `133,194,960 B` (`127.0 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.45 s` (script-reported `0.29 s`), CPU `0.26 s` (`0.23 s` user + `0.03 s` sys), max RSS `17,596,416 B` (`16.8 MiB`).
- **Unit B-1d (`SphericalFaces.lean`: closed region equality, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `48.57 s`, CPU `14.82 s` (`5.71 s` user + `9.11 s` sys), max RSS `2,951,692,288 B` (`2814.9 MiB`), peak memory footprint `185,509,552 B` (`176.9 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `43.39 s`, CPU `13.28 s` (`5.54 s` user + `7.74 s` sys), max RSS `2,959,278,080 B` (`2822.2 MiB`), peak memory footprint `184,231,600 B` (`175.7 MiB`).
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `2977/2977`, 0 warnings): wall `27.34 s`, CPU `10.75 s` (`5.16 s` user + `5.59 s` sys), max RSS `2,993,553,408 B` (`2854.9 MiB`), peak memory footprint `185,804,464 B` (`177.2 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `82` checks): wall `15.77 s`, CPU `5.01 s` (`1.51 s` user + `3.50 s` sys), max RSS `3,283,337,216 B` (`3131.2 MiB`), peak memory footprint `133,899,616 B` (`127.7 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.68 s` (script-reported `0.33 s`), CPU `0.28 s` (`0.24 s` user + `0.04 s` sys), max RSS `18,694,144 B` (`17.8 MiB`).
- **Unit B-2a (`ConvexHullTriangulation.lean` + `SphericalFaces.lean`: active core & initial hull map, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ConvexHullTriangulation TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `102.81 s`, CPU `41.13 s` (`26.83 s` user + `14.30 s` sys), max RSS `3,729,555,456 B` (`3556.8 MiB`), peak memory footprint `202,106,592 B` (`192.7 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `68.22 s`, CPU `16.43 s` (`6.31 s` user + `10.12 s` sys), max RSS `3,412,951,040 B` (`3254.8 MiB`), peak memory footprint `197,633,640 B` (`188.5 MiB`).
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `3665/3665`, 0 warnings): wall `36.42 s`, CPU `13.25 s` (`6.11 s` user + `7.14 s` sys), max RSS `3,450,011,648 B` (`3290.2 MiB`), peak memory footprint `199,435,952 B` (`190.2 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `88` checks): wall `6.66 s`, CPU `3.90 s` (`1.37 s` user + `2.53 s` sys), max RSS `3,284,844,544 B` (`3132.7 MiB`), peak memory footprint `133,670,168 B` (`127.5 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.30 s`, CPU `0.22 s` (`0.21 s` user + `0.01 s` sys), max RSS `17,612,800 B` (`16.8 MiB`).
- **Unit B-2b (`SphericalFaces.lean`: open spherical polygons & persistent map invariants, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `48.03 s`, CPU `19.92 s` (`11.73 s` user + `8.19 s` sys), max RSS `3,459,710,976 B` (`3299.4 MiB`), peak memory footprint `197,994,112 B` (`188.8 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `39.05 s`, CPU `12.11 s` (`6.28 s` user + `5.83 s` sys), max RSS `3,458,367,488 B` (`3298.2 MiB`), peak memory footprint `195,274,392 B` (`186.2 MiB`).
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `39.35 s`, CPU `14.78 s` (`6.76 s` user + `8.02 s` sys), max RSS `3,457,630,208 B` (`3297.5 MiB`), peak memory footprint `200,074,904 B` (`190.8 MiB`).
  - Cycle 4 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `41.54 s`, CPU `11.68 s` (`6.50 s` user + `5.18 s` sys), max RSS `3,458,023,424 B` (`3297.8 MiB`), peak memory footprint `198,207,128 B` (`189.0 MiB`).
  - Cycle 5 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `3665/3665`, 0 warnings): wall `35.92 s`, CPU `14.60 s` (`7.01 s` user + `7.59 s` sys), max RSS `3,498,688,512 B` (`3336.6 MiB`), peak memory footprint `199,222,984 B` (`190.0 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `91` checks): wall `28.52 s`, CPU `6.28 s` (`1.62 s` user + `4.66 s` sys), max RSS `3,285,090,304 B` (`3132.9 MiB`), peak memory footprint `133,784,952 B` (`127.6 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.34 s`, CPU `0.22 s` (`0.21 s` user + `0.01 s` sys), max RSS `17,989,632 B` (`17.2 MiB`).
- **Unit B-2c (`SphericalFaces.lean`: rotation polar order & merged corner positivity, `LEAN_NUM_THREADS=2`)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `63.54 s`, CPU `23.86 s` (`15.07 s` user + `8.79 s` sys), max RSS `3,544,580,096 B` (`3380.4 MiB`), peak memory footprint `198,551,336 B` (`189.4 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `49.23 s`, CPU `22.18 s` (`15.50 s` user + `6.68 s` sys), max RSS `3,541,860,352 B` (`3377.8 MiB`), peak memory footprint `199,321,288 B` (`190.1 MiB`).
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `46.59 s`, CPU `22.90 s` (`15.09 s` user + `7.81 s` sys), max RSS `3,543,531,520 B` (`3379.4 MiB`), peak memory footprint `195,274,416 B` (`186.2 MiB`).
  - Cycle 4 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `41.46 s`, CPU `22.78 s` (`15.30 s` user + `7.48 s` sys), max RSS `3,495,510,016 B` (`3333.6 MiB`), peak memory footprint `199,272,184 B` (`190.0 MiB`).
  - Cycle 5 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `38.06 s`, CPU `17.84 s` (`10.57 s` user + `7.27 s` sys), max RSS `3,560,521,728 B` (`3395.6 MiB`), peak memory footprint `198,436,504 B` (`189.2 MiB`).
  - Cycle 6 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `37.76 s`, CPU `17.96 s` (`10.59 s` user + `7.37 s` sys), max RSS `3,560,898,560 B` (`3395.9 MiB`), peak memory footprint `199,042,760 B` (`189.8 MiB`).
  - Cycle 7 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `37.32 s`, CPU `18.21 s` (`10.71 s` user + `7.50 s` sys), max RSS `3,563,831,296 B` (`3398.7 MiB`), peak memory footprint `196,912,768 B` (`187.8 MiB`).
  - Cycle 8 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `3665/3665`, 0 warnings): wall `44.39 s`, CPU `19.00 s` (`11.11 s` user + `7.89 s` sys), max RSS `3,625,533,440 B` (`3457.6 MiB`), peak memory footprint `196,355,640 B` (`187.3 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `94` checks): wall `9.11 s`, CPU `4.15 s` (`1.38 s` user + `2.77 s` sys), max RSS `3,286,384,640 B` (`3134.1 MiB`), peak memory footprint `133,473,584 B` (`127.3 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.38 s`, CPU `0.23 s` (`0.22 s` user + `0.01 s` sys), max RSS `18,038,784 B` (`17.2 MiB`).
- **Unit B-2d/e/f (`SphericalFaces.lean`: `faceClosedSet_subset_open_of_not_bad`, `deleteEdge_geometricFaceMap`, `exists_activeMap`, `LEAN_NUM_THREADS=2`, cumulative Unit B-2 Cycles 17–19)**:
  - Cycle 17 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `50.76 s`, CPU `26.36 s` (`19.40 s` user + `6.96 s` sys), max RSS `3,657,236,480 B` (`3487.8 MiB`), peak memory footprint `198,878,800 B` (`189.7 MiB`).
  - Cycle 18 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `1`): wall `75.94 s`, CPU `29.57 s` (`19.62 s` user + `9.95 s` sys), max RSS `3,646,586,880 B` (`3477.7 MiB`), peak memory footprint `198,846,200 B` (`189.6 MiB`).
  - Cycle 19 `lake build TammesContactGraphs.GlobalOpt.SphericalFaces` (exit `0`, `3665/3665`, 0 warnings): wall `48.57 s`, CPU `22.04 s` (`13.72 s` user + `8.32 s` sys), max RSS `3,701,620,736 B` (`3530.1 MiB`), peak memory footprint `198,272,712 B` (`189.1 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `97` checks): wall `20.20 s`, CPU `5.41 s` (`1.54 s` user + `3.87 s` sys), max RSS `3,286,728,704 B` (`3134.5 MiB`), peak memory footprint `134,014,352 B` (`127.8 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `18` Lean files): wall `0.56 s` (script-reported `0.38 s`), CPU `0.28 s` (`0.25 s` user + `0.03 s` sys), max RSS `17,661,952 B` (`16.8 MiB`).
- **Unit B-3a (`ActiveMapConnectivity.lean`: `strictlyConvexSphPoly_injective`, `vertex_simple_faces_of_strictlyConvex`, `activeMap_two_connected`, `LEAN_NUM_THREADS=2`, Unit B-3 Cycles 1–2)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.ActiveMapConnectivity` (exit `1`): wall `48.20 s`, CPU `11.12 s` (`2.71 s` user + `8.41 s` sys), max RSS `3,303,505,920 B` (`3150.5 MiB`), peak memory footprint `195,421,872 B` (`186.4 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.ActiveMapConnectivity` (exit `0`, `3666/3666`, 0 warnings): wall `35.49 s`, CPU `10.28 s` (`2.73 s` user + `7.55 s` sys), max RSS `3,317,153,792 B` (`3163.5 MiB`), peak memory footprint `198,305,384 B` (`189.1 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `100` checks): wall `21.33 s`, CPU `5.70 s` (`1.54 s` user + `4.16 s` sys), max RSS `3,287,220,224 B` (`3134.9 MiB`), peak memory footprint `133,178,600 B` (`127.0 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `19` Lean files): wall `0.53 s` (script-reported `0.37 s`), CPU `0.29 s` (`0.26 s` user + `0.03 s` sys), max RSS `18,071,552 B` (`17.2 MiB`).
- **Unit B-3b/c (`ActiveMapConnectivity.lean`: spherical diagonals & face intersection restrictions, `LEAN_NUM_THREADS=2`, Unit B-3 Cycle 3)**:
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.ActiveMapConnectivity` (exit `0`, `3666/3666`, 0 warnings): wall `38.31 s`, CPU `11.62 s` (`3.81 s` user + `7.81 s` sys), max RSS `3,362,095,104 B` (`3206.3 MiB`), peak memory footprint `199,173,760 B` (`189.9 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `105` checks): wall `7.48 s`, CPU `3.97 s` (`1.36 s` user + `2.61 s` sys), max RSS `3,287,597,056 B` (`3135.3 MiB`), peak memory footprint `133,965,128 B` (`127.8 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `19` Lean files): wall `0.32 s` (script-reported `0.25 s`), CPU `0.28 s` (`0.25 s` user + `0.03 s` sys), max RSS `17,956,864 B` (`17.1 MiB`).
- **Unit B-3d/e (`ActiveMapConnectivity.lean`: `face_boundary_avoid2`, `neighbors_connected_avoid2`, `activeMap_three_connected`, `exists_activeMap_three_connected`, `LEAN_NUM_THREADS=2`, Unit B-3 Cycles 4–5)**:
  - Cycle 4 `lake build TammesContactGraphs.GlobalOpt.ActiveMapConnectivity` (exit `1`): wall `38.10 s`, CPU `12.07 s` (`4.28 s` user + `7.79 s` sys), max RSS `3,384,623,104 B` (`3227.8 MiB`), peak memory footprint `197,781,096 B` (`188.6 MiB`).
  - Cycle 5 `lake build TammesContactGraphs.GlobalOpt.ActiveMapConnectivity` (exit `0`, `3666/3666`, 0 warnings): wall `35.36 s`, CPU `11.21 s` (`4.39 s` user + `6.82 s` sys), max RSS `3,396,091,904 B` (`3238.8 MiB`), peak memory footprint `198,551,216 B` (`189.4 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `109` checks): wall `20.16 s`, CPU `5.67 s` (`1.56 s` user + `4.11 s` sys), max RSS `3,289,284,608 B` (`3136.9 MiB`), peak memory footprint `133,719,368 B` (`127.5 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `19` Lean files): wall `0.34 s` (script-reported `0.27 s`), CPU `0.29 s` (`0.26 s` user + `0.03 s` sys), max RSS `17,989,632 B` (`17.2 MiB`).
- **Unit B-4a/b (`SphericalPerimeter.lean`: `exists_open_hemisphere_center`, `pairwise_disjoint_hemisphereDisagreement`, `LEAN_NUM_THREADS=2`, Unit B-4 Cycles 1–2)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.SphericalPerimeter` (exit `1`): wall `72.32 s`, CPU `14.77 s` (`3.81 s` user + `10.96 s` sys), max RSS `3,327,262,720 B` (`3173.1 MiB`), peak memory footprint `196,962,016 B` (`187.8 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.SphericalPerimeter` (exit `0`, `3667/3667`, 0 warnings): wall `41.46 s`, CPU `11.08 s` (`3.17 s` user + `7.91 s` sys), max RSS `3,336,372,224 B` (`3181.8 MiB`), peak memory footprint `197,387,856 B` (`188.2 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `111` checks): wall `29.63 s`, CPU `6.64 s` (`1.67 s` user + `4.97 s` sys), max RSS `3,287,744,512 B` (`3135.4 MiB`), peak memory footprint `134,096,248 B` (`127.9 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `20` Lean files): wall `0.59 s` (script-reported `0.39 s`), CPU `0.30 s` (`0.26 s` user + `0.04 s` sys), max RSS `18,907,136 B` (`18.0 MiB`).
- **Unit B-4c/d & B-5a (`SphericalPerimeter.lean`: `openHemisphereIntersection_pos_measure`, `face_perimeter_lt_two_pi`, `activeMap_face_edge_geoDist_eq_tammes17`, `activeMap_face_size_bounds`, `exists_activeMap_face_size_bounds`, `LEAN_NUM_THREADS=2`, Unit B-4 Cycle 3)**:
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.SphericalPerimeter` (exit `0`, `3667/3667`, 0 warnings): wall `33.74 s`, CPU `11.17 s` (`3.95 s` user + `7.22 s` sys), max RSS `3,358,162,944 B` (`3202.6 MiB`), peak memory footprint `198,485,680 B` (`189.3 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `116` checks): wall `6.81 s`, CPU `3.86 s` (`1.36 s` user + `2.50 s` sys), max RSS `3,288,186,880 B` (`3135.9 MiB`), peak memory footprint `133,195,104 B` (`127.0 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `20` Lean files): wall `0.34 s` (script-reported `0.27 s`), CPU `0.29 s` (`0.26 s` user + `0.03 s` sys), max RSS `17,989,632 B` (`17.2 MiB`).
- **Unit B-5b/c (`RattlerFaces.lean`: `closedSphericalPolygon_diff_open_onGeodesicArc`, `rattler_not_on_activeMap_edge`, `rattler_mem_unique_open_face`, `rattler_not_mem_small_face`, `rattler_mem_unique_six_or_seven_face`, `LEAN_NUM_THREADS=2`, Final Mission Cycles 1–3)**:
  - Cycle 1 `lake build TammesContactGraphs.GlobalOpt.RattlerFaces` (exit `1`): wall `77.52 s`, CPU `15.99 s` (`4.25 s` user + `11.74 s` sys), max RSS `3,333,947,392 B` (`3179.5 MiB`), peak memory footprint `199,763,632 B` (`190.5 MiB`).
  - Cycle 2 `lake build TammesContactGraphs.GlobalOpt.RattlerFaces` (exit `1`): wall `84.82 s`, CPU `16.03 s` (`4.13 s` user + `11.90 s` sys), max RSS `3,336,257,536 B` (`3181.7 MiB`), peak memory footprint `199,599,840 B` (`190.4 MiB`).
  - Cycle 3 `lake build TammesContactGraphs.GlobalOpt.RattlerFaces` (exit `0`, `3668/3668`, 0 warnings): wall `37.42 s`, CPU `11.35 s` (`3.55 s` user + `7.80 s` sys), max RSS `3,354,574,848 B` (`3199.2 MiB`), peak memory footprint `199,337,576 B` (`190.1 MiB`).
  - Axiom audit `lake env lean scripts/AxiomsM5.lean` (exit `0`, `121` checks): wall `33.54 s`, CPU `7.24 s` (`1.72 s` user + `5.52 s` sys), max RSS `3,287,990,272 B` (`3135.7 MiB`), peak memory footprint `133,522,760 B` (`127.3 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `21` Lean files): wall `0.39 s`, CPU `0.26 s` (`0.24 s` user + `0.02 s` sys), max RSS `18,120,704 B` (`17.3 MiB`).
- **Unit C (`Completeness.lean`: `tammes17_m5_universal_baseline`, `activeMap_vertexDeg_eq_contactDeg`, `AdmissibleL17`, `admissibleL17_of_minEdgeOptimal17`, `tammes17_m5_integrated_completeness`, `LEAN_NUM_THREADS=2`, Final Mission Cycles 4–7)**:
  - Cycle 4 `lake build TammesContactGraphs.GlobalOpt.Completeness` (exit `1`): wall `53.21 s`, CPU `12.44 s` (`2.98 s` user + `9.46 s` sys), max RSS `3,299,295,232 B` (`3146.5 MiB`), peak memory footprint `198,420,120 B` (`189.2 MiB`).
  - Cycle 5 `lake build TammesContactGraphs.GlobalOpt.Completeness` (exit `1`): wall `38.25 s`, CPU `10.50 s` (`2.74 s` user + `7.76 s` sys), max RSS `3,318,366,208 B` (`3164.6 MiB`), peak memory footprint `197,617,232 B` (`188.5 MiB`).
  - Cycle 6 `lake build TammesContactGraphs.GlobalOpt.Completeness` (exit `1`): wall `35.08 s`, CPU `10.36 s` (`2.81 s` user + `7.55 s` sys), max RSS `3,321,643,008 B` (`3167.8 MiB`), peak memory footprint `199,370,368 B` (`190.1 MiB`).
  - Cycle 7 `lake build TammesContactGraphs.GlobalOpt.Completeness` (exit `0`, `3669/3669`, 0 warnings): wall `34.13 s`, CPU `10.32 s` (`2.82 s` user + `7.50 s` sys), max RSS `3,329,376,256 B` (`3175.1 MiB`), peak memory footprint `195,438,136 B` (`186.4 MiB`).
  - Full CI axiom audit `bash scripts/verify_lean_ci.sh axioms` (exit `0`, `M3/M4: 23` + `M5: 125` = `148` checks): wall `127.81 s`, CPU `21.58 s` (`4.48 s` user + `17.10 s` sys), max RSS `5,823,610,880 B` (`5553.8 MiB`; `axioms-m5`: wall `40.72 s`, CPU `7.72 s`, max RSS `3,288,563,712 B` / `3136.2 MiB`).
  - Hygiene check `bash scripts/verify_lean_ci.sh hygiene` (exit `0`, `0` violations across `22` Lean files): wall `0.41 s`, CPU `0.26 s` (`0.25 s` user + `0.02 s` sys), max RSS `18,169,856 B` (`17.3 MiB`).
