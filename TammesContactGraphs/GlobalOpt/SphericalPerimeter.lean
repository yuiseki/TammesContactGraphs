import TammesContactGraphs.GlobalOpt.ActiveMapConnectivity
import LeanGeodesy.Spherical.Lune

/-!
# Spherical Polygon Perimeter and Active Face Size Bounds (M5 Unit B-4 / B-5a)

Proves `face_perimeter_lt_two_pi` via `hemisphereDisagreement` regions and finite spherical
measure additivity, and deduces `activeMap_face_size_bounds` (`3 ≤ L ≤ 7`) for the active
contact map of a minimum-edge optimal 17-point spherical code.

1. **Checkpoint B-4a (Strict Hemisphere Containment)**:
   `exists_open_hemisphere_center`.
2. **Checkpoint B-4b (Pairwise Disjoint Directed Disagreement Regions)**:
   `sphericalCross_crossing_vec_eq`, `pairwise_disjoint_hemisphereDisagreement`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## Checkpoint B-4a: Strict Hemisphere Containment -/

/-- Every strictly convex spherical polygon lies strictly inside an open hemisphere:
there exists `c : UnitSphere` such that `0 < inner ℝ (v j).1 c.1` for every vertex `j`. -/
lemma exists_open_hemisphere_center {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) :
    ∃ c : UnitSphere, ∀ j : Fin L, 0 < inner ℝ (v j).1 c.1 := by
  have hL : 3 ≤ L := hv.1
  let w : Danzer17.E3 := ∑ i : Fin L, sphericalCross (v i).1 (v (cycNext i)).1
  have hw_pos : ∀ j : Fin L, 0 < inner ℝ (v j).1 w := by
    intro j
    simp only [w, inner_sum]
    refine Finset.sum_pos' (fun i _ => strictlyConvexSphPoly_vertex_mem_closed hv j i) ?_
    let i₀ : Fin L := cycNext j
    have hji0 : j ≠ i₀ := by
      intro h
      have h1 : j.1 = (cycNext j).1 := congrArg Fin.val h
      dsimp [cycNext] at h1
      by_cases hlt : j.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have heq : j.1 + 1 = L := by omega
        rw [heq, Nat.mod_self] at h1; omega
    have hji0_next : j ≠ cycNext i₀ := by
      intro h
      have h1 : j.1 = (cycNext (cycNext j)).1 := congrArg Fin.val h
      have hval : ∀ x : Fin L, (cycNext x).1 = if x.1 + 1 < L then x.1 + 1 else 0 := fun x => by
        dsimp [cycNext]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have heq : x.1 + 1 = L := by omega
          rw [heq, Nat.mod_self]
      rw [hval, hval] at h1
      split_ifs at h1 <;> omega
    exact ⟨i₀, Finset.mem_univ i₀, hv.2 i₀ j hji0 hji0_next⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have hpos := hw_pos ⟨0, by omega⟩
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨unitNormalize w hw_ne, fun j => ?_⟩
  simp only [unitNormalize, inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne)) (hw_pos j)

/-! ## Checkpoint B-4b: Pairwise Disjoint Directed Disagreement Regions -/

/-- For any `x, a, b : E3`, the crossing vector `s = (-⟪x, b⟫) • a + ⟪x, a⟫ • b` satisfies
`x × s = ‖x‖² • (a × b) - ⟪x, a × b⟫ • x`. -/
lemma sphericalCross_crossing_vec_eq (x a b : Danzer17.E3) :
    sphericalCross x ((-inner ℝ x b) • a + inner ℝ x a • b) =
      ‖x‖ ^ 2 • sphericalCross a b - inner ℝ x (sphericalCross a b) • x := by
  have hs : (-inner ℝ x b) • a + inner ℝ x a • b = sphericalCross (sphericalCross a b) x := by
    rw [sphericalCross_anticomm_E3 (sphericalCross a b) x, sphericalCross_cross_E3]
    rw [neg_sub, neg_smul, sub_eq_add_neg, add_comm]
  rw [hs, sphericalCross_cross_E3, real_inner_self_eq_norm_sq]

private lemma cycNext_inj {L : ℕ} : Function.Injective (cycNext (L := L)) := by
  intro i j hij
  have hval : ∀ x : Fin L, (cycNext x).1 = if x.1 + 1 < L then x.1 + 1 else 0 := fun x => by
    dsimp [cycNext]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : x.1 + 1 = L := by omega
      rw [heq, Nat.mod_self]
  have h1 : (cycNext i).1 = (cycNext j).1 := congrArg Fin.val hij
  rw [hval, hval] at h1
  apply Fin.ext
  split_ifs at h1 <;> omega

/-- For any strictly convex spherical polygon `v`, the directed hemisphere disagreement regions
`hemisphereDisagreement (v i) (v (cycNext i))` are pairwise disjoint across distinct edges `i ≠ j`. -/
lemma pairwise_disjoint_hemisphereDisagreement {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) :
    Pairwise (fun i j : Fin L =>
      Disjoint (hemisphereDisagreement (v i) (v (cycNext i)))
        (hemisphereDisagreement (v j) (v (cycNext j)))) := by
  have hL : 3 ≤ L := hv.1
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_hemisphereDisagreement] at hxi hxj
  have hxa : 0 < inner ℝ x.1 (v i).1 := by rw [real_inner_comm]; exact hxi.1
  have hxb : inner ℝ x.1 (v (cycNext i)).1 < 0 := by rw [real_inner_comm]; exact hxi.2
  have hxc : 0 < inner ℝ x.1 (v j).1 := by rw [real_inner_comm]; exact hxj.1
  have hxd : inner ℝ x.1 (v (cycNext j)).1 < 0 := by rw [real_inner_comm]; exact hxj.2
  by_cases hadj1 : j = cycNext i
  · subst hadj1
    linarith
  by_cases hadj2 : i = cycNext j
  · subst hadj2
    linarith
  have hnext_ne : cycNext j ≠ cycNext i := fun h => hij (cycNext_inj h).symm
  let a : Danzer17.E3 := (v i).1
  let b : Danzer17.E3 := (v (cycNext i)).1
  let c : Danzer17.E3 := (v j).1
  let d : Danzer17.E3 := (v (cycNext j)).1
  let s : Danzer17.E3 := (-inner ℝ x.1 b) • a + inner ℝ x.1 a • b
  let t : Danzer17.E3 := (-inner ℝ x.1 d) • c + inner ℝ x.1 c • d
  have hxs : inner ℝ x.1 s = 0 := by
    simp only [s, inner_add_right, inner_smul_right]
    ring
  have hxt : inner ℝ x.1 t = 0 := by
    simp only [t, inner_add_right, inner_smul_right]
    ring
  have ht_pos : 0 < inner ℝ t (sphericalCross a b) := by
    have h1 : 0 < inner ℝ c (sphericalCross a b) := hv.2 i j (Ne.symm hij) hadj1
    have h2 : 0 < inner ℝ d (sphericalCross a b) := hv.2 i (cycNext j) (Ne.symm hadj2) hnext_ne
    simp only [t, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hneg_d : 0 < -inner ℝ x.1 d := by linarith
    nlinarith
  have hs_pos : 0 < inner ℝ s (sphericalCross c d) := by
    have h1 : 0 < inner ℝ a (sphericalCross c d) := hv.2 j i hij hadj2
    have h2 : 0 < inner ℝ b (sphericalCross c d) := hv.2 j (cycNext i) (Ne.symm hadj1) (Ne.symm hnext_ne)
    simp only [s, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hneg_b : 0 < -inner ℝ x.1 b := by linarith
    nlinarith
  have hcross_s : sphericalCross x.1 s =
      sphericalCross a b - inner ℝ x.1 (sphericalCross a b) • x.1 := by
    have h := sphericalCross_crossing_vec_eq x.1 a b
    rw [x.2, one_pow, one_smul] at h
    exact h
  have hcross_t : sphericalCross x.1 t =
      sphericalCross c d - inner ℝ x.1 (sphericalCross c d) • x.1 := by
    have h := sphericalCross_crossing_vec_eq x.1 c d
    rw [x.2, one_pow, one_smul] at h
    exact h
  have h_tab : inner ℝ t (sphericalCross a b) = inner ℝ t (sphericalCross x.1 s) := by
    rw [hcross_s, inner_sub_right, inner_smul_right, real_inner_comm x.1 t, hxt, mul_zero, sub_zero]
  have h_scd : inner ℝ s (sphericalCross c d) = inner ℝ s (sphericalCross x.1 t) := by
    rw [hcross_t, inner_sub_right, inner_smul_right, real_inner_comm x.1 s, hxs, mul_zero, sub_zero]
  have h_opp : inner ℝ t (sphericalCross x.1 s) = -inner ℝ s (sphericalCross x.1 t) := by
    rw [inner_triple_cyclic t x.1 s, inner_triple_cyclic s x.1 t,
      sphericalCross_anticomm_E3 s t, inner_neg_right]
  linarith

/-! ## Checkpoint B-4c: Positive Area Omitted from the Disagreement Union -/

/-- The open intersection of the open hemispheres centered at all vertices of `v`. -/
def openHemisphereIntersection {L : ℕ} (v : Fin L → UnitSphere) : Set UnitSphere :=
  {x : UnitSphere | ∀ i : Fin L, 0 < inner ℝ (v i).1 x.1}

lemma isOpen_openHemisphereIntersection {L : ℕ} (v : Fin L → UnitSphere) :
    IsOpen (openHemisphereIntersection v) := by
  have heq : openHemisphereIntersection v =
      ⋂ i : Fin L, {x : UnitSphere | 0 < inner ℝ (v i).1 x.1} := by
    ext x
    simp [openHemisphereIntersection]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  have hcont : Continuous (fun x : UnitSphere => inner ℝ (v i).1 x.1) :=
    continuous_const.inner continuous_subtype_val
  exact isOpen_lt continuous_const hcont

lemma disjoint_hemisphereDisagreement_openHemisphereIntersection {L : ℕ}
    (v : Fin L → UnitSphere) (i : Fin L) :
    Disjoint (hemisphereDisagreement (v i) (v (cycNext i))) (openHemisphereIntersection v) := by
  rw [Set.disjoint_left]
  intro x hxD hxH
  exact absurd (hxH (cycNext i)) (not_lt.mpr (le_of_lt hxD.2))

/-- For any strictly convex spherical polygon `v`, the omitted open hemisphere intersection has
strictly positive spherical surface area. -/
lemma openHemisphereIntersection_pos_measure {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) :
    0 < surfaceAreaMeasure (openHemisphereIntersection v) := by
  have hL : 3 ≤ L := hv.1
  obtain ⟨c, hc⟩ := exists_open_hemisphere_center hv
  have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne (fun i : Fin L => inner ℝ (v i).1 c.1)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ => hc i
  let η : ℝ := min (1 / 2) (δ ^ 2 / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_sq : η ≤ δ ^ 2 / 4 := min_le_right _ _
  let r : ℝ := Real.arccos (1 - η)
  have hr0 : 0 ≤ r := Real.arccos_nonneg _
  have hrπ : r ≤ Real.pi := Real.arccos_le_pi _
  have hcos_r : Real.cos r = 1 - η := Real.cos_arccos (by linarith) (by linarith)
  have hcap_sub : openCap c r ⊆ openHemisphereIntersection v := by
    rw [openCap_eq_inner hr0 hrπ c]
    intro x hx i
    have hcx : 1 - η < inner ℝ c.1 x.1 := by simpa [hcos_r] using hx
    have hsq : ‖x.1 - c.1‖ ^ 2 = 2 - 2 * inner ℝ c.1 x.1 := by
      have h := norm_sub_sq_real x.1 c.1
      rw [x.2, c.2, real_inner_comm c.1 x.1] at h
      linarith
    have hnorm_lt : ‖x.1 - c.1‖ < δ := by
      have hsq_lt : ‖x.1 - c.1‖ ^ 2 < δ ^ 2 := by nlinarith
      have hnn : 0 ≤ ‖x.1 - c.1‖ := norm_nonneg _
      nlinarith
    have hcs : inner ℝ (v i).1 (c.1 - x.1) ≤ ‖x.1 - c.1‖ := by
      calc inner ℝ (v i).1 (c.1 - x.1)
          ≤ ‖(v i).1‖ * ‖c.1 - x.1‖ := real_inner_le_norm _ _
        _ = ‖c.1 - x.1‖ := by rw [(v i).2, one_mul]
        _ = ‖x.1 - c.1‖ := norm_sub_rev c.1 x.1
    have hδ_le : δ ≤ inner ℝ (v i).1 c.1 := Finset.inf'_le _ (Finset.mem_univ i)
    rw [inner_sub_right] at hcs
    linarith
  have hcap_pos : 0 < surfaceAreaMeasure (openCap c r) := by
    rw [surfaceAreaMeasure_openCap_ennreal hr0 hrπ, hcos_r]
    rw [ENNReal.ofReal_pos]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  exact lt_of_lt_of_le hcap_pos (MeasureTheory.measure_mono hcap_sub)

/-! ## Checkpoint B-4d: Perimeter Inequality (`face_perimeter_lt_two_pi`) -/

/-- **Spherical Convex Polygon Perimeter Bound (M5 Unit B-4)**: The perimeter of any strictly convex
spherical polygon is strictly less than `2π`. -/
theorem face_perimeter_lt_two_pi {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) :
    (∑ i : Fin L, geoDist (v i) (v (cycNext i))) < 2 * Real.pi := by
  let D : Fin L → Set UnitSphere := fun i => hemisphereDisagreement (v i) (v (cycNext i))
  let H : Set UnitSphere := openHemisphereIntersection v
  have hD_meas : ∀ i : Fin L, MeasurableSet (D i) :=
    fun i => measurableSet_hemisphereDisagreement (v i) (v (cycNext i))
  have hH_meas : MeasurableSet H := (isOpen_openHemisphereIntersection v).measurableSet
  have hU_disj_H : Disjoint (⋃ i : Fin L, D i) H :=
    Set.disjoint_iUnion_left.mpr fun i =>
      disjoint_hemisphereDisagreement_openHemisphereIntersection v i
  have hU_meas : surfaceAreaMeasure (⋃ i : Fin L, D i) = ∑ i : Fin L, surfaceAreaMeasure (D i) := by
    rw [MeasureTheory.measure_iUnion (pairwise_disjoint_hemisphereDisagreement hv) hD_meas,
      tsum_fintype]
  have hsum_add_le :
      (∑ i : Fin L, surfaceAreaMeasure (D i)) + surfaceAreaMeasure H ≤
        surfaceAreaMeasure Set.univ := by
    calc (∑ i : Fin L, surfaceAreaMeasure (D i)) + surfaceAreaMeasure H
        = surfaceAreaMeasure (⋃ i : Fin L, D i) + surfaceAreaMeasure H := by rw [hU_meas]
      _ = surfaceAreaMeasure ((⋃ i : Fin L, D i) ∪ H) :=
          (MeasureTheory.measure_union hU_disj_H hH_meas).symm
      _ ≤ surfaceAreaMeasure Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
  have hD_ne_top : ∀ i : Fin L, surfaceAreaMeasure (D i) ≠ ⊤ :=
    fun i => ne_of_lt (surfaceAreaMeasure_apply_lt_top (D i))
  have hsum_ne_top : (∑ i : Fin L, surfaceAreaMeasure (D i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => hD_ne_top i
  have hH_ne_top : surfaceAreaMeasure H ≠ ⊤ :=
    ne_of_lt (surfaceAreaMeasure_apply_lt_top H)
  have huniv_ne_top : surfaceAreaMeasure Set.univ ≠ ⊤ :=
    ne_of_lt (surfaceAreaMeasure_apply_lt_top Set.univ)
  have htoReal_le :
      (∑ i : Fin L, (surfaceAreaMeasure (D i)).toReal) + (surfaceAreaMeasure H).toReal ≤
        4 * Real.pi := by
    have h1 := ENNReal.toReal_mono huniv_ne_top hsum_add_le
    rw [ENNReal.toReal_add hsum_ne_top hH_ne_top,
      ENNReal.toReal_sum (fun i _ => hD_ne_top i),
      surfaceAreaMeasure_univ_ennreal,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi)] at h1
    exact h1
  have hH_toReal_pos : 0 < (surfaceAreaMeasure H).toReal :=
    ENNReal.toReal_pos (ne_of_gt (openHemisphereIntersection_pos_measure hv)) hH_ne_top
  have hsum_lt : (∑ i : Fin L, (surfaceAreaMeasure (D i)).toReal) < 4 * Real.pi := by
    linarith
  have hsum_eq :
      (∑ i : Fin L, (surfaceAreaMeasure (D i)).toReal) =
        2 * (∑ i : Fin L, geoDist (v i) (v (cycNext i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact surfaceAreaMeasure_hemisphereDisagreement (v i) (v (cycNext i))
  linarith

/-! ## Checkpoint B-5a: Active Face Size Bounds (`3 ≤ L ≤ 7`) -/

/-- Every boundary edge of every face of an active contact combinatorial map has spherical
geodesic length equal to `tammes17`. -/
lemma activeMap_face_edge_geoDist_eq_tammes17 {p : Fin 17 → UnitSphere}
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1)
    (d : D) (i : Fin (faceLen M d)) :
    geoDist (faceCyclePoly (activeCorePts p) M d i)
      (faceCyclePoly (activeCorePts p) M d (cycNext i)) = tammes17 := by
  let x : D := (M.facePerm ^ i.1) d
  have hnext : (M.facePerm ^ (cycNext i).1) d = M.facePerm x := facePerm_pow_cycNext M d i
  have hsrc_fp : M.src (M.facePerm x) = M.src (M.inv x) := by
    have h := M.src_rot (M.rot.symm (M.inv x))
    simpa [CombMap.facePerm] using h.symm
  have hmem : (activeCoreEquiv p (M.src (M.inv x))).1 ∈
      contactNeighbors p uOpt17 (activeCoreEquiv p (M.src x)).1 :=
    (hedge (M.src x) (M.src (M.inv x))).mp ⟨x, rfl, rfl⟩
  have hinner :
      inner ℝ (p (activeCoreEquiv p (M.src x)).1).1
        (p (activeCoreEquiv p (M.src (M.inv x))).1).1 = uOpt17 := by
    simp only [contactNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.2
  rw [geoDist_eq_arccos_inner]
  simp only [faceCyclePoly, faceCycleVerts, activeCorePts, hnext, hsrc_fp, x]
  rw [hinner, arccos_uOpt17]

/-- **Active Face Size Bounds (M5 Unit B-5a)**: Every face of an active contact combinatorial map
on a minimum-edge optimal 17-point spherical code has between `3` and `7` sides (`3 ≤ L ≤ 7`). -/
theorem activeMap_face_size_bounds {p : Fin 17 → UnitSphere}
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1)
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d))
    (d : D) :
    3 ≤ faceLen M d ∧ faceLen M d ≤ 7 := by
  have hge3 : 3 ≤ faceLen M d := (hface_convex d).1
  refine ⟨hge3, ?_⟩
  have hperim := face_perimeter_lt_two_pi (hface_convex d)
  have hsum_eq :
      (∑ i : Fin (faceLen M d),
        geoDist (faceCyclePoly (activeCorePts p) M d i)
          (faceCyclePoly (activeCorePts p) M d (cycNext i))) =
      ((faceLen M d : ℕ) : ℝ) * tammes17 := by
    have hcongr :
        (∑ i : Fin (faceLen M d),
          geoDist (faceCyclePoly (activeCorePts p) M d i)
            (faceCyclePoly (activeCorePts p) M d (cycNext i))) =
        ∑ _i : Fin (faceLen M d), tammes17 :=
      Finset.sum_congr rfl fun i _ => activeMap_face_edge_geoDist_eq_tammes17 M hedge d i
    rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum_eq] at hperim
  have hL_pos : (0 : ℝ) < ((faceLen M d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < faceLen M d)
  have hmul : ((faceLen M d : ℕ) : ℝ) * (Real.pi / 4) < 2 * Real.pi :=
    lt_trans (mul_lt_mul_of_pos_left pi_div_four_lt_tammes17 hL_pos) hperim
  have hL_lt8_real : ((faceLen M d : ℕ) : ℝ) < 8 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hL_lt8 : faceLen M d < 8 := by exact_mod_cast hL_lt8_real
  omega

/-- Bundled existence of the active contact combinatorial map with all Unit B-2, B-3, B-4, and B-5a
guarantees (2-connectivity, 3-connectivity, Euler characteristic `2`, strict convexity, spherical
covering, disjoint open interiors, face perimeter `< 2π`, and face sizes `3 ≤ L ≤ 7`), ready for
direct reuse in Unit C. -/
theorem exists_activeMap_face_size_bounds {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      (∀ i j : Fin (activeVertices p uOpt17).card,
        (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
          (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1) ∧
      M.isConnected ∧
      M.isTwoConnected ∧
      M.isThreeConnected ∧
      M.eulerChar = 2 ∧
      (∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d)) ∧
      (⋃ d : D, faceClosedSet (activeCorePts p) M d) = Set.univ ∧
      (∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
        Disjoint (faceOpenSet (activeCorePts p) M d₁) (faceOpenSet (activeCorePts p) M d₂)) ∧
      (∀ d : D,
        (∑ i : Fin (faceLen M d),
          geoDist (faceCyclePoly (activeCorePts p) M d i)
            (faceCyclePoly (activeCorePts p) M d (cycNext i))) < 2 * Real.pi) ∧
      (∀ d : D, 3 ≤ faceLen M d ∧ faceLen M d ≤ 7) := by
  obtain ⟨D, hfin, hdec, M, hedge, hconn, h2conn, h3conn, heuler, hconv, hcover, hdisj⟩ :=
    exists_activeMap_three_connected hp
  exact ⟨D, hfin, hdec, M, hedge, hconn, h2conn, h3conn, heuler, hconv, hcover, hdisj,
    fun d => face_perimeter_lt_two_pi (hconv d),
    fun d => activeMap_face_size_bounds M hedge hconv d⟩

end

end TammesContactGraphs.GlobalOpt
