import TammesContactGraphs.GlobalOpt.SphericalPerimeter

/-!
# Rattler Face Assignment and Small-Face Exclusion (M5 Unit B-5b / B-5c)

Proves that for any minimum-edge optimal 17-point spherical code `p` and its active contact
combinatorial map `M`:

1. **Checkpoint B-5b-1 (Boundary Characterization)**:
   `closedSphericalPolygon_diff_open_onGeodesicArc` — any point in `closedSphericalPolygon v \ openSphericalPolygon v`
   lies on `OnGeodesicArc (v i) (v (cycNext i))` for some boundary edge `i`.
2. **Checkpoint B-5b-2 (No Rattlers on Contact Edges)**:
   `rattler_not_on_activeMap_edge` — no rattler lies on any boundary geodesic arc of `M`.
3. **Checkpoint B-5b-3 (Unique Open Face Assignment)**:
   `rattler_mem_unique_open_face` — every rattler lies in the open interior of a unique face
   (up to `M.facePerm.SameCycle`).
4. **Checkpoint B-5c (Exclusion from 3-, 4-, and 5-gons)**:
   `rattler_not_mem_small_face`, `rattler_mem_unique_six_or_seven_face`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## Checkpoint B-5b-1: Boundary Characterization -/

private lemma cycNext_ne_self {L : ℕ} (hL : 3 ≤ L) (i : Fin L) : cycNext i ≠ i := by
  intro h
  have h1 : (cycNext i).1 = i.1 := congrArg Fin.val h
  dsimp [cycNext] at h1
  by_cases hlt : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have heq : i.1 + 1 = L := by omega
    rw [heq, Nat.mod_self] at h1; omega

/-- Any point in the closed region of a strictly convex spherical polygon that does not lie in its
open region must lie on the closed geodesic arc of some boundary edge. -/
lemma closedSphericalPolygon_diff_open_onGeodesicArc {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) {r : UnitSphere}
    (hr_cl : r ∈ closedSphericalPolygon v) (hr_not_op : r ∉ openSphericalPolygon v) :
    ∃ i : Fin L, OnGeodesicArc (v i) (v (cycNext i)) r := by
  have hL : 3 ≤ L := hv.1
  have hex_i : ∃ i : Fin L, inner ℝ r.1 (sphericalCross (v i).1 (v (cycNext i)).1) = 0 := by
    by_contra hall
    push Not at hall
    apply hr_not_op
    intro i
    exact lt_of_le_of_ne (hr_cl i) (Ne.symm (hall i))
  obtain ⟨i, hzero⟩ := hex_i
  let w : Danzer17.E3 := sphericalCross (v i).1 (v (cycNext i)).1
  obtain ⟨k, hk1, hk2, la, lb, lc, hla, hlb, hlc, hr_eq⟩ :=
    in_strictlyConvexSphPoly_iff_fan_cone hv r hr_cl
  let i0 : Fin L := ⟨0, by omega⟩
  let k1 : Fin L := ⟨k.1 + 1, hk2⟩
  have hnn : ∀ m : Fin L, 0 ≤ inner ℝ (v m).1 w :=
    fun m => strictlyConvexSphPoly_vertex_mem_closed hv m i
  have hsum_zero :
      la * inner ℝ (v i0).1 w + lb * inner ℝ (v k).1 w + lc * inner ℝ (v k1).1 w = 0 := by
    have h := congrArg (fun x => inner ℝ x w) hr_eq
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real] at h
    exact h.symm.trans hzero
  have ha_zero : la * inner ℝ (v i0).1 w = 0 := by
    have h1 : 0 ≤ la * inner ℝ (v i0).1 w := mul_nonneg hla (hnn i0)
    have h2 : 0 ≤ lb * inner ℝ (v k).1 w := mul_nonneg hlb (hnn k)
    have h3 : 0 ≤ lc * inner ℝ (v k1).1 w := mul_nonneg hlc (hnn k1)
    linarith
  have hb_zero : lb * inner ℝ (v k).1 w = 0 := by
    have h1 : 0 ≤ la * inner ℝ (v i0).1 w := mul_nonneg hla (hnn i0)
    have h2 : 0 ≤ lb * inner ℝ (v k).1 w := mul_nonneg hlb (hnn k)
    have h3 : 0 ≤ lc * inner ℝ (v k1).1 w := mul_nonneg hlc (hnn k1)
    linarith
  have hc_zero : lc * inner ℝ (v k1).1 w = 0 := by
    have h1 : 0 ≤ la * inner ℝ (v i0).1 w := mul_nonneg hla (hnn i0)
    have h2 : 0 ≤ lb * inner ℝ (v k).1 w := mul_nonneg hlb (hnn k)
    have h3 : 0 ≤ lc * inner ℝ (v k1).1 w := mul_nonneg hlc (hnn k1)
    linarith
  have hdecomp : ∀ (m : Fin L) (t : ℝ), t * inner ℝ (v m).1 w = 0 →
      t • (v m).1 =
        (if m = i then t else 0) • (v i).1 + (if m = cycNext i then t else 0) • (v (cycNext i)).1 := by
    intro m t ht
    by_cases hmi : m = i
    · have hm_ne : i ≠ cycNext i := (cycNext_ne_self hL i).symm
      simp [hmi, hm_ne]
    · by_cases hmn : m = cycNext i
      · simp [hmn, cycNext_ne_self hL i]
      · have hpos : 0 < inner ℝ (v m).1 w := hv.2 i m hmi hmn
        have ht0 : t = 0 := (mul_eq_zero.mp ht).resolve_right (ne_of_gt hpos)
        simp [hmi, hmn, ht0]
  let α' : ℝ := (if i0 = i then la else 0) + (if k = i then lb else 0) + (if k1 = i then lc else 0)
  let β' : ℝ := (if i0 = cycNext i then la else 0) + (if k = cycNext i then lb else 0) +
    (if k1 = cycNext i then lc else 0)
  have hα'_nn : 0 ≤ α' := by
    dsimp [α']
    have h1 : 0 ≤ (if i0 = i then la else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if k = i then lb else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if k1 = i then lc else 0) := by split_ifs <;> linarith
    linarith
  have hβ'_nn : 0 ≤ β' := by
    dsimp [β']
    have h1 : 0 ≤ (if i0 = cycNext i then la else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ (if k = cycNext i then lb else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if k1 = cycNext i then lc else 0) := by split_ifs <;> linarith
    linarith
  have hr_ab : r.1 = α' • (v i).1 + β' • (v (cycNext i)).1 := by
    rw [hr_eq, hdecomp i0 la ha_zero, hdecomp k lb hb_zero, hdecomp k1 lc hc_zero]
    simp only [α', β', add_smul]
    abel
  have hsum_pos : 0 < α' + β' := by
    by_contra hle
    push Not at hle
    have hα0 : α' = 0 := by linarith
    have hβ0 : β' = 0 := by linarith
    rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hr_ab
    have hnorm := r.2
    rw [hr_ab, norm_zero] at hnorm
    norm_num at hnorm
  refine ⟨i, α' / (α' + β'), β' / (α' + β'),
    div_nonneg hα'_nn (le_of_lt hsum_pos),
    div_nonneg hβ'_nn (le_of_lt hsum_pos), ?_, (α' + β')⁻¹, inv_pos.mpr hsum_pos, ?_⟩
  · field_simp [ne_of_gt hsum_pos]
  · rw [hr_ab, smul_add, smul_smul, smul_smul]
    simp only [div_eq_inv_mul]

/-! ## Checkpoint B-5b-2: Rattlers Cannot Lie on Contact Edges -/

/-- No rattler of a minimum-edge optimal 17-point spherical code can lie on the closed geodesic
arc of any boundary edge of the active contact combinatorial map. -/
lemma rattler_not_on_activeMap_edge {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1)
    {r : Fin 17} (hr : r ∈ rattlerVertices p uOpt17)
    (d : D) (i : Fin (faceLen M d)) :
    ¬ OnGeodesicArc (faceCyclePoly (activeCorePts p) M d i)
        (faceCyclePoly (activeCorePts p) M d (cycNext i)) (p r) := by
  intro harc
  let x : D := (M.facePerm ^ i.1) d
  have hnext : (M.facePerm ^ (cycNext i).1) d = M.facePerm x := facePerm_pow_cycNext M d i
  have hsrc_fp : M.src (M.facePerm x) = M.src (M.inv x) := by
    have h := M.src_rot (M.rot.symm (M.inv x))
    simpa [CombMap.facePerm] using h.symm
  let a : Fin 17 := (activeCoreEquiv p (M.src x)).1
  let b : Fin 17 := (activeCoreEquiv p (M.src (M.inv x))).1
  have ha_act : a ∈ activeVertices p uOpt17 := (activeCoreEquiv p (M.src x)).2
  have hb_act : b ∈ activeVertices p uOpt17 := (activeCoreEquiv p (M.src (M.inv x))).2
  have hra_ne : r ≠ a := fun h =>
    Finset.disjoint_left.mp (active_disjoint_rattlers p uOpt17) (h ▸ ha_act) hr
  have hrb_ne : r ≠ b := fun h =>
    Finset.disjoint_left.mp (active_disjoint_rattlers p uOpt17) (h ▸ hb_act) hr
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hra_le : inner ℝ (p r).1 (p a).1 ≤ uOpt17 := hcode r a hra_ne
  have hrb_le : inner ℝ (p r).1 (p b).1 ≤ uOpt17 := hcode r b hrb_ne
  have hmem : b ∈ contactNeighbors p uOpt17 a :=
    (hedge (M.src x) (M.src (M.inv x))).mp ⟨x, rfl, rfl⟩
  have hab_eq : inner ℝ (p a).1 (p b).1 = uOpt17 := by
    simp only [contactNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.2
  have harc_ab : OnGeodesicArc (p a) (p b) (p r) := by
    simpa [faceCyclePoly, faceCycleVerts, activeCorePts, hnext, hsrc_fp, x, a, b] using harc
  have hm1 : (-1 : ℝ) < uOpt17 := by linarith [uOpt17_bounds.1]
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  have hgt := rattler_dist_to_contact_edge_gt_half hm1 hu1 hab_eq hra_le hrb_le harc_ab
  rw [arccos_uOpt17, geoDist_self] at hgt
  linarith [tammes17_pos]

/-! ## Checkpoint B-5b-3: Existence and Uniqueness of an Open Face -/

/-- Every rattler of `p` lies in the open interior of a unique face of the active contact
combinatorial map `M` (unique up to `M.facePerm.SameCycle`). -/
lemma rattler_mem_unique_open_face {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1)
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d))
    (hface_cover : (⋃ d : D, faceClosedSet (activeCorePts p) M d) = Set.univ)
    (hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet (activeCorePts p) M d₁) (faceOpenSet (activeCorePts p) M d₂))
    {r : Fin 17} (hr : r ∈ rattlerVertices p uOpt17) :
    ∃ d : D,
      p r ∈ faceOpenSet (activeCorePts p) M d ∧
      ∀ d' : D, p r ∈ faceOpenSet (activeCorePts p) M d' → M.facePerm.SameCycle d d' := by
  have hmem_univ : p r ∈ (⋃ d : D, faceClosedSet (activeCorePts p) M d) := by
    rw [hface_cover]; trivial
  obtain ⟨d, hd_cl⟩ := Set.mem_iUnion.mp hmem_univ
  have hd_op : p r ∈ faceOpenSet (activeCorePts p) M d := by
    by_contra hnot_op
    obtain ⟨i, hi⟩ :=
      closedSphericalPolygon_diff_open_onGeodesicArc (hface_convex d) hd_cl hnot_op
    exact rattler_not_on_activeMap_edge hp M hedge hr d i hi
  refine ⟨d, hd_op, fun d' hd'_op => ?_⟩
  by_contra hnot_sc
  exact Set.disjoint_left.mp (hface_disjoint d d' hnot_sc) hd_op hd'_op

/-! ## Checkpoint B-5c: Exclusion from 3-, 4-, and 5-gonal Faces -/

private lemma cycNext_fin_cast {L L' : ℕ} (h : L = L') (i : Fin L') :
    Fin.cast h.symm (cycNext i) = cycNext (Fin.cast h.symm i) := by
  subst h
  rfl

/-- No rattler can lie in the closed region of any face of length `3`, `4`, or `5` in the active
contact combinatorial map. -/
lemma rattler_not_mem_small_face {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1)
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d))
    {r : Fin 17} (hr : r ∈ rattlerVertices p uOpt17)
    (d : D) (hlen_le5 : faceLen M d ≤ 5) :
    p r ∉ faceClosedSet (activeCorePts p) M d := by
  intro hr_cl
  have hge3 : 3 ≤ faceLen M d := (hface_convex d).1
  have hu0 : 0 < uOpt17 := by linarith [uOpt17_bounds.1]
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hcast_props : ∀ {L' : ℕ} (hL : faceLen M d = L'),
      let v : Fin L' → UnitSphere := fun i => faceCyclePoly (activeCorePts p) M d (Fin.cast hL.symm i)
      StrictlyConvexSphPoly v ∧
      (∀ i : Fin L', 0 ≤ inner ℝ (p r).1 (sphericalCross (v i).1 (v (cycNext i)).1)) ∧
      (∀ i : Fin L', inner ℝ (v i).1 (v (cycNext i)).1 = uOpt17) ∧
      (∀ i : Fin L', inner ℝ (p r).1 (v i).1 ≤ uOpt17) := by
    intro L' hL v
    have hp_cast := poly_cast_props hL (faceCyclePoly (activeCorePts p) M d)
    have hv : StrictlyConvexSphPoly v := hp_cast.1.mpr (hface_convex d)
    have hr_in : ∀ i : Fin L', 0 ≤ inner ℝ (p r).1 (sphericalCross (v i).1 (v (cycNext i)).1) := by
      have hmem : p r ∈ closedSphericalPolygon v := by
        rw [hp_cast.2.1]
        exact hr_cl
      exact hmem
    have hedges : ∀ i : Fin L', inner ℝ (v i).1 (v (cycNext i)).1 = uOpt17 := by
      intro i
      let j : Fin (faceLen M d) := Fin.cast hL.symm i
      have hj_next : Fin.cast hL.symm (cycNext i) = cycNext j := cycNext_fin_cast hL i
      let x : D := (M.facePerm ^ j.1) d
      have hnext : (M.facePerm ^ (cycNext j).1) d = M.facePerm x := facePerm_pow_cycNext M d j
      have hsrc_fp : M.src (M.facePerm x) = M.src (M.inv x) := by
        have h := M.src_rot (M.rot.symm (M.inv x))
        simpa [CombMap.facePerm] using h.symm
      have hmem : (activeCoreEquiv p (M.src (M.inv x))).1 ∈
          contactNeighbors p uOpt17 (activeCoreEquiv p (M.src x)).1 :=
        (hedge (M.src x) (M.src (M.inv x))).mp ⟨x, rfl, rfl⟩
      simp only [v, hj_next, faceCyclePoly, faceCycleVerts, activeCorePts, hnext, hsrc_fp, j, x]
      simp only [contactNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem.2
    have hr_sep : ∀ i : Fin L', inner ℝ (p r).1 (v i).1 ≤ uOpt17 := by
      intro i
      let j : Fin (faceLen M d) := Fin.cast hL.symm i
      let idx : Fin 17 := (activeCoreEquiv p (faceCycleVerts M d j)).1
      have hact : idx ∈ activeVertices p uOpt17 := (activeCoreEquiv p (faceCycleVerts M d j)).2
      have hne : r ≠ idx := fun h =>
        Finset.disjoint_left.mp (active_disjoint_rattlers p uOpt17) (h ▸ hact) hr
      exact hcode r idx hne
    exact ⟨hv, hr_in, hedges, hr_sep⟩
  have hcases : faceLen M d = 3 ∨ faceLen M d = 4 ∨ faceLen M d = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · obtain ⟨hv, hr_in, hedges, hr_sep⟩ := hcast_props h3
    obtain ⟨k, hk1, hk2, hcone⟩ := in_strictlyConvexSphPoly_iff_fan_cone hv (p r) hr_in
    have hcone' : InSphericalCone3
        (faceCyclePoly (activeCorePts p) M d (Fin.cast h3.symm 0))
        (faceCyclePoly (activeCorePts p) M d (Fin.cast h3.symm 1))
        (faceCyclePoly (activeCorePts p) M d (Fin.cast h3.symm 2)) (p r) := by
      have h0_eq : (⟨0, Nat.lt_of_lt_of_le (by decide) hv.1⟩ : Fin 3) = 0 := rfl
      have hk_eq : k = (1 : Fin 3) := by apply Fin.ext; dsimp; omega
      have hvk : faceCyclePoly (activeCorePts p) M d (Fin.cast h3.symm k) =
          faceCyclePoly (activeCorePts p) M d (Fin.cast h3.symm 1) := by rw [hk_eq]
      have hvk1 : faceCyclePoly (activeCorePts p) M d (Fin.cast h3.symm ⟨k.1 + 1, hk2⟩) =
          faceCyclePoly (activeCorePts p) M d (Fin.cast h3.symm 2) := by
        congr 1; apply Fin.ext; dsimp; omega
      simpa only [h0_eq, hvk, hvk1] using hcone
    have h01 : cycNext (0 : Fin 3) = 1 := by decide
    have h12 : cycNext (1 : Fin 3) = 2 := by decide
    have hab := hedges 0; rw [h01] at hab
    have hbc := hedges 1; rw [h12] at hbc
    exact ear_no_rattler hu0 hu1 hab hbc (hr_sep 0) (hr_sep 1) (hr_sep 2) hcone'
  · obtain ⟨hv, hr_in, hedges, hr_sep⟩ := hcast_props h4
    exact convex_quad_no_rattler hu0 hu1 hv hedges hr_in hr_sep
  · obtain ⟨hv, hr_in, hedges, hr_sep⟩ := hcast_props h5
    have hu_lo : (3 / 5 : ℝ) ≤ uOpt17 := le_of_lt uOpt17_bounds.1
    have hu_hi : uOpt17 ≤ 629 / 1000 := le_trans uOpt17_bounds.2.1 uOpt17_bounds.2.2.2
    exact convex_pentagon_no_rattler hu_lo hu_hi hv hedges hr_in hr_sep

/-- **Rattler Face Assignment Theorem (M5 Unit B-5b / B-5c)**: Every rattler of a minimum-edge
optimal 17-point spherical code lies in the open interior of a unique face (up to
`M.facePerm.SameCycle`) of the active contact combinatorial map, and that face is a hexagon
(`faceLen = 6`) or a heptagon (`faceLen = 7`). -/
theorem rattler_mem_unique_six_or_seven_face {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1)
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d))
    (hface_cover : (⋃ d : D, faceClosedSet (activeCorePts p) M d) = Set.univ)
    (hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet (activeCorePts p) M d₁) (faceOpenSet (activeCorePts p) M d₂))
    {r : Fin 17} (hr : r ∈ rattlerVertices p uOpt17) :
    ∃ d : D,
      p r ∈ faceOpenSet (activeCorePts p) M d ∧
      (faceLen M d = 6 ∨ faceLen M d = 7) ∧
      ∀ d' : D, p r ∈ faceOpenSet (activeCorePts p) M d' → M.facePerm.SameCycle d d' := by
  obtain ⟨d, hd_op, huniq⟩ :=
    rattler_mem_unique_open_face hp M hedge hface_convex hface_cover hface_disjoint hr
  have hbounds := activeMap_face_size_bounds M hedge hface_convex d
  have hgt5 : 5 < faceLen M d := by
    by_contra hle5
    push Not at hle5
    exact rattler_not_mem_small_face hp M hedge hface_convex hr d hle5
      (openSphericalPolygon_subset_closed _ hd_op)
  exact ⟨d, hd_op, by omega, huniq⟩

end

end TammesContactGraphs.GlobalOpt
