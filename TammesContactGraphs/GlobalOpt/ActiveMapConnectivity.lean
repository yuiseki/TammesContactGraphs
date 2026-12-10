import TammesContactGraphs.GlobalOpt.SphericalFaces

/-!
# Three-Connectedness of the Active Contact Map (M5 Unit B-3)

Proves 2-connectivity (`activeMap_two_connected`) and 3-connectivity (`activeMap_three_connected`)
for the active contact combinatorial map produced by `exists_activeMap`.

1. **Checkpoint B-3a (Vertex Simplicity & 2-Connectivity)**:
   `CombMap.isTwoConnected`, `CombMap.isThreeConnected`, `strictlyConvexSphPoly_injective`,
   `vertex_simple_faces_of_strictlyConvex`, `activeMap_two_connected`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## Checkpoint B-3a: Vertex Simplicity & 2-Connectivity -/

/-- 2-connectivity of a combinatorial map `M`: `|V| ≥ 3` and removing any single vertex `v`
preserves reachability between all remaining vertices. -/
def CombMap.isTwoConnected {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  3 ≤ Fintype.card V ∧
  ∀ v u w : V, u ≠ v → w ≠ v →
    Relation.ReflTransGen
      (fun a b => a ≠ v ∧ b ≠ v ∧ ∃ d : D, M.src d = a ∧ M.src (M.inv d) = b) u w

/-- 3-connectivity of a combinatorial map `M`: `|V| ≥ 4` and removing any two distinct vertices
`u, v` preserves reachability between all remaining vertices `a, b`. -/
def CombMap.isThreeConnected {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  4 ≤ Fintype.card V ∧
  ∀ u v a b : V, u ≠ v → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
    Relation.ReflTransGen
      (fun x y => x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
        ∃ d : D, M.src d = x ∧ M.src (M.inv d) = y) a b

private lemma cycNext_val_eq {L : ℕ} (x : Fin L) :
    (cycNext x).1 = if x.1 + 1 < L then x.1 + 1 else 0 := by
  dsimp [cycNext]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : x.1 + 1 = L := by omega
    rw [this, Nat.mod_self]

/-- The vertex sequence of any strictly convex spherical polygon is injective. -/
lemma strictlyConvexSphPoly_injective {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) : Function.Injective v := by
  have hL : 3 ≤ L := hv.1
  intro i j hij
  by_contra hne
  by_cases hnext : j = cycNext i
  · let k : Fin L := cycNext j
    have hki : k ≠ i := by
      intro h
      have h1 : (cycNext j).1 = i.1 := congrArg Fin.val h
      have h2 : j.1 = (cycNext i).1 := congrArg Fin.val hnext
      rw [cycNext_val_eq] at h1 h2
      split_ifs at h1 h2 <;> omega
    have hkj : k ≠ cycNext i := by
      rw [← hnext]
      intro h
      have h1 : (cycNext j).1 = j.1 := congrArg Fin.val h
      rw [cycNext_val_eq] at h1
      split_ifs at h1 <;> omega
    have hpos := hv.2 i k hki hkj
    rw [← hnext, ← hij, sphericalCross_self, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := hv.2 i j (Ne.symm hne) hnext
    rw [← hij, inner_sphericalCross_self_left] at hpos
    exact lt_irrefl 0 hpos

/-- If every face cycle of a combinatorial map `M` embedded via an injective `q` bounds a
strictly convex spherical polygon, then every face is vertex-simple: two darts on the same face
with the same source vertex must be equal. -/
lemma vertex_simple_faces_of_strictlyConvex {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d)) :
    ∀ x y : D, M.facePerm.SameCycle x y → M.src x = M.src y → x = y := by
  intro x y hsc hsrc
  obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M x y).mp hsc
  let i₀ : Fin (faceLen M x) := ⟨0, faceLen_pos M x⟩
  have hpoly_eq : faceCyclePoly q M x i₀ = faceCyclePoly q M x i := by
    simp only [faceCyclePoly, faceCycleVerts, i₀, pow_zero, Equiv.Perm.one_apply, hi]
    exact congrArg q hsrc
  have hi_eq : i₀ = i := strictlyConvexSphPoly_injective (hface_convex x) hpoly_eq
  have hi0 : i.1 = 0 := (congrArg Fin.val hi_eq).symm
  rw [← hi, hi0, pow_zero, Equiv.Perm.one_apply]

/-- **2-Connectivity of the Active Contact Map (M5 Unit B-3a)**: Any connected combinatorial map
on the active-vertex core of a minimum-edge optimal 17-point spherical code whose face cycles bound
strictly convex spherical polygons is 2-connected. -/
theorem activeMap_two_connected {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hconn : M.isConnected)
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d)) :
    M.isTwoConnected := by
  have hcard9 : 9 ≤ (activeVertices p uOpt17).card := (minEdge_optimal17_active_card_ge_nine hp).1
  have hV3 : 3 ≤ Fintype.card (Fin (activeVertices p uOpt17).card) := by
    simp only [Fintype.card_fin]
    omega
  exact ⟨hV3, two_connected_of_vertex_simple_faces M hconn hV3
    (vertex_simple_faces_of_strictlyConvex hface_convex)⟩

/-! ## Checkpoint B-3b: Spherical Diagonals -/

/-- Normalize a nonzero vector in `E3` to `UnitSphere`. -/
def unitNormalize (x : Danzer17.E3) (hx : x ≠ 0) : UnitSphere :=
  ⟨‖x‖⁻¹ • x, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

/-- Any two distinct vertices of a strictly convex spherical polygon are non-antipodal:
`(v a).1 + (v b).1 ≠ 0`. -/
lemma strictlyConvexSphPoly_vertex_add_ne_zero {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) {a b : Fin L} (hab : a ≠ b) :
    (v a).1 + (v b).1 ≠ 0 := by
  have hL : 3 ≤ L := hv.1
  intro hsum
  have hneg : (v b).1 = (-1 : ℝ) • (v a).1 := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_right hsum
  by_cases hnext : b = cycNext a
  · let k : Fin L := cycNext b
    have hka : k ≠ a := by
      intro h
      have h1 : (cycNext b).1 = a.1 := congrArg Fin.val h
      have h2 : b.1 = (cycNext a).1 := congrArg Fin.val hnext
      rw [cycNext_val_eq] at h1 h2
      split_ifs at h1 h2 <;> omega
    have hkb : k ≠ cycNext a := by
      rw [← hnext]
      intro h
      have h1 : (cycNext b).1 = b.1 := congrArg Fin.val h
      rw [cycNext_val_eq] at h1
      split_ifs at h1 <;> omega
    have hpos := hv.2 a k hka hkb
    rw [← hnext, hneg, sphericalCross_smul_right, sphericalCross_self, smul_zero,
      inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := hv.2 a b (Ne.symm hab) hnext
    rw [hneg, inner_smul_left, inner_sphericalCross_self_left, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- The spherical midpoint `unitNormalize ((v a).1 + (v b).1)` of any two distinct vertices of a
strictly convex spherical polygon lies in its closed region. -/
lemma sphericalDiagonalMidpoint_mem_closed {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) {a b : Fin L} (hab : a ≠ b) :
    unitNormalize ((v a).1 + (v b).1) (strictlyConvexSphPoly_vertex_add_ne_zero hv hab) ∈
      closedSphericalPolygon v := by
  intro i
  simp only [unitNormalize, inner_smul_left, inner_add_left, RCLike.conj_to_real]
  have hinv : 0 < ‖(v a).1 + (v b).1‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (strictlyConvexSphPoly_vertex_add_ne_zero hv hab))
  have ha : 0 ≤ inner ℝ (v a).1 (sphericalCross (v i).1 (v (cycNext i)).1) :=
    strictlyConvexSphPoly_vertex_mem_closed hv a i
  have hb : 0 ≤ inner ℝ (v b).1 (sphericalCross (v i).1 (v (cycNext i)).1) :=
    strictlyConvexSphPoly_vertex_mem_closed hv b i
  exact mul_nonneg (le_of_lt hinv) (add_nonneg ha hb)

/-- The spherical midpoint of two non-adjacent distinct vertices of a strictly convex spherical
polygon lies strictly in its open region. -/
lemma sphericalDiagonalMidpoint_mem_open {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) {a b : Fin L} (hab : a ≠ b)
    (h1 : b ≠ cycNext a) (h2 : a ≠ cycNext b) :
    unitNormalize ((v a).1 + (v b).1) (strictlyConvexSphPoly_vertex_add_ne_zero hv hab) ∈
      openSphericalPolygon v := by
  intro i
  simp only [unitNormalize, inner_smul_left, inner_add_left, RCLike.conj_to_real]
  have hinv : 0 < ‖(v a).1 + (v b).1‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (strictlyConvexSphPoly_vertex_add_ne_zero hv hab))
  have ha : 0 ≤ inner ℝ (v a).1 (sphericalCross (v i).1 (v (cycNext i)).1) :=
    strictlyConvexSphPoly_vertex_mem_closed hv a i
  have hb : 0 ≤ inner ℝ (v b).1 (sphericalCross (v i).1 (v (cycNext i)).1) :=
    strictlyConvexSphPoly_vertex_mem_closed hv b i
  have hsum_pos : 0 < inner ℝ (v a).1 (sphericalCross (v i).1 (v (cycNext i)).1) +
      inner ℝ (v b).1 (sphericalCross (v i).1 (v (cycNext i)).1) := by
    by_cases hai : a = i
    · subst hai
      have hbi : b ≠ a := Ne.symm hab
      have hb_pos := hv.2 a b hbi h1
      linarith
    · by_cases ha_next : a = cycNext i
      · have hbi : b ≠ i := fun h => h2 (h ▸ ha_next)
        have hb_next : b ≠ cycNext i := fun h => hab (ha_next.trans h.symm)
        have hb_pos := hv.2 i b hbi hb_next
        linarith
      · have ha_pos := hv.2 i a hai ha_next
        linarith
  exact mul_pos hinv hsum_pos

/-! ## Checkpoint B-3c: Face Intersection Restrictions -/

/-- Every strictly convex spherical polygon has a nonempty open interior (constructed by normalizing
the sum of its vertices). -/
lemma exists_mem_openSphericalPolygon {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) :
    ∃ r₀ : UnitSphere, r₀ ∈ openSphericalPolygon v := by
  have hL : 3 ≤ L := hv.1
  let S : Danzer17.E3 := ∑ k : Fin L, (v k).1
  have hS_inner : ∀ i : Fin L,
      0 < inner ℝ S (sphericalCross (v i).1 (v (cycNext i)).1) := by
    intro i
    simp only [S, sum_inner]
    refine Finset.sum_pos' (fun k _ => strictlyConvexSphPoly_vertex_mem_closed hv k i) ?_
    let j : Fin L := cycNext (cycNext i)
    have hji : j ≠ i := by
      intro h
      have h1 : (cycNext (cycNext i)).1 = i.1 := congrArg Fin.val h
      rw [cycNext_val_eq, cycNext_val_eq] at h1
      split_ifs at h1 <;> omega
    have hj_next : j ≠ cycNext i := by
      intro h
      have h1 : (cycNext (cycNext i)).1 = (cycNext i).1 := congrArg Fin.val h
      rw [cycNext_val_eq] at h1
      split_ifs at h1 <;> omega
    exact ⟨j, Finset.mem_univ j, hv.2 i j hji hj_next⟩
  have hS_ne : S ≠ 0 := by
    intro h0
    have hpos := hS_inner ⟨0, by omega⟩
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨unitNormalize S hS_ne, fun i => ?_⟩
  simp only [unitNormalize, inner_smul_left, RCLike.conj_to_real]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hS_ne)) (hS_inner i)

/-- Every point of the closed region of a strictly convex spherical polygon lies in the closure of
its open region. -/
lemma closedSphericalPolygon_subset_closure_open {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) :
    closedSphericalPolygon v ⊆ closure (openSphericalPolygon v) := by
  have hL : 3 ≤ L := hv.1
  obtain ⟨r₀, hr₀⟩ := exists_mem_openSphericalPolygon hv
  intro r hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := min (1 / 2) (ε / 8)
  have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_eps : t ≤ ε / 8 := min_le_right _ _
  let x : Danzer17.E3 := r.1 + t • r₀.1
  have hx_inner : ∀ i : Fin L,
      0 < inner ℝ x (sphericalCross (v i).1 (v (cycNext i)).1) := by
    intro i
    simp only [x, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have h1 : 0 ≤ inner ℝ r.1 (sphericalCross (v i).1 (v (cycNext i)).1) := hr i
    have h2 : 0 < inner ℝ r₀.1 (sphericalCross (v i).1 (v (cycNext i)).1) := hr₀ i
    nlinarith
  have hx_ne : x ≠ 0 := by
    intro h0
    have hpos := hx_inner ⟨0, by omega⟩
    rw [h0, inner_zero_left] at hpos
    exact lt_irrefl 0 hpos
  let p_t : UnitSphere := unitNormalize x hx_ne
  refine ⟨p_t, fun i => ?_, ?_⟩
  · simp only [p_t, unitNormalize, inner_smul_left, RCLike.conj_to_real]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hx_ne)) (hx_inner i)
  · rw [Subtype.dist_eq, dist_eq_norm]
    have hxr : ‖x - r.1‖ = t := by
      have hsub : x - r.1 = t • r₀.1 := by simp [x]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, r₀.2, mul_one]
    have hnorm_diff : |‖x‖ - 1| ≤ t := by
      have h1 : |‖x‖ - ‖r.1‖| ≤ ‖x - r.1‖ := abs_norm_sub_norm_le x r.1
      rw [r.2, hxr] at h1
      exact h1
    have hnorm_ge : 1 / 2 ≤ ‖x‖ := by
      have h := (abs_le.mp hnorm_diff).1
      linarith
    have hnorm_pos : 0 < ‖x‖ := by linarith
    have hrewrite : r.1 - p_t.1 = ‖x‖⁻¹ • ((‖x‖ - 1) • r.1 - (x - r.1)) := by
      simp only [p_t, unitNormalize, smul_sub, sub_smul, one_smul]
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hnorm_pos), one_smul]
      abel
    rw [hrewrite, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)]
    have htri : ‖(‖x‖ - 1) • r.1 - (x - r.1)‖ ≤ 2 * t := by
      calc ‖(‖x‖ - 1) • r.1 - (x - r.1)‖
          ≤ ‖(‖x‖ - 1) • r.1‖ + ‖x - r.1‖ := norm_sub_le _ _
        _ = |‖x‖ - 1| * ‖r.1‖ + t := by rw [norm_smul, Real.norm_eq_abs, hxr]
        _ = |‖x‖ - 1| + t := by rw [r.2, mul_one]
        _ ≤ t + t := by linarith
        _ = 2 * t := by ring
    have hbound : ‖x‖⁻¹ * ‖(‖x‖ - 1) • r.1 - (x - r.1)‖ ≤ 4 * t := by
      calc ‖x‖⁻¹ * ‖(‖x‖ - 1) • r.1 - (x - r.1)‖
          ≤ ‖x‖⁻¹ * (2 * t) := by
            exact mul_le_mul_of_nonneg_left htri (le_of_lt (inv_pos.mpr hnorm_pos))
        _ ≤ 2 * (2 * t) := by
            have hinv_le : ‖x‖⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ hnorm_pos (by norm_num : (0 : ℝ) < 2)]
              linarith
            nlinarith
        _ = 4 * t := by ring
    linarith

/-- If two open sets are disjoint, then the first is disjoint from any subset of the closure of
the second. -/
lemma disjoint_open_of_subset_closure {X : Type*} [TopologicalSpace X]
    {U V C : Set X} (hU : IsOpen U) (hdisj : Disjoint U V) (hC : C ⊆ closure V) :
    Disjoint U C := by
  rw [Set.disjoint_left]
  intro x hxU hxC
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hC hxC) U hU hxU
  exact Set.disjoint_left.mp hdisj hyU hyV

/-- In a combinatorial map with strictly convex faces and pairwise disjoint open faces, the open
region of any face is disjoint from the closed region of any distinct face. -/
lemma faceOpenSet_disjoint_faceClosedSet {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d))
    (hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet q M d₁) (faceOpenSet q M d₂))
    {d₁ d₂ : D} (hnot : ¬ M.facePerm.SameCycle d₁ d₂) :
    Disjoint (faceOpenSet q M d₁) (faceClosedSet q M d₂) :=
  disjoint_open_of_subset_closure (isOpen_openSphericalPolygon _)
    (hface_disjoint d₁ d₂ hnot)
    (closedSphericalPolygon_subset_closure_open (hface_convex d₂))

private lemma src_facePerm_eq_src_inv {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) (x : D) :
    M.src (M.facePerm x) = M.src (M.inv x) := by
  have h := M.src_rot (M.rot.symm (M.inv x))
  simpa [CombMap.facePerm] using h.symm

/-- If two vertices `u, v` are non-adjacent in `M`, then at most one face of `M` contains both `u`
and `v`. -/
lemma face_sameCycle_of_nonadj_shared_vertices {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d))
    (hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet q M d₁) (faceOpenSet q M d₂))
    {u v : Fin m} (huv : u ≠ v)
    (hnonadj : ¬ ∃ d : D, M.src d = u ∧ M.src (M.inv d) = v)
    {d₁ d₂ x₁ y₁ x₂ y₂ : D}
    (hx1 : M.facePerm.SameCycle d₁ x₁) (hy1 : M.facePerm.SameCycle d₁ y₁)
    (hux1 : M.src x₁ = u) (hvy1 : M.src y₁ = v)
    (hx2 : M.facePerm.SameCycle d₂ x₂) (hy2 : M.facePerm.SameCycle d₂ y₂)
    (hux2 : M.src x₂ = u) (hvy2 : M.src y₂ = v) :
    M.facePerm.SameCycle d₁ d₂ := by
  by_contra hnot
  have hmem_open : ∀ {d x y : D},
      M.facePerm.SameCycle d x → M.facePerm.SameCycle d y →
      M.src x = u → M.src y = v →
      ∃ hne : (q u).1 + (q v).1 ≠ 0, unitNormalize ((q u).1 + (q v).1) hne ∈ faceOpenSet q M d := by
    intro d x y hx hy hux hvy
    obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M d x).mp hx
    obtain ⟨j, hj⟩ := (facePerm_sameCycle_iff_exists_pow M d y).mp hy
    have hij : i ≠ j := by
      intro h; subst h; exact huv (hux.symm.trans (congrArg M.src (hi.symm.trans hj) |>.trans hvy))
    have hvi : faceCyclePoly q M d i = q u := by
      simp [faceCyclePoly, faceCycleVerts, hi, hux]
    have hvj : faceCyclePoly q M d j = q v := by
      simp [faceCyclePoly, faceCycleVerts, hj, hvy]
    have h1 : j ≠ cycNext i := by
      intro h
      apply hnonadj
      refine ⟨x, hux, ?_⟩
      rw [← src_facePerm_eq_src_inv M x, ← hi, ← facePerm_pow_cycNext M d i, ← h, hj, hvy]
    have h2 : i ≠ cycNext j := by
      intro h
      apply hnonadj
      refine ⟨M.inv y, ?_, ?_⟩
      · rw [← src_facePerm_eq_src_inv M y, ← hj, ← facePerm_pow_cycNext M d j, ← h, hi, hux]
      · calc M.src (M.inv (M.inv y)) = M.src ((M.inv * M.inv) y) := rfl
          _ = M.src y := by rw [M.inv_inv, Equiv.Perm.one_apply]
          _ = v := hvy
    have hne_poly := strictlyConvexSphPoly_vertex_add_ne_zero (hface_convex d) hij
    have hne_uv : (q u).1 + (q v).1 ≠ 0 := by rwa [hvi, hvj] at hne_poly
    refine ⟨hne_uv, ?_⟩
    have hm := sphericalDiagonalMidpoint_mem_open (hface_convex d) hij h1 h2
    have hpt : unitNormalize ((q u).1 + (q v).1) hne_uv =
        unitNormalize ((faceCyclePoly q M d i).1 + (faceCyclePoly q M d j).1) hne_poly := by
      apply Subtype.ext
      simp only [unitNormalize, hvi, hvj]
    rw [hpt]
    exact hm
  obtain ⟨hne1, hm1⟩ := hmem_open hx1 hy1 hux1 hvy1
  obtain ⟨hne2, hm2⟩ := hmem_open hx2 hy2 hux2 hvy2
  exact Set.disjoint_left.mp (hface_disjoint d₁ d₂ hnot) hm1 hm2

/-- If `d_uv` is a dart connecting `u` to `v` (`M.src d_uv = u`, `M.src (M.inv d_uv) = v`), then
any face containing both `u` and `v` must be one of the two faces incident to the edge `d_uv`
(i.e. the face of `d_uv` or the face of `M.inv d_uv`). -/
lemma face_sameCycle_of_adj_shared_vertices {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d))
    (hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet q M d₁) (faceOpenSet q M d₂))
    {u v : Fin m} {d_uv : D} (hdu : M.src d_uv = u) (hdv : M.src (M.inv d_uv) = v)
    {d x y : D}
    (hx : M.facePerm.SameCycle d x) (hy : M.facePerm.SameCycle d y)
    (hux : M.src x = u) (hvy : M.src y = v) :
    M.facePerm.SameCycle d d_uv ∨ M.facePerm.SameCycle d (M.inv d_uv) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnot1, hnot2⟩ := hnot
  have huv : u ≠ v := by
    rw [← hdu, ← hdv]
    exact (M.no_self_loop d_uv).symm
  obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M d x).mp hx
  obtain ⟨j, hj⟩ := (facePerm_sameCycle_iff_exists_pow M d y).mp hy
  have hij : i ≠ j := by
    intro h; subst h; exact huv (hux.symm.trans (congrArg M.src (hi.symm.trans hj) |>.trans hvy))
  have h1 : j ≠ cycNext i := by
    intro h
    have hx_inv : M.src (M.inv x) = v := by
      rw [← src_facePerm_eq_src_inv M x, ← hi, ← facePerm_pow_cycNext M d i, ← h, hj, hvy]
    have hx_eq : x = d_uv := M.no_multi_edge x d_uv (hux.trans hdu.symm) (hx_inv.trans hdv.symm)
    exact hnot1 (hx_eq ▸ hx)
  have h2 : i ≠ cycNext j := by
    intro h
    have hy_inv : M.src (M.inv y) = u := by
      rw [← src_facePerm_eq_src_inv M y, ← hj, ← facePerm_pow_cycNext M d j, ← h, hi, hux]
    have hd_inv_inv : M.src (M.inv (M.inv d_uv)) = u := by
      calc M.src (M.inv (M.inv d_uv)) = M.src ((M.inv * M.inv) d_uv) := rfl
        _ = M.src d_uv := by rw [M.inv_inv, Equiv.Perm.one_apply]
        _ = u := hdu
    have hy_eq : y = M.inv d_uv :=
      M.no_multi_edge y (M.inv d_uv) (hvy.trans hdv.symm) (hy_inv.trans hd_inv_inv.symm)
    exact hnot2 (hy_eq ▸ hy)
  have hvi : faceCyclePoly q M d i = q u := by
    simp [faceCyclePoly, faceCycleVerts, hi, hux]
  have hvj : faceCyclePoly q M d j = q v := by
    simp [faceCyclePoly, faceCycleVerts, hj, hvy]
  have hne_poly := strictlyConvexSphPoly_vertex_add_ne_zero (hface_convex d) hij
  have hne_uv : (q u).1 + (q v).1 ≠ 0 := by rwa [hvi, hvj] at hne_poly
  have hm_open : unitNormalize ((q u).1 + (q v).1) hne_uv ∈ faceOpenSet q M d := by
    have hm := sphericalDiagonalMidpoint_mem_open (hface_convex d) hij h1 h2
    have hpt : unitNormalize ((q u).1 + (q v).1) hne_uv =
        unitNormalize ((faceCyclePoly q M d i).1 + (faceCyclePoly q M d j).1) hne_poly := by
      apply Subtype.ext
      simp only [unitNormalize, hvi, hvj]
    rwa [hpt]
  have hL_duv : 3 ≤ faceLen M d_uv := (hface_convex d_uv).1
  let i0 : Fin (faceLen M d_uv) := ⟨0, by omega⟩
  let i1 : Fin (faceLen M d_uv) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  have hv0 : faceCyclePoly q M d_uv i0 = q u := by
    simp [faceCyclePoly, faceCycleVerts, i0, pow_zero, Equiv.Perm.one_apply, hdu]
  have hv1 : faceCyclePoly q M d_uv i1 = q v := by
    simp [faceCyclePoly, faceCycleVerts, i1, pow_one, src_facePerm_eq_src_inv, hdv]
  have hne_poly2 := strictlyConvexSphPoly_vertex_add_ne_zero (hface_convex d_uv) h01
  have hm_closed : unitNormalize ((q u).1 + (q v).1) hne_uv ∈ faceClosedSet q M d_uv := by
    have hm := sphericalDiagonalMidpoint_mem_closed (hface_convex d_uv) h01
    have hpt : unitNormalize ((q u).1 + (q v).1) hne_uv =
        unitNormalize ((faceCyclePoly q M d_uv i0).1 + (faceCyclePoly q M d_uv i1).1) hne_poly2 := by
      apply Subtype.ext
      simp only [unitNormalize, hv0, hv1]
    rwa [hpt]
  exact Set.disjoint_left.mp
    (faceOpenSet_disjoint_faceClosedSet hface_convex hface_disjoint hnot1)
    hm_open hm_closed

/-! ## Checkpoint B-3d: Combinatorial Two-Vertex Cut Lemma -/

/-- Edge relation of `M` avoiding two vertices `u` and `v`. -/
def Avoid2 {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (u v : V) (x y : V) : Prop :=
  x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ ∃ d : D, M.src d = x ∧ M.src (M.inv d) = y

lemma avoid2_symm {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (u v : V) {x y : V} (h : Avoid2 M u v x y) : Avoid2 M u v y x := by
  rcases h with ⟨hxu, hxv, hyu, hyv, d, hd1, hd2⟩
  refine ⟨hyu, hyv, hxu, hxv, M.inv d, hd2, ?_⟩
  calc M.src (M.inv (M.inv d)) = M.src ((M.inv * M.inv) d) := rfl
    _ = M.src d := by rw [M.inv_inv, Equiv.Perm.one_apply]
    _ = x := hd1

lemma reflTransGen_avoid2_symm {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (u v : V) {x y : V}
    (h : Relation.ReflTransGen (Avoid2 M u v) x y) :
    Relation.ReflTransGen (Avoid2 M u v) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (avoid2_symm M u v hstep)) ih

/-- Helper: cyclic-step index `(c.1 + n) % k` in `Fin k` (`0 < k`). -/
private lemma fin_cycle_step_ne {k : ℕ} (hk : 0 < k) (i_bad : Fin k) (n : ℕ) (hn : n < k - 1) :
    (⟨((cycNext i_bad).1 + n) % k, Nat.mod_lt _ hk⟩ : Fin k) ≠ i_bad := by
  intro h
  have hval : ((cycNext i_bad).1 + n) % k = i_bad.1 := congrArg Fin.val h
  have hmod : ((cycNext i_bad).1 + n) % k = (i_bad.1 + (n + 1)) % k := by
    dsimp [cycNext]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 n]
  rw [hmod] at hval
  by_cases hlt : i_bad.1 + (n + 1) < k
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hsub : i_bad.1 + (n + 1) - k < k := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hval
    omega

/-- In a finite cyclic sequence `Fin k` (`0 < k`), omitting at most one cyclic edge `i_bad → cycNext i_bad`
leaves all elements connected under the symmetric reflexive-transitive closure. -/
lemma reflTransGen_fin_cycle_omit_one_edge {k : ℕ} (hk : 0 < k) {R : Fin k → Fin k → Prop}
    (hsym : ∀ i j, R i j → R j i)
    (i_bad : Fin k) (hstep : ∀ i : Fin k, i ≠ i_bad → R i (cycNext i)) :
    ∀ a b : Fin k, Relation.ReflTransGen R a b := by
  let c : Fin k := cycNext i_bad
  let f : ℕ → Fin k := fun n => ⟨(c.1 + n) % k, Nat.mod_lt _ hk⟩
  have hf_succ : ∀ n : ℕ, f (n + 1) = cycNext (f n) := by
    intro n
    ext
    dsimp [f, cycNext]
    simp [← add_assoc, Nat.add_mod]
  have hreach : ∀ n : ℕ, n < k → Relation.ReflTransGen R c (f n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hf0 : f 0 = c := by ext; simp [f, Nat.mod_eq_of_lt c.2]
      rw [hf0]
    | succ n ih =>
      intro hn
      have hne : f n ≠ i_bad := fin_cycle_step_ne hk i_bad n (by omega)
      rw [hf_succ n]
      exact Relation.ReflTransGen.tail (ih (by omega)) (hstep (f n) hne)
  have hall : ∀ x : Fin k, Relation.ReflTransGen R c x := by
    intro x
    let n : ℕ := if c.1 ≤ x.1 then x.1 - c.1 else x.1 + k - c.1
    have hn : n < k := by dsimp [n]; split_ifs <;> omega
    have hfx : f n = x := by
      ext
      dsimp [f, n]
      split_ifs with hcx
      · rw [show c.1 + (x.1 - c.1) = x.1 by omega, Nat.mod_eq_of_lt x.2]
      · rw [show c.1 + (x.1 + k - c.1) = x.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    rw [← hfx]
    exact hreach n hn
  have hsym_rtg : ∀ x y : Fin k, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsym _ _ hxy)) ih
  intro a b
  exact Relation.ReflTransGen.trans (hsym_rtg c a (hall a)) (hall b)

/-- In a finite cyclic sequence `Fin k` (`0 < k`), omitting one vertex `i_bad` and both incident
cyclic edges leaves all remaining vertices connected under the symmetric reflexive-transitive
closure. -/
lemma reflTransGen_fin_cycle_omit_one_vertex {k : ℕ} (hk : 0 < k) {R : Fin k → Fin k → Prop}
    (hsym : ∀ i j, R i j → R j i)
    (i_bad : Fin k) (hstep : ∀ i : Fin k, i ≠ i_bad → cycNext i ≠ i_bad → R i (cycNext i)) :
    ∀ a b : Fin k, a ≠ i_bad → b ≠ i_bad → Relation.ReflTransGen R a b := by
  intro a b ha hb
  by_cases hk1 : k = 1
  · subst hk1
    exact absurd (Subsingleton.elim a i_bad) ha
  have hk2 : 2 ≤ k := by omega
  let c : Fin k := cycNext i_bad
  let f : ℕ → Fin k := fun n => ⟨(c.1 + n) % k, Nat.mod_lt _ hk⟩
  have hf_succ : ∀ n : ℕ, f (n + 1) = cycNext (f n) := by
    intro n
    ext
    dsimp [f, cycNext]
    simp [← add_assoc, Nat.add_mod]
  have hf_last : f (k - 1) = i_bad := by
    ext
    dsimp [f, c, cycNext]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i_bad.1 + 1 + (k - 1) = i_bad.1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i_bad.2]
  have hreach : ∀ n : ℕ, n < k - 1 → Relation.ReflTransGen R c (f n) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hf0 : f 0 = c := by ext; simp [f, Nat.mod_eq_of_lt c.2]
      rw [hf0]
    | succ n ih =>
      intro hn
      have hne1 : f n ≠ i_bad := fin_cycle_step_ne hk i_bad n (by omega)
      have hne2 : cycNext (f n) ≠ i_bad := by
        rw [← hf_succ n]
        exact fin_cycle_step_ne hk i_bad (n + 1) hn
      rw [hf_succ n]
      exact Relation.ReflTransGen.tail (ih (by omega)) (hstep (f n) hne1 hne2)
  have hall : ∀ x : Fin k, x ≠ i_bad → Relation.ReflTransGen R c x := by
    intro x hx
    let n : ℕ := if c.1 ≤ x.1 then x.1 - c.1 else x.1 + k - c.1
    have hn_lt : n < k := by dsimp [n]; split_ifs <;> omega
    have hfx : f n = x := by
      ext
      dsimp [f, n]
      split_ifs with hcx
      · rw [show c.1 + (x.1 - c.1) = x.1 by omega, Nat.mod_eq_of_lt x.2]
      · rw [show c.1 + (x.1 + k - c.1) = x.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
    have hn_ne : n ≠ k - 1 := by
      intro heq
      rw [heq, hf_last] at hfx
      exact hx hfx.symm
    rw [← hfx]
    exact hreach n (by omega)
  have hsym_rtg : ∀ x y : Fin k, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hxy ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsym _ _ hxy)) ih
  exact Relation.ReflTransGen.trans (hsym_rtg c a (hall a ha)) (hall b hb)

/-- Walking around a face boundary from `M.src (M.inv d)` to `M.src (M.inv (M.rot d))` avoids both
`u = M.src d` (by vertex simplicity of the face) and `v` (assuming the face does not contain `v`). -/
lemma face_boundary_avoid2 {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d))
    {u v : Fin m} {d : D} (hdu : M.src d = u)
    (hno_v : ∀ y : D, M.facePerm.SameCycle d y → M.src y ≠ v) :
    Relation.ReflTransGen (Avoid2 M u v) (M.src (M.inv d)) (M.src (M.inv (M.rot d))) := by
  have hsimple := vertex_simple_faces_of_strictlyConvex hface_convex
  have hL : 3 ≤ faceLen M d := (hface_convex d).1
  have hsc_pow : ∀ k : ℕ, M.facePerm.SameCycle d ((M.facePerm ^ k) d) :=
    fun k => ⟨(k : ℤ), by rw [zpow_natCast]⟩
  have hwalk : ∀ k : ℕ, 1 ≤ k → k ≤ faceLen M d - 1 →
      Relation.ReflTransGen (Avoid2 M u v)
        (M.src (M.inv d)) (M.src ((M.facePerm ^ k) d)) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [pow_one, src_facePerm_eq_src_inv]
      · have hprev := ih (by omega) (by omega)
        let x : D := (M.facePerm ^ k) d
        let y : D := (M.facePerm ^ (k + 1)) d
        have hxy : M.facePerm x = y := by
          dsimp [x, y]
          rw [pow_succ', Equiv.Perm.mul_apply]
        have hx_ne_u : M.src x ≠ u := by
          intro hxu
          have hxd : d = x := hsimple d x (hsc_pow k) (hdu.trans hxu.symm)
          have hinj := facePerm_pow_inj M d (i := ⟨0, by omega⟩) (j := ⟨k, by omega⟩)
            (by simpa [x] using hxd)
          have hval : (0 : ℕ) = k := congrArg Fin.val hinj
          omega
        have hy_ne_u : M.src y ≠ u := by
          intro hyu
          have hyd : d = y := hsimple d y (hsc_pow (k + 1)) (hdu.trans hyu.symm)
          have hinj := facePerm_pow_inj M d (i := ⟨0, by omega⟩) (j := ⟨k + 1, by omega⟩)
            (by simpa [y] using hyd)
          have hval : (0 : ℕ) = k + 1 := congrArg Fin.val hinj
          omega
        have hx_ne_v : M.src x ≠ v := hno_v x (hsc_pow k)
        have hy_ne_v : M.src y ≠ v := hno_v y (hsc_pow (k + 1))
        have hstep : Avoid2 M u v (M.src x) (M.src y) := by
          refine ⟨hx_ne_u, hx_ne_v, hy_ne_u, hy_ne_v, x, rfl, ?_⟩
          rw [← src_facePerm_eq_src_inv M x, hxy]
        exact Relation.ReflTransGen.tail hprev hstep
  have hlast_eq : (M.facePerm ^ (faceLen M d - 1)) d = M.inv (M.rot d) := by
    apply M.facePerm.injective
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show faceLen M d - 1 + 1 = faceLen M d by omega,
      facePerm_pow_faceLen]
    change d = M.rot.symm (M.inv (M.inv (M.rot d)))
    have hinv2 : M.inv (M.inv (M.rot d)) = M.rot d := by
      calc M.inv (M.inv (M.rot d)) = (M.inv * M.inv) (M.rot d) := rfl
        _ = M.rot d := by rw [M.inv_inv, Equiv.Perm.one_apply]
    rw [hinv2, Equiv.symm_apply_apply]
  have hres := hwalk (faceLen M d - 1) (by omega) le_rfl
  rwa [hlast_eq] at hres

/-- All neighbors of `u` (other than `v`) are mutually reachable in `M` without visiting `u` or `v`. -/
lemma neighbors_connected_avoid2 {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d))
    (hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet q M d₁) (faceOpenSet q M d₂))
    {u v : Fin m} (huv : u ≠ v)
    {d₁ d₂ : D} (hd1 : M.src d₁ = u) (hd2 : M.src d₂ = u)
    (hv1 : M.src (M.inv d₁) ≠ v) (hv2 : M.src (M.inv d₂) ≠ v) :
    Relation.ReflTransGen (Avoid2 M u v) (M.src (M.inv d₁)) (M.src (M.inv d₂)) := by
  have hsimple := vertex_simple_faces_of_strictlyConvex hface_convex
  have hprops := rot_pow_vertexDeg_props M d₁
  rw [hd1] at hprops
  let k : ℕ := M.vertexDeg u
  have hk_pos : 0 < k := by
    have hmem : d₁ ∈ Finset.univ.filter (fun d => M.src d = u) := by
      simp [hd1]
    exact Finset.card_pos.mpr ⟨d₁, hmem⟩
  let dart : Fin k → D := fun i => (M.rot ^ i.1) d₁
  have hdart_src : ∀ i : Fin k, M.src (dart i) = u := fun i => by
    simpa [dart, hd1] using src_rot_pow M d₁ i.1
  have hdart_inj : Function.Injective dart := fun i j h => hprops.2.1 i j h
  have hdart_next : ∀ i : Fin k, dart (cycNext i) = M.rot (dart i) := by
    intro i
    dsimp [dart]
    rw [cycNext_val_eq]
    split_ifs with hlt
    · rw [pow_succ', Equiv.Perm.mul_apply]
    · have heq : i.1 + 1 = k := by omega
      rw [pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', heq, hprops.1]
  let R : Fin k → Fin k → Prop := fun i j =>
    Relation.ReflTransGen (Avoid2 M u v) (M.src (M.inv (dart i))) (M.src (M.inv (dart j)))
  have hR_symm : ∀ i j, R i j → R j i := fun _ _ h => reflTransGen_avoid2_symm M u v h
  obtain ⟨i₁, hi1⟩ := (hprops.2.2 d₁).mp hd1
  obtain ⟨i₂, hi2⟩ := (hprops.2.2 d₂).mp hd2
  have hR_step : ∀ i : Fin k,
      (∀ y : D, M.facePerm.SameCycle (dart i) y → M.src y ≠ v) →
      R i (cycNext i) := by
    intro i hno_v
    dsimp [R]
    rw [hdart_next i]
    exact face_boundary_avoid2 hface_convex (hdart_src i) hno_v
  have hrtg_to_R : ∀ {a b : Fin k}, Relation.ReflTransGen R a b → R a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.trans ih hstep
  have hgoal : R i₁ i₂ := by
    by_cases hadj : ∃ d_uv : D, M.src d_uv = u ∧ M.src (M.inv d_uv) = v
    · obtain ⟨d_uv, hdu, hdv⟩ := hadj
      obtain ⟨i_v, hi_v⟩ := (hprops.2.2 d_uv).mp hdu
      have hi1_ne : i₁ ≠ i_v := by
        intro h; subst h
        exact hv1 (by rw [← hi1, hi_v, hdv])
      have hi2_ne : i₂ ≠ i_v := by
        intro h; subst h
        exact hv2 (by rw [← hi2, hi_v, hdv])
      refine hrtg_to_R (reflTransGen_fin_cycle_omit_one_vertex hk_pos hR_symm i_v ?_ i₁ i₂
        hi1_ne hi2_ne)
      intro i hi_ne hnext_ne
      apply hR_step i
      intro y hsc hyv
      have hor := face_sameCycle_of_adj_shared_vertices hface_convex hface_disjoint
        hdu hdv (Equiv.Perm.SameCycle.refl _ _) hsc (hdart_src i) hyv
      rcases hor with hsame1 | hsame2
      · have heq : dart i = d_uv := hsimple (dart i) d_uv hsame1 ((hdart_src i).trans hdu.symm)
        exact hi_ne (hdart_inj (heq.trans hi_v.symm))
      · let z : D := M.rot.symm d_uv
        have hfp_inv : M.facePerm (M.inv d_uv) = z := by
          change M.rot.symm (M.inv (M.inv d_uv)) = M.rot.symm d_uv
          have hinv2 : M.inv (M.inv d_uv) = d_uv := by
            calc M.inv (M.inv d_uv) = (M.inv * M.inv) d_uv := rfl
              _ = d_uv := by rw [M.inv_inv, Equiv.Perm.one_apply]
          rw [hinv2]
        have hsc_z : M.facePerm.SameCycle (dart i) z :=
          hsame2.trans ⟨(1 : ℤ), by simpa using hfp_inv⟩
        have hz_src : M.src z = u := by
          have h : M.src (M.rot z) = M.src z := M.src_rot z
          have hrz : M.rot z = d_uv := Equiv.apply_symm_apply M.rot d_uv
          rw [hrz, hdu] at h
          exact h.symm
        have heq : dart i = z := hsimple (dart i) z hsc_z ((hdart_src i).trans hz_src.symm)
        have hrot_eq : dart (cycNext i) = dart i_v := by
          rw [hdart_next i, heq]
          simpa [z, dart] using hi_v.symm
        exact hnext_ne (hdart_inj hrot_eq)
    · by_cases hex_bad : ∃ i_bad : Fin k, ∃ y : D, M.facePerm.SameCycle (dart i_bad) y ∧ M.src y = v
      · obtain ⟨i_bad, y_bad, hsc_bad, hyv_bad⟩ := hex_bad
        refine hrtg_to_R (reflTransGen_fin_cycle_omit_one_edge hk_pos hR_symm i_bad ?_ i₁ i₂)
        intro i hi_ne
        apply hR_step i
        intro y hsc hyv
        have hsame := face_sameCycle_of_nonadj_shared_vertices hface_convex hface_disjoint
          huv hadj (Equiv.Perm.SameCycle.refl _ _) hsc (hdart_src i) hyv
          (Equiv.Perm.SameCycle.refl _ _) hsc_bad (hdart_src i_bad) hyv_bad
        have heq : dart i = dart i_bad :=
          hsimple (dart i) (dart i_bad) hsame ((hdart_src i).trans (hdart_src i_bad).symm)
        exact hi_ne (hdart_inj heq)
      · push Not at hex_bad
        refine hrtg_to_R (reflTransGen_fin_cycle_omit_one_edge hk_pos hR_symm ⟨0, hk_pos⟩ ?_ i₁ i₂)
        intro i _
        exact hR_step i (fun y hsc => hex_bad i y hsc)
  dsimp [R, dart] at hgoal
  rwa [hi1, hi2] at hgoal

/-! ## Checkpoint B-3e: Integration (`activeMap_three_connected`) -/

/-- From any path avoiding `v` starting at `x ≠ u` and ending at `u`, extract a neighbor `w` of `u`
(`w ≠ v`) reachable from `x` while avoiding both `u` and `v`. -/
private lemma exists_avoid2_to_neighbor_of_avoid1 {V D : Type}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) {u v : V} :
    ∀ {x : V}, x ≠ u →
      Relation.ReflTransGen
        (fun a b => a ≠ v ∧ b ≠ v ∧ ∃ d : D, M.src d = a ∧ M.src (M.inv d) = b) x u →
      ∃ d : D, M.src d = u ∧ M.src (M.inv d) ≠ v ∧
        Relation.ReflTransGen (Avoid2 M u v) x (M.src (M.inv d)) := by
  intro x hxu hpath
  refine Relation.ReflTransGen.head_induction_on hpath (fun h => absurd rfl h) ?_ hxu
  intro a b hstep _ ih hau
  rcases hstep with ⟨hav, hbv, d, hda, hdb⟩
  by_cases hbu : b = u
  · subst hbu
    refine ⟨M.inv d, hdb, ?_, ?_⟩
    · have hinv2 : M.src (M.inv (M.inv d)) = a := by
        calc M.src (M.inv (M.inv d)) = M.src ((M.inv * M.inv) d) := rfl
          _ = M.src d := by rw [M.inv_inv, Equiv.Perm.one_apply]
          _ = a := hda
      rw [hinv2]
      exact hav
    · have hinv2 : M.src (M.inv (M.inv d)) = a := by
        calc M.src (M.inv (M.inv d)) = M.src ((M.inv * M.inv) d) := rfl
          _ = M.src d := by rw [M.inv_inv, Equiv.Perm.one_apply]
          _ = a := hda
      rw [hinv2]
  · obtain ⟨d', hd'u, hd'v, hreach⟩ := ih hbu
    exact ⟨d', hd'u, hd'v, Relation.ReflTransGen.head ⟨hau, hav, hbu, hbv, d, hda, hdb⟩ hreach⟩

/-- **3-Connectivity of the Active Contact Map (M5 Unit B-3)**: Any connected combinatorial map on
the active-vertex core of a minimum-edge optimal 17-point spherical code whose face cycles bound
strictly convex spherical polygons with pairwise disjoint open interiors is 3-connected. -/
theorem activeMap_three_connected {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hconn : M.isConnected)
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d))
    (hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet (activeCorePts p) M d₁) (faceOpenSet (activeCorePts p) M d₂)) :
    M.isThreeConnected := by
  have hcard9 : 9 ≤ (activeVertices p uOpt17).card := (minEdge_optimal17_active_card_ge_nine hp).1
  have hV4 : 4 ≤ Fintype.card (Fin (activeVertices p uOpt17).card) := by
    simp only [Fintype.card_fin]
    omega
  have h2conn := activeMap_two_connected hp M hconn hface_convex
  refine ⟨hV4, fun u v a b huv hau hav hbu hbv => ?_⟩
  have h_au := h2conn.2 v a u hav huv
  have h_bu := h2conn.2 v b u hbv huv
  obtain ⟨d₁, hd1u, hd1v, hreach_a⟩ := exists_avoid2_to_neighbor_of_avoid1 M hau h_au
  obtain ⟨d₂, hd2u, hd2v, hreach_b⟩ := exists_avoid2_to_neighbor_of_avoid1 M hbu h_bu
  have h_nbrs := neighbors_connected_avoid2 hface_convex hface_disjoint huv hd1u hd2u hd1v hd2v
  exact Relation.ReflTransGen.trans hreach_a
    (Relation.ReflTransGen.trans h_nbrs (reflTransGen_avoid2_symm M u v hreach_b))

/-- Bundled existence of the active contact map together with its 2-connectivity and 3-connectivity
(for direct reuse in M5 Unit C). -/
theorem exists_activeMap_three_connected {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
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
        Disjoint (faceOpenSet (activeCorePts p) M d₁) (faceOpenSet (activeCorePts p) M d₂)) := by
  obtain ⟨D, hfin, hdec, M, hedge, hconn, heuler, hconv, hcover, hdisj⟩ := exists_activeMap hp
  exact ⟨D, hfin, hdec, M, hedge, hconn,
    activeMap_two_connected hp M hconn hconv,
    activeMap_three_connected hp M hconn hconv hdisj,
    heuler, hconv, hcover, hdisj⟩

end

end TammesContactGraphs.GlobalOpt
