import TammesContactGraphs.GlobalOpt.M6TrustedStatements

/-!
# M6 Common Active Contact Map and Exact Vertex Angle Sum (Tracks A2 Companion & A2)

Proves the two foundational M6 theorems linking M5's active contact map construction to the
pruned admissibility framework:

1. `exists_activeMap_with_rotPolarOrdered` (`Trusted_exists_activeMap_with_rotPolarOrdered`):
   Produces one single active contact combinatorial map `M` satisfying `M5CommonMapWitness p M`
   (including `RotPolarOrdered (activeCorePts p) M`), without modifying any M5 signatures.
2. `activeMap_vertex_angle_sum_eq_two_pi` (`Trusted_activeMap_vertex_angle_sum_eq_two_pi`):
   Proves `VertexAngleSumEqTwoPi (activeCorePts p) M` directly from `RotPolarOrdered` and
   strict face convexity via right-handed tangent-plane polar angles.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical InnerProductGeometry

/-! ## Theorem 1: Common Active Contact Map with `RotPolarOrdered` -/

private lemma exists_activeMap_aux_rot {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∀ N : ℕ, ∀ {D : Type} [Fintype D] [DecidableEq D]
      (G : GeometricFaceMap (activeCorePts p) uOpt17 D),
      RotPolarOrdered (activeCorePts p) G.M →
      Fintype.card D ≤ N →
      ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D')
        (G' : GeometricFaceMap (activeCorePts p) uOpt17 D'),
        RotPolarOrdered (activeCorePts p) G'.M ∧
        ∀ d : D', G'.M.src (G'.M.inv d) ∈ contactNeighbors (activeCorePts p) uOpt17 (G'.M.src d) := by
  intro N
  induction N with
  | zero =>
    intro D hfin hdec G hrot hcard
    refine ⟨D, hfin, hdec, G, hrot, fun d => ?_⟩
    have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨d⟩
    omega
  | succ N ih =>
    intro D hfin hdec G hrot hcard
    rcases Classical.em
        (∀ d : D, G.M.src (G.M.inv d) ∈ contactNeighbors (activeCorePts p) uOpt17 (G.M.src d))
      with hall | hnot
    · exact ⟨D, hfin, hdec, G, hrot, hall⟩
    · push Not at hnot
      obtain ⟨d, hd_noncontact⟩ := hnot
      obtain ⟨G', hrot'⟩ := deleteEdge_geometricFaceMap hp G hrot d hd_noncontact
      have hlt : Fintype.card {x : D // x ≠ d ∧ x ≠ G.M.inv d} < Fintype.card D :=
        Fintype.card_subtype_lt (x := d) (by simp)
      exact ih G' hrot' (by omega)

/-- **M6 Theorem 1 (A2 Companion)**: Every minimum-edge optimal 17-point spherical code `p` admits
one single active contact combinatorial map `M` satisfying `M5CommonMapWitness p M` (including
`RotPolarOrdered (activeCorePts p) M`). -/
theorem exists_activeMap_with_rotPolarOrdered :
    Trusted_exists_activeMap_with_rotPolarOrdered := by
  intro p hp
  let G₀ := initialGeometricFaceMap hp
  have hrot₀ := initial_rotPolarOrdered hp
  obtain ⟨D, hfin, hdec, G, hrot, hall⟩ :=
    exists_activeMap_aux_rot hp (Fintype.card (HullDart (activeCorePts p))) G₀ hrot₀ le_rfl
  have hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, G.M.src d = i ∧ G.M.src (G.M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1 := by
    intro i j
    rw [← activeCore_mem_contactNeighbors_iff p i j]
    constructor
    · rintro ⟨d, rfl, rfl⟩
      exact hall d
    · exact G.hcontact_sub i j
  have hdeg_active :
      ∀ i ∈ activeVertices p uOpt17, 3 ≤ contactDeg p uOpt17 i ∧ contactDeg p uOpt17 i ≤ 5 := by
    intro i hi
    have hu0 : 0 < uOpt17 := by linarith [uOpt17_bounds.1]
    have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
    have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
    exact unshiftable_deg_ge_three hu0 hu1 hcode (mem_activeVertices_iff.mp hi)
      (minEdge_optimal17_unshiftable hp i hi)
  have hdeg : ∀ i : Fin (activeVertices p uOpt17).card,
      G.M.vertexDeg i = contactDeg p uOpt17 (activeCoreEquiv p i).1 ∧
      3 ≤ G.M.vertexDeg i ∧ G.M.vertexDeg i ≤ 5 := by
    intro i
    have hveq := activeMap_vertexDeg_eq_contactDeg G.M hedge i
    have hcb := hdeg_active (activeCoreEquiv p i).1 (activeCoreEquiv p i).2
    exact ⟨hveq, hveq ▸ hcb.1, hveq ▸ hcb.2⟩
  refine ⟨D, hfin, hdec, G.M, hedge, hdeg, G.hconn,
    activeMap_two_connected hp G.M G.hconn G.hface_convex,
    activeMap_three_connected hp G.M G.hconn G.hface_convex G.hface_disjoint,
    G.heuler,
    vertex_simple_faces_of_strictlyConvex G.hface_convex,
    G.hface_convex, G.hface_cover, G.hface_disjoint,
    fun d => face_perimeter_lt_two_pi (G.hface_convex d),
    fun d => activeMap_face_size_bounds G.M hedge G.hface_convex d,
    fun r hr => rattler_mem_unique_six_or_seven_face hp G.M hedge G.hface_convex
      G.hface_cover G.hface_disjoint hr,
    fun r hr d hle5 => rattler_not_mem_small_face hp G.M hedge G.hface_convex hr d hle5,
    hrot⟩

/-! ## Theorem 4 (Track A2): Exact Vertex Angle Sum `= 2π` -/

private lemma facePerm_pow_sub_one_eq_inv_rot {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) (d : D) :
    (M.facePerm ^ (faceLen M d - 1)) d = M.inv (M.rot d) := by
  have hpos : 0 < faceLen M d := faceLen_pos M d
  apply M.facePerm.injective
  rw [← Equiv.Perm.mul_apply, ← pow_succ', show faceLen M d - 1 + 1 = faceLen M d by omega,
    facePerm_pow_faceLen]
  change d = M.rot.symm (M.inv (M.inv (M.rot d)))
  have hinv2 : M.inv (M.inv (M.rot d)) = M.rot d := by
    calc M.inv (M.inv (M.rot d)) = (M.inv * M.inv) (M.rot d) := rfl
      _ = M.rot d := by rw [M.inv_inv, Equiv.Perm.one_apply]
  rw [hinv2, Equiv.symm_apply_apply]

private lemma src_facePerm_eq_inv {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) (d : D) :
    M.src (M.facePerm d) = M.src (M.inv d) := by
  have h := M.src_rot (M.rot.symm (M.inv d))
  simpa [CombMap.facePerm] using h.symm

/-- General exact vertex angle sum theorem: in any embedded combinatorial map `(q, M)` with
`RotPolarOrdered q M`, strictly convex spherical faces, and vertex degrees `≥ 2`, the incident
spherical face corner angles around every vertex `v` sum to `2π`. -/
lemma vertex_angle_sum_eq_two_pi_of_rotPolarOrdered {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hdeg2 : ∀ v : Fin m, 2 ≤ M.vertexDeg v)
    (hconv : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d))
    (hrot : RotPolarOrdered q M) :
    VertexAngleSumEqTwoPi q M := by
  intro v
  obtain ⟨e₁, e₂, d₀, θ, he1, he2, hve1, hve2, he12, hcross, hproj, hd₀_src,
    hθ_mem, hθ_strict, hθ_cos, hθ_sin⟩ := hrot v
  let k : ℕ := M.vertexDeg v
  have hk2 : 2 ≤ k := hdeg2 v
  have hk_pos : 0 < k := by omega
  have hbij := rot_pow_vertexDeg_props M d₀
  rw [hd₀_src] at hbij
  let dart : Fin k → D := fun i => (M.rot ^ i.1) d₀
  have hdart_src : ∀ i : Fin k, M.src (dart i) = v := fun i =>
    (src_rot_pow M d₀ i.1).trans hd₀_src
  have hdart_next : ∀ i : Fin k, dart (cycNext i) = M.rot (dart i) := by
    intro i
    dsimp [dart, cycNext]
    by_cases hlt : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
    · have heq : i.1 + 1 = k := by omega
      rw [heq, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply,
        ← pow_succ', heq, hbij.1]
  have himg : Finset.univ.filter (fun d : D => M.src d = v) = Finset.univ.image dart := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, dart]
    exact hbij.2.2 x
  rw [himg, Finset.sum_image (fun i _ j _ h => hbij.2.1 i j h)]
  let f : ℕ → ℝ := fun t => if ht : t < k then θ ⟨t, ht⟩ else 2 * Real.pi + θ ⟨0, hk_pos⟩
  have hcorner_eq : ∀ i : Fin k, mapCornerAngle q M (dart i) = f (i.1 + 1) - f i.1 := by
    intro i
    let d := dart i
    let j : Fin k := cycNext i
    let a : UnitSphere := q (M.src (M.inv d))
    let b : UnitSphere := q (M.src (M.inv (M.rot d)))
    have ha_cos : Real.cos (θ i) =
        inner ℝ (sphericalTangent (q v) a) e₁ / ‖sphericalTangent (q v) a‖ := hθ_cos i
    have ha_sin : Real.sin (θ i) =
        inner ℝ (sphericalTangent (q v) a) e₂ / ‖sphericalTangent (q v) a‖ := hθ_sin i
    have hb_cos : Real.cos (θ j) =
        inner ℝ (sphericalTangent (q v) b) e₁ / ‖sphericalTangent (q v) b‖ := by
      have h := hθ_cos j
      change Real.cos (θ j) =
        inner ℝ (sphericalTangent (q v) (q (M.src (M.inv (dart j))))) e₁ /
          ‖sphericalTangent (q v) (q (M.src (M.inv (dart j))))‖ at h
      rwa [hdart_next i] at h
    have hb_sin : Real.sin (θ j) =
        inner ℝ (sphericalTangent (q v) b) e₂ / ‖sphericalTangent (q v) b‖ := by
      have h := hθ_sin j
      change Real.sin (θ j) =
        inner ℝ (sphericalTangent (q v) (q (M.src (M.inv (dart j))))) e₂ /
          ‖sphericalTangent (q v) (q (M.src (M.inv (dart j))))‖ at h
      rwa [hdart_next i] at h
    have hta_pos : 0 < ‖sphericalTangent (q v) a‖ := by
      rw [norm_pos_iff]
      intro h0
      rw [h0, norm_zero, div_zero] at ha_cos ha_sin
      have h1 := Real.sin_sq_add_cos_sq (θ i)
      rw [ha_cos, ha_sin] at h1
      norm_num at h1
    have htb_pos : 0 < ‖sphericalTangent (q v) b‖ := by
      rw [norm_pos_iff]
      intro h0
      rw [h0, norm_zero, div_zero] at hb_cos hb_sin
      have h1 := Real.sin_sq_add_cos_sq (θ j)
      rw [hb_cos, hb_sin] at h1
      norm_num at h1
    have hcos_eq : Real.cos (mapCornerAngle q M d) = Real.cos (θ j - θ i) := by
      unfold mapCornerAngle sphericalInteriorAngle
      rw [hdart_src i, InnerProductGeometry.cos_angle, Real.cos_sub,
        ha_cos, ha_sin, hb_cos, hb_sin]
      have hparse := hproj (sphericalTangent (q v) a) (sphericalTangent (q v) b)
      have h0a : inner ℝ (q v).1 (sphericalTangent (q v) a) = 0 := by
        simp only [sphericalTangent, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, (q v).2]
        ring
      have h0b : inner ℝ (q v).1 (sphericalTangent (q v) b) = 0 := by
        simp only [sphericalTangent, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, (q v).2]
        ring
      rw [h0a, zero_mul, sub_zero] at hparse
      have hta_ne : ‖sphericalTangent (q v) a‖ ≠ 0 := hta_pos.ne'
      have htb_ne : ‖sphericalTangent (q v) b‖ ≠ 0 := htb_pos.ne'
      change inner ℝ (sphericalTangent (q v) a) (sphericalTangent (q v) b) /
          (‖sphericalTangent (q v) a‖ * ‖sphericalTangent (q v) b‖) = _
      field_simp
      linarith
    have hsin_pos : 0 < Real.sin (θ j - θ i) := by
      have hcross_eq := inner_sphericalCross_frame_sin he1 he2 hve1 hve2 he12 hcross hproj
        ha_cos ha_sin hb_cos hb_sin
      have htriple_pos : 0 < inner ℝ a.1 (sphericalCross b.1 (q v).1) := by
        have hcd := hconv d
        have hL3 : 3 ≤ faceLen M d := hcd.1
        have hnext_last : cycNext (⟨faceLen M d - 1, by omega⟩ : Fin (faceLen M d)) =
            ⟨0, by omega⟩ := by
          ext; simp [cycNext, show faceLen M d - 1 + 1 = faceLen M d by omega]
        have hpos := hcd.2 ⟨faceLen M d - 1, by omega⟩ ⟨1, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          (by rw [hnext_last]; intro h; simp [Fin.ext_iff] at h)
        rw [hnext_last] at hpos
        have hv0 : faceCyclePoly q M d ⟨0, by omega⟩ = q v := by
          simp [faceCyclePoly, faceCycleVerts]
          exact congrArg q (hdart_src i)
        have hv1 : faceCyclePoly q M d ⟨1, by omega⟩ = a := by
          simp [faceCyclePoly, faceCycleVerts, src_facePerm_eq_inv, a]
        have hvlast : faceCyclePoly q M d ⟨faceLen M d - 1, by omega⟩ = b := by
          simp [faceCyclePoly, faceCycleVerts, facePerm_pow_sub_one_eq_inv_rot, b]
        rwa [hv0, hv1, hvlast] at hpos
      have hprod_pos : 0 < ‖sphericalTangent (q v) a‖ * ‖sphericalTangent (q v) b‖ :=
        mul_pos hta_pos htb_pos
      nlinarith
    set Δ : ℝ := f (i.1 + 1) - f i.1
    have hΔ_trig : Real.cos Δ = Real.cos (θ j - θ i) ∧ Real.sin Δ = Real.sin (θ j - θ i) := by
      by_cases hlt : i.1 + 1 < k
      · have hj_eq : j = ⟨i.1 + 1, hlt⟩ := by ext; simp [j, cycNext, Nat.mod_eq_of_lt hlt]
        have hΔ_eq : Δ = θ j - θ i := by simp [Δ, f, hlt, i.2, hj_eq]
        rw [hΔ_eq]; exact ⟨rfl, rfl⟩
      · have heq : i.1 + 1 = k := by omega
        have hj_eq : j = ⟨0, hk_pos⟩ := by ext; simp [j, cycNext, heq]
        have hΔ_eq : Δ = (θ j - θ i) + 2 * Real.pi := by
          simp only [Δ, f, hlt, i.2, ↓reduceDIte, hj_eq]
          ring
        rw [hΔ_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]
        exact ⟨rfl, rfl⟩
    have hΔ_pos : 0 < Δ := by
      by_cases hlt : i.1 + 1 < k
      · simp only [Δ, f, hlt, i.2, ↓reduceDIte]
        have hlt_fin : i < ⟨i.1 + 1, hlt⟩ := Fin.mk_lt_mk.mpr (by omega)
        linarith [hθ_strict i ⟨i.1 + 1, hlt⟩ hlt_fin]
      · simp only [Δ, f, hlt, i.2, ↓reduceDIte]
        linarith [(hθ_mem ⟨0, hk_pos⟩).1, (hθ_mem i).2]
    have hΔ_lt_two_pi : Δ < 2 * Real.pi := by
      by_cases hlt : i.1 + 1 < k
      · simp only [Δ, f, hlt, i.2, ↓reduceDIte]
        linarith [(hθ_mem ⟨i.1 + 1, hlt⟩).2, (hθ_mem i).1]
      · have hi_pos : 0 < i.1 := by omega
        have hlt_fin : (⟨0, hk_pos⟩ : Fin k) < i := Fin.mk_lt_mk.mpr hi_pos
        simp only [Δ, f, hlt, i.2, ↓reduceDIte]
        linarith [hθ_strict ⟨0, hk_pos⟩ i hlt_fin]
    have hΔ_le_pi : Δ ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      have hsin_neg : Real.sin Δ < 0 := by
        have hsub_pos : 0 < Δ - Real.pi := by linarith
        have hsub_lt : Δ - Real.pi < Real.pi := by linarith
        have hpos := Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
        rw [Real.sin_sub_pi] at hpos
        linarith
      linarith [hΔ_trig.2]
    have hcos_match : Real.cos (mapCornerAngle q M d) = Real.cos Δ := by
      rw [hcos_eq, hΔ_trig.1]
    have h0_ang : 0 ≤ mapCornerAngle q M d := angle_nonneg _ _
    have hpi_ang : mapCornerAngle q M d ≤ Real.pi := angle_le_pi _ _
    have harc := congrArg Real.arccos hcos_match
    rwa [Real.arccos_cos h0_ang hpi_ang, Real.arccos_cos hΔ_pos.le hΔ_le_pi] at harc
  calc (∑ i : Fin k, mapCornerAngle q M (dart i))
      = ∑ i : Fin k, (f (i.1 + 1) - f i.1) := Finset.sum_congr rfl fun i _ => hcorner_eq i
    _ = ∑ t ∈ Finset.range k, (f (t + 1) - f t) := Fin.sum_univ_eq_sum_range (fun t => f (t + 1) - f t) k
    _ = f k - f 0 := Finset.sum_range_sub f k
    _ = 2 * Real.pi := by simp [f, hk_pos]

/-- **M6 Theorem 4 (Track A2)**: At every active vertex of a common active contact map `M`
satisfying `M5CommonMapWitness p M`, the sum of incident spherical face corner angles equals `2π`. -/
theorem activeMap_vertex_angle_sum_eq_two_pi :
    Trusted_activeMap_vertex_angle_sum_eq_two_pi := by
  intro p _hp D _ _ M hM
  obtain ⟨_, hdeg, _, _, _, _, _, hconv, _, _, _, _, _, _, hrot⟩ := hM
  exact vertex_angle_sum_eq_two_pi_of_rotPolarOrdered (fun v => by have := (hdeg v).2.1; omega)
    hconv hrot

end

end TammesContactGraphs.GlobalOpt
