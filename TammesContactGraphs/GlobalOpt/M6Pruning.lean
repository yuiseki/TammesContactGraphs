import TammesContactGraphs.GlobalOpt.M6CommonMap

/-!
# M6 Mathematical Pruning Theorems (Tracks A1, A3, A4)

Proves the eight local geometric and combinatorial pruning theorems on the common active contact
combinatorial map `M`:

- **Track A1**:
  - `admissible_deg3_neighbor_at_most_one_edge` (`Trusted_admissible_deg3_neighbor_at_most_one_edge`)
  - `admissible_deg3_at_most_one_triangle` (`Trusted_admissible_deg3_at_most_one_triangle`)
- **Track A3**:
  - `spherical_rhombus_gram_eq` (`Trusted_spherical_rhombus_gram_eq`)
  - `rhombus_corner_angle_le_two_alpha` (`Trusted_rhombus_corner_angle_le_two_alpha`)
  - `cos_two_pi_sub_four_alpha_gt_neg_one_ninth` (`Trusted_cos_two_pi_sub_four_alpha_gt_neg_one_ninth`)
  - `no_adjacent_deg5_in_rhombus` (`Trusted_no_adjacent_deg5_in_rhombus`)
- **Track A4**:
  - `no_tri_quad_only_vertex_of_weight_le_five` (`Trusted_no_tri_quad_only_vertex_of_weight_le_five`)
  - `forbidden_local_patterns_A4` (`Trusted_forbidden_local_patterns_A4`)
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical InnerProductGeometry

/-! ## Shared Combinatorial Map Helpers -/

private lemma src_facePerm_eq_inv' {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) (d : D) :
    M.src (M.facePerm d) = M.src (M.inv d) := by
  have h := M.src_rot (M.rot.symm (M.inv d))
  simpa [CombMap.facePerm] using h.symm

private lemma facePerm_pow_sub_one_eq_inv_rot' {V D : Type} [Fintype V] [DecidableEq V]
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

private lemma map_inv_inv {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) (d : D) :
    M.inv (M.inv d) = d := by
  calc M.inv (M.inv d) = (M.inv * M.inv) d := rfl
    _ = d := by rw [M.inv_inv, Equiv.Perm.one_apply]

private lemma mapAdjacent_symm {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) {u w : V}
    (h : mapAdjacent M u w) : mapAdjacent M w u := by
  rcases h with ⟨d, rfl, rfl⟩
  exact ⟨M.inv d, rfl, by rw [map_inv_inv]⟩

/-- In any active contact map `M` satisfying `M5CommonMapWitness p M`, distinct darts cannot share
both endpoints `(M.src d, M.src (M.inv d))`. -/
private lemma activeMap_dart_unique_endpoints {p : Fin 17 → UnitSphere}
    {D : Type} [Fintype D] [DecidableEq D]
    {M : CombMap (Fin (activeVertices p uOpt17).card) D}
    (hM : M5CommonMapWitness p M) {d₁ d₂ : D}
    (hsrc : M.src d₁ = M.src d₂) (hdst : M.src (M.inv d₁) = M.src (M.inv d₂)) :
    d₁ = d₂ := by
  classical
  obtain ⟨hedge, hdeg, _⟩ := hM
  set v := M.src d₁
  let S : Finset D := Finset.univ.filter fun d : D => M.src d = v
  let T : Finset (Fin (activeVertices p uOpt17).card) :=
    Finset.univ.filter fun w => mapAdjacent M v w
  have hmaps : Set.MapsTo (fun d : D => M.src (M.inv d)) (S : Set D) (T : Set _) := by
    intro d hd
    have hdv : M.src d = v := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hdv, rfl⟩⟩
  have hsurj : Set.SurjOn (fun d : D => M.src (M.inv d)) (S : Set D) (T : Set _) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨d, hdv, hdw⟩
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdv⟩, hdw⟩
  have hT_card : T.card = contactDeg p uOpt17 (activeCoreEquiv p v).1 := by
    have hbij : Finset.card T =
        (contactNeighbors p uOpt17 (activeCoreEquiv p v).1).card := by
      refine Finset.card_bij (fun w _ => (activeCoreEquiv p w).1) ?_ ?_ ?_
      · intro w hw
        exact (hedge v w).mp (Finset.mem_filter.mp hw).2
      · intro w₁ _ w₂ _ heq
        exact (activeCoreEquiv p).injective (Subtype.ext heq)
      · intro j hj
        have hj_act : j ∈ activeVertices p uOpt17 := by
          rw [mem_activeVertices_iff]
          exact Finset.card_pos.mpr ⟨(activeCoreEquiv p v).1, contactNeighbors_symm.mp hj⟩
        refine ⟨(activeCoreEquiv p).symm ⟨j, hj_act⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hedge v _).mpr ?_⟩
          simpa using hj
        · simp
    exact hbij
  have hcard_le : S.card ≤ T.card := by
    have hS : S.card = M.vertexDeg v := rfl
    rw [hS, hT_card, (hdeg v).1]
  have hinj : Set.InjOn (fun d : D => M.src (M.inv d)) (S : Set D) :=
    Finset.injOn_of_surjOn_of_card_le (fun d => M.src (M.inv d)) hmaps hsurj hcard_le
  exact hinj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc.symm⟩) hdst

private lemma activeMap_dart_ne_endpoints {p : Fin 17 → UnitSphere}
    {D : Type} [Fintype D] [DecidableEq D]
    {M : CombMap (Fin (activeVertices p uOpt17).card) D}
    (hM : M5CommonMapWitness p M) (d : D) :
    M.src d ≠ M.src (M.inv d) ∧
    inner ℝ (activeCorePts p (M.src d)).1 (activeCorePts p (M.src (M.inv d))).1 = uOpt17 := by
  have hmem := (hM.1 (M.src d) (M.src (M.inv d))).mp ⟨d, rfl, rfl⟩
  obtain ⟨hne, hdot⟩ := mem_contactNeighbors_iff.mp hmem
  refine ⟨fun heq => hne (congrArg (fun w => (activeCoreEquiv p w).1) heq.symm), hdot⟩

private lemma activeMap_dart_ne_inv {p : Fin 17 → UnitSphere}
    {D : Type} [Fintype D] [DecidableEq D]
    {M : CombMap (Fin (activeVertices p uOpt17).card) D}
    (hM : M5CommonMapWitness p M) (d : D) :
    d ≠ M.inv d := by
  intro h
  have hne := (activeMap_dart_ne_endpoints hM d).1
  exact hne (congrArg M.src h)

/-! ## Track A1: Degree-3 Local Pruning -/

/-- **M6 Theorem 2 (Track A1(i))**: Every degree-3 vertex `v` in `M` has at most 1 undirected edge
(at most 2 directed darts) among its 3 neighbors. -/
theorem admissible_deg3_neighbor_at_most_one_edge :
    Trusted_admissible_deg3_neighbor_at_most_one_edge := by
  classical
  intro p hp D _ _ M hM v hdeg3
  let _ := Classical.decPred (fun d : D =>
    mapAdjacent M v (M.src d) ∧ mapAdjacent M v (M.src (M.inv d)))
  set S : Finset D := Finset.univ.filter fun d : D =>
    mapAdjacent M v (M.src d) ∧ mapAdjacent M v (M.src (M.inv d))
  by_contra hgt
  push Not at hgt
  have hS3 : 3 ≤ S.card := by omega
  obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hpair_le : ({d₁, M.inv d₁} : Finset D).card ≤ 2 := Finset.card_le_two
  have hdiff_ne : (S \ {d₁, M.inv d₁}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : S ⊆ {d₁, M.inv d₁} := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have := Finset.card_le_card hsub
    omega
  obtain ⟨d₂, hd₂_diff⟩ := hdiff_ne
  obtain ⟨hd₂, hd₂_not⟩ := Finset.mem_sdiff.mp hd₂_diff
  have hd₂_ne1 : d₂ ≠ d₁ := by
    intro h; exact hd₂_not (by simp [h])
  have hd₂_ne1_inv : d₂ ≠ M.inv d₁ := by
    intro h; exact hd₂_not (by simp [h])
  -- Endpoints of d₁ and d₂
  let u₁ := M.src d₁
  let w₁ := M.src (M.inv d₁)
  let u₂ := M.src d₂
  let w₂ := M.src (M.inv d₂)
  have hu₁w₁ : u₁ ≠ w₁ := (activeMap_dart_ne_endpoints hM d₁).1
  have hu₂w₂ : u₂ ≠ w₂ := (activeMap_dart_ne_endpoints hM d₂).1
  have hN_card : (Finset.univ.filter fun w => mapAdjacent M v w).card = 3 := by
    have hbij : (Finset.univ.filter fun w => mapAdjacent M v w).card =
        contactDeg p uOpt17 (activeCoreEquiv p v).1 := by
      refine Finset.card_bij (fun w _ => (activeCoreEquiv p w).1) ?_ ?_ ?_
      · intro w hw; exact (hM.1 v w).mp (Finset.mem_filter.mp hw).2
      · intro w₁ _ w₂ _ heq; exact (activeCoreEquiv p).injective (Subtype.ext heq)
      · intro j hj
        have hj_act : j ∈ activeVertices p uOpt17 := by
          rw [mem_activeVertices_iff]
          exact Finset.card_pos.mpr ⟨(activeCoreEquiv p v).1, contactNeighbors_symm.mp hj⟩
        refine ⟨(activeCoreEquiv p).symm ⟨j, hj_act⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hM.1 v _).mpr (by simpa using hj)⟩, by simp⟩
    rw [hbij, ← (hM.2.1 v).1, hdeg3]
  set N := Finset.univ.filter fun w => mapAdjacent M v w
  have hu₁N : u₁ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd₁).2.1⟩
  have hw₁N : w₁ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd₁).2.2⟩
  have hu₂N : u₂ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd₂).2.1⟩
  have hw₂N : w₂ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd₂).2.2⟩
  -- The two 2-element subsets {u₁, w₁} and {u₂, w₂} of the 3-element set N are distinct,
  -- hence they share exactly one vertex a, and the other two vertices b, c are both adjacent to a.
  have hsets_ne : ({u₁, w₁} : Finset _) ≠ {u₂, w₂} := by
    intro heq
    have hu₂_in : u₂ ∈ ({u₁, w₁} : Finset _) := by rw [heq]; simp
    have hw₂_in : w₂ ∈ ({u₁, w₁} : Finset _) := by rw [heq]; simp
    rcases Finset.mem_insert.mp hu₂_in with h1 | h1
    · rcases Finset.mem_insert.mp hw₂_in with h2 | h2
      · exact hu₂w₂ (h1.trans h2.symm)
      · have h2' : w₂ = w₁ := Finset.mem_singleton.mp h2
        exact hd₂_ne1 (activeMap_dart_unique_endpoints hM h1 h2')
    · have h1' : u₂ = w₁ := Finset.mem_singleton.mp h1
      rcases Finset.mem_insert.mp hw₂_in with h2 | h2
      · exact hd₂_ne1_inv (activeMap_dart_unique_endpoints hM h1'
          (by rw [map_inv_inv]; exact h2))
      · have h2' : w₂ = w₁ := Finset.mem_singleton.mp h2
        exact hu₂w₂ (h1'.trans h2'.symm)
  have hex_common : ∃ a b c : Fin (activeVertices p uOpt17).card,
      a ∈ N ∧ b ∈ N ∧ c ∈ N ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      mapAdjacent M a b ∧ mapAdjacent M a c := by
    have hnot_disj : ¬ Disjoint ({u₁, w₁} : Finset _) {u₂, w₂} := by
      intro hdisj
      have hsub : {u₁, w₁} ∪ {u₂, w₂} ⊆ N := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · rcases Finset.mem_insert.mp h with rfl | h'
          · exact hu₁N
          · rw [Finset.mem_singleton.mp h']; exact hw₁N
        · rcases Finset.mem_insert.mp h with rfl | h'
          · exact hu₂N
          · rw [Finset.mem_singleton.mp h']; exact hw₂N
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hu₁w₁, Finset.card_pair hu₂w₂,
        hN_card] at hcard
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨a, ha1, ha2⟩ := hnot_disj
    have h1_adj : ∃ b, b ∈ ({u₁, w₁} : Finset _) ∧ a ≠ b ∧ mapAdjacent M a b := by
      rcases Finset.mem_insert.mp ha1 with rfl | ha1'
      · exact ⟨w₁, by simp, hu₁w₁, ⟨d₁, rfl, rfl⟩⟩
      · rw [Finset.mem_singleton.mp ha1']
        exact ⟨u₁, by simp, hu₁w₁.symm, mapAdjacent_symm M ⟨d₁, rfl, rfl⟩⟩
    have h2_adj : ∃ c, c ∈ ({u₂, w₂} : Finset _) ∧ a ≠ c ∧ mapAdjacent M a c := by
      rcases Finset.mem_insert.mp ha2 with rfl | ha2'
      · exact ⟨w₂, by simp, hu₂w₂, ⟨d₂, rfl, rfl⟩⟩
      · rw [Finset.mem_singleton.mp ha2']
        exact ⟨u₂, by simp, hu₂w₂.symm, mapAdjacent_symm M ⟨d₂, rfl, rfl⟩⟩
    obtain ⟨b, hb1, hab, hadj_ab⟩ := h1_adj
    obtain ⟨c, hc2, hac, hadj_ac⟩ := h2_adj
    have hbc : b ≠ c := by
      intro heq
      subst heq
      apply hsets_ne
      have hs1 : ({u₁, w₁} : Finset _) = {a, b} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha1
          · rw [Finset.mem_singleton.mp hx']; exact hb1
        · rw [Finset.card_pair hu₁w₁, Finset.card_pair hab]
      have hs2 : ({u₂, w₂} : Finset _) = {a, b} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha2
          · rw [Finset.mem_singleton.mp hx']; exact hc2
        · rw [Finset.card_pair hu₂w₂, Finset.card_pair hab]
      rw [hs1, hs2]
    have haN : a ∈ N := by
      rcases Finset.mem_insert.mp ha1 with rfl | h'; exact hu₁N; rw [Finset.mem_singleton.mp h']; exact hw₁N
    have hbN : b ∈ N := by
      rcases Finset.mem_insert.mp hb1 with rfl | h'; exact hu₁N; rw [Finset.mem_singleton.mp h']; exact hw₁N
    have hcN : c ∈ N := by
      rcases Finset.mem_insert.mp hc2 with rfl | h'; exact hu₂N; rw [Finset.mem_singleton.mp h']; exact hw₂N
    exact ⟨a, b, c, haN, hbN, hcN, hab, hac, hbc, hadj_ab, hadj_ac⟩
  obtain ⟨a, b, c, haN, hbN, hcN, hab, hac, hbc, hadj_ab, hadj_ac⟩ := hex_common
  have hu0 : 0 < uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  have hv_deg : contactDeg p uOpt17 (activeCoreEquiv p v).1 = 3 := by
    rw [← (hM.2.1 v).1, hdeg3]
  have hunshift : ¬ IsShiftable p uOpt17 (activeCoreEquiv p v).1 :=
    minEdge_optimal17_unshiftable hp _ (activeCoreEquiv p v).2
  have ha_nbr : (activeCoreEquiv p a).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p v).1 :=
    (hM.1 v a).mp (Finset.mem_filter.mp haN).2
  have hb_nbr : (activeCoreEquiv p b).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p v).1 :=
    (hM.1 v b).mp (Finset.mem_filter.mp hbN).2
  have hc_nbr : (activeCoreEquiv p c).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p v).1 :=
    (hM.1 v c).mp (Finset.mem_filter.mp hcN).2
  have hab_ne : (activeCoreEquiv p a).1 ≠ (activeCoreEquiv p b).1 := fun h =>
    hab ((activeCoreEquiv p).injective (Subtype.ext h))
  have hac_ne : (activeCoreEquiv p a).1 ≠ (activeCoreEquiv p c).1 := fun h =>
    hac ((activeCoreEquiv p).injective (Subtype.ext h))
  have hbc_ne : (activeCoreEquiv p b).1 ≠ (activeCoreEquiv p c).1 := fun h =>
    hbc ((activeCoreEquiv p).injective (Subtype.ext h))
  have hab_dot : inner ℝ (p (activeCoreEquiv p a).1).1 (p (activeCoreEquiv p b).1).1 = uOpt17 :=
    (mem_contactNeighbors_iff.mp ((hM.1 a b).mp hadj_ab)).2
  have hac_dot : inner ℝ (p (activeCoreEquiv p a).1).1 (p (activeCoreEquiv p c).1).1 = uOpt17 :=
    (mem_contactNeighbors_iff.mp ((hM.1 a c).mp hadj_ac)).2
  exact unshiftable_deg3_neighbor_at_most_one_edge hu0 hu1 hv_deg hunshift
    ha_nbr hb_nbr hc_nbr hab_ne hac_ne hbc_ne hab_dot hac_dot

/-- **M6 Theorem 3 (Track A1(ii))**: Every degree-3 vertex `v` in `M` is incident to at most 1
triangular (`3`-gon) face. -/
theorem admissible_deg3_at_most_one_triangle :
    Trusted_admissible_deg3_at_most_one_triangle := by
  classical
  intro p hp D _ _ M hM v hdeg3
  have hA1i := admissible_deg3_neighbor_at_most_one_edge hp M hM v hdeg3
  let _ := Classical.decPred (fun d : D =>
    mapAdjacent M v (M.src d) ∧ mapAdjacent M v (M.src (M.inv d)))
  set S : Finset D := Finset.univ.filter fun d : D =>
    mapAdjacent M v (M.src d) ∧ mapAdjacent M v (M.src (M.inv d))
  by_contra hgt
  push Not at hgt
  have h2 : 1 < (Finset.univ.filter fun d : D => M.src d = v ∧ faceLen M d = 3).card := hgt
  obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hd₁_src, hd₁_len⟩ := (Finset.mem_filter.mp hd₁).2
  obtain ⟨hd₂_src, hd₂_len⟩ := (Finset.mem_filter.mp hd₂).2
  have hopp : ∀ d : D, M.src d = v → faceLen M d = 3 →
      M.facePerm d ∈ S ∧ M.inv (M.facePerm d) ∈ S ∧
      M.src (M.facePerm d) = M.src (M.inv d) ∧
      M.src (M.inv (M.facePerm d)) = M.src (M.inv (M.rot d)) := by
    intro d hd_src hd_len
    have hsrc_fp : M.src (M.facePerm d) = M.src (M.inv d) := src_facePerm_eq_inv' M d
    have hinv_fp : M.src (M.inv (M.facePerm d)) = M.src (M.inv (M.rot d)) := by
      have h1 : M.src (M.inv (M.facePerm d)) = M.src (M.facePerm (M.facePerm d)) :=
        (src_facePerm_eq_inv' M (M.facePerm d)).symm
      have h2' : M.facePerm (M.facePerm d) = (M.facePerm ^ (faceLen M d - 1)) d := by
        rw [hd_len]; rfl
      rw [h1, h2', facePerm_pow_sub_one_eq_inv_rot']
    have hadj1 : mapAdjacent M v (M.src (M.facePerm d)) := by
      rw [hsrc_fp]; exact ⟨d, hd_src, rfl⟩
    have hadj2 : mapAdjacent M v (M.src (M.inv (M.facePerm d))) := by
      rw [hinv_fp]; exact ⟨M.rot d, (M.src_rot d).trans hd_src, rfl⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj1, hadj2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj2, by rw [map_inv_inv]; exact hadj1⟩,
      hsrc_fp, hinv_fp⟩
  obtain ⟨he₁_S, he₁_inv_S, he₁_src, he₁_dst⟩ := hopp d₁ hd₁_src hd₁_len
  obtain ⟨he₂_S, _, he₂_src, he₂_dst⟩ := hopp d₂ hd₂_src hd₂_len
  set e₁ := M.facePerm d₁
  set e₂ := M.facePerm d₂
  have hne1 : e₁ ≠ M.inv e₁ := activeMap_dart_ne_inv hM e₁
  have hne2 : e₁ ≠ e₂ := fun h => hd12 (M.facePerm.injective h)
  have hne3 : M.inv e₁ ≠ e₂ := by
    intro h
    have hsrc_eq : M.src (M.inv d₂) = M.src (M.inv (M.rot d₁)) := by
      rw [← he₂_src, ← h, he₁_dst]
    have hdst_eq : M.src (M.inv (M.rot d₂)) = M.src (M.inv d₁) := by
      rw [← he₂_dst, ← h, map_inv_inv, he₁_src]
    have hd2_eq : d₂ = M.rot d₁ :=
      activeMap_dart_unique_endpoints hM (hd₂_src.trans ((M.src_rot d₁).trans hd₁_src).symm) hsrc_eq
    have hrot_d2_eq : M.rot d₂ = d₁ :=
      activeMap_dart_unique_endpoints hM (((M.src_rot d₂).trans hd₂_src).trans hd₁_src.symm) hdst_eq
    have hrot2 : (M.rot ^ 2) d₁ = (M.rot ^ 0) d₁ := by
      change M.rot (M.rot d₁) = d₁
      rw [← hd2_eq, hrot_d2_eq]
    have hbij := rot_pow_vertexDeg_props M d₁
    rw [hd₁_src, hdeg3] at hbij
    have hfin := hbij.2.1 ⟨2, by decide⟩ ⟨0, by decide⟩ hrot2
    simp at hfin
  have hsub : ({e₁, M.inv e₁, e₂} : Finset D) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact he₁_S
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      · exact he₁_inv_S
      · rw [Finset.mem_singleton.mp hx2]; exact he₂_S
  have hcard3 : ({e₁, M.inv e₁, e₂} : Finset D).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne3]
    · simp [hne1, hne2]
  have hle := Finset.card_le_card hsub
  rw [hcard3] at hle
  have hS_le : S.card ≤ 2 := by simpa [S] using hA1i
  omega

/-! ## Track A3: Spherical Rhombus Gram Identity, Corner Bound, and No Adjacent Degree-5 -/

/-- **M6 Theorem 5 (Track A3(a))**: General 4×4 spherical rhombus Gram determinant identity. -/
theorem spherical_rhombus_gram_eq :
    Trusted_spherical_rhombus_gram_eq := by
  intro a b c e u hab hbc hce hea hac hbe
  let v₁ : Danzer17.E3 := a.1 - c.1
  let v₂ : Danzer17.E3 := b.1 - e.1
  let s₁ : Danzer17.E3 := a.1 + c.1
  let s₂ : Danzer17.E3 := b.1 + e.1
  have ha1 : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
  have hb1 : inner ℝ b.1 b.1 = 1 := by rw [real_inner_self_eq_norm_sq, b.2]; norm_num
  have hc1 : inner ℝ c.1 c.1 = 1 := by rw [real_inner_self_eq_norm_sq, c.2]; norm_num
  have he1 : inner ℝ e.1 e.1 = 1 := by rw [real_inner_self_eq_norm_sq, e.2]; norm_num
  have hae : inner ℝ a.1 e.1 = u := by rw [real_inner_comm, hea]
  have hcb : inner ℝ c.1 b.1 = u := by rw [real_inner_comm, hbc]
  have hba : inner ℝ b.1 a.1 = u := by rw [real_inner_comm, hab]
  have hec : inner ℝ e.1 c.1 = u := by rw [real_inner_comm, hce]
  have hv1_v2 : inner ℝ v₁ v₂ = 0 := by
    simp only [v₁, v₂, inner_sub_left, inner_sub_right, hab, hce, hae, hcb]
    ring
  have hv1_s1 : inner ℝ v₁ s₁ = 0 := by
    simp only [v₁, s₁, inner_sub_left, inner_add_right, ha1, hc1, real_inner_comm a.1 c.1]
    ring
  have hv1_s2 : inner ℝ v₁ s₂ = 0 := by
    simp only [v₁, s₂, inner_sub_left, inner_add_right, hab, hce, hae, hcb]
    ring
  have hv2_s1 : inner ℝ v₂ s₁ = 0 := by
    simp only [v₂, s₁, inner_sub_left, inner_add_right, hbc, hea, hba, hec]
    ring
  have hv2_s2 : inner ℝ v₂ s₂ = 0 := by
    simp only [v₂, s₂, inner_sub_left, inner_add_right, hb1, he1, real_inner_comm b.1 e.1]
    ring
  have hv1_sq : inner ℝ v₁ v₁ = 2 * (1 - inner ℝ a.1 c.1) := by
    simp only [v₁, inner_sub_left, inner_sub_right, ha1, hc1, real_inner_comm c.1 a.1]
    ring
  have hv2_sq : inner ℝ v₂ v₂ = 2 * (1 - inner ℝ b.1 e.1) := by
    simp only [v₂, inner_sub_left, inner_sub_right, hb1, he1, real_inner_comm e.1 b.1]
    ring
  let w : Danzer17.E3 := sphericalCross v₁ v₂
  have hw_sq : inner ℝ w w = 4 * (1 - inner ℝ a.1 c.1) * (1 - inner ℝ b.1 e.1) := by
    rw [inner_sphericalCross_E3, hv1_sq, hv2_sq, hv1_v2]
    ring
  have hw_pos : 0 < inner ℝ w w := by
    rw [hw_sq]
    have h1 : 0 < 1 - inner ℝ a.1 c.1 := by linarith
    have h2 : 0 < 1 - inner ℝ b.1 e.1 := by linarith
    positivity
  have hdet_eq : inner ℝ v₁ (sphericalCross v₂ w) = inner ℝ w w := by
    rw [inner_triple_cyclic, inner_triple_cyclic, real_inner_comm]
  have hcol : ∀ s : Danzer17.E3, inner ℝ v₁ s = 0 → inner ℝ v₂ s = 0 →
      inner ℝ w w • s = inner ℝ s w • w := by
    intro s hs1 hs2
    have hcr := cramer_triple_E3 v₁ v₂ w s
    rw [hdet_eq] at hcr
    have hc1' : inner ℝ s (sphericalCross v₂ w) = 0 := by
      rw [sphericalCross_cross_E3, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm v₁ s, hs1, real_inner_comm v₂ s, hs2]
      ring
    have hc2' : inner ℝ s (sphericalCross w v₁) = 0 := by
      rw [sphericalCross_cross_left_E3, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm v₁ s, hs1, real_inner_comm v₂ s, hs2]
      ring
    rw [hc1', hc2', zero_smul, zero_smul, add_zero, zero_add] at hcr
    exact hcr
  have hs1_col := hcol s₁ hv1_s1 hv2_s1
  have hs2_col := hcol s₂ hv1_s2 hv2_s2
  have h_s1s1 : inner ℝ w w * inner ℝ s₁ s₁ = inner ℝ s₁ w ^ 2 := by
    have h := congrArg (fun z => inner ℝ z (inner ℝ w w • s₁)) hs1_col
    simp only [real_inner_smul_left, real_inner_smul_right] at h
    rw [real_inner_comm s₁ w] at h
    exact mul_left_cancel₀ hw_pos.ne' (by linear_combination h)
  have h_s2s2 : inner ℝ w w * inner ℝ s₂ s₂ = inner ℝ s₂ w ^ 2 := by
    have h := congrArg (fun z => inner ℝ z (inner ℝ w w • s₂)) hs2_col
    simp only [real_inner_smul_left, real_inner_smul_right] at h
    rw [real_inner_comm s₂ w] at h
    exact mul_left_cancel₀ hw_pos.ne' (by linear_combination h)
  have h_s1s2 : inner ℝ w w * inner ℝ s₁ s₂ = inner ℝ s₁ w * inner ℝ s₂ w := by
    have h := congrArg (fun z => inner ℝ z (inner ℝ w w • s₂)) hs1_col
    simp only [real_inner_smul_left, real_inner_smul_right] at h
    rw [real_inner_comm s₂ w] at h
    exact mul_left_cancel₀ hw_pos.ne' (by linear_combination h)
  have hgram : inner ℝ s₁ s₁ * inner ℝ s₂ s₂ = inner ℝ s₁ s₂ ^ 2 := by
    have hprod : inner ℝ w w ^ 2 * (inner ℝ s₁ s₁ * inner ℝ s₂ s₂) =
        inner ℝ w w ^ 2 * inner ℝ s₁ s₂ ^ 2 := by
      calc inner ℝ w w ^ 2 * (inner ℝ s₁ s₁ * inner ℝ s₂ s₂)
          = (inner ℝ w w * inner ℝ s₁ s₁) * (inner ℝ w w * inner ℝ s₂ s₂) := by ring
        _ = inner ℝ s₁ w ^ 2 * inner ℝ s₂ w ^ 2 := by rw [h_s1s1, h_s2s2]
        _ = (inner ℝ s₁ w * inner ℝ s₂ w) ^ 2 := by ring
        _ = (inner ℝ w w * inner ℝ s₁ s₂) ^ 2 := by rw [h_s1s2]
        _ = inner ℝ w w ^ 2 * inner ℝ s₁ s₂ ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hw_pos.ne') hprod
  have hs1_val : inner ℝ s₁ s₁ = 2 * (1 + inner ℝ a.1 c.1) := by
    simp only [s₁, inner_add_left, inner_add_right, ha1, hc1, real_inner_comm c.1 a.1]
    ring
  have hs2_val : inner ℝ s₂ s₂ = 2 * (1 + inner ℝ b.1 e.1) := by
    simp only [s₂, inner_add_left, inner_add_right, hb1, he1, real_inner_comm e.1 b.1]
    ring
  have hs12_val : inner ℝ s₁ s₂ = 4 * u := by
    simp only [s₁, s₂, inner_add_left, inner_add_right, hab, hce, hae, hcb]
    ring
  rw [hs1_val, hs2_val, hs12_val] at hgram
  linarith

/-- **M6 Theorem 6 (Track A3(b))**: Universal spherical rhombus interior-angle upper bound
`θ ≤ 2 * arccos (u / (1 + u))`. -/
theorem rhombus_corner_angle_le_two_alpha :
    Trusted_rhombus_corner_angle_le_two_alpha := by
  intro a b c e u hu_lo hu_hi _hconv hab hbc hce hea hac hbe
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have hgram := spherical_rhombus_gram_eq a b c e u hab hbc hce hea
    (hac.trans_lt hu1) (hbe.trans_lt hu1)
  have h1x_le : 1 + inner ℝ a.1 c.1 ≤ 1 + u := by linarith
  have h1y_nn : 0 ≤ 1 + inner ℝ b.1 e.1 := by linarith [neg_one_le_inner b e]
  have h1y_ge : 4 * u ^ 2 / (1 + u) ≤ 1 + inner ℝ b.1 e.1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hcos_ang : Real.cos (sphericalInteriorAngle a b e) =
      (inner ℝ b.1 e.1 - u ^ 2) / (1 - u ^ 2) := by
    rw [cos_sphericalInteriorAngle_eq, hab, real_inner_comm e.1 a.1, hea]
    have h1u : 0 < 1 - u ^ 2 := by nlinarith
    rw [Real.mul_self_sqrt h1u.le]
    ring
  have hc_mem : -1 ≤ u / (1 + u) ∧ u / (1 + u) ≤ 1 := by
    have h0 : 0 ≤ u / (1 + u) := by positivity
    have h1 : u / (1 + u) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    exact ⟨by linarith, h1⟩
  have hcos_2a : Real.cos (2 * Real.arccos (u / (1 + u))) = 2 * (u / (1 + u)) ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos hc_mem.1 hc_mem.2]
  have hcos_ge : Real.cos (2 * Real.arccos (u / (1 + u))) ≤
      Real.cos (sphericalInteriorAngle a b e) := by
    rw [hcos_2a, hcos_ang]
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have h1u : 0 < 1 + u := by linarith
    rw [le_div_iff₀ h1u2]
    have hident : (2 * (u / (1 + u)) ^ 2 - 1) * (1 - u ^ 2) =
        (4 * u ^ 2 / (1 + u) - 1) - u ^ 2 := by
      have hne : 1 + u ≠ 0 := h1u.ne'
      field_simp
      ring
    linarith
  have h2a_nonneg : 0 ≤ 2 * Real.arccos (u / (1 + u)) :=
    mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have h2a_le_pi : 2 * Real.arccos (u / (1 + u)) ≤ Real.pi := by
    have hle : Real.arccos (u / (1 + u)) ≤ Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos (by positivity)
    linarith
  by_contra hgt
  push Not at hgt
  have hlt := Real.strictAntiOn_cos ⟨h2a_nonneg, h2a_le_pi⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩ hgt
  change Real.cos (sphericalInteriorAngle a b e) < Real.cos (2 * Real.arccos (u / (1 + u))) at hlt
  linarith

/-- **M6 Theorem 7 (Track A3(c))**: Pure double-angle lower bound
`cos (2π - 4α(u)) > -1 / 9` for `u ∈ (3/5, 629/1000]`. -/
theorem cos_two_pi_sub_four_alpha_gt_neg_one_ninth :
    Trusted_cos_two_pi_sub_four_alpha_gt_neg_one_ninth := by
  intro u hu_lo hu_hi
  set c : ℝ := u / (1 + u)
  have hc_lo : (3 / 8 : ℝ) < c := by
    dsimp [c]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hc_hi : c < (2 / 5 : ℝ) := by
    dsimp [c]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hcos_eq : Real.cos (2 * Real.pi - 4 * Real.arccos c) = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by
    rw [Real.cos_two_pi_sub, show (4 : ℝ) * Real.arccos c = 2 * (2 * Real.arccos c) by ring,
      Real.cos_two_mul, Real.cos_two_mul, Real.cos_arccos (by linarith) (by linarith)]
  rw [hcos_eq]
  have h2c : 2 * c ^ 2 - 1 < -(17 / 25 : ℝ) := by nlinarith
  nlinarith

/-- Helper: in any active contact map `M`, every corner angle `mapCornerAngle (activeCorePts p) M x`
is at least `arccos (uOpt17 / (1 + uOpt17))`. -/
private lemma activeMap_corner_angle_ge_alpha {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    {M : CombMap (Fin (activeVertices p uOpt17).card) D}
    (hM : M5CommonMapWitness p M) (x : D) :
    Real.arccos (uOpt17 / (1 + uOpt17)) ≤ mapCornerAngle (activeCorePts p) M x := by
  have hu0 : 0 < uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hab : inner ℝ (activeCorePts p (M.src x)).1 (activeCorePts p (M.src (M.inv x))).1 = uOpt17 :=
    (activeMap_dart_ne_endpoints hM x).2
  have hac : inner ℝ (activeCorePts p (M.src x)).1
      (activeCorePts p (M.src (M.inv (M.rot x)))).1 = uOpt17 := by
    have h := (activeMap_dart_ne_endpoints hM (M.rot x)).2
    rwa [M.src_rot] at h
  have hne_end : M.src (M.inv x) ≠ M.src (M.inv (M.rot x)) := by
    intro heq
    have hx_eq : x = M.rot x := activeMap_dart_unique_endpoints hM (M.src_rot x).symm heq
    have hbij := rot_pow_vertexDeg_props M x
    have hdeg3 : 3 ≤ M.vertexDeg (M.src x) := (hM.2.1 (M.src x)).2.1
    have h1 : (M.rot ^ 1) x = (M.rot ^ 0) x := by simpa using hx_eq.symm
    have hfin := hbij.2.1 ⟨1, by omega⟩ ⟨0, by omega⟩ h1
    simp at hfin
  have hbc : inner ℝ (activeCorePts p (M.src (M.inv x))).1
      (activeCorePts p (M.src (M.inv (M.rot x)))).1 ≤ uOpt17 := by
    exact hcode _ _ (fun h => hne_end ((activeCoreEquiv p).injective (Subtype.ext h)))
  have hcos_le := cos_contact_corner_angle_le hu0 hu1 hab hac hbc
  have harc := Real.arccos_le_arccos hcos_le
  unfold mapCornerAngle sphericalInteriorAngle at harc ⊢
  rwa [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at harc

/-- **M6 Theorem 8 (Track A3(d))**: No 4-face (spherical rhombus) of `M` has two adjacent vertices
both of degree 5. -/
theorem no_adjacent_deg5_in_rhombus :
    Trusted_no_adjacent_deg5_in_rhombus := by
  classical
  intro p hp D _ _ M hM d hlen4 ⟨hdeg_u, hdeg_v⟩
  have hu_lo : (3 / 5 : ℝ) < uOpt17 := three_fifths_lt_uOpt17
  have hu_hi : uOpt17 ≤ 629 / 1000 := uOpt17_bounds.2.1.trans uOpt17_bounds.2.2.2
  have hu0 : 0 < uOpt17 := by linarith
  have hu1 : uOpt17 < 1 := by linarith
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hsimple := hM.2.2.2.2.2.2.1
  have hsum_all := activeMap_vertex_angle_sum_eq_two_pi hp M hM
  -- Four consecutive darts around the 4-face
  let d0 : D := d
  let d1 : D := M.facePerm d
  let d2 : D := (M.facePerm ^ 2) d
  let d3 : D := (M.facePerm ^ 3) d
  let a : UnitSphere := activeCorePts p (M.src d0)
  let b : UnitSphere := activeCorePts p (M.src d1)
  let c : UnitSphere := activeCorePts p (M.src d2)
  let e : UnitSphere := activeCorePts p (M.src d3)
  have hd1_src : M.src d1 = M.src (M.inv d0) := src_facePerm_eq_inv' M d0
  have hd2_src : M.src d2 = M.src (M.inv d1) := src_facePerm_eq_inv' M d1
  have hd3_src : M.src d3 = M.src (M.inv d2) := src_facePerm_eq_inv' M d2
  have hd0_src : M.src d0 = M.src (M.inv d3) := by
    have h4 : M.facePerm d3 = d0 := by
      change (M.facePerm ^ 4) d = d
      rw [← hlen4, facePerm_pow_faceLen]
    rw [← h4, src_facePerm_eq_inv']
  have hab : inner ℝ a.1 b.1 = uOpt17 := by
    dsimp [a, b]; rw [hd1_src]; exact (activeMap_dart_ne_endpoints hM d0).2
  have hbc : inner ℝ b.1 c.1 = uOpt17 := by
    dsimp [b, c]; rw [hd2_src]; exact (activeMap_dart_ne_endpoints hM d1).2
  have hce : inner ℝ c.1 e.1 = uOpt17 := by
    dsimp [c, e]; rw [hd3_src]; exact (activeMap_dart_ne_endpoints hM d2).2
  have hea : inner ℝ e.1 a.1 = uOpt17 := by
    dsimp [e, a]; rw [hd0_src]; exact (activeMap_dart_ne_endpoints hM d3).2
  have hd02_ne : M.src d0 ≠ M.src d2 := by
    intro heq
    have hsame : M.facePerm.SameCycle d0 d2 := ⟨(2 : ℤ), rfl⟩
    have hd_eq : d0 = d2 := hsimple d0 d2 hsame heq
    have hfin := facePerm_pow_inj M d (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) hd_eq
    simp at hfin
  have hd13_ne : M.src d1 ≠ M.src d3 := by
    intro heq
    have hsame : M.facePerm.SameCycle d1 d3 := ⟨(2 : ℤ), by change (M.facePerm ^ 2) (M.facePerm d) = (M.facePerm ^ 3) d; rfl⟩
    have hd_eq : d1 = d3 := hsimple d1 d3 hsame heq
    have hfin := facePerm_pow_inj M d (i := ⟨1, by omega⟩) (j := ⟨3, by omega⟩) hd_eq
    simp at hfin
  have hac_le : inner ℝ a.1 c.1 ≤ uOpt17 :=
    hcode _ _ (fun h => hd02_ne ((activeCoreEquiv p).injective (Subtype.ext h)))
  have hbe_le : inner ℝ b.1 e.1 ≤ uOpt17 :=
    hcode _ _ (fun h => hd13_ne ((activeCoreEquiv p).injective (Subtype.ext h)))
  have hgram := spherical_rhombus_gram_eq a b c e uOpt17 hab hbc hce hea
    (hac_le.trans_lt hu1) (hbe_le.trans_lt hu1)
  set α : ℝ := Real.arccos (uOpt17 / (1 + uOpt17))
  -- Upper bound on corner angle at a = M.src d0 (degree 5)
  have hangle_a : sphericalInteriorAngle a b e ≤ 2 * Real.pi - 4 * α := by
    have hcorner_d0 : mapCornerAngle (activeCorePts p) M d0 = sphericalInteriorAngle a b e := by
      unfold mapCornerAngle
      have h3 : M.inv (M.rot d0) = d3 := by
        have h := facePerm_pow_sub_one_eq_inv_rot' M d0
        rw [hlen4] at h
        exact h.symm
      rw [← hd1_src, h3]
    have hsum_v := hsum_all (M.src d0)
    set Sv := Finset.univ.filter fun x : D => M.src x = M.src d0
    have hd0_mem : d0 ∈ Sv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← Finset.add_sum_erase Sv _ hd0_mem] at hsum_v
    have herase_card : (Sv.erase d0).card = 4 := by
      rw [Finset.card_erase_of_mem hd0_mem]
      change M.vertexDeg (M.src d) - 1 = 4
      omega
    have hge4 : 4 * α ≤ ∑ x ∈ Sv.erase d0, mapCornerAngle (activeCorePts p) M x := by
      calc 4 * α = ∑ _x ∈ Sv.erase d0, α := by rw [Finset.sum_const, herase_card, nsmul_eq_mul]; norm_num
        _ ≤ ∑ x ∈ Sv.erase d0, mapCornerAngle (activeCorePts p) M x :=
            Finset.sum_le_sum fun x _ => activeMap_corner_angle_ge_alpha hp hM x
    rw [hcorner_d0] at hsum_v
    linarith
  -- Upper bound on corner angle at b = M.src d1 (degree 5)
  have hangle_b : sphericalInteriorAngle b c a ≤ 2 * Real.pi - 4 * α := by
    have hlen_d1 : faceLen M d1 = 4 := by
      have h := faceLen_eq_of_sameCycle M (⟨(1 : ℤ), rfl⟩ : M.facePerm.SameCycle d d1)
      omega
    have hcorner_d1 : mapCornerAngle (activeCorePts p) M d1 = sphericalInteriorAngle b c a := by
      unfold mapCornerAngle
      have h3 : M.inv (M.rot d1) = d0 := by
        have h := facePerm_pow_sub_one_eq_inv_rot' M d1
        rw [hlen_d1] at h
        have h4 : (M.facePerm ^ 3) d1 = d0 := by
          change (M.facePerm ^ 4) d = d
          rw [← hlen4, facePerm_pow_faceLen]
        rw [← h, h4]
      rw [← hd2_src, h3]
    have hsum_v := hsum_all (M.src d1)
    set Sv := Finset.univ.filter fun x : D => M.src x = M.src d1
    have hd1_mem : d1 ∈ Sv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← Finset.add_sum_erase Sv _ hd1_mem] at hsum_v
    have hdeg_d1 : M.vertexDeg (M.src d1) = 5 := by rw [hd1_src]; exact hdeg_v
    have herase_card : (Sv.erase d1).card = 4 := by
      rw [Finset.card_erase_of_mem hd1_mem]
      change M.vertexDeg (M.src d1) - 1 = 4
      omega
    have hge4 : 4 * α ≤ ∑ x ∈ Sv.erase d1, mapCornerAngle (activeCorePts p) M x := by
      calc 4 * α = ∑ _x ∈ Sv.erase d1, α := by rw [Finset.sum_const, herase_card, nsmul_eq_mul]; norm_num
        _ ≤ ∑ x ∈ Sv.erase d1, mapCornerAngle (activeCorePts p) M x :=
            Finset.sum_le_sum fun x _ => activeMap_corner_angle_ge_alpha hp hM x
    rw [hcorner_d1] at hsum_v
    linarith
  -- Show 2π - 4α ∈ [0, π]
  have hα_gt : Real.pi / 3 < α := by
    have hlt_half : uOpt17 / (1 + uOpt17) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hnn_u : (0 : ℝ) ≤ uOpt17 / (1 + uOpt17) := by positivity
    have harc := Real.arccos_lt_arccos (by linarith) hlt_half (by norm_num)
    rw [show (1 / 2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three],
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
    exact harc
  have hα_lt : α < 2 * Real.pi / 5 := by
    have h38 : (3 / 8 : ℝ) < uOpt17 / (1 + uOpt17) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hcos_lt : Real.cos (2 * Real.pi / 5) < uOpt17 / (1 + uOpt17) :=
      cos_two_pi_div_five_lt_three_eighths.trans h38
    have hle1 : uOpt17 / (1 + uOpt17) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have harc := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt hle1
    rw [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
    exact harc
  have h2pi4a_mem : 2 * Real.pi - 4 * α ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith, by linarith⟩
  have hcos_lb : (-1 / 9 : ℝ) < Real.cos (2 * Real.pi - 4 * α) :=
    cos_two_pi_sub_four_alpha_gt_neg_one_ninth uOpt17 hu_lo hu_hi
  have hcos_a : (-1 / 9 : ℝ) < Real.cos (sphericalInteriorAngle a b e) :=
    hcos_lb.trans_le (Real.antitoneOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ h2pi4a_mem hangle_a)
  have hcos_b : (-1 / 9 : ℝ) < Real.cos (sphericalInteriorAngle b c a) :=
    hcos_lb.trans_le (Real.antitoneOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ h2pi4a_mem hangle_b)
  have h1u2 : 0 < 1 - uOpt17 ^ 2 := by nlinarith
  have hbe_gt : (10 * uOpt17 ^ 2 - 1) / 9 < inner ℝ b.1 e.1 := by
    rw [cos_sphericalInteriorAngle_eq, hab, real_inner_comm e.1 a.1, hea,
      Real.mul_self_sqrt h1u2.le] at hcos_a
    rw [lt_div_iff₀ h1u2] at hcos_a
    linarith
  have hac_gt : (10 * uOpt17 ^ 2 - 1) / 9 < inner ℝ a.1 c.1 := by
    rw [cos_sphericalInteriorAngle_eq, hbc, real_inner_comm a.1 b.1, hab,
      Real.mul_self_sqrt h1u2.le, real_inner_comm a.1 c.1] at hcos_b
    rw [lt_div_iff₀ h1u2] at hcos_b
    linarith
  have h2u_lt : 2 * uOpt17 < 1 + (10 * uOpt17 ^ 2 - 1) / 9 := by nlinarith
  have h1ac_gt : 2 * uOpt17 < 1 + inner ℝ a.1 c.1 := by linarith
  have h1be_gt : 2 * uOpt17 < 1 + inner ℝ b.1 e.1 := by linarith
  have hprod_gt : 4 * uOpt17 ^ 2 < (1 + inner ℝ a.1 c.1) * (1 + inner ℝ b.1 e.1) := by
    nlinarith
  linarith

/-! ## Track A4: General Weight Bound and Forbidden Local Vertex Patterns -/

/-- **M6 Theorem 9 (Track A4(a))**: No vertex `v` whose incident faces are all `3`-gons and `4`-gons
can satisfy `(#incident 3-faces) + 2 * (#incident 4-faces) ≤ 5`. -/
theorem no_tri_quad_only_vertex_of_weight_le_five :
    Trusted_no_tri_quad_only_vertex_of_weight_le_five := by
  classical
  intro p hp D _ _ M hM v h34 hwt
  have hu_lo : (3 / 5 : ℝ) < uOpt17 := three_fifths_lt_uOpt17
  have hu_hi : uOpt17 ≤ 629 / 1000 := uOpt17_bounds.2.1.trans uOpt17_bounds.2.2.2
  have hu0 : 0 < uOpt17 := by linarith
  have hu1 : uOpt17 < 1 := by linarith
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hsimple := hM.2.2.2.2.2.2.1
  have hconv := hM.2.2.2.2.2.2.2.1
  set α : ℝ := Real.arccos (uOpt17 / (1 + uOpt17))
  have hα_nn : 0 ≤ α := Real.arccos_nonneg _
  have htri_ang : ∀ d : D, M.src d = v → faceLen M d = 3 →
      mapCornerAngle (activeCorePts p) M d = α := by
    intro d _ hlen3
    let d1 := M.facePerm d
    let d2 := (M.facePerm ^ 2) d
    have hd1_src : M.src d1 = M.src (M.inv d) := src_facePerm_eq_inv' M d
    have hd2_eq : d2 = M.inv (M.rot d) := by
      have h := facePerm_pow_sub_one_eq_inv_rot' M d
      rw [hlen3] at h
      exact h
    have hd2_src : M.src d2 = M.src (M.inv d1) := src_facePerm_eq_inv' M d1
    have hab : inner ℝ (activeCorePts p (M.src d)).1 (activeCorePts p (M.src (M.inv d))).1 = uOpt17 :=
      (activeMap_dart_ne_endpoints hM d).2
    have hac : inner ℝ (activeCorePts p (M.src d)).1
        (activeCorePts p (M.src (M.inv (M.rot d)))).1 = uOpt17 := by
      have h := (activeMap_dart_ne_endpoints hM (M.rot d)).2
      rwa [M.src_rot] at h
    have hbc : inner ℝ (activeCorePts p (M.src (M.inv d))).1
        (activeCorePts p (M.src (M.inv (M.rot d)))).1 = uOpt17 := by
      rw [← hd1_src, ← hd2_eq, hd2_src]
      exact (activeMap_dart_ne_endpoints hM d1).2
    have hcos : Real.cos (mapCornerAngle (activeCorePts p) M d) = uOpt17 / (1 + uOpt17) := by
      unfold mapCornerAngle
      rw [cos_sphericalInteriorAngle_eq, hab, hac, hbc]
      have h1u2 : 0 < 1 - uOpt17 ^ 2 := by nlinarith
      rw [Real.mul_self_sqrt h1u2.le]
      have hne1 : 1 - uOpt17 ≠ 0 := by linarith
      have hne2 : 1 + uOpt17 ≠ 0 := by linarith
      field_simp
      ring
    have harc := congrArg Real.arccos hcos
    unfold mapCornerAngle sphericalInteriorAngle at harc ⊢
    rwa [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at harc
  have hquad_ang : ∀ d : D, M.src d = v → faceLen M d = 4 →
      mapCornerAngle (activeCorePts p) M d ≤ 2 * α := by
    intro d _ hlen4
    let d1 := M.facePerm d
    let d2 := (M.facePerm ^ 2) d
    let d3 := (M.facePerm ^ 3) d
    let a := activeCorePts p (M.src d)
    let b := activeCorePts p (M.src d1)
    let c := activeCorePts p (M.src d2)
    let e := activeCorePts p (M.src d3)
    have hd1_src : M.src d1 = M.src (M.inv d) := src_facePerm_eq_inv' M d
    have hd2_src : M.src d2 = M.src (M.inv d1) := src_facePerm_eq_inv' M d1
    have hd3_src : M.src d3 = M.src (M.inv d2) := src_facePerm_eq_inv' M d2
    have hd0_src : M.src d = M.src (M.inv d3) := by
      have h4 : M.facePerm d3 = d := by
        change (M.facePerm ^ 4) d = d
        rw [← hlen4, facePerm_pow_faceLen]
      rw [← h4, src_facePerm_eq_inv']
    have hab : inner ℝ a.1 b.1 = uOpt17 := by
      dsimp [a, b]; rw [hd1_src]; exact (activeMap_dart_ne_endpoints hM d).2
    have hbc : inner ℝ b.1 c.1 = uOpt17 := by
      dsimp [b, c]; rw [hd2_src]; exact (activeMap_dart_ne_endpoints hM d1).2
    have hce : inner ℝ c.1 e.1 = uOpt17 := by
      dsimp [c, e]; rw [hd3_src]; exact (activeMap_dart_ne_endpoints hM d2).2
    have hea : inner ℝ e.1 a.1 = uOpt17 := by
      dsimp [e, a]; rw [hd0_src]; exact (activeMap_dart_ne_endpoints hM d3).2
    have hd02_ne : M.src d ≠ M.src d2 := by
      intro heq
      have hd_eq : d = d2 := hsimple d d2 ⟨(2 : ℤ), rfl⟩ heq
      have hfin := facePerm_pow_inj M d (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) hd_eq
      simp at hfin
    have hd13_ne : M.src d1 ≠ M.src d3 := by
      intro heq
      have hd_eq : d1 = d3 := hsimple d1 d3
        ⟨(2 : ℤ), by change (M.facePerm ^ 2) (M.facePerm d) = (M.facePerm ^ 3) d; rfl⟩ heq
      have hfin := facePerm_pow_inj M d (i := ⟨1, by omega⟩) (j := ⟨3, by omega⟩) hd_eq
      simp at hfin
    have hac_le : inner ℝ a.1 c.1 ≤ uOpt17 :=
      hcode _ _ (fun h => hd02_ne ((activeCoreEquiv p).injective (Subtype.ext h)))
    have hbe_le : inner ℝ b.1 e.1 ≤ uOpt17 :=
      hcode _ _ (fun h => hd13_ne ((activeCoreEquiv p).injective (Subtype.ext h)))
    have hconv4 : StrictlyConvexSphPoly ![a, b, c, e] := by
      have hcd := hconv d
      have hpoly_eq : ∀ i : Fin 4,
          (![a, b, c, e] : Fin 4 → UnitSphere) i =
            faceCyclePoly (activeCorePts p) M d ⟨i.1, by omega⟩ := by
        intro i; fin_cases i <;> rfl
      refine ⟨by decide, fun i j hji hjn => ?_⟩
      rw [hpoly_eq i, hpoly_eq j, hpoly_eq (cycNext i)]
      have hnext_eq : (⟨(cycNext i).1, by omega⟩ : Fin (faceLen M d)) =
          cycNext (⟨i.1, by omega⟩ : Fin (faceLen M d)) := by
        ext; simp [cycNext, hlen4]
      rw [hnext_eq]
      exact hcd.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        (fun h => hji (Fin.ext (by simpa using congrArg Fin.val h)))
        (fun h => hjn (Fin.ext (by
          have hv := congrArg Fin.val h
          simp [cycNext, hlen4] at hv ⊢
          exact hv)))
    have hcorner_eq : mapCornerAngle (activeCorePts p) M d = sphericalInteriorAngle a b e := by
      unfold mapCornerAngle
      have h3 : M.inv (M.rot d) = d3 := by
        have h := facePerm_pow_sub_one_eq_inv_rot' M d
        rw [hlen4] at h
        exact h.symm
      rw [← hd1_src, h3]
    rw [hcorner_eq]
    exact rhombus_corner_angle_le_two_alpha a b c e uOpt17 hu_lo hu_hi hconv4
      hab hbc hce hea hac_le hbe_le
  set Sv : Finset D := Finset.univ.filter fun d : D => M.src d = v
  set S3 : Finset D := Finset.univ.filter fun d : D => M.src d = v ∧ faceLen M d = 3
  set S4 : Finset D := Finset.univ.filter fun d : D => M.src d = v ∧ faceLen M d = 4
  have hdisj : Disjoint S3 S4 := by
    rw [Finset.disjoint_filter]
    intro d _ h1 h2; omega
  have hunion : S3 ∪ S4 = Sv := by
    ext d
    simp only [S3, S4, Sv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases h34 d h with h3 | h4
      · exact Or.inl ⟨h, h3⟩
      · exact Or.inr ⟨h, h4⟩
  have hsum_2pi := activeMap_vertex_angle_sum_eq_two_pi hp M hM v
  change ∑ d ∈ Sv, mapCornerAngle (activeCorePts p) M d = 2 * Real.pi at hsum_2pi
  rw [← hunion, Finset.sum_union hdisj] at hsum_2pi
  have hs3 : ∑ d ∈ S3, mapCornerAngle (activeCorePts p) M d = (S3.card : ℝ) * α := by
    have hcongr : ∑ d ∈ S3, mapCornerAngle (activeCorePts p) M d = ∑ _d ∈ S3, α :=
      Finset.sum_congr rfl fun d hd => by
        have h := (Finset.mem_filter.mp hd).2
        exact htri_ang d h.1 h.2
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hs4 : ∑ d ∈ S4, mapCornerAngle (activeCorePts p) M d ≤ (S4.card : ℝ) * (2 * α) := by
    calc ∑ d ∈ S4, mapCornerAngle (activeCorePts p) M d
        ≤ ∑ _d ∈ S4, (2 * α) := Finset.sum_le_sum fun d hd => by
            have h := (Finset.mem_filter.mp hd).2
            exact hquad_ang d h.1 h.2
      _ = (S4.card : ℝ) * (2 * α) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hwt_real : (S3.card : ℝ) + 2 * (S4.card : ℝ) ≤ 5 := by exact_mod_cast hwt
  have h2pi_le : 2 * Real.pi ≤ 5 * α := by nlinarith
  have hα_ge : 2 * Real.pi / 5 ≤ α := by linarith
  have hcos_le : uOpt17 / (1 + uOpt17) ≤ Real.cos (2 * Real.pi / 5) := by
    have h := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hα_ge
    have hnn_u : (0 : ℝ) ≤ uOpt17 / (1 + uOpt17) := by positivity
    rwa [Real.cos_arccos (by linarith) (by rw [div_le_one (by linarith)]; linarith)] at h
  have h38 : (3 / 8 : ℝ) < uOpt17 / (1 + uOpt17) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  linarith [cos_two_pi_div_five_lt_three_eighths]

/-- **M6 Theorem 10 (Track A4(b))**: Explicit exclusion of the four local vertex face-size
multisets `(5; 3,3,3,3,3)`, `(4; 3,3,3,3)`, `(4; 3,3,3,4)`, and `(3; 3,4,4)`. -/
theorem forbidden_local_patterns_A4 :
    Trusted_forbidden_local_patterns_A4 := by
  classical
  intro p hp D _ _ M hM
  have hgen := no_tri_quad_only_vertex_of_weight_le_five hp M hM
  have helper : ∀ v : Fin (activeVertices p uOpt17).card,
      incidentFaceCountOfLen M v 3 + incidentFaceCountOfLen M v 4 = M.vertexDeg v →
      incidentFaceCountOfLen M v 3 + 2 * incidentFaceCountOfLen M v 4 ≤ 5 →
      False := by
    intro v hsum hwt
    apply hgen v _ hwt
    intro d hd_src
    set Sv : Finset D := Finset.univ.filter fun x : D => M.src x = v
    set S3 : Finset D := Finset.univ.filter fun x : D => M.src x = v ∧ faceLen M x = 3
    set S4 : Finset D := Finset.univ.filter fun x : D => M.src x = v ∧ faceLen M x = 4
    have hdisj : Disjoint S3 S4 := by rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hsub : S3 ∪ S4 ⊆ Sv := by
      intro x hx
      simp only [S3, S4, Sv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have heq : S3 ∪ S4 = Sv := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_union_of_disjoint hdisj]
      exact hsum.ge
    have hd_in : d ∈ S3 ∪ S4 := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_src⟩
    rcases Finset.mem_union.mp hd_in with h3 | h4
    · exact Or.inl (Finset.mem_filter.mp h3).2.2
    · exact Or.inr (Finset.mem_filter.mp h4).2.2
  have hle_deg : ∀ v : Fin (activeVertices p uOpt17).card,
      incidentFaceCountOfLen M v 3 + incidentFaceCountOfLen M v 4 ≤ M.vertexDeg v := by
    intro v
    set Sv : Finset D := Finset.univ.filter fun x : D => M.src x = v
    set S3 : Finset D := Finset.univ.filter fun x : D => M.src x = v ∧ faceLen M x = 3
    set S4 : Finset D := Finset.univ.filter fun x : D => M.src x = v ∧ faceLen M x = 4
    have hdisj : Disjoint S3 S4 := by rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
    have hsub : S3 ∪ S4 ⊆ Sv := by
      intro x hx
      simp only [S3, S4, Sv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj] at hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hdeg h3
    have h4 : incidentFaceCountOfLen M v 4 = 0 := by have := hle_deg v; omega
    exact helper v (by omega) (by omega)
  · intro v hdeg h3
    have h4 : incidentFaceCountOfLen M v 4 = 0 := by have := hle_deg v; omega
    exact helper v (by omega) (by omega)
  · intro v hdeg h3 h4
    exact helper v (by omega) (by omega)
  · intro v hdeg h3 h4
    exact helper v (by omega) (by omega)

end

end TammesContactGraphs.GlobalOpt
