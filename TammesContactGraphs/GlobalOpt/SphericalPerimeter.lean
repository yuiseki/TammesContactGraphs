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

end

end TammesContactGraphs.GlobalOpt
