import TammesContactGraphs.GlobalOpt.ContactGeom

/-!
# Spherical Convex Polygon Gluing (M5 Unit B-1)

Provides purely algebraic gluing theorems for strictly convex spherical polygons
(`StrictlyConvexSphPoly`) sharing an oppositely oriented edge `(a, b)` whose merged corners
remain strictly convex (`< π`):

1. **Checkpoint B-1a (Endpoint Support)**:
   `glue_endpoint_support_pos`, `glue_endpoint_support_pos_left`,
   `glue_shared_edge_last_support_pos`, `glue_shared_edge_first_support_pos`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## Checkpoint B-1a: Endpoint Support -/

/-- Endpoint support transfer via `cramer_triple_E3 b a c y`: if `b · (a × c) > 0`, `y` lies on
the closed positive side of `a × c` and the strict positive side of `b × a`, and `w` vanishes on
`a` while strictly positive on `b` and `c`, then `y · w > 0`. -/
lemma glue_endpoint_support_pos {a b c y w : Danzer17.E3}
    (hdet : 0 < inner ℝ b (sphericalCross a c))
    (hy_ac : 0 ≤ inner ℝ y (sphericalCross a c))
    (hy_ba : 0 < inner ℝ y (sphericalCross b a))
    (ha_w : inner ℝ a w = 0)
    (hb_w : 0 < inner ℝ b w)
    (hc_w : 0 < inner ℝ c w) :
    0 < inner ℝ y w := by
  have hcr := congrArg (fun v => inner ℝ v w) (cramer_triple_E3 b a c y)
  simp only [inner_add_left, real_inner_smul_left, ha_w, mul_zero, add_zero] at hcr
  nlinarith

/-- Symmetric variant of `glue_endpoint_support_pos` where `y · (a × c) > 0` and
`y · (b × a) ≥ 0`. -/
lemma glue_endpoint_support_pos_left {a b c y w : Danzer17.E3}
    (hdet : 0 < inner ℝ b (sphericalCross a c))
    (hy_ac : 0 < inner ℝ y (sphericalCross a c))
    (hy_ba : 0 ≤ inner ℝ y (sphericalCross b a))
    (ha_w : inner ℝ a w = 0)
    (hb_w : 0 < inner ℝ b w)
    (hc_w : 0 < inner ℝ c w) :
    0 < inner ℝ y w := by
  have hcr := congrArg (fun v => inner ℝ v w) (cramer_triple_E3 b a c y)
  simp only [inner_add_left, real_inner_smul_left, ha_w, mul_zero, add_zero] at hcr
  nlinarith

/-- For two strictly convex spherical polygons `v₁, v₂` sharing the oppositely oriented edge
`v₁ 0 = v₂ 1` (`a`) and `v₁ 1 = v₂ 0` (`b`), if the merged corner at `a` is strictly convex
(`0 < ⟪v₂ 2, v₁ (L₁ - 1) × v₁ 0⟫`), then every non-shared vertex `v₂ j` (`2 ≤ j`) lies strictly
on the inward side of the last edge `v₁ (L₁ - 1) → v₁ 0` of `v₁`. -/
lemma glue_shared_edge_last_support_pos {L₁ L₂ : ℕ}
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hv₁ : StrictlyConvexSphPoly v₁) (hv₂ : StrictlyConvexSphPoly v₂)
    (hshared0 : v₁ ⟨0, by have := hv₁.1; omega⟩ = v₂ ⟨1, by have := hv₂.1; omega⟩)
    (hshared1 : v₁ ⟨1, by have := hv₁.1; omega⟩ = v₂ ⟨0, by have := hv₂.1; omega⟩)
    (hcorner_a : 0 < inner ℝ (v₂ ⟨2, by have := hv₂.1; omega⟩).1
      (sphericalCross (v₁ ⟨L₁ - 1, by have := hv₁.1; omega⟩).1
        (v₁ ⟨0, by have := hv₁.1; omega⟩).1))
    {j : Fin L₂} (hj : 2 ≤ j.1) :
    0 < inner ℝ (v₂ j).1
      (sphericalCross (v₁ ⟨L₁ - 1, by have := hv₁.1; omega⟩).1
        (v₁ ⟨0, by have := hv₁.1; omega⟩).1) := by
  have hL1 : 3 ≤ L₁ := hv₁.1
  have hL2 : 3 ≤ L₂ := hv₂.1
  have hnext2_0 : cycNext (⟨0, by omega⟩ : Fin L₂) = ⟨1, by omega⟩ := by
    ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < L₂)]
  have hnext2_1 : cycNext (⟨1, by omega⟩ : Fin L₂) = ⟨2, by omega⟩ := by
    ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 2 < L₂)]
  have hnext1_last : cycNext (⟨L₁ - 1, by omega⟩ : Fin L₁) = ⟨0, by omega⟩ := by
    ext; simp [cycNext, show L₁ - 1 + 1 = L₁ by omega]
  have hdet : 0 < inner ℝ (v₂ ⟨0, by omega⟩).1
      (sphericalCross (v₂ ⟨1, by omega⟩).1 (v₂ ⟨2, by omega⟩).1) := by
    have h := hv₂.2 ⟨1, by omega⟩ ⟨0, by omega⟩ (by intro heq; simp [Fin.ext_iff] at heq)
      (by rw [hnext2_1]; intro heq; simp [Fin.ext_iff] at heq)
    rwa [hnext2_1] at h
  have hy_ac : 0 ≤ inner ℝ (v₂ j).1
      (sphericalCross (v₂ ⟨1, by omega⟩).1 (v₂ ⟨2, by omega⟩).1) := by
    by_cases hj2 : j.1 = 2
    · have hjeq : j = ⟨2, by omega⟩ := Fin.ext hj2
      rw [hjeq, inner_right_cross_zero]
    · have h := hv₂.2 ⟨1, by omega⟩ j
        (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        (by rw [hnext2_1]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hnext2_1] at h
      exact h.le
  have hy_ba : 0 < inner ℝ (v₂ j).1
      (sphericalCross (v₂ ⟨0, by omega⟩).1 (v₂ ⟨1, by omega⟩).1) := by
    have h := hv₂.2 ⟨0, by omega⟩ j
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (by rw [hnext2_0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
    rwa [hnext2_0] at h
  have ha_w : inner ℝ (v₂ ⟨1, by omega⟩).1
      (sphericalCross (v₁ ⟨L₁ - 1, by omega⟩).1 (v₁ ⟨0, by omega⟩).1) = 0 := by
    rw [← hshared0]
    exact inner_right_cross_zero _ _
  have hb_w : 0 < inner ℝ (v₂ ⟨0, by omega⟩).1
      (sphericalCross (v₁ ⟨L₁ - 1, by omega⟩).1 (v₁ ⟨0, by omega⟩).1) := by
    rw [← hshared1]
    have h := hv₁.2 ⟨L₁ - 1, by omega⟩ ⟨1, by omega⟩
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (by rw [hnext1_last]; intro heq; simp [Fin.ext_iff] at heq)
    rwa [hnext1_last] at h
  exact glue_endpoint_support_pos hdet hy_ac hy_ba ha_w hb_w hcorner_a

/-- For two strictly convex spherical polygons `v₁, v₂` sharing the oppositely oriented edge
`v₁ 0 = v₂ 1` (`a`) and `v₁ 1 = v₂ 0` (`b`), if the merged corner at `b` is strictly convex
(`0 < ⟪v₁ 2, v₂ (L₂ - 1) × v₂ 0⟫`), then every non-shared vertex `v₂ j` (`2 ≤ j`) lies strictly
on the inward side of the first non-shared edge `v₁ 1 → v₁ 2` of `v₁`. -/
lemma glue_shared_edge_first_support_pos {L₁ L₂ : ℕ}
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hv₁ : StrictlyConvexSphPoly v₁) (hv₂ : StrictlyConvexSphPoly v₂)
    (hshared0 : v₁ ⟨0, by have := hv₁.1; omega⟩ = v₂ ⟨1, by have := hv₂.1; omega⟩)
    (hshared1 : v₁ ⟨1, by have := hv₁.1; omega⟩ = v₂ ⟨0, by have := hv₂.1; omega⟩)
    (hcorner_b : 0 < inner ℝ (v₁ ⟨2, by have := hv₁.1; omega⟩).1
      (sphericalCross (v₂ ⟨L₂ - 1, by have := hv₂.1; omega⟩).1
        (v₂ ⟨0, by have := hv₂.1; omega⟩).1))
    {j : Fin L₂} (hj : 2 ≤ j.1) :
    0 < inner ℝ (v₂ j).1
      (sphericalCross (v₁ ⟨1, by have := hv₁.1; omega⟩).1
        (v₁ ⟨2, by have := hv₁.1; omega⟩).1) := by
  have hL1 : 3 ≤ L₁ := hv₁.1
  have hL2 : 3 ≤ L₂ := hv₂.1
  have hnext2_0 : cycNext (⟨0, by omega⟩ : Fin L₂) = ⟨1, by omega⟩ := by
    ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < L₂)]
  have hnext2_last : cycNext (⟨L₂ - 1, by omega⟩ : Fin L₂) = ⟨0, by omega⟩ := by
    ext; simp [cycNext, show L₂ - 1 + 1 = L₂ by omega]
  have hnext1_1 : cycNext (⟨1, by omega⟩ : Fin L₁) = ⟨2, by omega⟩ := by
    ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 2 < L₁)]
  have hdet : 0 < inner ℝ (v₂ ⟨L₂ - 1, by omega⟩).1
      (sphericalCross (v₂ ⟨0, by omega⟩).1 (v₂ ⟨1, by omega⟩).1) := by
    have h := hv₂.2 ⟨0, by omega⟩ ⟨L₂ - 1, by omega⟩
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (by rw [hnext2_0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
    rwa [hnext2_0] at h
  have hy_ac : 0 < inner ℝ (v₂ j).1
      (sphericalCross (v₂ ⟨0, by omega⟩).1 (v₂ ⟨1, by omega⟩).1) := by
    have h := hv₂.2 ⟨0, by omega⟩ j
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (by rw [hnext2_0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
    rwa [hnext2_0] at h
  have hy_ba : 0 ≤ inner ℝ (v₂ j).1
      (sphericalCross (v₂ ⟨L₂ - 1, by omega⟩).1 (v₂ ⟨0, by omega⟩).1) := by
    by_cases hjlast : j.1 = L₂ - 1
    · have hjeq : j = ⟨L₂ - 1, by omega⟩ := Fin.ext hjlast
      rw [hjeq, inner_left_cross_zero]
    · have h := hv₂.2 ⟨L₂ - 1, by omega⟩ j
        (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        (by rw [hnext2_last]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hnext2_last] at h
      exact h.le
  have ha_w : inner ℝ (v₂ ⟨0, by omega⟩).1
      (sphericalCross (v₁ ⟨1, by omega⟩).1 (v₁ ⟨2, by omega⟩).1) = 0 := by
    rw [← hshared1]
    exact inner_left_cross_zero _ _
  have hb_w : 0 < inner ℝ (v₂ ⟨L₂ - 1, by omega⟩).1
      (sphericalCross (v₁ ⟨1, by omega⟩).1 (v₁ ⟨2, by omega⟩).1) := by
    rw [hshared1, ← inner_triple_cyclic]
    exact hcorner_b
  have hc_w : 0 < inner ℝ (v₂ ⟨1, by omega⟩).1
      (sphericalCross (v₁ ⟨1, by omega⟩).1 (v₁ ⟨2, by omega⟩).1) := by
    rw [← hshared0]
    have h := hv₁.2 ⟨1, by omega⟩ ⟨0, by omega⟩ (by intro heq; simp [Fin.ext_iff] at heq)
      (by rw [hnext1_1]; intro heq; simp [Fin.ext_iff] at heq)
    rwa [hnext1_1] at h
  exact glue_endpoint_support_pos_left hdet hy_ac hy_ba ha_w hb_w hc_w

end

end TammesContactGraphs.GlobalOpt
