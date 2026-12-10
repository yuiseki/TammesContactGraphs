import TammesContactGraphs.GlobalOpt.ContactGeom
import TammesContactGraphs.GlobalOpt.Normalization
import TammesContactGraphs.GlobalOpt.CombinatorialMap
import TammesContactGraphs.GlobalOpt.ConvexHullTriangulation

/-!
# Spherical Convex Polygon Gluing (M5 Unit B-1)

Provides purely algebraic gluing theorems for strictly convex spherical polygons
(`StrictlyConvexSphPoly`) sharing an oppositely oriented edge `(a, b)` whose merged corners
remain strictly convex (`< π`):

1. **Checkpoint B-1a (Endpoint Support)**:
   `glue_endpoint_support_pos`, `glue_endpoint_support_pos_left`,
   `glue_shared_edge_last_support_pos`, `glue_shared_edge_first_support_pos`.
2. **Checkpoint B-1b (Positive Crossing Cone)**:
   `glue_crossing_vec_span`, `glue_crossing_cone_pos`, `glue_shared_edge_crossing_cone_pos`.
3. **Checkpoint B-1c (Global Strict Convexity)**:
   `gluePolyVertices`, `glue_edge_v1_pos_v2`, `glue_strictlyConvexSphPoly`.
4. **Checkpoint B-1d (Closed Region Equality)**:
   `closedSphericalPolygon`, `glue_sphericalPolygon_closedSet_eq_union`.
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

/-! ## Checkpoint B-1b: Positive Crossing Cone -/

/-- For any non-collinear `a, b` (`n = a × b ≠ 0`) and any `x, y`, the crossing vector
`z = (-⟪n, y⟫) • x + ⟪n, x⟫ • y` is orthogonal to `n` and therefore lies in `span {a, b}`. -/
lemma glue_crossing_vec_span {a b x y : Danzer17.E3}
    (hn : sphericalCross a b ≠ 0) :
    let n := sphericalCross a b
    let z := (-inner ℝ n y) • x + inner ℝ n x • y
    ∃ α β : ℝ, z = α • a + β • b := by
  intro n z
  have hdet : inner ℝ a (sphericalCross b n) = ‖n‖ ^ 2 := by
    rw [inner_triple_cyclic, inner_triple_cyclic, real_inner_self_eq_norm_sq]
  have hzn : inner ℝ z n = 0 := by
    dsimp only [z]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm n x, real_inner_comm n y]
    ring
  have hcr := cramer_triple_E3 a b n z
  rw [hdet, show inner ℝ z (sphericalCross a b) = 0 from hzn, zero_smul, add_zero] at hcr
  have hn2_ne : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  refine ⟨inner ℝ z (sphericalCross b n) / ‖n‖ ^ 2,
    inner ℝ z (sphericalCross n a) / ‖n‖ ^ 2, ?_⟩
  calc
    z = (‖n‖ ^ 2)⁻¹ • (‖n‖ ^ 2 • z) := (inv_smul_smul₀ hn2_ne z).symm
    _ = (‖n‖ ^ 2)⁻¹ • (inner ℝ z (sphericalCross b n) • a +
          inner ℝ z (sphericalCross n a) • b) := by rw [hcr]
    _ = (inner ℝ z (sphericalCross b n) / ‖n‖ ^ 2) • a +
        (inner ℝ z (sphericalCross n a) / ‖n‖ ^ 2) • b := by
        rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

/-- Positive crossing cone criterion: if `x` and `y` lie strictly on opposite sides of `n = a × b`
and two supporting normals `w_a` (vanishing on `a`, positive on `b`) and `w_b` (vanishing on `b`,
positive on `a`) are nonnegative on `x` and strictly positive on `y`, then the crossing vector
`z = (-⟪n, y⟫) • x + ⟪n, x⟫ • y` is a strictly positive linear combination of `a` and `b`. -/
lemma glue_crossing_cone_pos {a b x y w_a w_b : Danzer17.E3}
    (hn : sphericalCross a b ≠ 0)
    (hx_pos : 0 < inner ℝ (sphericalCross a b) x)
    (hy_neg : inner ℝ (sphericalCross a b) y < 0)
    (ha_wa : inner ℝ a w_a = 0) (hb_wa : 0 < inner ℝ b w_a)
    (hx_wa : 0 ≤ inner ℝ x w_a) (hy_wa : 0 < inner ℝ y w_a)
    (hb_wb : inner ℝ b w_b = 0) (ha_wb : 0 < inner ℝ a w_b)
    (hx_wb : 0 ≤ inner ℝ x w_b) (hy_wb : 0 < inner ℝ y w_b) :
    let n := sphericalCross a b
    let z := (-inner ℝ n y) • x + inner ℝ n x • y
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ z = α • a + β • b := by
  intro n z
  obtain ⟨α, β, hz⟩ := glue_crossing_vec_span (a := a) (b := b) (x := x) (y := y) hn
  change z = α • a + β • b at hz
  have hwa : inner ℝ z w_a = β * inner ℝ b w_a := by
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left, ha_wa, mul_zero, zero_add]
  have hwa_pos : 0 < inner ℝ z w_a := by
    dsimp only [z]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  have hβ_pos : 0 < β := by nlinarith
  have hwb : inner ℝ z w_b = α * inner ℝ a w_b := by
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left, hb_wb, mul_zero, add_zero]
  have hwb_pos : 0 < inner ℝ z w_b := by
    dsimp only [z]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  have hα_pos : 0 < α := by nlinarith
  exact ⟨α, β, hα_pos, hβ_pos, hz⟩

/-- For any two non-shared vertices `v₁ i` (`2 ≤ i`) and `v₂ j` (`2 ≤ j`) of two strictly convex
spherical polygons sharing the oppositely oriented edge `(a, b)` with strictly convex merged
corners at `a` and `b`, the crossing vector `z = (-⟪a × b, v₂ j⟫) • v₁ i + ⟪a × b, v₁ i⟫ • v₂ j`
is a strictly positive linear combination of `a` and `b`. -/
lemma glue_shared_edge_crossing_cone_pos {L₁ L₂ : ℕ}
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hv₁ : StrictlyConvexSphPoly v₁) (hv₂ : StrictlyConvexSphPoly v₂)
    (hshared0 : v₁ ⟨0, by have := hv₁.1; omega⟩ = v₂ ⟨1, by have := hv₂.1; omega⟩)
    (hshared1 : v₁ ⟨1, by have := hv₁.1; omega⟩ = v₂ ⟨0, by have := hv₂.1; omega⟩)
    (hcorner_a : 0 < inner ℝ (v₂ ⟨2, by have := hv₂.1; omega⟩).1
      (sphericalCross (v₁ ⟨L₁ - 1, by have := hv₁.1; omega⟩).1
        (v₁ ⟨0, by have := hv₁.1; omega⟩).1))
    (hcorner_b : 0 < inner ℝ (v₁ ⟨2, by have := hv₁.1; omega⟩).1
      (sphericalCross (v₂ ⟨L₂ - 1, by have := hv₂.1; omega⟩).1
        (v₂ ⟨0, by have := hv₂.1; omega⟩).1))
    {i : Fin L₁} (hi : 2 ≤ i.1) {j : Fin L₂} (hj : 2 ≤ j.1) :
    let a := (v₁ ⟨0, by have := hv₁.1; omega⟩).1
    let b := (v₁ ⟨1, by have := hv₁.1; omega⟩).1
    let n := sphericalCross a b
    let z := (-inner ℝ n (v₂ j).1) • (v₁ i).1 + inner ℝ n (v₁ i).1 • (v₂ j).1
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ z = α • a + β • b := by
  have hL1 : 3 ≤ L₁ := hv₁.1
  have hL2 : 3 ≤ L₂ := hv₂.1
  have hnext1_0 : cycNext (⟨0, by omega⟩ : Fin L₁) = ⟨1, by omega⟩ := by
    ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < L₁)]
  have hnext1_1 : cycNext (⟨1, by omega⟩ : Fin L₁) = ⟨2, by omega⟩ := by
    ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 2 < L₁)]
  have hnext1_last : cycNext (⟨L₁ - 1, by omega⟩ : Fin L₁) = ⟨0, by omega⟩ := by
    ext; simp [cycNext, show L₁ - 1 + 1 = L₁ by omega]
  have hnext2_0 : cycNext (⟨0, by omega⟩ : Fin L₂) = ⟨1, by omega⟩ := by
    ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < L₂)]
  let a := (v₁ ⟨0, by omega⟩).1
  let b := (v₁ ⟨1, by omega⟩).1
  let w_a := sphericalCross (v₁ ⟨L₁ - 1, by omega⟩).1 a
  let w_b := sphericalCross b (v₁ ⟨2, by omega⟩).1
  have hx_pos : 0 < inner ℝ (sphericalCross a b) (v₁ i).1 := by
    rw [real_inner_comm]
    have h := hv₁.2 ⟨0, by omega⟩ i
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (by rw [hnext1_0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
    rwa [hnext1_0] at h
  have hn : sphericalCross a b ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at hx_pos
    exact lt_irrefl 0 hx_pos
  have hy_neg : inner ℝ (sphericalCross a b) (v₂ j).1 < 0 := by
    rw [real_inner_comm]
    have h2 := hv₂.2 ⟨0, by omega⟩ j
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (by rw [hnext2_0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
    rw [hnext2_0] at h2
    have hab : sphericalCross a b = -sphericalCross (v₂ ⟨0, by omega⟩).1 (v₂ ⟨1, by omega⟩).1 := by
      dsimp only [a, b]
      rw [hshared0, hshared1, sphericalCross_anticomm_E3]
    rw [hab, inner_neg_right]
    linarith
  have ha_wa : inner ℝ a w_a = 0 := inner_right_cross_zero _ _
  have hb_wa : 0 < inner ℝ b w_a := by
    have h := hv₁.2 ⟨L₁ - 1, by omega⟩ ⟨1, by omega⟩
      (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      (by rw [hnext1_last]; intro heq; simp [Fin.ext_iff] at heq)
    rwa [hnext1_last] at h
  have hx_wa : 0 ≤ inner ℝ (v₁ i).1 w_a := by
    by_cases hil : i.1 = L₁ - 1
    · have hieq : i = ⟨L₁ - 1, by omega⟩ := Fin.ext hil
      rw [hieq]
      exact (inner_left_cross_zero _ _).ge
    · have h := hv₁.2 ⟨L₁ - 1, by omega⟩ i
        (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        (by rw [hnext1_last]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hnext1_last] at h
      exact h.le
  have hy_wa : 0 < inner ℝ (v₂ j).1 w_a :=
    glue_shared_edge_last_support_pos hv₁ hv₂ hshared0 hshared1 hcorner_a hj
  have hb_wb : inner ℝ b w_b = 0 := inner_left_cross_zero _ _
  have ha_wb : 0 < inner ℝ a w_b := by
    have h := hv₁.2 ⟨1, by omega⟩ ⟨0, by omega⟩ (by intro heq; simp [Fin.ext_iff] at heq)
      (by rw [hnext1_1]; intro heq; simp [Fin.ext_iff] at heq)
    rwa [hnext1_1] at h
  have hx_wb : 0 ≤ inner ℝ (v₁ i).1 w_b := by
    by_cases hi2 : i.1 = 2
    · have hieq : i = ⟨2, by omega⟩ := Fin.ext hi2
      rw [hieq]
      exact (inner_right_cross_zero _ _).ge
    · have h := hv₁.2 ⟨1, by omega⟩ i
        (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        (by rw [hnext1_1]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hnext1_1] at h
      exact h.le
  have hy_wb : 0 < inner ℝ (v₂ j).1 w_b :=
    glue_shared_edge_first_support_pos hv₁ hv₂ hshared0 hshared1 hcorner_b hj
  exact glue_crossing_cone_pos hn hx_pos hy_neg ha_wa hb_wa hx_wa hy_wa hb_wb ha_wb hx_wb hy_wb

/-! ## Checkpoint B-1c: Global Strict Convexity -/

/-- Merged cyclic boundary of two spherical polygons `v₁` (`L₁ ≥ 3`) and `v₂` (`L₂ ≥ 3`)
sharing the oppositely oriented edge `v₁ 0 = v₂ 1` (`a`) and `v₁ 1 = v₂ 0` (`b`), omitting the
shared edge: `[v₁ 1, v₁ 2, …, v₁ (L₁ - 1), v₂ 1, v₂ 2, …, v₂ (L₂ - 1)]`. -/
def gluePolyVertices {L₁ L₂ : ℕ} (hL1 : 3 ≤ L₁) (hL2 : 3 ≤ L₂)
    (v₁ : Fin L₁ → UnitSphere) (v₂ : Fin L₂ → UnitSphere) :
    Fin (L₁ + L₂ - 2) → UnitSphere :=
  fun k =>
    if h : k.1 < L₁ - 1 then
      v₁ ⟨k.1 + 1, by omega⟩
    else
      v₂ ⟨k.1 - (L₁ - 1) + 1, by omega⟩

/-- Every edge `k → cycNext k` in the first half (`k.1 < L₁ - 1`) of `gluePolyVertices` coincides
with the non-shared edge `⟨k.1 + 1, _⟩ → cycNext ⟨k.1 + 1, _⟩` of `v₁`. -/
lemma gluePolyVertices_edge_left {L₁ L₂ : ℕ} (hL1 : 3 ≤ L₁) (hL2 : 3 ≤ L₂)
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hshared0 : v₁ ⟨0, by omega⟩ = v₂ ⟨1, by omega⟩)
    {k : Fin (L₁ + L₂ - 2)} (hk : k.1 < L₁ - 1) :
    gluePolyVertices hL1 hL2 v₁ v₂ k = v₁ ⟨k.1 + 1, by omega⟩ ∧
    gluePolyVertices hL1 hL2 v₁ v₂ (cycNext k) = v₁ (cycNext ⟨k.1 + 1, by omega⟩) := by
  refine ⟨by simp [gluePolyVertices, hk], ?_⟩
  have hnextk : (cycNext k).1 = k.1 + 1 := by
    simp [cycNext, Nat.mod_eq_of_lt (by omega : k.1 + 1 < L₁ + L₂ - 2)]
  by_cases hk2 : k.1 + 1 < L₁ - 1
  · have hlt : (cycNext k).1 < L₁ - 1 := by omega
    have hnext1 : cycNext (⟨k.1 + 1, by omega⟩ : Fin L₁) = ⟨k.1 + 2, by omega⟩ := by
      ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : k.1 + 2 < L₁)]
    rw [gluePolyVertices, dite_eq_left hlt, hnext1]
    congr 1; ext; dsimp; omega
  · have hge : ¬ (cycNext k).1 < L₁ - 1 := by omega
    have hnext1 : cycNext (⟨k.1 + 1, by omega⟩ : Fin L₁) = ⟨0, by omega⟩ := by
      ext; simp [cycNext, show k.1 + 1 + 1 = L₁ by omega]
    rw [gluePolyVertices, dite_eq_right hge, hnext1, hshared0]
    congr 1; ext; dsimp; omega

/-- Every edge `k → cycNext k` in the second half (`L₁ - 1 ≤ k.1`) of `gluePolyVertices` coincides
with the non-shared edge `⟨k.1 - (L₁ - 1) + 1, _⟩ → cycNext ⟨k.1 - (L₁ - 1) + 1, _⟩` of `v₂`. -/
lemma gluePolyVertices_edge_right {L₁ L₂ : ℕ} (hL1 : 3 ≤ L₁) (hL2 : 3 ≤ L₂)
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hshared1 : v₁ ⟨1, by omega⟩ = v₂ ⟨0, by omega⟩)
    {k : Fin (L₁ + L₂ - 2)} (hk : ¬ k.1 < L₁ - 1) :
    gluePolyVertices hL1 hL2 v₁ v₂ k = v₂ ⟨k.1 - (L₁ - 1) + 1, by omega⟩ ∧
    gluePolyVertices hL1 hL2 v₁ v₂ (cycNext k) =
      v₂ (cycNext ⟨k.1 - (L₁ - 1) + 1, by omega⟩) := by
  refine ⟨by simp [gluePolyVertices, hk], ?_⟩
  by_cases hklast : k.1 + 1 < L₁ + L₂ - 2
  · have hnextk : (cycNext k).1 = k.1 + 1 := by
      simp [cycNext, Nat.mod_eq_of_lt hklast]
    have hge : ¬ (cycNext k).1 < L₁ - 1 := by omega
    have hnext2 : cycNext (⟨k.1 - (L₁ - 1) + 1, by omega⟩ : Fin L₂) =
        ⟨k.1 - (L₁ - 1) + 2, by omega⟩ := by
      ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : k.1 - (L₁ - 1) + 2 < L₂)]
    rw [gluePolyVertices, dite_eq_right hge, hnext2]
    congr 1; ext; dsimp; omega
  · have hnextk : (cycNext k).1 = 0 := by
      simp [cycNext, show k.1 + 1 = L₁ + L₂ - 2 by omega]
    have hlt : (cycNext k).1 < L₁ - 1 := by omega
    have hnext2 : cycNext (⟨k.1 - (L₁ - 1) + 1, by omega⟩ : Fin L₂) = ⟨0, by omega⟩ := by
      ext; simp [cycNext, show k.1 - (L₁ - 1) + 1 + 1 = L₂ by omega]
    rw [gluePolyVertices, dite_eq_left hlt, hnext2, ← hshared1]
    congr 1; ext; dsimp; omega

/-- Every non-shared edge `v₁ i → v₁ (cycNext i)` (`1 ≤ i`) of `v₁` has strictly positive inward
normal inner product with every non-shared vertex `v₂ j` (`2 ≤ j`) of `v₂`. -/
lemma glue_edge_v1_pos_v2 {L₁ L₂ : ℕ}
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hv₁ : StrictlyConvexSphPoly v₁) (hv₂ : StrictlyConvexSphPoly v₂)
    (hshared0 : v₁ ⟨0, by have := hv₁.1; omega⟩ = v₂ ⟨1, by have := hv₂.1; omega⟩)
    (hshared1 : v₁ ⟨1, by have := hv₁.1; omega⟩ = v₂ ⟨0, by have := hv₂.1; omega⟩)
    (hcorner_a : 0 < inner ℝ (v₂ ⟨2, by have := hv₂.1; omega⟩).1
      (sphericalCross (v₁ ⟨L₁ - 1, by have := hv₁.1; omega⟩).1
        (v₁ ⟨0, by have := hv₁.1; omega⟩).1))
    (hcorner_b : 0 < inner ℝ (v₁ ⟨2, by have := hv₁.1; omega⟩).1
      (sphericalCross (v₂ ⟨L₂ - 1, by have := hv₂.1; omega⟩).1
        (v₂ ⟨0, by have := hv₂.1; omega⟩).1))
    {i : Fin L₁} (hi : 1 ≤ i.1) {j : Fin L₂} (hj : 2 ≤ j.1) :
    0 < inner ℝ (v₂ j).1 (sphericalCross (v₁ i).1 (v₁ (cycNext i)).1) := by
  have hL1 : 3 ≤ L₁ := hv₁.1
  by_cases hi1 : i.1 = 1
  · have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
    have hnext1 : cycNext (⟨1, by omega⟩ : Fin L₁) = ⟨2, by omega⟩ := by
      ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 2 < L₁)]
    rw [hieq, hnext1]
    exact glue_shared_edge_first_support_pos hv₁ hv₂ hshared0 hshared1 hcorner_b hj
  · by_cases hilast : i.1 = L₁ - 1
    · have hieq : i = ⟨L₁ - 1, by omega⟩ := Fin.ext hilast
      have hnextlast : cycNext (⟨L₁ - 1, by omega⟩ : Fin L₁) = ⟨0, by omega⟩ := by
        ext; simp [cycNext, show L₁ - 1 + 1 = L₁ by omega]
      rw [hieq, hnextlast]
      exact glue_shared_edge_last_support_pos hv₁ hv₂ hshared0 hshared1 hcorner_a hj
    · obtain ⟨α, β, hα, hβ, hz⟩ :=
        glue_shared_edge_crossing_cone_pos hv₁ hv₂ hshared0 hshared1 hcorner_a hcorner_b
          (by omega : 2 ≤ i.1) hj
      let a := (v₁ ⟨0, by omega⟩).1
      let b := (v₁ ⟨1, by omega⟩).1
      let n := sphericalCross a b
      let w := sphericalCross (v₁ i).1 (v₁ (cycNext i)).1
      have hnext_i : (cycNext i).1 = i.1 + 1 := by
        simp [cycNext, Nat.mod_eq_of_lt (by omega : i.1 + 1 < L₁)]
      have hnext1_0 : cycNext (⟨0, by omega⟩ : Fin L₁) = ⟨1, by omega⟩ := by
        ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < L₁)]
      have hx_n : 0 < inner ℝ n (v₁ i).1 := by
        rw [real_inner_comm]
        have h := hv₁.2 ⟨0, by omega⟩ i
          (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
          (by rw [hnext1_0]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        rwa [hnext1_0] at h
      have ha_w : 0 < inner ℝ a w :=
        hv₁.2 i ⟨0, by omega⟩
          (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      have hb_w : 0 < inner ℝ b w :=
        hv₁.2 i ⟨1, by omega⟩
          (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
          (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
      have hw_eq := congrArg (fun u => inner ℝ u w) hz
      simp only [inner_add_left, real_inner_smul_left] at hw_eq
      have hxw : inner ℝ (v₁ i).1 w = 0 := inner_left_cross_zero _ _
      rw [hxw, mul_zero, zero_add] at hw_eq
      dsimp only [a, b, n, w] at hx_n ha_w hb_w hw_eq
      nlinarith

/-- Gluing two strictly convex spherical polygons `v₁` and `v₂` along a shared oppositely oriented
edge `(a, b)` whose two merged corners remain strictly convex (`< π`) yields a strictly convex
spherical polygon `gluePolyVertices hv₁.1 hv₂.1 v₁ v₂`. -/
lemma glue_strictlyConvexSphPoly {L₁ L₂ : ℕ}
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hv₁ : StrictlyConvexSphPoly v₁) (hv₂ : StrictlyConvexSphPoly v₂)
    (hshared0 : v₁ ⟨0, by have := hv₁.1; omega⟩ = v₂ ⟨1, by have := hv₂.1; omega⟩)
    (hshared1 : v₁ ⟨1, by have := hv₁.1; omega⟩ = v₂ ⟨0, by have := hv₂.1; omega⟩)
    (hcorner_a : 0 < inner ℝ (v₂ ⟨2, by have := hv₂.1; omega⟩).1
      (sphericalCross (v₁ ⟨L₁ - 1, by have := hv₁.1; omega⟩).1
        (v₁ ⟨0, by have := hv₁.1; omega⟩).1))
    (hcorner_b : 0 < inner ℝ (v₁ ⟨2, by have := hv₁.1; omega⟩).1
      (sphericalCross (v₂ ⟨L₂ - 1, by have := hv₂.1; omega⟩).1
        (v₂ ⟨0, by have := hv₂.1; omega⟩).1)) :
    StrictlyConvexSphPoly (gluePolyVertices hv₁.1 hv₂.1 v₁ v₂) := by
  have hL1 : 3 ≤ L₁ := hv₁.1
  have hL2 : 3 ≤ L₂ := hv₂.1
  refine ⟨by omega, ?_⟩
  intro k m hm1 hm2
  by_cases hk : k.1 < L₁ - 1
  · obtain ⟨hk_eq, hk_next⟩ := gluePolyVertices_edge_left hL1 hL2 hshared0 hk
    rw [hk_eq, hk_next]
    set i : Fin L₁ := ⟨k.1 + 1, by omega⟩
    by_cases hm : m.1 < L₁ - 1
    · rw [gluePolyVertices, dite_eq_left hm]
      set i' : Fin L₁ := ⟨m.1 + 1, by omega⟩
      have hne1 : i' ≠ i := by
        intro heq
        apply hm1
        ext
        have := congrArg Fin.val heq
        dsimp [i, i'] at this
        omega
      have hne2 : i' ≠ cycNext i := by
        intro heq
        have hval := congrArg Fin.val heq
        by_cases hk2 : k.1 + 1 < L₁ - 1
        · have hni : (cycNext i).1 = k.1 + 2 := by
            simp [i, cycNext, Nat.mod_eq_of_lt (by omega : k.1 + 2 < L₁)]
          have hnk : (cycNext k).1 = k.1 + 1 := by
            simp [cycNext, Nat.mod_eq_of_lt (by omega : k.1 + 1 < L₁ + L₂ - 2)]
          apply hm2
          ext
          dsimp [i'] at hval
          omega
        · have hni : (cycNext i).1 = 0 := by
            simp [i, cycNext, show k.1 + 1 + 1 = L₁ by omega]
          dsimp [i'] at hval
          omega
      exact hv₁.2 i i' hne1 hne2
    · rw [gluePolyVertices, dite_eq_right hm]
      by_cases hm0 : m.1 = L₁ - 1
      · have hmeq : (⟨m.1 - (L₁ - 1) + 1, by omega⟩ : Fin L₂) = ⟨1, by omega⟩ := by
          ext; dsimp; omega
        rw [hmeq, ← hshared0]
        have hne1 : (⟨0, by omega⟩ : Fin L₁) ≠ i := by
          intro heq; have := congrArg Fin.val heq; dsimp [i] at this; omega
        have hne2 : (⟨0, by omega⟩ : Fin L₁) ≠ cycNext i := by
          intro heq
          have hval := congrArg Fin.val heq
          by_cases hk2 : k.1 + 1 < L₁ - 1
          · have hni : (cycNext i).1 = k.1 + 2 := by
              simp [i, cycNext, Nat.mod_eq_of_lt (by omega : k.1 + 2 < L₁)]
            dsimp at hval; omega
          · have hnk : (cycNext k).1 = k.1 + 1 := by
              simp [cycNext, Nat.mod_eq_of_lt (by omega : k.1 + 1 < L₁ + L₂ - 2)]
            apply hm2; ext; omega
        exact hv₁.2 i ⟨0, by omega⟩ hne1 hne2
      · exact glue_edge_v1_pos_v2 hv₁ hv₂ hshared0 hshared1 hcorner_a hcorner_b
          (by dsimp [i]; omega) (by dsimp; omega)
  · obtain ⟨hk_eq, hk_next⟩ := gluePolyVertices_edge_right hL1 hL2 hshared1 hk
    rw [hk_eq, hk_next]
    set j : Fin L₂ := ⟨k.1 - (L₁ - 1) + 1, by omega⟩
    by_cases hm : m.1 < L₁ - 1
    · rw [gluePolyVertices, dite_eq_left hm]
      by_cases hm0 : m.1 = 0
      · have hmeq : (⟨m.1 + 1, by omega⟩ : Fin L₁) = ⟨1, by omega⟩ := by
          ext; dsimp; omega
        rw [hmeq, hshared1]
        have hne1 : (⟨0, by omega⟩ : Fin L₂) ≠ j := by
          intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega
        have hne2 : (⟨0, by omega⟩ : Fin L₂) ≠ cycNext j := by
          intro heq
          have hval := congrArg Fin.val heq
          by_cases hklast : k.1 + 1 < L₁ + L₂ - 2
          · have hnj : (cycNext j).1 = k.1 - (L₁ - 1) + 2 := by
              simp [j, cycNext, Nat.mod_eq_of_lt (by omega : k.1 - (L₁ - 1) + 2 < L₂)]
            dsimp at hval; omega
          · have hnk : (cycNext k).1 = 0 := by
              simp [cycNext, show k.1 + 1 = L₁ + L₂ - 2 by omega]
            apply hm2; ext; omega
        exact hv₂.2 j ⟨0, by omega⟩ hne1 hne2
      · exact glue_edge_v1_pos_v2 hv₂ hv₁ hshared1.symm hshared0.symm hcorner_b hcorner_a
          (by dsimp [j]; omega) (by dsimp; omega)
    · rw [gluePolyVertices, dite_eq_right hm]
      set j' : Fin L₂ := ⟨m.1 - (L₁ - 1) + 1, by omega⟩
      have hne1 : j' ≠ j := by
        intro heq
        apply hm1
        ext
        have := congrArg Fin.val heq
        dsimp [j, j'] at this
        omega
      have hne2 : j' ≠ cycNext j := by
        intro heq
        have hval := congrArg Fin.val heq
        by_cases hklast : k.1 + 1 < L₁ + L₂ - 2
        · have hnj : (cycNext j).1 = k.1 - (L₁ - 1) + 2 := by
            simp [j, cycNext, Nat.mod_eq_of_lt (by omega : k.1 - (L₁ - 1) + 2 < L₂)]
          have hnk : (cycNext k).1 = k.1 + 1 := by
            simp [cycNext, Nat.mod_eq_of_lt hklast]
          apply hm2
          ext
          dsimp [j'] at hval
          omega
        · have hnj : (cycNext j).1 = 0 := by
            simp [j, cycNext, show k.1 - (L₁ - 1) + 1 + 1 = L₂ by omega]
          dsimp [j'] at hval
          omega
      exact hv₂.2 j j' hne1 hne2

/-! ## Checkpoint B-1d: Closed Region Equality -/

/-- Closed spherical polygon region defined as the intersection of closed inward half-spaces
bounded by the oriented edges `v i → v (cycNext i)`. -/
def closedSphericalPolygon {L : ℕ} (v : Fin L → UnitSphere) : Set UnitSphere :=
  {r : UnitSphere | ∀ i : Fin L, 0 ≤ inner ℝ r.1 (sphericalCross (v i).1 (v (cycNext i)).1)}

/-- Every vertex of a strictly convex spherical polygon lies in its closed region. -/
lemma strictlyConvexSphPoly_vertex_mem_closed {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) (m : Fin L) :
    v m ∈ closedSphericalPolygon v := by
  intro i
  by_cases hm1 : m = i
  · rw [hm1, inner_left_cross_zero]
  · by_cases hm2 : m = cycNext i
    · rw [hm2, inner_right_cross_zero]
    · exact (hv.2 i m hm1 hm2).le

/-- A closed spherical polygon region is closed under `InSphericalCone3`. -/
lemma closedSphericalPolygon_cone_subset {L : ℕ} {w : Fin L → UnitSphere}
    {a b c r : UnitSphere}
    (ha : a ∈ closedSphericalPolygon w) (hb : b ∈ closedSphericalPolygon w)
    (hc : c ∈ closedSphericalPolygon w) (hcone : InSphericalCone3 a b c r) :
    r ∈ closedSphericalPolygon w := by
  rcases hcone with ⟨la, lb, lc, hla, hlb, hlc, hreq⟩
  intro i
  have hai := ha i
  have hbi := hb i
  have hci := hc i
  rw [hreq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]
  nlinarith

/-- Every vertex of `v₁` appears in `gluePolyVertices`. -/
lemma exists_gluePolyVertices_eq_v1 {L₁ L₂ : ℕ} (hL1 : 3 ≤ L₁) (hL2 : 3 ≤ L₂)
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hshared0 : v₁ ⟨0, by omega⟩ = v₂ ⟨1, by omega⟩) (i : Fin L₁) :
    ∃ m : Fin (L₁ + L₂ - 2), gluePolyVertices hL1 hL2 v₁ v₂ m = v₁ i := by
  by_cases hi0 : i.1 = 0
  · refine ⟨⟨L₁ - 1, by omega⟩, ?_⟩
    have h1 : gluePolyVertices hL1 hL2 v₁ v₂ ⟨L₁ - 1, by omega⟩ = v₂ ⟨1, by omega⟩ := by
      rw [gluePolyVertices, dite_eq_right (by dsimp; omega)]
      congr 1; ext; dsimp; omega
    have h2 : v₁ i = v₁ ⟨0, by omega⟩ := congrArg v₁ (Fin.ext hi0)
    rw [h1, h2, hshared0]
  · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
    rw [gluePolyVertices, dite_eq_left (by dsimp; omega)]
    congr 1; ext; dsimp; omega

/-- Every vertex of `v₂` appears in `gluePolyVertices`. -/
lemma exists_gluePolyVertices_eq_v2 {L₁ L₂ : ℕ} (hL1 : 3 ≤ L₁) (hL2 : 3 ≤ L₂)
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hshared1 : v₁ ⟨1, by omega⟩ = v₂ ⟨0, by omega⟩) (j : Fin L₂) :
    ∃ m : Fin (L₁ + L₂ - 2), gluePolyVertices hL1 hL2 v₁ v₂ m = v₂ j := by
  by_cases hj0 : j.1 = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    have h1 : gluePolyVertices hL1 hL2 v₁ v₂ ⟨0, by omega⟩ = v₁ ⟨1, by omega⟩ := by
      rw [gluePolyVertices, dite_eq_left (by dsimp; omega)]
    have h2 : v₂ j = v₂ ⟨0, by omega⟩ := congrArg v₂ (Fin.ext hj0)
    rw [h1, h2, hshared1]
  · refine ⟨⟨L₁ - 1 + (j.1 - 1), by omega⟩, ?_⟩
    rw [gluePolyVertices, dite_eq_right (by dsimp; omega)]
    congr 1; ext; dsimp; omega

/-- The closed spherical polygon region of the glued polygon `gluePolyVertices hv₁.1 hv₂.1 v₁ v₂`
equals the union of the two closed spherical polygon regions `closedSphericalPolygon v₁` and
`closedSphericalPolygon v₂`. -/
lemma glue_sphericalPolygon_closedSet_eq_union {L₁ L₂ : ℕ}
    {v₁ : Fin L₁ → UnitSphere} {v₂ : Fin L₂ → UnitSphere}
    (hv₁ : StrictlyConvexSphPoly v₁) (hv₂ : StrictlyConvexSphPoly v₂)
    (hshared0 : v₁ ⟨0, by have := hv₁.1; omega⟩ = v₂ ⟨1, by have := hv₂.1; omega⟩)
    (hshared1 : v₁ ⟨1, by have := hv₁.1; omega⟩ = v₂ ⟨0, by have := hv₂.1; omega⟩)
    (hcorner_a : 0 < inner ℝ (v₂ ⟨2, by have := hv₂.1; omega⟩).1
      (sphericalCross (v₁ ⟨L₁ - 1, by have := hv₁.1; omega⟩).1
        (v₁ ⟨0, by have := hv₁.1; omega⟩).1))
    (hcorner_b : 0 < inner ℝ (v₁ ⟨2, by have := hv₁.1; omega⟩).1
      (sphericalCross (v₂ ⟨L₂ - 1, by have := hv₂.1; omega⟩).1
        (v₂ ⟨0, by have := hv₂.1; omega⟩).1)) :
    closedSphericalPolygon (gluePolyVertices hv₁.1 hv₂.1 v₁ v₂) =
      closedSphericalPolygon v₁ ∪ closedSphericalPolygon v₂ := by
  have hL1 : 3 ≤ L₁ := hv₁.1
  have hL2 : 3 ≤ L₂ := hv₂.1
  have hmerged := glue_strictlyConvexSphPoly hv₁ hv₂ hshared0 hshared1 hcorner_a hcorner_b
  ext r
  constructor
  · intro hr
    by_cases hsign : 0 ≤ inner ℝ r.1
        (sphericalCross (v₁ ⟨0, by omega⟩).1 (v₁ ⟨1, by omega⟩).1)
    · left
      intro i
      by_cases hi0 : i.1 = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hnext0 : cycNext (⟨0, by omega⟩ : Fin L₁) = ⟨1, by omega⟩ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < L₁)]
        rw [hieq, hnext0]
        exact hsign
      · let k : Fin (L₁ + L₂ - 2) := ⟨i.1 - 1, by omega⟩
        have hk : k.1 < L₁ - 1 := by dsimp [k]; omega
        obtain ⟨hk_eq, hk_next⟩ := gluePolyVertices_edge_left hL1 hL2 hshared0 hk
        have hki : (⟨k.1 + 1, by omega⟩ : Fin L₁) = i := by ext; dsimp [k]; omega
        have hrk := hr k
        rw [hk_eq, hk_next, hki] at hrk
        exact hrk
    · right
      intro j
      by_cases hj0 : j.1 = 0
      · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
        have hnext0 : cycNext (⟨0, by omega⟩ : Fin L₂) = ⟨1, by omega⟩ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < L₂)]
        rw [hjeq, hnext0, ← hshared0, ← hshared1, sphericalCross_anticomm_E3, inner_neg_right]
        linarith
      · let k : Fin (L₁ + L₂ - 2) := ⟨L₁ - 1 + (j.1 - 1), by omega⟩
        have hk : ¬ k.1 < L₁ - 1 := by dsimp [k]; omega
        obtain ⟨hk_eq, hk_next⟩ := gluePolyVertices_edge_right hL1 hL2 hshared1 hk
        have hkj : (⟨k.1 - (L₁ - 1) + 1, by omega⟩ : Fin L₂) = j := by ext; dsimp [k]; omega
        have hrk := hr k
        rw [hk_eq, hk_next, hkj] at hrk
        exact hrk
  · rintro (hr₁ | hr₂)
    · obtain ⟨k, _, hk2, hcone⟩ := in_strictlyConvexSphPoly_iff_fan_cone hv₁ r hr₁
      have hv1_mem : ∀ i : Fin L₁,
          v₁ i ∈ closedSphericalPolygon (gluePolyVertices hv₁.1 hv₂.1 v₁ v₂) := by
        intro i
        obtain ⟨m, hm⟩ := exists_gluePolyVertices_eq_v1 hL1 hL2 hshared0 i
        rw [← hm]
        exact strictlyConvexSphPoly_vertex_mem_closed hmerged m
      exact closedSphericalPolygon_cone_subset (hv1_mem _) (hv1_mem k) (hv1_mem ⟨k.1 + 1, hk2⟩) hcone
    · obtain ⟨k, _, hk2, hcone⟩ := in_strictlyConvexSphPoly_iff_fan_cone hv₂ r hr₂
      have hv2_mem : ∀ j : Fin L₂,
          v₂ j ∈ closedSphericalPolygon (gluePolyVertices hv₁.1 hv₂.1 v₁ v₂) := by
        intro j
        obtain ⟨m, hm⟩ := exists_gluePolyVertices_eq_v2 hL1 hL2 hshared1 j
        rw [← hm]
        exact strictlyConvexSphPoly_vertex_mem_closed hmerged m
      exact closedSphericalPolygon_cone_subset (hv2_mem _) (hv2_mem k) (hv2_mem ⟨k.1 + 1, hk2⟩) hcone

/-! ## Section 5: Active Core & Initial Convex-Hull Map (Checkpoint B-2a) -/

/-- Canonical bijection between `Fin (activeVertices p uOpt17).card` and the subtype of active
vertices of `p` at `uOpt17`. -/
def activeCoreEquiv (p : Fin 17 → UnitSphere) :
    Fin (activeVertices p uOpt17).card ≃ {i : Fin 17 // i ∈ activeVertices p uOpt17} :=
  (activeVertices p uOpt17).equivFin.symm

/-- Restriction of `p : Fin 17 → UnitSphere` to its active-vertex core indexed by
`Fin (activeVertices p uOpt17).card`. -/
def activeCorePts (p : Fin 17 → UnitSphere) :
    Fin (activeVertices p uOpt17).card → UnitSphere :=
  fun i => p (activeCoreEquiv p i).1

lemma activeCorePts_isSphericalCode {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    IsSphericalCode (activeCorePts p) uOpt17 := by
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  intro i j hij
  have hne : (activeCoreEquiv p i).1 ≠ (activeCoreEquiv p j).1 := by
    intro heq
    exact hij ((activeCoreEquiv p).injective (Subtype.ext heq))
  exact hcode (activeCoreEquiv p i).1 (activeCoreEquiv p j).1 hne

lemma activeCorePts_injective {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    Function.Injective (activeCorePts p) := by
  intro i j hij
  by_contra hne
  have hdot : inner ℝ (activeCorePts p i).1 (activeCorePts p j).1 ≤ uOpt17 :=
    activeCorePts_isSphericalCode hp i j hne
  have hsq := sq_norm_sub_unit (activeCorePts p i) (activeCorePts p j)
  rw [hij] at hdot
  rw [hij, sub_self, norm_zero, zero_pow (by norm_num)] at hsq
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  linarith

lemma activeCore_mem_contactNeighbors_iff (p : Fin 17 → UnitSphere)
    (i j : Fin (activeVertices p uOpt17).card) :
    j ∈ contactNeighbors (activeCorePts p) uOpt17 i ↔
      (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1 := by
  rw [mem_contactNeighbors_iff, mem_contactNeighbors_iff]
  constructor
  · rintro ⟨hne, hdot⟩
    refine ⟨?_, hdot⟩
    intro heq
    exact hne ((activeCoreEquiv p).injective (Subtype.ext heq))
  · rintro ⟨hne, hdot⟩
    refine ⟨?_, hdot⟩
    intro heq
    exact hne (by rw [heq])

lemma contactNeighbor_mem_activeVertices {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ}
    {i j : Fin n} (hj : j ∈ contactNeighbors p u i) : j ∈ activeVertices p u := by
  rw [mem_activeVertices_iff]
  have hi : i ∈ contactNeighbors p u j := contactNeighbors_symm.mp hj
  exact Finset.card_pos.mpr ⟨i, hi⟩

lemma activeCore_contactDeg_eq (p : Fin 17 → UnitSphere)
    (i : Fin (activeVertices p uOpt17).card) :
    contactDeg (activeCorePts p) uOpt17 i =
      contactDeg p uOpt17 (activeCoreEquiv p i).1 := by
  unfold contactDeg
  refine Finset.card_bij (fun j _ => (activeCoreEquiv p j).1) ?_ ?_ ?_
  · intro j hj
    exact (activeCore_mem_contactNeighbors_iff p i j).mp hj
  · intro j₁ _ j₂ _ heq
    exact (activeCoreEquiv p).injective (Subtype.ext heq)
  · intro k hk
    have hk_act : k ∈ activeVertices p uOpt17 := contactNeighbor_mem_activeVertices hk
    refine ⟨(activeCoreEquiv p).symm ⟨k, hk_act⟩, ?_, ?_⟩
    · rw [activeCore_mem_contactNeighbors_iff]
      simpa using hk
    · simp

lemma activeCore_not_isShiftable {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    (i : Fin (activeVertices p uOpt17).card) :
    ¬ IsShiftable (activeCorePts p) uOpt17 i := by
  intro hshift
  rcases hshift with ⟨v, hv0, hv_orth, hv_nbr⟩
  apply minEdge_optimal17_unshiftable hp (activeCoreEquiv p i).1 (activeCoreEquiv p i).2
  refine ⟨v, hv0, hv_orth, ?_⟩
  intro k hk
  have hk_act : k ∈ activeVertices p uOpt17 := contactNeighbor_mem_activeVertices hk
  let j : Fin (activeVertices p uOpt17).card := (activeCoreEquiv p).symm ⟨k, hk_act⟩
  have hj : j ∈ contactNeighbors (activeCorePts p) uOpt17 i := by
    rw [activeCore_mem_contactNeighbors_iff]
    simpa [j] using hk
  have hval : activeCorePts p j = p k := by simp [activeCorePts, j]
  simpa [hval] using hv_nbr j hj

lemma activeCore_contactDeg_bounds {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    (i : Fin (activeVertices p uOpt17).card) :
    3 ≤ contactDeg (activeCorePts p) uOpt17 i ∧
      contactDeg (activeCorePts p) uOpt17 i ≤ 5 := by
  have hu0 : 0 < uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  have hi_deg : 0 < contactDeg (activeCorePts p) uOpt17 i := by
    rw [activeCore_contactDeg_eq]
    exact (mem_activeVertices_iff).mp (activeCoreEquiv p i).2
  exact unshiftable_deg_ge_three hu0 hu1 (activeCorePts_isSphericalCode hp) hi_deg
    (activeCore_not_isShiftable hp i)

lemma activeVertices_isContactComponent {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    IsContactComponent p uOpt17 (activeVertices p uOpt17) := by
  refine ⟨minEdge_optimal17_active_nonempty hp, fun _ hi => hi, ?_, ?_⟩
  · intro _ _ j hj
    exact contactNeighbor_mem_activeVertices hj
  · exact minEdge_optimal17_active_connected hp

lemma activeCore_ball_subset_convexHull {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Danzer17.E3, ‖y‖ < ε →
        y ∈ convexHull ℝ (Set.range fun i => (activeCorePts p i).1) := by
  obtain ⟨ε, hε, hball⟩ := ball_subset_convexHull_of_component hp (activeVertices_isContactComponent hp)
  have hset : (Set.range fun i => (activeCorePts p i).1) =
      ((activeVertices p uOpt17).image fun i => (p i).1 : Set Danzer17.E3) := by
    ext y
    simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe, activeCorePts]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(activeCoreEquiv p i).1, (activeCoreEquiv p i).2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(activeCoreEquiv p).symm ⟨k, hk⟩, by simp⟩
  rw [hset]
  exact ⟨ε, hε, hball⟩

/-- The initial convex-hull triangulation combinatorial map on the active-vertex core of `p`. -/
noncomputable def activeCoreHullMap {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    CombMap (Fin (activeVertices p uOpt17).card) (HullDart (activeCorePts p)) :=
  hullTriMap (activeCorePts_injective hp) (activeCore_ball_subset_convexHull hp)

lemma activeCore_contact_edge_has_dart {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {i j : Fin (activeVertices p uOpt17).card}
    (hij : j ∈ contactNeighbors (activeCorePts p) uOpt17 i) :
    ∃ d : HullDart (activeCorePts p),
      (activeCoreHullMap hp).src d = i ∧
        (activeCoreHullMap hp).src ((activeCoreHullMap hp).inv d) = j := by
  obtain ⟨hji_ne, hdot⟩ := (mem_contactNeighbors_iff).mp hij
  have hij_ne : i ≠ j := hji_ne.symm
  have hu_lo : (-1 : ℝ) < uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu_hi : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  obtain ⟨S_L, _, hL, _, _, ⟨k, hk_src, hk_dst⟩, _⟩ :=
    contact_edge_is_facet_boundary (activeCorePts_injective hp)
      (activeCore_ball_subset_convexHull hp) hu_lo hu_hi
      (activeCorePts_isSphericalCode hp) hij_ne hdot
  obtain ⟨d, _, hd_src, hd_dst⟩ := exists_facet_boundary_dart (activeCorePts_injective hp) hL k
  refine ⟨d, ?_, ?_⟩
  · simpa [activeCoreHullMap, hullTriMap] using hd_src.trans hk_src
  · have hdst_eq :
        (activeCoreHullMap hp).src ((activeCoreHullMap hp).inv d) =
          hullDst (activeCorePts_injective hp) d := by
      change hullSrc (activeCorePts_injective hp)
        (hullInvFun (activeCorePts_injective hp) (activeCore_ball_subset_convexHull hp) d) = _
      exact (hullInvFun_spec (activeCorePts_injective hp) (activeCore_ball_subset_convexHull hp) d).1
    exact hdst_eq.trans (hd_dst.trans hk_dst)

/-! ## Section 6: Open Spherical Polygons & Persistent Map Invariants (Checkpoint B-2b) -/

/-- Open spherical polygon bounded by `v : Fin L → UnitSphere`: points strictly on the positive
side of every directed edge `(v k, v (cycNext k))`. -/
def openSphericalPolygon {L : ℕ} (v : Fin L → UnitSphere) : Set UnitSphere :=
  {r : UnitSphere | ∀ k : Fin L, 0 < inner ℝ r.1 (sphericalCross (v k).1 (v (cycNext k)).1)}

lemma openSphericalPolygon_subset_closed {L : ℕ} (v : Fin L → UnitSphere) :
    openSphericalPolygon v ⊆ closedSphericalPolygon v :=
  fun _ hr k => le_of_lt (hr k)

lemma isOpen_openSphericalPolygon {L : ℕ} (v : Fin L → UnitSphere) :
    IsOpen (openSphericalPolygon v) := by
  have heq : openSphericalPolygon v =
      ⋂ k : Fin L, {r : UnitSphere | 0 < inner ℝ r.1 (sphericalCross (v k).1 (v (cycNext k)).1)} := by
    ext r
    simp [openSphericalPolygon]
  rw [heq]
  refine isOpen_iInter_of_finite fun k => ?_
  have hcont : Continuous (fun r : UnitSphere =>
      inner ℝ r.1 (sphericalCross (v k).1 (v (cycNext k)).1)) :=
    Continuous.inner continuous_subtype_val continuous_const
  exact isOpen_lt continuous_const hcont

/-- The finset of darts in the `M.facePerm`-cycle of `d`. -/
def faceOrbitFinset {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) : Finset D :=
  letI := Classical.decPred (fun x : D => M.facePerm.SameCycle d x)
  Finset.univ.filter (fun x => M.facePerm.SameCycle d x)

/-- The number of darts in the `M.facePerm`-cycle of `d`. -/
def faceLen {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) : ℕ :=
  (faceOrbitFinset M d).card

lemma mem_faceOrbitFinset_iff {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d x : D) :
    x ∈ faceOrbitFinset M d ↔ M.facePerm.SameCycle d x := by
  simp [faceOrbitFinset]

lemma faceOrbitFinset_eq_of_sameCycle {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) {d₁ d₂ : D}
    (h : M.facePerm.SameCycle d₁ d₂) :
    faceOrbitFinset M d₁ = faceOrbitFinset M d₂ := by
  ext x
  simp only [mem_faceOrbitFinset_iff]
  exact ⟨fun h1 => h.symm.trans h1, fun h2 => h.trans h2⟩

lemma faceLen_eq_of_sameCycle {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) {d₁ d₂ : D}
    (h : M.facePerm.SameCycle d₁ d₂) :
    faceLen M d₁ = faceLen M d₂ := by
  simp [faceLen, faceOrbitFinset_eq_of_sameCycle M h]

lemma faceLen_pos {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) : 0 < faceLen M d :=
  Finset.card_pos.mpr ⟨d, (mem_faceOrbitFinset_iff M d d).mpr (Equiv.Perm.SameCycle.refl _ _)⟩

lemma perm_pow_card_orbit {D : Type} [Fintype D] [DecidableEq D]
    (σ : Equiv.Perm D) (d : D) :
    let orb := letI := Classical.decPred (fun x : D => σ.SameCycle d x)
      Finset.univ.filter (fun x => σ.SameCycle d x)
    (σ ^ orb.card) d = d ∧
    (∀ i j : Fin orb.card, (σ ^ i.1) d = (σ ^ j.1) d → i = j) ∧
    (∀ x : D, σ.SameCycle d x ↔ ∃ i : Fin orb.card, (σ ^ i.1) d = x) := by
  classical
  intro orb
  have hmem_pow : ∀ k : ℕ, (σ ^ k) d ∈ orb := by
    intro k
    simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(k : ℤ), by simp⟩
  have hex_pos : ∃ k : ℕ, 0 < k ∧ (σ ^ k) d = d := by
    let f : Fin (orb.card + 1) → orb := fun i => ⟨(σ ^ i.1) d, hmem_pow i.1⟩
    have hnot_inj : ¬ Function.Injective f := by
      intro hinj
      have hle := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hij, hne⟩
    have hval : (σ ^ i.1) d = (σ ^ j.1) d := congrArg Subtype.val hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨j.1 - i.1, by omega, ?_⟩
      apply (σ ^ i.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, Nat.sub_add_cancel (le_of_lt hlt), hval]
    · refine ⟨i.1 - j.1, by omega, ?_⟩
      apply (σ ^ j.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, Nat.sub_add_cancel (le_of_lt hgt), ← hval]
  let p := Nat.find hex_pos
  have hp_pos : 0 < p := (Nat.find_spec hex_pos).1
  have hp_fix : (σ ^ p) d = d := (Nat.find_spec hex_pos).2
  have hp_min : ∀ k : ℕ, 0 < k → k < p → (σ ^ k) d ≠ d := fun k hk0 hklt =>
    fun hfix => Nat.find_min hex_pos hklt ⟨hk0, hfix⟩
  have hpow_mod : ∀ k : ℕ, (σ ^ k) d = (σ ^ (k % p)) d := by
    intro k
    have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    have hmul : ∀ m : ℕ, (σ ^ (p * m)) d = d := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_fix, ih]
    conv_lhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hinj_p : ∀ i j : Fin p, (σ ^ i.1) d = (σ ^ j.1) d → i = j := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : (σ ^ (j.1 - i.1)) d = d := by
        apply (σ ^ i.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, Nat.sub_add_cancel (le_of_lt hlt), ← hij]
      exact hp_min (j.1 - i.1) (by omega) (by omega) h1
    · have h1 : (σ ^ (i.1 - j.1)) d = d := by
        apply (σ ^ j.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, Nat.sub_add_cancel (le_of_lt hgt), hij]
      exact hp_min (i.1 - j.1) (by omega) (by omega) h1
  have hsurj_p : ∀ x : D, σ.SameCycle d x ↔ ∃ i : Fin p, (σ ^ i.1) d = x := by
    intro x
    constructor
    · rintro ⟨z, rfl⟩
      have hneg : ∀ n : ℕ, ∃ k : ℕ, (σ ^ (-(n : ℤ))) d = (σ ^ k) d := by
        intro n
        refine ⟨(p - n % p) % p, ?_⟩
        apply (σ ^ (n : ℤ)).injective
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
        rw [zpow_natCast, ← Equiv.Perm.mul_apply, ← pow_add, hpow_mod]
        have hmod : (n + (p - n % p) % p) % p = 0 := by
          have hlt_mod : n % p < p := Nat.mod_lt n hp_pos
          have h1 : (n + (p - n % p)) % p = 0 := by
            by_cases h0 : n % p = 0
            · simp [h0]
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : p - n % p < p),
                show n % p + (p - n % p) = p by omega, Nat.mod_self]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          exact h1
        rw [hmod, pow_zero, Equiv.Perm.one_apply]
      cases z with
      | ofNat n =>
        refine ⟨⟨n % p, Nat.mod_lt n hp_pos⟩, ?_⟩
        rw [Int.ofNat_eq_natCast, zpow_natCast, ← hpow_mod]
      | negSucc n =>
        obtain ⟨k, hk⟩ := hneg (n + 1)
        refine ⟨⟨k % p, Nat.mod_lt k hp_pos⟩, ?_⟩
        rw [Int.negSucc_eq, ← hpow_mod, ← hk]
        push_cast
        rfl
    · rintro ⟨i, rfl⟩
      exact ⟨(i.1 : ℤ), by simp⟩
  have hcard : p = orb.card := by
    have heq : orb = Finset.univ.image (fun i : Fin p => (σ ^ i.1) d) := by
      ext x
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact hsurj_p x
    rw [heq, Finset.card_image_of_injective _ hinj_p, Finset.card_fin]
  rw [← hcard]
  exact ⟨hp_fix, hinj_p, hsurj_p⟩

lemma facePerm_pow_faceLen {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) :
    (M.facePerm ^ faceLen M d) d = d :=
  (perm_pow_card_orbit M.facePerm d).1

lemma facePerm_pow_inj {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) {i j : Fin (faceLen M d)}
    (h : (M.facePerm ^ i.1) d = (M.facePerm ^ j.1) d) : i = j :=
  (perm_pow_card_orbit M.facePerm d).2.1 i j h

lemma facePerm_sameCycle_iff_exists_pow {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) (d x : D) :
    M.facePerm.SameCycle d x ↔ ∃ i : Fin (faceLen M d), (M.facePerm ^ i.1) d = x :=
  (perm_pow_card_orbit M.facePerm d).2.2 x

lemma facePerm_pow_cycNext {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) (k : Fin (faceLen M d)) :
    (M.facePerm ^ (cycNext k).1) d = M.facePerm ((M.facePerm ^ k.1) d) := by
  have hpos : 0 < faceLen M d := faceLen_pos M d
  by_cases hlast : k.1 + 1 < faceLen M d
  · have hval : (cycNext k).1 = k.1 + 1 := by simp [cycNext, Nat.mod_eq_of_lt hlast]
    rw [hval, pow_succ', Equiv.Perm.mul_apply]
  · have hk : k.1 + 1 = faceLen M d := by omega
    have hval : (cycNext k).1 = 0 := by simp [cycNext, hk]
    rw [hval, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ', hk,
      facePerm_pow_faceLen]

/-- Vertex sequence around the face cycle of `d` in `M`, matching the cyclic order of `M.facePerm`. -/
def faceCycleVerts {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) : Fin (faceLen M d) → V :=
  fun k => M.src ((M.facePerm ^ k.1) d)

/-- Spherical polygon vertices around the face cycle of `d` in `M`. -/
def faceCyclePoly {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (q : V → UnitSphere) (M : CombMap V D) (d : D) : Fin (faceLen M d) → UnitSphere :=
  fun k => q (faceCycleVerts M d k)

/-- Closed spherical polygon region of the face containing dart `d`. -/
def faceClosedSet {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (q : V → UnitSphere) (M : CombMap V D) (d : D) : Set UnitSphere :=
  closedSphericalPolygon (faceCyclePoly q M d)

/-- Open spherical polygon region of the face containing dart `d`. -/
def faceOpenSet {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (q : V → UnitSphere) (M : CombMap V D) (d : D) : Set UnitSphere :=
  openSphericalPolygon (faceCyclePoly q M d)

/-- Transporting `StrictlyConvexSphPoly`, `closedSphericalPolygon`, and `openSphericalPolygon`
along an equality of lengths `h : L₁ = L₂`. -/
lemma poly_cast_props {L₁ L₂ : ℕ} (h : L₁ = L₂) (v : Fin L₁ → UnitSphere) :
    (StrictlyConvexSphPoly (fun k : Fin L₂ => v (Fin.cast h.symm k)) ↔ StrictlyConvexSphPoly v) ∧
    closedSphericalPolygon (fun k : Fin L₂ => v (Fin.cast h.symm k)) = closedSphericalPolygon v ∧
    openSphericalPolygon (fun k : Fin L₂ => v (Fin.cast h.symm k)) = openSphericalPolygon v := by
  subst h
  exact ⟨Iff.rfl, rfl, rfl⟩

/-- Cyclic-shift helper: if `w k = v ((k + s) % L)`, then `StrictlyConvexSphPoly`,
`closedSphericalPolygon`, and `openSphericalPolygon` are preserved. -/
lemma cyclic_shift_poly_props {L : ℕ} (hL : 0 < L) (v w : Fin L → UnitSphere) (s : ℕ)
    (hshift : ∀ k : Fin L, w k = v ⟨(k.1 + s) % L, Nat.mod_lt _ hL⟩) :
    (StrictlyConvexSphPoly v → StrictlyConvexSphPoly w) ∧
    closedSphericalPolygon w = closedSphericalPolygon v ∧
    openSphericalPolygon w = openSphericalPolygon v := by
  have hlt_s : s % L < L := Nat.mod_lt s hL
  have hs_cancel : (s + (L - s % L)) % L = 0 := by
    by_cases h0 : s % L = 0
    · simp [h0]
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : L - s % L < L),
        show s % L + (L - s % L) = L by omega, Nat.mod_self]
  let σ : Fin L ≃ Fin L :=
    { toFun := fun k => ⟨(k.1 + s) % L, Nat.mod_lt _ hL⟩
      invFun := fun k => ⟨(k.1 + (L - s % L)) % L, Nat.mod_lt _ hL⟩
      left_inv := fun k => by
        ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_mod, hs_cancel,
          add_zero, Nat.mod_mod, Nat.mod_eq_of_lt k.2]
      right_inv := fun k => by
        ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm (L - s % L) s,
          Nat.add_mod, hs_cancel, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt k.2] }
  have hσ_next : ∀ k : Fin L, σ (cycNext k) = cycNext (σ k) := by
    intro k
    ext
    simp only [σ, cycNext, Equiv.coe_fn_mk]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  have hw : ∀ k : Fin L, w k = v (σ k) := hshift
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    refine ⟨hv.1, ?_⟩
    intro k m hm1 hm2
    rw [hw k, hw (cycNext k), hw m, hσ_next k]
    refine hv.2 (σ k) (σ m) ?_ ?_
    · intro h; exact hm1 (σ.injective h)
    · intro h; rw [← hσ_next k] at h; exact hm2 (σ.injective h)
  · ext r
    simp only [closedSphericalPolygon, Set.mem_ofPred_eq]
    constructor
    · intro hr k
      have := hr (σ.symm k)
      rw [hw, hw, hσ_next, Equiv.apply_symm_apply] at this
      exact this
    · intro hr k
      rw [hw, hw, hσ_next]
      exact hr (σ k)
  · ext r
    simp only [openSphericalPolygon, Set.mem_ofPred_eq]
    constructor
    · intro hr k
      have := hr (σ.symm k)
      rw [hw, hw, hσ_next, Equiv.apply_symm_apply] at this
      exact this
    · intro hr k
      rw [hw, hw, hσ_next]
      exact hr (σ k)

lemma faceCyclePoly_sameCycle_props {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (q : V → UnitSphere) (M : CombMap V D) {d₁ d₂ : D}
    (h : M.facePerm.SameCycle d₁ d₂) :
    (StrictlyConvexSphPoly (faceCyclePoly q M d₁) → StrictlyConvexSphPoly (faceCyclePoly q M d₂)) ∧
    faceClosedSet q M d₂ = faceClosedSet q M d₁ ∧
    faceOpenSet q M d₂ = faceOpenSet q M d₁ := by
  obtain ⟨s, hs⟩ := (facePerm_sameCycle_iff_exists_pow M d₁ d₂).mp h
  have hlen : faceLen M d₁ = faceLen M d₂ := faceLen_eq_of_sameCycle M h
  have hpos : 0 < faceLen M d₁ := faceLen_pos M d₁
  let w : Fin (faceLen M d₁) → UnitSphere := fun k => faceCyclePoly q M d₂ (Fin.cast hlen k)
  have hshift : ∀ k : Fin (faceLen M d₁),
      w k = faceCyclePoly q M d₁ ⟨(k.1 + s.1) % faceLen M d₁, Nat.mod_lt _ hpos⟩ := by
    intro k
    dsimp [w, faceCyclePoly, faceCycleVerts]
    congr 2
    rw [← hs, ← Equiv.Perm.mul_apply, ← pow_add]
    have hdiv : k.1 + s.1 = faceLen M d₁ * ((k.1 + s.1) / faceLen M d₁) +
        (k.1 + s.1) % faceLen M d₁ := (Nat.div_add_mod _ _).symm
    have hmul : ∀ m : ℕ, (M.facePerm ^ (faceLen M d₁ * m)) d₁ = d₁ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, facePerm_pow_faceLen, ih]
    conv_lhs => rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hprops := cyclic_shift_poly_props hpos (faceCyclePoly q M d₁) w s.1 hshift
  have hc := poly_cast_props hlen.symm (faceCyclePoly q M d₂)
  refine ⟨fun h1 => hc.1.mp (hprops.1 h1), ?_, ?_⟩
  · change closedSphericalPolygon (faceCyclePoly q M d₂) = closedSphericalPolygon (faceCyclePoly q M d₁)
    rw [← hc.2.1]; exact hprops.2.1
  · change openSphericalPolygon (faceCyclePoly q M d₂) = openSphericalPolygon (faceCyclePoly q M d₁)
    rw [← hc.2.2]; exact hprops.2.2

/-- A positive spherical triangle `(a, b, c)` forms a 3-vertex `StrictlyConvexSphPoly`, and its
closed and open spherical polygon sets coincide with `vertexSphericalTriangle` and
`openVertexSphericalTriangle`. -/
lemma positiveSphericalTriangle_poly_props {a b c : UnitSphere}
    (h : IsPositiveSphericalTriangle a b c) (v : Fin 3 → UnitSphere)
    (hv0 : v 0 = a) (hv1 : v 1 = b) (hv2 : v 2 = c) :
    StrictlyConvexSphPoly v ∧
    closedSphericalPolygon v = vertexSphericalTriangle a b c h ∧
    openSphericalPolygon v = openVertexSphericalTriangle a b c h := by
  have hdet : 0 < inner ℝ a.1 (sphericalCross b.1 c.1) := h.1
  have hdet1 : 0 < inner ℝ b.1 (sphericalCross c.1 a.1) := by
    rw [← inner_sphericalCross_triple]; exact hdet
  have hdet2 : 0 < inner ℝ c.1 (sphericalCross a.1 b.1) := by
    rw [← inner_sphericalCross_triple']; exact hdet
  refine ⟨⟨le_rfl, ?_⟩, ?_, ?_⟩
  · intro k m hm1 hm2
    fin_cases k <;> fin_cases m
    all_goals try exact absurd rfl hm1
    all_goals try exact absurd (by decide : _ = cycNext _) hm2
    · simpa [cycNext, hv0, hv1, hv2] using hdet2
    · simpa [cycNext, hv0, hv1, hv2] using hdet
    · simpa [cycNext, hv0, hv1, hv2] using hdet1
  · ext r
    rw [mem_vertexSphericalTriangle_iff h]
    simp only [closedSphericalPolygon, Set.mem_ofPred_eq, Fin.forall_fin_succ]
    simp [cycNext, hv0, hv1, hv2]
  · ext r
    rw [mem_openVertexSphericalTriangle_iff h]
    simp only [openSphericalPolygon, Set.mem_ofPred_eq, Fin.forall_fin_succ]
    simp [cycNext, hv0, hv1, hv2]

/-- Persistent geometric and combinatorial map invariants maintained throughout non-contact edge
deletion from `activeCoreHullMap hp` down to the final active contact map. -/
structure GeometricFaceMap {m : ℕ} (q : Fin m → UnitSphere) (u : ℝ)
    (D : Type) [Fintype D] [DecidableEq D] where
  M : CombMap (Fin m) D
  hconn : M.isConnected
  heuler : M.eulerChar = 2
  hcontact_sub : ∀ i j : Fin m,
    j ∈ contactNeighbors q u i →
    ∃ d : D, M.src d = i ∧ M.src (M.inv d) = j
  hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d)
  hface_cover : (⋃ d : D, faceClosedSet q M d) = Set.univ
  hface_disjoint : ∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
    Disjoint (faceOpenSet q M d₁) (faceOpenSet q M d₂)

/-- The initial convex-hull triangulation `activeCoreHullMap hp` satisfies all persistent
`GeometricFaceMap` invariants. -/
noncomputable def initialGeometricFaceMap {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    GeometricFaceMap (activeCorePts p) uOpt17 (HullDart (activeCorePts p)) := by
  let q := activeCorePts p
  have hq_inj : Function.Injective q := activeCorePts_injective hp
  have hball := activeCore_ball_subset_convexHull hp
  let M := activeCoreHullMap hp
  have hfp : M.facePerm = nextTriPerm q := Equiv.ext (hullFacePerm_eq_nextTri hq_inj hball)
  have hnext_step : ∀ (t : HullTriangle q) (s : Fin 3),
      nextTriPerm q ⟨t, s⟩ = ⟨t, ⟨(s.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩⟩ := by
    intro t s
    fin_cases s <;> rfl
  have hnext_pow : ∀ (t : HullTriangle q) (s : Fin 3) (k : ℕ),
      (M.facePerm ^ k) ⟨t, s⟩ = ⟨t, ⟨(s.1 + k) % 3, Nat.mod_lt _ (by omega)⟩⟩ := by
    intro t s k
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, add_zero]
      congr 1
      ext
      simp [Nat.mod_eq_of_lt s.2]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hfp, hnext_step]
      congr 1
      ext
      dsimp
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hsame_iff : ∀ d₁ d₂ : HullDart q, M.facePerm.SameCycle d₁ d₂ ↔ d₁.tri = d₂.tri := by
    intro d₁ d₂
    constructor
    · intro hsc
      obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M d₁ d₂).mp hsc
      rw [← hi, hnext_pow]
    · intro htri
      refine (facePerm_sameCycle_iff_exists_pow M d₁ d₂).mpr ?_
      have hex : ∃ k : ℕ, (M.facePerm ^ k) d₁ = d₂ := by
        refine ⟨(3 + d₂.side.1 - d₁.side.1) % 3, ?_⟩
        rw [hnext_pow]
        cases d₁ with
        | mk t₁ s₁ =>
          cases d₂ with
          | mk t₂ s₂ =>
            dsimp at htri ⊢
            subst htri
            congr 1
            ext
            dsimp
            omega
      obtain ⟨k, hk⟩ := hex
      have hsc : M.facePerm.SameCycle d₁ d₂ := ⟨(k : ℤ), by simpa using hk⟩
      exact (facePerm_sameCycle_iff_exists_pow M d₁ d₂).mp hsc
  have hlen3 : ∀ d : HullDart q, faceLen M d = 3 := by
    intro d
    have horb : faceOrbitFinset M d =
        Finset.univ.image (fun s : Fin 3 => (⟨d.tri, s⟩ : HullDart q)) := by
      ext x
      simp only [mem_faceOrbitFinset_iff, hsame_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro htri
        exact ⟨x.side, by cases x; dsimp at htri ⊢; subst htri; rfl⟩
      · rintro ⟨s, rfl⟩; rfl
    have hinj : Function.Injective (fun s : Fin 3 => (⟨d.tri, s⟩ : HullDart q)) := by
      intro s₁ s₂ h; cases h; rfl
    simp [faceLen, horb, Finset.card_image_of_injective _ hinj]
  have htri_props : ∀ t : HullTriangle q,
      StrictlyConvexSphPoly (faceCyclePoly q M ⟨t, 0⟩) ∧
      faceClosedSet q M ⟨t, 0⟩ = triClosedSet hq_inj t ∧
      faceOpenSet q M ⟨t, 0⟩ = triOpenSet hq_inj t := by
    intro t
    have hlen : faceLen M ⟨t, 0⟩ = 3 := hlen3 ⟨t, 0⟩
    let v : Fin 3 → UnitSphere := fun k => faceCyclePoly q M ⟨t, 0⟩ (Fin.cast hlen.symm k)
    have hv0 : v 0 = q (triV0 hq_inj t) := by
      dsimp [v, faceCyclePoly, faceCycleVerts]
      simp [M, activeCoreHullMap, hullTriMap, hullSrc]
    have hv1 : v 1 = q (triV1 hq_inj t) := by
      dsimp [v, faceCyclePoly, faceCycleVerts]
      rw [hnext_pow]
      simp [M, activeCoreHullMap, hullTriMap, hullSrc]
    have hv2 : v 2 = q (triV2 hq_inj t) := by
      dsimp [v, faceCyclePoly, faceCycleVerts]
      rw [hnext_pow]
      simp [M, activeCoreHullMap, hullTriMap, hullSrc]
    have hp3 := positiveSphericalTriangle_poly_props (tri_isPositiveSphericalTriangle hq_inj t)
      v hv0 hv1 hv2
    have hcast := poly_cast_props hlen (faceCyclePoly q M ⟨t, 0⟩)
    exact ⟨hcast.1.mp hp3.1, hcast.2.1.symm.trans hp3.2.1, hcast.2.2.symm.trans hp3.2.2⟩
  refine
    { M := M
      hconn := hullTriMap_isConnected hq_inj hball
      heuler := hullTriMap_euler_eq_two hq_inj hball
      hcontact_sub := fun _ _ hij => activeCore_contact_edge_has_dart hp hij
      hface_convex := ?_
      hface_cover := ?_
      hface_disjoint := ?_ }
  · intro d
    have hsc : M.facePerm.SameCycle ⟨d.tri, 0⟩ d := (hsame_iff _ _).mpr rfl
    exact (faceCyclePoly_sameCycle_props q M hsc).1 (htri_props d.tri).1
  · refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← iUnion_triClosedSet_eq_univ hq_inj hball]
    intro r hr
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hr
    refine Set.mem_iUnion.mpr ⟨⟨t, 0⟩, ?_⟩
    rw [(htri_props t).2.1]
    exact ht
  · intro d₁ d₂ hnot
    have hne : d₁.tri ≠ d₂.tri := fun h => hnot ((hsame_iff d₁ d₂).mpr h)
    have h1 : faceOpenSet q M d₁ = triOpenSet hq_inj d₁.tri := by
      have hsc : M.facePerm.SameCycle ⟨d₁.tri, 0⟩ d₁ := (hsame_iff _ _).mpr rfl
      rw [(faceCyclePoly_sameCycle_props q M hsc).2.2, (htri_props d₁.tri).2.2]
    have h2 : faceOpenSet q M d₂ = triOpenSet hq_inj d₂.tri := by
      have hsc : M.facePerm.SameCycle ⟨d₂.tri, 0⟩ d₂ := (hsame_iff _ _).mpr rfl
      rw [(faceCyclePoly_sameCycle_props q M hsc).2.2, (htri_props d₂.tri).2.2]
    rw [h1, h2]
    exact pairwise_disjoint_openTriangles hq_inj hne

end

end TammesContactGraphs.GlobalOpt
