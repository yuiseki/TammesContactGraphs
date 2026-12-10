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

private lemma initialGeometricFaceMap_face_props {p : Fin 17 → UnitSphere}
    (hp : IsMinEdgeOptimal17 p) :
    (∀ d : HullDart (activeCorePts p),
      StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) (activeCoreHullMap hp) d)) ∧
    ((⋃ d : HullDart (activeCorePts p),
      faceClosedSet (activeCorePts p) (activeCoreHullMap hp) d) = Set.univ) ∧
    (∀ d₁ d₂ : HullDart (activeCorePts p),
      ¬ (activeCoreHullMap hp).facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet (activeCorePts p) (activeCoreHullMap hp) d₁)
        (faceOpenSet (activeCorePts p) (activeCoreHullMap hp) d₂)) := by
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
  refine ⟨?_, ?_, ?_⟩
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

/-- The initial convex-hull triangulation `activeCoreHullMap hp` satisfies all persistent
`GeometricFaceMap` invariants. -/
noncomputable def initialGeometricFaceMap {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    GeometricFaceMap (activeCorePts p) uOpt17 (HullDart (activeCorePts p)) :=
  { M := activeCoreHullMap hp
    hconn := hullTriMap_isConnected (activeCorePts_injective hp) (activeCore_ball_subset_convexHull hp)
    heuler := hullTriMap_euler_eq_two (activeCorePts_injective hp) (activeCore_ball_subset_convexHull hp)
    hcontact_sub := fun _ _ hij => activeCore_contact_edge_has_dart hp hij
    hface_convex := (initialGeometricFaceMap_face_props hp).1
    hface_cover := (initialGeometricFaceMap_face_props hp).2.1
    hface_disjoint := (initialGeometricFaceMap_face_props hp).2.2 }

/-! ## Section 7: Rotation Polar Order & Merged Corner Positivity (Checkpoint B-2c) -/

lemma src_eq_of_rot_sameCycle {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) {d₀ x : D} (h : M.rot.SameCycle d₀ x) : M.src x = M.src d₀ := by
  rcases h with ⟨z, rfl⟩
  have hpow : ∀ n : ℕ, M.src ((M.rot ^ n) d₀) = M.src d₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.src_rot, ih]
  have hinv : ∀ y : D, M.src (M.rot.symm y) = M.src y := by
    intro y
    have := M.src_rot (M.rot.symm y)
    simpa using this.symm
  have hneg : ∀ n : ℕ, M.src ((M.rot ^ (-(n : ℤ))) d₀) = M.src d₀ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, neg_add, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one,
        Equiv.Perm.inv_def, hinv, ih]
  cases z with
  | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using hpow n
  | negSucc n =>
    rw [Int.negSucc_eq]
    have := hneg (n + 1)
    push_cast at this
    exact this

lemma rotOrbit_eq_src_filter {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d₀ : D) :
    (letI := Classical.decPred (fun x : D => M.rot.SameCycle d₀ x);
      Finset.univ.filter (fun x => M.rot.SameCycle d₀ x)) =
    Finset.univ.filter (fun x : D => M.src x = M.src d₀) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨src_eq_of_rot_sameCycle M, fun hsrc => M.rot_transitive d₀ x hsrc.symm⟩

lemma rot_pow_vertexDeg_props {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d₀ : D) :
    (M.rot ^ M.vertexDeg (M.src d₀)) d₀ = d₀ ∧
    (∀ i j : Fin (M.vertexDeg (M.src d₀)), (M.rot ^ i.1) d₀ = (M.rot ^ j.1) d₀ → i = j) ∧
    (∀ x : D, M.src x = M.src d₀ ↔ ∃ i : Fin (M.vertexDeg (M.src d₀)), (M.rot ^ i.1) d₀ = x) := by
  have h := perm_pow_card_orbit M.rot d₀
  dsimp only at h
  have hcard : (letI := Classical.decPred (fun x : D => M.rot.SameCycle d₀ x)
      Finset.univ.filter (fun x => M.rot.SameCycle d₀ x)).card = M.vertexDeg (M.src d₀) := by
    rw [rotOrbit_eq_src_filter M d₀]
    rfl
  rw [hcard] at h
  refine ⟨h.1, h.2.1, fun x => ?_⟩
  rw [← h.2.2 x]
  exact ⟨fun hx => M.rot_transitive d₀ x hx.symm, src_eq_of_rot_sameCycle M⟩

lemma src_rot_pow {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d₀ : D) (k : ℕ) : M.src ((M.rot ^ k) d₀) = M.src d₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.src_rot, ih]

/-- Positive (counter-clockwise) tangent-plane polar angle ordering of the outgoing darts around
every vertex `v` in a combinatorial map `M` embedded via `q : Fin m → UnitSphere`. -/
def RotPolarOrdered {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    (q : Fin m → UnitSphere) (M : CombMap (Fin m) D) : Prop :=
  ∀ v : Fin m,
    ∃ (e₁ e₂ : Danzer17.E3) (d₀ : D) (θ : Fin (M.vertexDeg v) → ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ (q v).1 e₁ = 0 ∧ inner ℝ (q v).1 e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      sphericalCross e₁ e₂ = (q v).1 ∧
      (∀ y z : Danzer17.E3,
        inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
          inner ℝ y z - inner ℝ (q v).1 y * inner ℝ (q v).1 z) ∧
      M.src d₀ = v ∧
      (∀ i : Fin (M.vertexDeg v), θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
      (∀ i j : Fin (M.vertexDeg v), i < j → θ i < θ j) ∧
      (∀ i : Fin (M.vertexDeg v),
        Real.cos (θ i) =
          inner ℝ (sphericalTangent (q v) (q (M.src (M.inv ((M.rot ^ i.1) d₀))))) e₁ /
            ‖sphericalTangent (q v) (q (M.src (M.inv ((M.rot ^ i.1) d₀))))‖) ∧
      (∀ i : Fin (M.vertexDeg v),
        Real.sin (θ i) =
          inner ℝ (sphericalTangent (q v) (q (M.src (M.inv ((M.rot ^ i.1) d₀))))) e₂ /
            ‖sphericalTangent (q v) (q (M.src (M.inv ((M.rot ^ i.1) d₀))))‖)

lemma inner_sphericalTangent_of_orth {u a : UnitSphere} {e : Danzer17.E3}
    (hue : inner ℝ u.1 e = 0) :
    inner ℝ (sphericalTangent u a) e = inner ℝ a.1 e := by
  simp only [sphericalTangent, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hue,
    mul_zero, sub_zero]

/-- In a right-handed orthonormal tangent frame `(e₁, e₂)` at `u`, the triple product
`⟪a, b × u⟫` equals `‖t_a‖ * ‖t_b‖ * sin (θ_b - θ_a)`. -/
lemma inner_sphericalCross_frame_sin {u a b : UnitSphere} {e₁ e₂ : Danzer17.E3}
    (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hue1 : inner ℝ u.1 e₁ = 0) (hue2 : inner ℝ u.1 e₂ = 0) (he12 : inner ℝ e₁ e₂ = 0)
    (hcross : sphericalCross e₁ e₂ = u.1)
    (hproj : ∀ y z : Danzer17.E3,
      inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
        inner ℝ y z - inner ℝ u.1 y * inner ℝ u.1 z)
    {θ_a θ_b : ℝ}
    (ha_cos : Real.cos θ_a = inner ℝ (sphericalTangent u a) e₁ / ‖sphericalTangent u a‖)
    (ha_sin : Real.sin θ_a = inner ℝ (sphericalTangent u a) e₂ / ‖sphericalTangent u a‖)
    (hb_cos : Real.cos θ_b = inner ℝ (sphericalTangent u b) e₁ / ‖sphericalTangent u b‖)
    (hb_sin : Real.sin θ_b = inner ℝ (sphericalTangent u b) e₂ / ‖sphericalTangent u b‖) :
    inner ℝ a.1 (sphericalCross b.1 u.1) =
      ‖sphericalTangent u a‖ * ‖sphericalTangent u b‖ * Real.sin (θ_b - θ_a) := by
  have hu1 : inner ℝ u.1 u.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, u.2, one_pow]
  have he1_sq : inner ℝ e₁ e₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, he1, one_pow]
  have he2_sq : inner ℝ e₂ e₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, he2, one_pow]
  have hexpand : ∀ y : Danzer17.E3,
      y = (inner ℝ u.1 y) • u.1 + (inner ℝ y e₁) • e₁ + (inner ℝ y e₂) • e₂ := by
    intro y
    set w := y - ((inner ℝ u.1 y) • u.1 + (inner ℝ y e₁) • e₁ + (inner ℝ y e₂) • e₂)
    have hnorm : inner ℝ w w = 0 := by
      have hpy := hproj y y
      have he1u : inner ℝ e₁ u.1 = 0 := by rw [real_inner_comm]; exact hue1
      have he2u : inner ℝ e₂ u.1 = 0 := by rw [real_inner_comm]; exact hue2
      have he21 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm]; exact he12
      simp only [w, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, hu1, he1_sq, he2_sq,
        hue1, hue2, he12, he1u, he2u, he21]
      rw [real_inner_comm e₁ y, real_inner_comm e₂ y, real_inner_comm y u.1] at hpy ⊢
      linarith
    have hw0 : w = 0 := inner_self_eq_zero.mp hnorm
    exact sub_eq_zero.mp hw0
  have htriple : inner ℝ a.1 (sphericalCross b.1 u.1) =
      inner ℝ a.1 e₁ * inner ℝ b.1 e₂ - inner ℝ a.1 e₂ * inner ℝ b.1 e₁ := by
    rw [inner_sphericalCross_triple']
    conv_lhs => rw [hexpand a.1, hexpand b.1]
    simp only [sphericalCross_add_left, sphericalCross_add_right, sphericalCross_smul_left,
      sphericalCross_smul_right, inner_add_right, inner_smul_right,
      inner_sphericalCross_self_left, inner_sphericalCross_self_right,
      sphericalCross_self, inner_zero_right, mul_zero, add_zero, zero_add]
    rw [sphericalCross_anticomm e₂ e₁, inner_neg_right, hcross, hu1]
    ring
  have hta_ne : ‖sphericalTangent u a‖ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at ha_cos ha_sin
    have h1 := Real.sin_sq_add_cos_sq θ_a
    rw [ha_cos, ha_sin] at h1
    norm_num at h1
  have htb_ne : ‖sphericalTangent u b‖ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hb_cos hb_sin
    have h1 := Real.sin_sq_add_cos_sq θ_b
    rw [hb_cos, hb_sin] at h1
    norm_num at h1
  have ha1 : inner ℝ a.1 e₁ = ‖sphericalTangent u a‖ * Real.cos θ_a := by
    rw [← inner_sphericalTangent_of_orth hue1, ha_cos, mul_div_cancel₀ _ hta_ne]
  have ha2 : inner ℝ a.1 e₂ = ‖sphericalTangent u a‖ * Real.sin θ_a := by
    rw [← inner_sphericalTangent_of_orth hue2, ha_sin, mul_div_cancel₀ _ hta_ne]
  have hb1 : inner ℝ b.1 e₁ = ‖sphericalTangent u b‖ * Real.cos θ_b := by
    rw [← inner_sphericalTangent_of_orth hue1, hb_cos, mul_div_cancel₀ _ htb_ne]
  have hb2 : inner ℝ b.1 e₂ = ‖sphericalTangent u b‖ * Real.sin θ_b := by
    rw [← inner_sphericalTangent_of_orth hue2, hb_sin, mul_div_cancel₀ _ htb_ne]
  rw [htriple, ha1, ha2, hb1, hb2, Real.sin_sub]
  ring

/-- The initial convex-hull triangulation `activeCoreHullMap hp` satisfies `RotPolarOrdered`. -/
lemma initial_rotPolarOrdered {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    RotPolarOrdered (activeCorePts p) (activeCoreHullMap hp) := by
  let q := activeCorePts p
  have hq_inj : Function.Injective q := activeCorePts_injective hp
  have hball := activeCore_ball_subset_convexHull hp
  let M := activeCoreHullMap hp
  intro v
  obtain ⟨d₀, hd₀_src⟩ := M.src_surj v
  obtain ⟨e₁', e₂', he1', he2', hve1', hve2', he12', hcross', _, hproj'⟩ :=
    exists_rightHanded_tangent_frame (q v)
  have hdst_eq : ∀ d : HullDart q, M.src (M.inv d) = hullDst hq_inj d := fun d =>
    (hullInvFun_spec hq_inj hball d).1
  have hpos_tri : ∀ d : HullDart q, M.src d = v →
      IsPositiveSphericalTriangle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d)) := by
    intro d hd
    have hsrc : hullSrc hq_inj d = v := hd
    rw [← hsrc]
    exact hullDart_tri_positive hq_inj d
  have hex_phi : ∀ d : HullDart q, M.src d = v →
      ∃ φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        Real.cos φ = inner ℝ (q (hullDst hq_inj d)).1 e₁' /
          ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖ ∧
        Real.sin φ = inner ℝ (q (hullDst hq_inj d)).1 e₂' /
          ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖ := by
    intro d hd
    exact exists_tangent_polarAngle (hpos_tri d hd).2.1 hproj'
  choose φ hφ_mem hφ_cos hφ_sin using hex_phi
  let φ₀ : ℝ := φ d₀ hd₀_src
  let e₁ : Danzer17.E3 := Real.cos φ₀ • e₁' + Real.sin φ₀ • e₂'
  let e₂ : Danzer17.E3 := (-Real.sin φ₀) • e₁' + Real.cos φ₀ • e₂'
  have he1'_sq : inner ℝ e₁' e₁' = 1 := by rw [real_inner_self_eq_norm_sq, he1', one_pow]
  have he2'_sq : inner ℝ e₂' e₂' = 1 := by rw [real_inner_self_eq_norm_sq, he2', one_pow]
  have he21' : inner ℝ e₂' e₁' = 0 := by rw [real_inner_comm]; exact he12'
  have he1 : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [e₁, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he1'_sq, he2'_sq, he12', he21']
      have hsc := Real.sin_sq_add_cos_sq φ₀
      nlinarith
    nlinarith [norm_nonneg e₁]
  have he2 : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [e₂, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he1'_sq, he2'_sq, he12', he21']
      have hsc := Real.sin_sq_add_cos_sq φ₀
      nlinarith
    nlinarith [norm_nonneg e₂]
  have hve1 : inner ℝ (q v).1 e₁ = 0 := by
    simp only [e₁, inner_add_right, inner_smul_right, hve1', hve2', mul_zero, add_zero]
  have hve2 : inner ℝ (q v).1 e₂ = 0 := by
    simp only [e₂, inner_add_right, inner_smul_right, hve1', hve2', mul_zero, add_zero]
  have he12 : inner ℝ e₁ e₂ = 0 := by
    simp only [e₁, e₂, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he1'_sq, he2'_sq, he12', he21']
    ring
  have hcross : sphericalCross e₁ e₂ = (q v).1 := by
    simp only [e₁, e₂, sphericalCross_add_left, sphericalCross_add_right,
      sphericalCross_smul_left, sphericalCross_smul_right, sphericalCross_self, smul_zero,
      add_zero, zero_add]
    rw [sphericalCross_anticomm e₂' e₁', smul_neg, hcross', smul_neg, neg_smul, neg_neg,
      smul_smul, smul_smul, ← add_smul]
    have hsc : Real.sin φ₀ * Real.sin φ₀ + Real.cos φ₀ * Real.cos φ₀ = 1 := by
      have := Real.sin_sq_add_cos_sq φ₀; nlinarith
    rw [hsc, one_smul]
  have hproj : ∀ y z : Danzer17.E3,
      inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
        inner ℝ y z - inner ℝ (q v).1 y * inner ℝ (q v).1 z := by
    intro y z
    rw [← hproj' y z]
    simp only [e₁, e₂, inner_add_right, inner_smul_right]
    have hring :
        (Real.cos φ₀ * inner ℝ y e₁' + Real.sin φ₀ * inner ℝ y e₂') *
            (Real.cos φ₀ * inner ℝ z e₁' + Real.sin φ₀ * inner ℝ z e₂') +
          (-Real.sin φ₀ * inner ℝ y e₁' + Real.cos φ₀ * inner ℝ y e₂') *
            (-Real.sin φ₀ * inner ℝ z e₁' + Real.cos φ₀ * inner ℝ z e₂') =
        (Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2) *
          (inner ℝ y e₁' * inner ℝ z e₁' + inner ℝ y e₂' * inner ℝ z e₂') := by ring
    rw [hring, Real.sin_sq_add_cos_sq, one_mul]
  let α : HullDart q → ℝ := fun d =>
    sphericalInteriorAngle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d))
  let k : ℕ := M.vertexDeg v
  let θ : Fin k → ℝ := fun i => ∑ j ∈ Finset.range i.1, α ((M.rot ^ j) d₀)
  have hsrc_pow : ∀ n : ℕ, M.src ((M.rot ^ n) d₀) = v := fun n =>
    (src_rot_pow M d₀ n).trans hd₀_src
  have hrot_dst : ∀ d : HullDart q, hullDst hq_inj (M.rot d) = hullThird hq_inj d := fun d =>
    hullDst_rot hq_inj hball d
  have hstep : ∀ n : ℕ,
      0 < α ((M.rot ^ n) d₀) ∧
      ∃ m : ℤ, α ((M.rot ^ n) d₀) =
        φ ((M.rot ^ (n + 1)) d₀) (hsrc_pow (n + 1)) - φ ((M.rot ^ n) d₀) (hsrc_pow n) +
          (m : ℝ) * (2 * Real.pi) := by
    intro n
    set dn := (M.rot ^ n) d₀
    have hdn_src : M.src dn = v := hsrc_pow n
    have hnext_eq : (M.rot ^ (n + 1)) d₀ = M.rot dn := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hdst_next : hullDst hq_inj ((M.rot ^ (n + 1)) d₀) = hullThird hq_inj dn := by
      rw [hnext_eq]; exact hrot_dst dn
    have hc_cos := hφ_cos ((M.rot ^ (n + 1)) d₀) (hsrc_pow (n + 1))
    have hc_sin := hφ_sin ((M.rot ^ (n + 1)) d₀) (hsrc_pow (n + 1))
    rw [hdst_next] at hc_cos hc_sin
    have hs := positiveSphericalTriangle_interiorAngle_step (hpos_tri dn hdn_src)
      hcross' hproj' (hφ_cos dn hdn_src) (hφ_sin dn hdn_src) hc_cos hc_sin
    exact ⟨hs.1, hs.2.2⟩
  have hsum_eq : (∑ j ∈ Finset.range k, α ((M.rot ^ j) d₀)) = 2 * Real.pi := by
    have hbij := rot_pow_vertexDeg_props M d₀
    rw [hd₀_src] at hbij
    have himg : Finset.univ.filter (fun d : HullDart q => hullSrc hq_inj d = v) =
        Finset.univ.image (fun i : Fin k => (M.rot ^ i.1) d₀) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact hbij.2.2 x
    have htot := hullTriMap_vertex_angle_sum_eq_two_pi hq_inj hball v
    rw [himg, Finset.sum_image (fun a _ b _ h => hbij.2.1 a b h)] at htot
    rw [← Fin.sum_univ_eq_sum_range (fun j => α ((M.rot ^ j) d₀)) k]
    exact htot
  have hθ_nonneg : ∀ i : Fin k, 0 ≤ θ i := fun i =>
    Finset.sum_nonneg fun j _ => le_of_lt (hstep j).1
  have hrange_lt : ∀ {a b : ℕ}, a < b →
      (∑ j ∈ Finset.range a, α ((M.rot ^ j) d₀)) < ∑ j ∈ Finset.range b, α ((M.rot ^ j) d₀) := by
    intro a b hab
    have hsub : Finset.range a ⊆ Finset.range b := Finset.range_mono (le_of_lt hab)
    rw [← Finset.sum_sdiff hsub]
    have hpos_diff : 0 < ∑ j ∈ Finset.range b \ Finset.range a, α ((M.rot ^ j) d₀) := by
      refine Finset.sum_pos' (fun j _ => le_of_lt (hstep j).1) ⟨a, ?_, (hstep a).1⟩
      simp [hab]
    linarith
  have hθ_lt : ∀ i : Fin k, θ i < 2 * Real.pi := fun i => by
    rw [← hsum_eq]; exact hrange_lt i.2
  have hθ_strict : ∀ i j : Fin k, i < j → θ i < θ j := fun i j hij =>
    hrange_lt hij
  have hθ_mod : ∀ n : ℕ, ∃ m : ℤ,
      (∑ j ∈ Finset.range n, α ((M.rot ^ j) d₀)) =
        (φ ((M.rot ^ n) d₀) (hsrc_pow n) - φ₀) + (m : ℝ) * (2 * Real.pi) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp [φ₀]
    | succ n ih =>
      obtain ⟨m₁, hm₁⟩ := ih
      obtain ⟨m₂, hm₂⟩ := (hstep n).2
      refine ⟨m₁ + m₂, ?_⟩
      rw [Finset.sum_range_succ, hm₁, hm₂]
      push_cast
      ring
  refine ⟨e₁, e₂, d₀, θ, he1, he2, hve1, hve2, he12, hcross, hproj, hd₀_src,
    fun i => ⟨hθ_nonneg i, hθ_lt i⟩, hθ_strict, ?_, ?_⟩
  · intro i
    obtain ⟨m, hm⟩ := hθ_mod i.1
    change Real.cos (∑ j ∈ Finset.range i.1, α ((M.rot ^ j) d₀)) = _
    rw [hm, Real.cos_add_int_mul_two_pi, Real.cos_sub, hdst_eq,
      hφ_cos _ (hsrc_pow i.1), hφ_sin _ (hsrc_pow i.1),
      inner_sphericalTangent_of_orth hve1]
    simp only [e₁, inner_add_right, inner_smul_right]
    ring
  · intro i
    obtain ⟨m, hm⟩ := hθ_mod i.1
    change Real.sin (∑ j ∈ Finset.range i.1, α ((M.rot ^ j) d₀)) = _
    rw [hm, Real.sin_add_int_mul_two_pi, Real.sin_sub, hdst_eq,
      hφ_cos _ (hsrc_pow i.1), hφ_sin _ (hsrc_pow i.1),
      inner_sphericalTangent_of_orth hve2]
    simp only [e₂, inner_add_right, inner_smul_right]
    ring

/-- Explicit characterization of `M'.rot` after deleting a non-loop edge `{d, M.inv d}`,
derived directly from `M'.src`, `M'.inv`, and `M'.facePerm`. -/
lemma deleteEdge_rot_eq {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (d : D) (_hloop : M.src d ≠ M.src (M.inv d))
    (M' : CombMap V {x : D // x ≠ d ∧ x ≠ M.inv d})
    (hinv : ∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, (M'.inv x).1 = M.inv x.1)
    (hfp : ∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d},
      (M'.facePerm x).1 =
        if M.facePerm x.1 = d then M.facePerm (M.inv d)
        else if M.facePerm x.1 = M.inv d then M.facePerm d
        else M.facePerm x.1)
    (y : {x : D // x ≠ d ∧ x ≠ M.inv d}) :
    (M'.rot y).1 =
      if M.rot y.1 = d then M.rot d
      else if M.rot y.1 = M.inv d then M.rot (M.inv d)
      else M.rot y.1 := by
  have hinv_inv : ∀ x : D, M.inv (M.inv x) = x := fun x => by
    calc M.inv (M.inv x) = (M.inv * M.inv) x := rfl
      _ = x := by rw [M.inv_inv, Equiv.Perm.one_apply]
  have hfp_inv : ∀ x : D, M.facePerm (M.inv x) = M.rot.symm x := fun x => by
    change M.rot.symm (M.inv (M.inv x)) = M.rot.symm x
    rw [hinv_inv]
  have hfp'_inv : ∀ z : {x : D // x ≠ d ∧ x ≠ M.inv d},
      M'.facePerm (M'.inv z) = M'.rot.symm z := fun z => by
    change M'.rot.symm (M'.inv (M'.inv z)) = M'.rot.symm z
    have h1 : M'.inv (M'.inv z) = z := by
      calc M'.inv (M'.inv z) = (M'.inv * M'.inv) z := rfl
        _ = z := by rw [M'.inv_inv, Equiv.Perm.one_apply]
    rw [h1]
  set z := M'.rot y
  have hy_eq : y.1 = (M'.rot.symm z).1 := by simp [z]
  have hstep : (M'.rot.symm z).1 =
      if M.rot.symm z.1 = d then M.rot.symm d
      else if M.rot.symm z.1 = M.inv d then M.rot.symm (M.inv d)
      else M.rot.symm z.1 := by
    rw [← hfp'_inv z, hfp (M'.inv z), hinv z, hfp_inv z.1, hfp_inv d]
    have hfd : M.facePerm d = M.rot.symm (M.inv d) := rfl
    rw [hfd]
  rw [← hy_eq] at hstep
  by_cases h1 : M.rot.symm z.1 = d
  · rw [ite_eq_left h1] at hstep
    have hmy : M.rot y.1 = d := by rw [hstep]; simp
    have hzd : z.1 = M.rot d := (Equiv.symm_apply_eq M.rot).mp h1
    rw [ite_eq_left hmy, hzd]
  · rw [ite_eq_right h1] at hstep
    by_cases h2 : M.rot.symm z.1 = M.inv d
    · rw [ite_eq_left h2] at hstep
      have hmy : M.rot y.1 = M.inv d := by rw [hstep]; simp
      have hmy_ne : M.rot y.1 ≠ d := by rw [hmy]; exact M.inv_ne d
      have hze : z.1 = M.rot (M.inv d) := (Equiv.symm_apply_eq M.rot).mp h2
      rw [ite_eq_right hmy_ne, ite_eq_left hmy, hze]
    · rw [ite_eq_right h2] at hstep
      have hmy : M.rot y.1 = z.1 := by rw [hstep]; simp
      have hmy_ne1 : M.rot y.1 ≠ d := by rw [hmy]; exact z.2.1
      have hmy_ne2 : M.rot y.1 ≠ M.inv d := by rw [hmy]; exact z.2.2
      rw [ite_eq_right hmy_ne1, ite_eq_right hmy_ne2, hmy]

/-- Deleting a non-loop edge `{d, M.inv d}` preserves `RotPolarOrdered`. -/
lemma deleteEdge_rotPolarOrdered {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hrot : RotPolarOrdered q M)
    (d : D) (hloop : M.src d ≠ M.src (M.inv d))
    (hd1 : 2 ≤ M.vertexDeg (M.src d)) (hd2 : 2 ≤ M.vertexDeg (M.src (M.inv d)))
    (M' : CombMap (Fin m) {x : D // x ≠ d ∧ x ≠ M.inv d})
    (hsrc : ∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, M'.src x = M.src x.1)
    (hinv : ∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, (M'.inv x).1 = M.inv x.1)
    (hfp : ∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d},
      (M'.facePerm x).1 =
        if M.facePerm x.1 = d then M.facePerm (M.inv d)
        else if M.facePerm x.1 = M.inv d then M.facePerm d
        else M.facePerm x.1) :
    RotPolarOrdered q M' := by
  have hrot_eq := deleteEdge_rot_eq M d hloop M' hinv hfp
  intro v
  obtain ⟨e₁, e₂, d₀, θ, he1, he2, hve1, hve2, he12, hcross, hproj, hd₀_src,
    hθ_mem, hθ_strict, hθ_cos, hθ_sin⟩ := hrot v
  by_cases hv : v = M.src d ∨ v = M.src (M.inv d)
  · -- Exactly one of `d` or `M.inv d` has source `v`
    obtain ⟨e_del, he_src, he_mem, he_only⟩ :
        ∃ e_del : D, M.src e_del = v ∧ (e_del = d ∨ e_del = M.inv d) ∧
          ∀ x : D, M.src x = v → (x ≠ d ∧ x ≠ M.inv d ↔ x ≠ e_del) := by
      rcases hv with rfl | rfl
      · refine ⟨d, rfl, Or.inl rfl, fun x hx => ?_⟩
        constructor
        · exact fun h => h.1
        · intro hne
          refine ⟨hne, fun h2 => hloop (hx.symm.trans (congrArg M.src h2))⟩
      · refine ⟨M.inv d, rfl, Or.inr rfl, fun x hx => ?_⟩
        constructor
        · exact fun h => h.2
        · intro hne
          refine ⟨fun h1 => hloop ((congrArg M.src h1).symm.trans hx), hne⟩
    have hdeg_ge : 2 ≤ M.vertexDeg v := by
      rcases hv with rfl | rfl
      · exact hd1
      · exact hd2
    have hdeg' : M'.vertexDeg v = M.vertexDeg v - 1 := by
      have hcard_sub :
          (Finset.univ.filter (fun x : {x : D // x ≠ d ∧ x ≠ M.inv d} => M'.src x = v)).card =
          ((Finset.univ.filter (fun x : D => M.src x = v)).erase e_del).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          have hxv : M.src x.1 = v := by rw [← hsrc x]; exact (Finset.mem_filter.mp hx).2
          exact Finset.mem_erase.mpr ⟨((he_only x.1 hxv).mp x.2),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
          have hxv : M.src x = v := (Finset.mem_filter.mp hmem).2
          refine ⟨⟨x, (he_only x hxv).mpr hne⟩, ?_, rfl⟩
          simp [hsrc, hxv]
      have he_in : e_del ∈ Finset.univ.filter (fun x : D => M.src x = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_src⟩
      change (Finset.univ.filter (fun x : {x : D // x ≠ d ∧ x ≠ M.inv d} => M'.src x = v)).card = _
      rw [hcard_sub, Finset.card_erase_of_mem he_in]
      rfl
    have hbij := rot_pow_vertexDeg_props M d₀
    rw [hd₀_src] at hbij
    obtain ⟨j₀, hj₀⟩ := (hbij.2.2 e_del).mp he_src
    have hrot_skip : ∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, M.src x.1 = v →
        (M'.rot x).1 = if M.rot x.1 = e_del then M.rot e_del else M.rot x.1 := by
      intro x hx
      rw [hrot_eq x]
      have hrx_src : M.src (M.rot x.1) = v := by rw [M.src_rot, hx]
      rcases he_mem with rfl | rfl
      · by_cases h1 : M.rot x.1 = e_del
        · simp [h1]
        · have h2 : M.rot x.1 ≠ M.inv e_del := fun heq =>
            hloop (he_src.trans (hrx_src.symm.trans (congrArg M.src heq)))
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1]
      · have h1 : M.rot x.1 ≠ d := fun heq =>
          hloop ((congrArg M.src heq).symm.trans (hrx_src.trans he_src.symm))
        by_cases h2 : M.rot x.1 = M.inv d
        · rw [ite_eq_right h1, ite_eq_left h2]
        · rw [ite_eq_right h1, ite_eq_right h2]
    let idx : Fin (M'.vertexDeg v) → Fin (M.vertexDeg v) := fun i =>
      if j₀.1 = 0 then ⟨i.1 + 1, by omega⟩
      else if i.1 < j₀.1 then ⟨i.1, by omega⟩
      else ⟨i.1 + 1, by omega⟩
    have hidx_ne : ∀ i : Fin (M'.vertexDeg v), idx i ≠ j₀ := by
      intro i
      dsimp [idx]
      split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
    have hidx_strict : ∀ i₁ i₂ : Fin (M'.vertexDeg v), i₁ < i₂ → idx i₁ < idx i₂ := by
      intro i₁ i₂ hlt
      dsimp [idx]
      split_ifs <;> simp only [Fin.lt_def] <;> omega
    have hmem_idx : ∀ i : Fin (M'.vertexDeg v),
        (M.rot ^ (idx i).1) d₀ ≠ d ∧ (M.rot ^ (idx i).1) d₀ ≠ M.inv d := by
      intro i
      have hsrc_i : M.src ((M.rot ^ (idx i).1) d₀) = v := (src_rot_pow M d₀ _).trans hd₀_src
      refine (he_only _ hsrc_i).mpr ?_
      intro heq
      rw [← hj₀] at heq
      exact hidx_ne i (hbij.2.1 _ _ heq)
    have hpos' : 0 < M'.vertexDeg v := by omega
    let d₀' : {x : D // x ≠ d ∧ x ≠ M.inv d} := ⟨(M.rot ^ (idx ⟨0, hpos'⟩).1) d₀, hmem_idx ⟨0, hpos'⟩⟩
    have hpow' : ∀ i : Fin (M'.vertexDeg v),
        ((M'.rot ^ i.1) d₀').1 = (M.rot ^ (idx i).1) d₀ := by
      intro i
      rcases i with ⟨n, hn⟩
      induction n with
      | zero => rfl
      | succ n ih =>
        have hn_lt : n < M'.vertexDeg v := by omega
        have ih' := ih hn_lt
        rw [pow_succ', Equiv.Perm.mul_apply, hrot_skip]
        · rw [ih']
          have hsrc_n : M.src ((M.rot ^ (idx ⟨n, hn_lt⟩).1) d₀) = v :=
            (src_rot_pow M d₀ _).trans hd₀_src
          by_cases hj0 : j₀.1 = 0
          · have h1 : (idx ⟨n, hn_lt⟩).1 = n + 1 := by simp [idx, hj0]
            have h2 : (idx ⟨n + 1, hn⟩).1 = n + 2 := by simp [idx, hj0]
            rw [h1, h2]
            have hne_del : M.rot ((M.rot ^ (n + 1)) d₀) ≠ e_del := by
              rw [← hj₀, ← Equiv.Perm.mul_apply, ← pow_succ']
              intro heq
              have := hbij.2.1 ⟨n + 2, by omega⟩ j₀ heq
              have := congrArg Fin.val this; dsimp at this; omega
            rw [ite_eq_right hne_del, ← Equiv.Perm.mul_apply, ← pow_succ']
          · by_cases hlt : n + 1 < j₀.1
            · have h1 : (idx ⟨n, hn_lt⟩).1 = n := by simp [idx, hj0, show n < j₀.1 by omega]
              have h2 : (idx ⟨n + 1, hn⟩).1 = n + 1 := by simp [idx, hj0, hlt]
              rw [h1, h2]
              have hne_del : M.rot ((M.rot ^ n) d₀) ≠ e_del := by
                rw [← hj₀, ← Equiv.Perm.mul_apply, ← pow_succ']
                intro heq
                have := hbij.2.1 ⟨n + 1, by omega⟩ j₀ heq
                have := congrArg Fin.val this; dsimp at this; omega
              rw [ite_eq_right hne_del, ← Equiv.Perm.mul_apply, ← pow_succ']
            · by_cases heq_j : n + 1 = j₀.1
              · have h1 : (idx ⟨n, hn_lt⟩).1 = n := by simp [idx, hj0, show n < j₀.1 by omega]
                have h2 : (idx ⟨n + 1, hn⟩).1 = n + 2 := by simp [idx, hj0, hlt]
                rw [h1, h2]
                have hhit : M.rot ((M.rot ^ n) d₀) = e_del := by
                  rw [← hj₀, ← Equiv.Perm.mul_apply, ← pow_succ', heq_j]
                rw [ite_eq_left hhit, ← hj₀, ← Equiv.Perm.mul_apply, ← pow_succ', ← heq_j]
              · have hgt : ¬ n < j₀.1 := by omega
                have h1 : (idx ⟨n, hn_lt⟩).1 = n + 1 := by simp [idx, hj0, hgt]
                have h2 : (idx ⟨n + 1, hn⟩).1 = n + 2 := by simp [idx, hj0, hlt]
                rw [h1, h2]
                have hne_del : M.rot ((M.rot ^ (n + 1)) d₀) ≠ e_del := by
                  rw [← hj₀, ← Equiv.Perm.mul_apply, ← pow_succ']
                  intro heq
                  have := hbij.2.1 ⟨n + 2, by omega⟩ j₀ heq
                  have := congrArg Fin.val this; dsimp at this; omega
                rw [ite_eq_right hne_del, ← Equiv.Perm.mul_apply, ← pow_succ']
        · rw [ih']; exact (src_rot_pow M d₀ _).trans hd₀_src
    refine ⟨e₁, e₂, d₀', fun i => θ (idx i), he1, he2, hve1, hve2, he12, hcross, hproj,
      by simp [d₀', hsrc, (src_rot_pow M d₀ _).trans hd₀_src],
      fun i => hθ_mem (idx i), fun i₁ i₂ h => hθ_strict _ _ (hidx_strict i₁ i₂ h), ?_, ?_⟩
    · intro i
      have hdst_i : M'.src (M'.inv ((M'.rot ^ i.1) d₀')) =
          M.src (M.inv ((M.rot ^ (idx i).1) d₀)) := by
        rw [hsrc, hinv, hpow' i]
      rw [hdst_i]
      exact hθ_cos (idx i)
    · intro i
      have hdst_i : M'.src (M'.inv ((M'.rot ^ i.1) d₀')) =
          M.src (M.inv ((M.rot ^ (idx i).1) d₀)) := by
        rw [hsrc, hinv, hpow' i]
      rw [hdst_i]
      exact hθ_sin (idx i)
  · -- Neither `d` nor `M.inv d` has source `v`
    push Not at hv
    have hmem_v : ∀ x : D, M.src x = v → x ≠ d ∧ x ≠ M.inv d := fun x hx =>
      ⟨fun h1 => hv.1 (hx.symm.trans (congrArg M.src h1)),
       fun h2 => hv.2 (hx.symm.trans (congrArg M.src h2))⟩
    have hdeg' : M'.vertexDeg v = M.vertexDeg v := by
      change (Finset.univ.filter (fun x : {x : D // x ≠ d ∧ x ≠ M.inv d} => M'.src x = v)).card =
        (Finset.univ.filter (fun x : D => M.src x = v)).card
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hsrc x]; exact (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro x hx
        have hxv : M.src x = v := (Finset.mem_filter.mp hx).2
        exact ⟨⟨x, hmem_v x hxv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsrc]; exact hxv⟩, rfl⟩
    let d₀' : {x : D // x ≠ d ∧ x ≠ M.inv d} := ⟨d₀, hmem_v d₀ hd₀_src⟩
    have hpow' : ∀ n : ℕ, ((M'.rot ^ n) d₀').1 = (M.rot ^ n) d₀ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hrot_eq, ih]
        have hsrc_r : M.src (M.rot ((M.rot ^ n) d₀)) = v := by
          rw [M.src_rot, src_rot_pow, hd₀_src]
        have hne := hmem_v _ hsrc_r
        rw [ite_eq_right hne.1, ite_eq_right hne.2, ← Equiv.Perm.mul_apply, ← pow_succ']
    refine ⟨e₁, e₂, d₀', fun i => θ (Fin.cast hdeg' i), he1, he2, hve1, hve2, he12, hcross, hproj,
      by simp [d₀', hsrc, hd₀_src],
      fun i => hθ_mem _, fun i₁ i₂ h => hθ_strict _ _ h, ?_, ?_⟩
    · intro i
      have hdst_i : M'.src (M'.inv ((M'.rot ^ i.1) d₀')) =
          M.src (M.inv ((M.rot ^ (Fin.cast hdeg' i).1) d₀)) := by
        rw [hsrc, hinv, hpow' i.1]; rfl
      rw [hdst_i]
      exact hθ_cos (Fin.cast hdeg' i)
    · intro i
      have hdst_i : M'.src (M'.inv ((M'.rot ^ i.1) d₀')) =
          M.src (M.inv ((M.rot ^ (Fin.cast hdeg' i).1) d₀)) := by
        rw [hsrc, hinv, hpow' i.1]; rfl
      rw [hdst_i]
      exact hθ_sin (Fin.cast hdeg' i)

/-- At an unshiftable vertex `v` of degree `≥ 3` (all contact neighbors present as darts),
deleting any non-contact outgoing dart `d` leaves a strictly convex merged corner (`< π`),
expressed as strict positivity of the triple product `⟪q w_prev, q w_next × q v⟫`. -/
lemma merged_corner_pos_of_rotPolarOrdered {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {u : ℝ} {M : CombMap (Fin m) D}
    (hrot : RotPolarOrdered q M)
    {v : Fin m} (hunshift : ¬ IsShiftable q u v)
    (hcontact_deg : 3 ≤ contactDeg q u v)
    (hcontact_sub : ∀ j ∈ contactNeighbors q u v, ∃ x : D, M.src x = v ∧ M.src (M.inv x) = j)
    {d : D} (hd_src : M.src d = v) (hd_noncontact : M.src (M.inv d) ∉ contactNeighbors q u v) :
    0 < inner ℝ (q (M.src (M.inv (M.rot.symm d)))).1
      (sphericalCross (q (M.src (M.inv (M.rot d)))).1 (q v).1) := by
  obtain ⟨e₁, e₂, d₀, θ, he1, he2, hve1, hve2, he12, hcross, hproj, hd₀_src,
    hθ_mem, hθ_strict, hθ_cos, hθ_sin⟩ := hrot v
  let k : ℕ := M.vertexDeg v
  have hbij := rot_pow_vertexDeg_props M d₀
  rw [hd₀_src] at hbij
  obtain ⟨j₀, hj₀⟩ := (hbij.2.2 d).mp hd_src
  let S : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k => M.src (M.inv ((M.rot ^ i.1) d₀)) ∈ contactNeighbors q u v)
  have hj₀_not_S : j₀ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hj₀]
    exact hd_noncontact
  have hS_surj : ∀ j ∈ contactNeighbors q u v, ∃ i ∈ S, M.src (M.inv ((M.rot ^ i.1) d₀)) = j := by
    intro j hj
    obtain ⟨x, hxv, hxj⟩ := hcontact_sub j hj
    obtain ⟨i, hi⟩ := (hbij.2.2 x).mp hxv
    refine ⟨i, ?_, by rw [hi]; exact hxj⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hi, hxj]
    exact hj
  have hS_card_ge : 3 ≤ S.card := by
    have hle : (contactNeighbors q u v).card ≤ S.card := by
      have hsub : contactNeighbors q u v ⊆ S.image (fun i : Fin k => M.src (M.inv ((M.rot ^ i.1) d₀))) := by
        intro j hj
        obtain ⟨i, hiS, hij⟩ := hS_surj j hj
        exact Finset.mem_image.mpr ⟨i, hiS, hij⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact hcontact_deg.trans hle
  have hk_ge : 4 ≤ k := by
    have hsub : insert j₀ S ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hj₀_not_S, Finset.card_fin] at hle
    omega
  let r : ℕ := S.card
  have hr_pos : 1 ≤ r := by omega
  let emb : Fin r ↪o Fin k := S.orderEmbOfFin rfl
  let b : Fin r → Fin m := fun t => M.src (M.inv ((M.rot ^ (emb t).1) d₀))
  let θc : Fin r → ℝ := fun t => θ (emb t)
  have hgaps := unshiftable_consecutive_angle_lt_pi hunshift e₁ e₂ he1 he2 hve1 hve2 he12 hr_pos
    b (fun t => (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl t)).2)
    (fun j hj => by
      obtain ⟨i, hiS, hij⟩ := hS_surj j hj
      have hrange : i ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hiS
      obtain ⟨t, ht⟩ := hrange
      exact ⟨t, by simp [b, ht, hij]⟩)
    θc (fun t => hθ_mem (emb t)) (fun t => hθ_cos (emb t)) (fun t => hθ_sin (emb t))
    (fun t₁ t₂ hlt => le_of_lt (hθ_strict _ _ (emb.strictMono hlt)))
  let j_prev : Fin k := ⟨(j₀.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  let j_next : Fin k := ⟨(j₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hprev_eq : (M.rot ^ j_prev.1) d₀ = M.rot.symm d := by
    apply M.rot.injective
    rw [Equiv.apply_symm_apply, ← hj₀, ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases h0 : j₀.1 = 0
    · have hp : j_prev.1 = k - 1 := by
        dsimp [j_prev]
        rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
      rw [hp, show k - 1 + 1 = k by omega, hbij.1, h0, pow_zero, Equiv.Perm.one_apply]
    · have hp : j_prev.1 = j₀.1 - 1 := by
        dsimp [j_prev]
        have h1 : j₀.1 + k - 1 = k + (j₀.1 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j₀.1 - 1 < k)]
      rw [hp, show j₀.1 - 1 + 1 = j₀.1 by omega]
  have hnext_eq : (M.rot ^ j_next.1) d₀ = M.rot d := by
    rw [← hj₀, ← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hlast : j₀.1 + 1 < k
    · have hn : j_next.1 = j₀.1 + 1 := by simp [j_next, Nat.mod_eq_of_lt hlast]
      rw [hn]
    · have hjk : j₀.1 + 1 = k := by omega
      have hn : j_next.1 = 0 := by simp [j_next, hjk]
      rw [hn, hjk, hbij.1, pow_zero, Equiv.Perm.one_apply]
  have hsin_eq := inner_sphericalCross_frame_sin he1 he2 hve1 hve2 he12 hcross hproj
    (hθ_cos j_prev) (hθ_sin j_prev) (hθ_cos j_next) (hθ_sin j_next)
  rw [hprev_eq, hnext_eq] at hsin_eq
  rw [hsin_eq]
  have hta_pos : 0 < ‖sphericalTangent (q v) (q (M.src (M.inv (M.rot.symm d))))‖ := by
    rw [norm_pos_iff]
    intro h0
    have hc := hθ_cos j_prev
    have hs := hθ_sin j_prev
    rw [hprev_eq, h0, norm_zero, div_zero] at hc hs
    have h1 := Real.sin_sq_add_cos_sq (θ j_prev)
    rw [hc, hs] at h1
    norm_num at h1
  have htb_pos : 0 < ‖sphericalTangent (q v) (q (M.src (M.inv (M.rot d))))‖ := by
    rw [norm_pos_iff]
    intro h0
    have hc := hθ_cos j_next
    have hs := hθ_sin j_next
    rw [hnext_eq, h0, norm_zero, div_zero] at hc hs
    have h1 := Real.sin_sq_add_cos_sq (θ j_next)
    rw [hc, hs] at h1
    norm_num at h1
  refine mul_pos (mul_pos hta_pos htb_pos) ?_
  -- Prove `0 < Real.sin (θ j_next - θ j_prev)` by comparing with the enclosing contact gap `< π`
  have hθ_mono : ∀ a b : Fin k, a ≤ b → θ a ≤ θ b := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hθ_strict a b hlt)
  have hwrap_lt : 2 * Real.pi + θ (emb ⟨0, hr_pos⟩) - θ (emb ⟨r - 1, by omega⟩) < Real.pi :=
    hgaps.2
  have hemb_ne : ∀ t : Fin r, emb t ≠ j₀ := fun t heq =>
    hj₀_not_S (heq ▸ S.orderEmbOfFin_mem rfl t)
  by_cases h0 : j₀.1 = 0
  · have hp : j_prev = ⟨k - 1, by omega⟩ := by
      ext; dsimp [j_prev]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    have hn : j_next = ⟨1, by omega⟩ := by
      ext; dsimp [j_next]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k)]
    have hle_next : j_next ≤ emb ⟨0, hr_pos⟩ := by
      have hne0 := hemb_ne ⟨0, hr_pos⟩
      have hval : (emb ⟨0, hr_pos⟩).1 ≠ 0 := by intro h; exact hne0 (Fin.ext (by omega))
      rw [hn]; exact Fin.le_def.mpr (by dsimp; omega)
    have hle_prev : emb ⟨r - 1, by omega⟩ ≤ j_prev := by
      rw [hp]; exact Fin.le_def.mpr (by have := (emb ⟨r - 1, by omega⟩).2; dsimp; omega)
    have hΔ_pos : 0 < 2 * Real.pi + θ j_next - θ j_prev := by
      linarith [(hθ_mem j_next).1, (hθ_mem j_prev).2]
    have hΔ_lt : 2 * Real.pi + θ j_next - θ j_prev < Real.pi := by
      linarith [hθ_mono _ _ hle_next, hθ_mono _ _ hle_prev, hwrap_lt]
    have hsin_shift : Real.sin (θ j_next - θ j_prev) =
        Real.sin (2 * Real.pi + θ j_next - θ j_prev) := by
      rw [show 2 * Real.pi + θ j_next - θ j_prev = (θ j_next - θ j_prev) + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    rw [hsin_shift]
    exact Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_lt
  · by_cases hlast : j₀.1 = k - 1
    · have hp : j_prev = ⟨k - 2, by omega⟩ := by
        ext; dsimp [j_prev]
        have h1 : j₀.1 + k - 1 = k + (k - 2) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k - 2 < k)]
      have hn : j_next = ⟨0, by omega⟩ := by
        ext; dsimp [j_next]
        rw [show j₀.1 + 1 = k by omega, Nat.mod_self]
      have hle_next : j_next ≤ emb ⟨0, hr_pos⟩ := by
        rw [hn]; exact Fin.le_def.mpr (Nat.zero_le _)
      have hle_prev : emb ⟨r - 1, by omega⟩ ≤ j_prev := by
        have hnelast := hemb_ne ⟨r - 1, by omega⟩
        have hval : (emb ⟨r - 1, by omega⟩).1 ≠ k - 1 := by
          intro h; exact hnelast (Fin.ext (by omega))
        rw [hp]; exact Fin.le_def.mpr (by have := (emb ⟨r - 1, by omega⟩).2; dsimp; omega)
      have hΔ_pos : 0 < 2 * Real.pi + θ j_next - θ j_prev := by
        linarith [(hθ_mem j_next).1, (hθ_mem j_prev).2]
      have hΔ_lt : 2 * Real.pi + θ j_next - θ j_prev < Real.pi := by
        linarith [hθ_mono _ _ hle_next, hθ_mono _ _ hle_prev, hwrap_lt]
      have hsin_shift : Real.sin (θ j_next - θ j_prev) =
          Real.sin (2 * Real.pi + θ j_next - θ j_prev) := by
        rw [show 2 * Real.pi + θ j_next - θ j_prev = (θ j_next - θ j_prev) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
      rw [hsin_shift]
      exact Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_lt
    · -- Interior case: `0 < j₀.1 < k - 1`, so `j_prev = j₀ - 1 < j₀ < j₀ + 1 = j_next`
      have hp : j_prev = ⟨j₀.1 - 1, by omega⟩ := by
        ext; dsimp [j_prev]
        have h1 : j₀.1 + k - 1 = k + (j₀.1 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j₀.1 - 1 < k)]
      have hn : j_next = ⟨j₀.1 + 1, by omega⟩ := by
        ext; dsimp [j_next]; rw [Nat.mod_eq_of_lt (by omega : j₀.1 + 1 < k)]
      have hΔ_pos : 0 < θ j_next - θ j_prev := by
        have hlt : j_prev < j_next := by rw [hp, hn]; exact Fin.mk_lt_mk.mpr (by omega)
        linarith [hθ_strict j_prev j_next hlt]
      have hΔ_lt : θ j_next - θ j_prev < Real.pi := by
        by_cases hex_lt : ∃ t : Fin r, emb t < j₀
        · by_cases hex_gt : ∃ t : Fin r, j₀ < emb t
          · let Tlt := Finset.univ.filter (fun t : Fin r => emb t < j₀)
            have hTlt_ne : Tlt.Nonempty := by
              obtain ⟨t, ht⟩ := hex_lt
              exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
            let tmax : Fin r := Tlt.max' hTlt_ne
            have htmax_lt : emb tmax < j₀ := (Finset.mem_filter.mp (Finset.max'_mem Tlt hTlt_ne)).2
            have htmax_not_last : tmax.1 + 1 < r := by
              obtain ⟨t2, ht2⟩ := hex_gt
              by_contra hge
              have hle_t : t2 ≤ tmax := by
                exact Fin.le_def.mpr (by omega)
              have := lt_trans (lt_of_lt_of_le ht2 (emb.monotone hle_t)) htmax_lt
              exact lt_irrefl _ this
            have hnext_gt : j₀ < emb ⟨tmax.1 + 1, htmax_not_last⟩ := by
              by_contra hle
              push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt
              · exact hemb_ne ⟨tmax.1 + 1, htmax_not_last⟩ heq
              · have hmem : (⟨tmax.1 + 1, htmax_not_last⟩ : Fin r) ∈ Tlt :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
                have hle_max := Finset.le_max' Tlt _ hmem
                have := Fin.le_def.mp hle_max
                dsimp at this
                omega
            have hle_prev : emb tmax ≤ j_prev := by
              rw [hp]; exact Fin.le_def.mpr (by have := Fin.lt_def.mp htmax_lt; dsimp; omega)
            have hle_next : j_next ≤ emb ⟨tmax.1 + 1, htmax_not_last⟩ := by
              rw [hn]; exact Fin.le_def.mpr (by have := Fin.lt_def.mp hnext_gt; dsimp; omega)
            have hgap := hgaps.1 tmax htmax_not_last
            linarith [hθ_mono _ _ hle_prev, hθ_mono _ _ hle_next, hgap]
          · -- All contact neighbors have `emb t < j₀`
            push Not at hex_gt
            have hlt_last : emb ⟨r - 1, by omega⟩ < j₀ :=
              lt_of_le_of_ne (hex_gt ⟨r - 1, by omega⟩) (hemb_ne ⟨r - 1, by omega⟩)
            have hle_prev : emb ⟨r - 1, by omega⟩ ≤ j_prev := by
              rw [hp]; exact Fin.le_def.mpr (by have := Fin.lt_def.mp hlt_last; dsimp; omega)
            linarith [hθ_mono _ _ hle_prev, (hθ_mem j_next).2,
              (hθ_mem (emb ⟨0, hr_pos⟩)).1, hwrap_lt]
        · -- All contact neighbors have `j₀ < emb t`
          push Not at hex_lt
          have hgt_first : j₀ < emb ⟨0, hr_pos⟩ :=
            lt_of_le_of_ne (hex_lt ⟨0, hr_pos⟩) (hemb_ne ⟨0, hr_pos⟩).symm
          have hle_next : j_next ≤ emb ⟨0, hr_pos⟩ := by
            rw [hn]; exact Fin.le_def.mpr (by have := Fin.lt_def.mp hgt_first; dsimp; omega)
          linarith [hθ_mono _ _ hle_next, (hθ_mem j_prev).1,
            (hθ_mem (emb ⟨r - 1, by omega⟩)).2, hwrap_lt]
      exact Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_lt

/-! ## Section 8: Non-Contact Edge Deletion & Active Contact Map Construction (Checkpoints B-2d/e/f) -/

/-- Any point in a strictly convex face's closed spherical polygon that avoids `hullBadSet q`
lies in the open spherical polygon of that face. -/
lemma faceClosedSet_subset_open_of_not_bad {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D} {d : D}
    (hv : StrictlyConvexSphPoly (faceCyclePoly q M d))
    {r : UnitSphere} (hr : r ∈ faceClosedSet q M d) (hnbad : r ∉ hullBadSet q) :
    r ∈ faceOpenSet q M d := by
  intro k
  let L := faceLen M d
  have hL : 3 ≤ L := hv.1
  have hge : 0 ≤ inner ℝ r.1
      (sphericalCross (faceCyclePoly q M d k).1 (faceCyclePoly q M d (cycNext k)).1) := hr k
  have hex_j : ∃ j : Fin L, j ≠ k ∧ j ≠ cycNext k := by
    by_cases h0 : (⟨0, by omega⟩ : Fin L) ≠ k ∧ (⟨0, by omega⟩ : Fin L) ≠ cycNext k
    · exact ⟨⟨0, by omega⟩, h0⟩
    · by_cases h1 : (⟨1, by omega⟩ : Fin L) ≠ k ∧ (⟨1, by omega⟩ : Fin L) ≠ cycNext k
      · exact ⟨⟨1, by omega⟩, h1⟩
      · rcases not_and_or.mp h0 with h0' | h0' <;> rcases not_and_or.mp h1 with h1' | h1'
        all_goals
          simp only [not_ne_iff, Fin.ext_iff] at h0' h1'
          refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> intro heq <;> simp only [Fin.ext_iff] at heq <;> omega
  obtain ⟨j, hj1, hj2⟩ := hex_j
  have hpos := hv.2 k j hj1 hj2
  let a : Fin m := faceCycleVerts M d k
  let b : Fin m := faceCycleVerts M d (cycNext k)
  have hcross_ne : sphericalCross (q a).1 (q b).1 ≠ 0 := by
    intro h0
    change 0 < inner ℝ (faceCyclePoly q M d j).1 (sphericalCross (q a).1 (q b).1) at hpos
    rw [h0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hne : inner ℝ (sphericalCross (q a).1 (q b).1) r.1 ≠ 0 := by
    intro h0
    exact hnbad (Set.mem_iUnion.mpr ⟨⟨(a, b), hcross_ne⟩, h0⟩)
  rw [real_inner_comm] at hne
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- Deleting a single non-contact edge `{d, G.M.inv d}` from a `GeometricFaceMap` with
`RotPolarOrdered` yields a strictly smaller `GeometricFaceMap` with `RotPolarOrdered` on
`{x : D // x ≠ d ∧ x ≠ G.M.inv d}`. -/
private lemma perm_sameCycle_of_pow_eq {α : Type*} (f : Equiv.Perm α) {a b : α} {k : ℕ}
    (h : (f ^ k) a = b) : f.SameCycle a b :=
  ⟨(k : ℤ), by rw [zpow_natCast]; exact h⟩

lemma deleteEdge_geometricFaceMap {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (G : GeometricFaceMap (activeCorePts p) uOpt17 D)
    (hrot : RotPolarOrdered (activeCorePts p) G.M)
    (d : D)
    (hd_noncontact : G.M.src (G.M.inv d) ∉ contactNeighbors (activeCorePts p) uOpt17 (G.M.src d)) :
    ∃ G' : GeometricFaceMap (activeCorePts p) uOpt17 {x : D // x ≠ d ∧ x ≠ G.M.inv d},
      RotPolarOrdered (activeCorePts p) G'.M := by
  let q := activeCorePts p
  let u := uOpt17
  let M := G.M
  let e := M.inv d
  let D' := {x : D // x ≠ d ∧ x ≠ M.inv d}
  have he_inv : M.inv e = d := by
    calc M.inv e = (M.inv * M.inv) d := rfl
      _ = d := by rw [M.inv_inv, Equiv.Perm.one_apply]
  have he_ne_d : e ≠ d := M.inv_ne d
  have he_noncontact : M.src (M.inv e) ∉ contactNeighbors q u (M.src e) := by
    rw [he_inv]
    intro h
    exact hd_noncontact (contactNeighbors_symm.mp h)
  have hsrc_rot_symm : ∀ y : D, M.src (M.rot.symm y) = M.src y := fun y => by
    have := M.src_rot (M.rot.symm y)
    simpa using this.symm
  have hsrc_fp : ∀ x : D, M.src (M.facePerm x) = M.src (M.inv x) := fun x =>
    hsrc_rot_symm (M.inv x)
  have hL1 : 3 ≤ faceLen M d := (G.hface_convex d).1
  have hL2 : 3 ≤ faceLen M e := (G.hface_convex e).1
  have hloop : M.src d ≠ M.src e := by
    intro hEq
    have h01 : faceCyclePoly q M d ⟨0, by omega⟩ = faceCyclePoly q M d ⟨1, by omega⟩ := by
      simp only [faceCyclePoly, faceCycleVerts, pow_zero, Equiv.Perm.one_apply, pow_one, hsrc_fp]
      exact congrArg q hEq
    have hnext0 : cycNext (⟨0, by omega⟩ : Fin (faceLen M d)) = ⟨1, by omega⟩ := by
      ext; simp [cycNext, Nat.mod_eq_of_lt (by omega : 1 < faceLen M d)]
    have hconv_d : StrictlyConvexSphPoly (faceCyclePoly q M d) := G.hface_convex d
    have hpos := hconv_d.2 ⟨0, by omega⟩ ⟨2, by omega⟩
      (by intro h; simp [Fin.ext_iff] at h)
      (by rw [hnext0]; intro h; simp [Fin.ext_iff] at h)
    rw [hnext0, h01, sphericalCross_self, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hdeg_ge3 : ∀ v : Fin (activeVertices p uOpt17).card, 3 ≤ M.vertexDeg v := by
    intro v
    have hc3 : 3 ≤ contactDeg q u v := (activeCore_contactDeg_bounds hp v).1
    have hle : (contactNeighbors q u v).card ≤ M.vertexDeg v := by
      have hsub : contactNeighbors q u v ⊆
          (Finset.univ.filter (fun x : D => M.src x = v)).image (fun x => M.src (M.inv x)) := by
        intro j hj
        obtain ⟨x, hxv, hxj⟩ := G.hcontact_sub v j hj
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv⟩, hxj⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    exact hc3.trans hle
  have hd1 : 2 ≤ M.vertexDeg (M.src d) := by have := hdeg_ge3 (M.src d); omega
  have hd2 : 2 ≤ M.vertexDeg (M.src e) := by have := hdeg_ge3 (M.src e); omega
  have hVconn' : ∀ u₁ w₁ : Fin (activeVertices p uOpt17).card,
      Relation.ReflTransGen
        (fun a b => ∃ x : D', M.src x.1 = a ∧ M.src (M.inv x.1) = b) u₁ w₁ := by
    have hreach_lift : ∀ a b : Fin 17, ContactReachable p uOpt17 a b →
        ∀ (ha : a ∈ activeVertices p uOpt17) (hb : b ∈ activeVertices p uOpt17),
        Relation.ReflTransGen
          (fun x y => ∃ z : D', M.src z.1 = x ∧ M.src (M.inv z.1) = y)
          ((activeCoreEquiv p).symm ⟨a, ha⟩) ((activeCoreEquiv p).symm ⟨b, hb⟩) := by
      intro a b hr
      induction hr with
      | refl =>
        intro ha hb
        exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        intro ha hc
        have hb : b ∈ activeVertices p uOpt17 :=
          contactNeighbor_mem_activeVertices (contactNeighbors_symm.mp hbc)
        refine Relation.ReflTransGen.tail (ih ha hb) ?_
        set vb := (activeCoreEquiv p).symm ⟨b, hb⟩
        set vc := (activeCoreEquiv p).symm ⟨c, hc⟩
        have hvc_nbr : vc ∈ contactNeighbors q u vb := by
          rw [activeCore_mem_contactNeighbors_iff]
          simpa [vb, vc] using hbc
        obtain ⟨x, hx_src, hx_dst⟩ := G.hcontact_sub vb vc hvc_nbr
        have hx_ne_d : x ≠ d := by
          intro hxd
          rw [hxd] at hx_src hx_dst
          rw [hx_src, hx_dst] at hd_noncontact
          exact hd_noncontact hvc_nbr
        have hx_ne_e : x ≠ M.inv d := by
          intro hxe
          rw [hxe] at hx_src hx_dst
          rw [hx_src, hx_dst] at he_noncontact
          exact he_noncontact hvc_nbr
        exact ⟨⟨x, hx_ne_d, hx_ne_e⟩, hx_src, hx_dst⟩
    intro u₁ w₁
    simpa using hreach_lift (activeCoreEquiv p u₁).1 (activeCoreEquiv p w₁).1
      (minEdge_optimal17_active_connected hp _ (activeCoreEquiv p u₁).2 _ (activeCoreEquiv p w₁).2)
      (activeCoreEquiv p u₁).2 (activeCoreEquiv p w₁).2
  obtain ⟨hdiff_face, M', hsrc, hinv, hconn', _, _, heuler', hfp⟩ :=
    M.deleteEdge G.hconn G.heuler d hd1 hd2 hVconn'
  have hrot' : RotPolarOrdered q M' :=
    deleteEdge_rotPolarOrdered hrot d hloop hd1 hd2 M' hsrc hinv hfp
  have hcontact_sub' : ∀ i j : Fin (activeVertices p uOpt17).card,
      j ∈ contactNeighbors q u i → ∃ x : D', M'.src x = i ∧ M'.src (M'.inv x) = j := by
    intro i j hij
    obtain ⟨x, hx_src, hx_dst⟩ := G.hcontact_sub i j hij
    have hx_ne_d : x ≠ d := by
      intro hxd
      rw [hxd] at hx_src hx_dst
      rw [hx_src, hx_dst] at hd_noncontact
      exact hd_noncontact hij
    have hx_ne_e : x ≠ M.inv d := by
      intro hxe
      rw [hxe] at hx_src hx_dst
      rw [hx_src, hx_dst] at he_noncontact
      exact he_noncontact hij
    exact ⟨⟨x, hx_ne_d, hx_ne_e⟩, by rw [hsrc, hx_src], by rw [hsrc, hinv, hx_dst]⟩
  -- Untouched faces: darts not in the `d`-cycle or `e`-cycle of `M.facePerm`
  have huntouched_pow : ∀ (x : D'), ¬ M.facePerm.SameCycle d x.1 → ¬ M.facePerm.SameCycle e x.1 →
      ∀ k : ℕ, ((M'.facePerm ^ k) x).1 = (M.facePerm ^ k) x.1 := by
    intro x hnd hne k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hfp, ih]
      have hsc_next : M.facePerm.SameCycle x.1 (M.facePerm ((M.facePerm ^ k) x.1)) :=
        ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]⟩
      have h1 : M.facePerm ((M.facePerm ^ k) x.1) ≠ d := fun h =>
        hnd ((h ▸ hsc_next).symm)
      have h2 : M.facePerm ((M.facePerm ^ k) x.1) ≠ M.inv d := fun h =>
        hne ((h ▸ hsc_next).symm)
      rw [ite_eq_right h1, ite_eq_right h2, ← Equiv.Perm.mul_apply, ← pow_succ']
  have huntouched_sameCycle : ∀ (x y : D'),
      ¬ M.facePerm.SameCycle d x.1 → ¬ M.facePerm.SameCycle e x.1 →
      (M'.facePerm.SameCycle x y ↔ M.facePerm.SameCycle x.1 y.1) := by
    intro x y hnd hne
    constructor
    · intro hsc
      obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M' x y).mp hsc
      have hval : (M.facePerm ^ i.1) x.1 = y.1 := by
        rw [← huntouched_pow x hnd hne i.1, hi]
      exact ⟨(i.1 : ℤ), by simpa using hval⟩
    · intro hsc
      obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M x.1 y.1).mp hsc
      have hval : (M'.facePerm ^ i.1) x = y :=
        Subtype.ext ((huntouched_pow x hnd hne i.1).trans hi)
      exact ⟨(i.1 : ℤ), by simpa using hval⟩
  have huntouched_props : ∀ (x : D'),
      ¬ M.facePerm.SameCycle d x.1 → ¬ M.facePerm.SameCycle e x.1 →
      StrictlyConvexSphPoly (faceCyclePoly q M' x) ∧
      faceClosedSet q M' x = faceClosedSet q M x.1 ∧
      faceOpenSet q M' x = faceOpenSet q M x.1 := by
    intro x hnd hne
    have hlen_u : faceLen M' x = faceLen M x.1 := by
      unfold faceLen
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [mem_faceOrbitFinset_iff] at hy ⊢
        exact (huntouched_sameCycle x y hnd hne).mp hy
      · intro y₁ _ y₂ _ h; exact Subtype.ext h
      · intro z hz
        rw [mem_faceOrbitFinset_iff] at hz
        have hzd : z ≠ d := fun h => hnd ((h ▸ hz).symm)
        have hze : z ≠ M.inv d := fun h => hne ((h ▸ hz).symm)
        refine ⟨⟨z, hzd, hze⟩, ?_, rfl⟩
        rw [mem_faceOrbitFinset_iff]
        exact (huntouched_sameCycle x ⟨z, hzd, hze⟩ hnd hne).mpr hz
    have hpoly_u :
        (fun k : Fin (faceLen M x.1) => faceCyclePoly q M' x (Fin.cast hlen_u.symm k)) =
        faceCyclePoly q M x.1 := by
      funext k
      simp only [faceCyclePoly, faceCycleVerts, Fin.val_cast, hsrc, huntouched_pow x hnd hne k.1]
    have hc := poly_cast_props hlen_u (faceCyclePoly q M' x)
    rw [hpoly_u] at hc
    exact ⟨hc.1.mp (G.hface_convex x.1), hc.2.1.symm, hc.2.2.symm⟩
  -- Merged face starting at `d_start = M.facePerm d`
  have hfd_ne_d : M.facePerm d ≠ d := by
    intro h
    have hinj := facePerm_pow_inj M d (i := ⟨1, by omega⟩) (j := ⟨0, by omega⟩)
      (by simpa using h)
    simp [Fin.ext_iff] at hinj
  have hfd_ne_e : M.facePerm d ≠ M.inv d := fun h =>
    hdiff_face ⟨(1 : ℤ), by simpa using h⟩
  let d_start : D' := ⟨M.facePerm d, hfd_ne_d, hfd_ne_e⟩
  have hpow_first : ∀ k : ℕ, k < faceLen M d - 1 →
      ((M'.facePerm ^ k) d_start).1 = (M.facePerm ^ (k + 1)) d := by
    intro k
    induction k with
    | zero => intro _; simp [d_start]
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, hfp, ih (by omega)]
      have hstep : M.facePerm ((M.facePerm ^ (k + 1)) d) = (M.facePerm ^ (k + 2)) d := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      rw [hstep]
      have hne_d : (M.facePerm ^ (k + 2)) d ≠ d := by
        intro h
        have hinj := facePerm_pow_inj M d (i := ⟨k + 2, by omega⟩) (j := ⟨0, by omega⟩)
          (by simpa using h)
        simp [Fin.ext_iff] at hinj
      have hne_e : (M.facePerm ^ (k + 2)) d ≠ M.inv d := fun h =>
        hdiff_face (perm_sameCycle_of_pow_eq M.facePerm h)
      rw [ite_eq_right hne_d, ite_eq_right hne_e]
  have hpow_jump : ((M'.facePerm ^ (faceLen M d - 1)) d_start).1 = M.facePerm e := by
    have hsplit : faceLen M d - 1 = (faceLen M d - 2) + 1 := by omega
    rw [hsplit, pow_succ', Equiv.Perm.mul_apply, hfp, hpow_first (faceLen M d - 2) (by omega)]
    have hhit : M.facePerm ((M.facePerm ^ (faceLen M d - 2 + 1)) d) = d := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show faceLen M d - 2 + 1 + 1 = faceLen M d by omega,
        facePerm_pow_faceLen]
    rw [ite_eq_left hhit]
  have hpow_second : ∀ j : ℕ, j < faceLen M e - 1 →
      ((M'.facePerm ^ (faceLen M d - 1 + j)) d_start).1 = (M.facePerm ^ (j + 1)) e := by
    intro j
    induction j with
    | zero => intro _; simpa using hpow_jump
    | succ j ih =>
      intro hj
      rw [show faceLen M d - 1 + (j + 1) = (faceLen M d - 1 + j) + 1 by omega,
        pow_succ', Equiv.Perm.mul_apply, hfp, ih (by omega)]
      have hstep : M.facePerm ((M.facePerm ^ (j + 1)) e) = (M.facePerm ^ (j + 2)) e := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      rw [hstep]
      have hne_d : (M.facePerm ^ (j + 2)) e ≠ d := fun h =>
        hdiff_face (perm_sameCycle_of_pow_eq M.facePerm h).symm
      have hne_e : (M.facePerm ^ (j + 2)) e ≠ M.inv d := by
        intro h
        have hinj := facePerm_pow_inj M e (i := ⟨j + 2, by omega⟩) (j := ⟨0, by omega⟩)
          (by simpa using h)
        simp [Fin.ext_iff] at hinj
      rw [ite_eq_right hne_d, ite_eq_right hne_e]
  have hpow_wrap : (M'.facePerm ^ (faceLen M d + faceLen M e - 2)) d_start = d_start := by
    apply Subtype.ext
    have hsplit : faceLen M d + faceLen M e - 2 = (faceLen M d - 1 + (faceLen M e - 2)) + 1 := by
      omega
    rw [hsplit, pow_succ', Equiv.Perm.mul_apply, hfp, hpow_second (faceLen M e - 2) (by omega)]
    have hhit : M.facePerm ((M.facePerm ^ (faceLen M e - 2 + 1)) e) = e := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show faceLen M e - 2 + 1 + 1 = faceLen M e by omega,
        facePerm_pow_faceLen]
    rw [hhit, ite_eq_right he_ne_d, ite_eq_left rfl]
  have hpow_mod_merged : ∀ n : ℕ,
      (M'.facePerm ^ n) d_start =
        (M'.facePerm ^ (n % (faceLen M d + faceLen M e - 2))) d_start := by
    intro n
    set P := faceLen M d + faceLen M e - 2
    have hmul : ∀ m : ℕ, (M'.facePerm ^ (P * m)) d_start = d_start := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_wrap, ih]
    conv_lhs => rw [(Nat.div_add_mod n P).symm, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hmerged_sameCycle : ∀ x : D',
      M'.facePerm.SameCycle d_start x ↔
        M.facePerm.SameCycle d x.1 ∨ M.facePerm.SameCycle e x.1 := by
    intro x
    constructor
    · intro hsc
      obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M' d_start x).mp hsc
      set P := faceLen M d + faceLen M e - 2
      have hP : 0 < P := by omega
      set r := i.1 % P
      have hr_lt : r < P := Nat.mod_lt _ hP
      have hxr : ((M'.facePerm ^ r) d_start).1 = x.1 := by
        rw [← hpow_mod_merged i.1, hi]
      by_cases h1 : r < faceLen M d - 1
      · left
        rw [hpow_first r h1] at hxr
        exact perm_sameCycle_of_pow_eq M.facePerm hxr
      · right
        have h2 : r - (faceLen M d - 1) < faceLen M e - 1 := by omega
        have hsum : faceLen M d - 1 + (r - (faceLen M d - 1)) = r := by omega
        rw [← hsum, hpow_second _ h2] at hxr
        exact perm_sameCycle_of_pow_eq M.facePerm hxr
    · rintro (hsc | hsc)
      · obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M d x.1).mp hsc
        have hi0 : i.1 ≠ 0 := by
          intro h0; rw [h0, pow_zero, Equiv.Perm.one_apply] at hi; exact x.2.1 hi.symm
        have hval : ((M'.facePerm ^ (i.1 - 1)) d_start).1 = x.1 := by
          rw [hpow_first (i.1 - 1) (by omega), show i.1 - 1 + 1 = i.1 by omega, hi]
        exact perm_sameCycle_of_pow_eq M'.facePerm (Subtype.ext hval)
      · obtain ⟨j, hj⟩ := (facePerm_sameCycle_iff_exists_pow M e x.1).mp hsc
        have hj0 : j.1 ≠ 0 := by
          intro h0; rw [h0, pow_zero, Equiv.Perm.one_apply] at hj; exact x.2.2 hj.symm
        have hval : ((M'.facePerm ^ (faceLen M d - 1 + (j.1 - 1))) d_start).1 = x.1 := by
          rw [hpow_second (j.1 - 1) (by omega), show j.1 - 1 + 1 = j.1 by omega, hj]
        exact perm_sameCycle_of_pow_eq M'.facePerm (Subtype.ext hval)
  have hlen_m : faceLen M' d_start = faceLen M d + faceLen M e - 2 := by
    set P := faceLen M d + faceLen M e - 2
    let f : Fin P → D' := fun k => (M'.facePerm ^ k.1) d_start
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ heq
      have hval : ((M'.facePerm ^ k₁.1) d_start).1 = ((M'.facePerm ^ k₂.1) d_start).1 :=
        congrArg Subtype.val heq
      by_cases h1 : k₁.1 < faceLen M d - 1
      · by_cases h2 : k₂.1 < faceLen M d - 1
        · rw [hpow_first k₁.1 h1, hpow_first k₂.1 h2] at hval
          have := facePerm_pow_inj M d (i := ⟨k₁.1 + 1, by omega⟩) (j := ⟨k₂.1 + 1, by omega⟩) hval
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
        · have h2' : k₂.1 - (faceLen M d - 1) < faceLen M e - 1 := by omega
          have hsum2 : faceLen M d - 1 + (k₂.1 - (faceLen M d - 1)) = k₂.1 := by omega
          rw [hpow_first k₁.1 h1, ← hsum2, hpow_second _ h2'] at hval
          have hsc1 : M.facePerm.SameCycle d ((M.facePerm ^ (k₁.1 + 1)) d) :=
            ⟨((k₁.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
          have hsc2 : M.facePerm.SameCycle e ((M.facePerm ^ (k₂.1 - (faceLen M d - 1) + 1)) e) :=
            ⟨(((k₂.1 - (faceLen M d - 1) + 1) : ℕ) : ℤ), by rw [zpow_natCast]⟩
          exact absurd (hsc1.trans (hval ▸ hsc2.symm)) hdiff_face
      · by_cases h2 : k₂.1 < faceLen M d - 1
        · have h1' : k₁.1 - (faceLen M d - 1) < faceLen M e - 1 := by omega
          have hsum1 : faceLen M d - 1 + (k₁.1 - (faceLen M d - 1)) = k₁.1 := by omega
          rw [← hsum1, hpow_second _ h1', hpow_first k₂.1 h2] at hval
          have hsc1 : M.facePerm.SameCycle e ((M.facePerm ^ (k₁.1 - (faceLen M d - 1) + 1)) e) :=
            ⟨(((k₁.1 - (faceLen M d - 1) + 1) : ℕ) : ℤ), by rw [zpow_natCast]⟩
          have hsc2 : M.facePerm.SameCycle d ((M.facePerm ^ (k₂.1 + 1)) d) :=
            ⟨((k₂.1 + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
          exact absurd (hsc2.trans (hval.symm ▸ hsc1.symm)) hdiff_face
        · have h1' : k₁.1 - (faceLen M d - 1) < faceLen M e - 1 := by omega
          have h2' : k₂.1 - (faceLen M d - 1) < faceLen M e - 1 := by omega
          have hsum1 : faceLen M d - 1 + (k₁.1 - (faceLen M d - 1)) = k₁.1 := by omega
          have hsum2 : faceLen M d - 1 + (k₂.1 - (faceLen M d - 1)) = k₂.1 := by omega
          rw [← hsum1, hpow_second _ h1', ← hsum2, hpow_second _ h2'] at hval
          have := facePerm_pow_inj M e
            (i := ⟨k₁.1 - (faceLen M d - 1) + 1, by omega⟩)
            (j := ⟨k₂.1 - (faceLen M d - 1) + 1, by omega⟩) hval
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
    have horb : faceOrbitFinset M' d_start = Finset.univ.image f := by
      ext x
      simp only [mem_faceOrbitFinset_iff, Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · intro hsc
        obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M' d_start x).mp hsc
        exact ⟨⟨i.1 % P, Nat.mod_lt _ (by omega)⟩, by rw [← hpow_mod_merged i.1, hi]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨(k.1 : ℤ), by simp⟩
    simp [faceLen, horb, Finset.card_image_of_injective _ hf_inj]
  -- Identify `faceCyclePoly q M' d_start` with `gluePolyVertices`
  let v₁ := faceCyclePoly q M d
  let v₂ := faceCyclePoly q M e
  have hpoly_m :
      (fun k : Fin (faceLen M d + faceLen M e - 2) =>
        faceCyclePoly q M' d_start (Fin.cast hlen_m.symm k)) =
      gluePolyVertices hL1 hL2 v₁ v₂ := by
    funext k
    simp only [faceCyclePoly, faceCycleVerts, Fin.val_cast, hsrc, gluePolyVertices, v₁, v₂]
    by_cases hk : k.1 < faceLen M d - 1
    · rw [dite_eq_left hk, hpow_first k.1 hk]
    · rw [dite_eq_right hk]
      have h2 : k.1 - (faceLen M d - 1) < faceLen M e - 1 := by omega
      have hsum : faceLen M d - 1 + (k.1 - (faceLen M d - 1)) = k.1 := by omega
      conv_lhs => rw [← hsum]
      rw [hpow_second _ h2]
  have hshared0 : v₁ ⟨0, by omega⟩ = v₂ ⟨1, by omega⟩ := by
    simp only [v₁, v₂, faceCyclePoly, faceCycleVerts, pow_zero, Equiv.Perm.one_apply, pow_one,
      hsrc_fp, he_inv]
  have hshared1 : v₁ ⟨1, by omega⟩ = v₂ ⟨0, by omega⟩ := by
    simp only [v₁, v₂, faceCyclePoly, faceCycleVerts, pow_zero, Equiv.Perm.one_apply, pow_one,
      hsrc_fp]
    rfl
  have hfp_prev : ∀ x : D, (M.facePerm ^ (faceLen M x - 1)) x = M.inv (M.rot x) := by
    intro x
    have hxlen : 0 < faceLen M x := faceLen_pos M x
    apply M.facePerm.injective
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show faceLen M x - 1 + 1 = faceLen M x by omega,
      facePerm_pow_faceLen]
    change x = M.rot.symm (M.inv (M.inv (M.rot x)))
    have hinv2 : M.inv (M.inv (M.rot x)) = M.rot x := by
      calc M.inv (M.inv (M.rot x)) = (M.inv * M.inv) (M.rot x) := rfl
        _ = M.rot x := by rw [M.inv_inv, Equiv.Perm.one_apply]
    rw [hinv2, Equiv.symm_apply_apply]
  have hfp_two : ∀ x : D, M.src ((M.facePerm ^ 2) (M.inv x)) = M.src (M.inv (M.rot.symm x)) := by
    intro x
    have h1 : M.facePerm (M.inv x) = M.rot.symm x := by
      change M.rot.symm (M.inv (M.inv x)) = M.rot.symm x
      have hinv2 : M.inv (M.inv x) = x := by
        calc M.inv (M.inv x) = (M.inv * M.inv) x := rfl
          _ = x := by rw [M.inv_inv, Equiv.Perm.one_apply]
      rw [hinv2]
    rw [pow_two, Equiv.Perm.mul_apply, h1, hsrc_fp]
  have hcorner_a : 0 < inner ℝ (v₂ ⟨2, by omega⟩).1
      (sphericalCross (v₁ ⟨faceLen M d - 1, by omega⟩).1 (v₁ ⟨0, by omega⟩).1) := by
    have hv2_2 : v₂ ⟨2, by omega⟩ = q (M.src (M.inv (M.rot.symm d))) := by
      simp only [v₂, faceCyclePoly, faceCycleVerts, e, hfp_two d]
    have hv1_last : v₁ ⟨faceLen M d - 1, by omega⟩ = q (M.src (M.inv (M.rot d))) := by
      simp only [v₁, faceCyclePoly, faceCycleVerts, hfp_prev d]
    have hv1_0 : v₁ ⟨0, by omega⟩ = q (M.src d) := by
      simp only [v₁, faceCyclePoly, faceCycleVerts, pow_zero, Equiv.Perm.one_apply]
    rw [hv2_2, hv1_last, hv1_0]
    exact merged_corner_pos_of_rotPolarOrdered hrot (activeCore_not_isShiftable hp (M.src d))
      (activeCore_contactDeg_bounds hp (M.src d)).1
      (fun j hj => G.hcontact_sub (M.src d) j hj) rfl hd_noncontact
  have hcorner_b : 0 < inner ℝ (v₁ ⟨2, by omega⟩).1
      (sphericalCross (v₂ ⟨faceLen M e - 1, by omega⟩).1 (v₂ ⟨0, by omega⟩).1) := by
    have hv1_2 : v₁ ⟨2, by omega⟩ = q (M.src (M.inv (M.rot.symm e))) := by
      have h2 := hfp_two e
      rw [he_inv] at h2
      simp only [v₁, faceCyclePoly, faceCycleVerts, h2]
    have hv2_last : v₂ ⟨faceLen M e - 1, by omega⟩ = q (M.src (M.inv (M.rot e))) := by
      simp only [v₂, faceCyclePoly, faceCycleVerts, hfp_prev e]
    have hv2_0 : v₂ ⟨0, by omega⟩ = q (M.src e) := by
      simp only [v₂, faceCyclePoly, faceCycleVerts, pow_zero, Equiv.Perm.one_apply]
    rw [hv1_2, hv2_last, hv2_0]
    exact merged_corner_pos_of_rotPolarOrdered hrot (activeCore_not_isShiftable hp (M.src e))
      (activeCore_contactDeg_bounds hp (M.src e)).1
      (fun j hj => G.hcontact_sub (M.src e) j hj) rfl he_noncontact
  have hm_cast := poly_cast_props hlen_m (faceCyclePoly q M' d_start)
  rw [hpoly_m] at hm_cast
  have hm_convex : StrictlyConvexSphPoly (faceCyclePoly q M' d_start) :=
    hm_cast.1.mp (glue_strictlyConvexSphPoly (G.hface_convex d) (G.hface_convex e)
      hshared0 hshared1 hcorner_a hcorner_b)
  have hm_closed : faceClosedSet q M' d_start = faceClosedSet q M d ∪ faceClosedSet q M e := by
    change closedSphericalPolygon (faceCyclePoly q M' d_start) =
      closedSphericalPolygon v₁ ∪ closedSphericalPolygon v₂
    rw [← hm_cast.2.1]
    exact glue_sphericalPolygon_closedSet_eq_union (G.hface_convex d) (G.hface_convex e)
      hshared0 hshared1 hcorner_a hcorner_b
  -- Assemble the new `GeometricFaceMap`
  have hdisj_merged_untouched : ∀ x_m x_u : D',
      M'.facePerm.SameCycle d_start x_m →
      ¬ M.facePerm.SameCycle d x_u.1 → ¬ M.facePerm.SameCycle e x_u.1 →
      Disjoint (faceOpenSet q M' x_m) (faceOpenSet q M' x_u) := by
    intro x_m x_u hxm hnd hne
    by_contra hnot_disj
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨r₀, hr₀_m, hr₀_u⟩ := hnot_disj
    let U := faceOpenSet q M' x_m ∩ faceOpenSet q M' x_u
    have hU_open : IsOpen U :=
      (isOpen_openSphericalPolygon _).inter (isOpen_openSphericalPolygon _)
    have hU_ne : U.Nonempty := ⟨r₀, hr₀_m, hr₀_u⟩
    obtain ⟨r, ⟨hr_m, hr_u⟩, _, hr_nbad⟩ :=
      (dense_iff_inter_open.mp (dense_univ_diff_hullBadSet q)) U hU_open hU_ne
    have hr_closed_m : r ∈ faceClosedSet q M' d_start := by
      rw [← (faceCyclePoly_sameCycle_props q M' hxm).2.1]
      exact openSphericalPolygon_subset_closed _ hr_m
    rw [hm_closed] at hr_closed_m
    rw [(huntouched_props x_u hnd hne).2.2] at hr_u
    rcases hr_closed_m with hr_d | hr_e
    · have hr_d_open := faceClosedSet_subset_open_of_not_bad (G.hface_convex d) hr_d hr_nbad
      exact Set.disjoint_left.mp (G.hface_disjoint d x_u.1 hnd) hr_d_open hr_u
    · have hr_e_open := faceClosedSet_subset_open_of_not_bad (G.hface_convex e) hr_e hr_nbad
      exact Set.disjoint_left.mp (G.hface_disjoint e x_u.1 hne) hr_e_open hr_u
  refine ⟨
    { M := M'
      hconn := hconn'
      heuler := heuler'
      hcontact_sub := hcontact_sub'
      hface_convex := ?_
      hface_cover := ?_
      hface_disjoint := ?_ },
    hrot'⟩
  · intro x
    by_cases hm : M.facePerm.SameCycle d x.1 ∨ M.facePerm.SameCycle e x.1
    · exact (faceCyclePoly_sameCycle_props q M' ((hmerged_sameCycle x).mpr hm)).1 hm_convex
    · push Not at hm
      exact (huntouched_props x hm.1 hm.2).1
  · refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← G.hface_cover]
    intro r hr
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hr
    by_cases hzd : M.facePerm.SameCycle d z
    · refine Set.mem_iUnion.mpr ⟨d_start, ?_⟩
      rw [hm_closed]
      left
      rwa [← (faceCyclePoly_sameCycle_props q M hzd).2.1]
    · by_cases hze : M.facePerm.SameCycle e z
      · refine Set.mem_iUnion.mpr ⟨d_start, ?_⟩
        rw [hm_closed]
        right
        rwa [← (faceCyclePoly_sameCycle_props q M hze).2.1]
      · have hz_ne_d : z ≠ d := fun h => hzd (h ▸ Equiv.Perm.SameCycle.refl _ _)
        have hz_ne_e : z ≠ M.inv d := fun h => hze (h ▸ Equiv.Perm.SameCycle.refl _ _)
        refine Set.mem_iUnion.mpr ⟨⟨z, hz_ne_d, hz_ne_e⟩, ?_⟩
        rw [(huntouched_props ⟨z, hz_ne_d, hz_ne_e⟩ hzd hze).2.1]
        exact hz
  · intro x₁ x₂ hnot
    by_cases h1 : M.facePerm.SameCycle d x₁.1 ∨ M.facePerm.SameCycle e x₁.1
    · have h1m : M'.facePerm.SameCycle d_start x₁ := (hmerged_sameCycle x₁).mpr h1
      by_cases h2 : M.facePerm.SameCycle d x₂.1 ∨ M.facePerm.SameCycle e x₂.1
      · exact absurd (h1m.symm.trans ((hmerged_sameCycle x₂).mpr h2)) hnot
      · push Not at h2
        exact hdisj_merged_untouched x₁ x₂ h1m h2.1 h2.2
    · push Not at h1
      by_cases h2 : M.facePerm.SameCycle d x₂.1 ∨ M.facePerm.SameCycle e x₂.1
      · exact (hdisj_merged_untouched x₂ x₁ ((hmerged_sameCycle x₂).mpr h2) h1.1 h1.2).symm
      · push Not at h2
        rw [(huntouched_props x₁ h1.1 h1.2).2.2, (huntouched_props x₂ h2.1 h2.2).2.2]
        have hnot_M : ¬ M.facePerm.SameCycle x₁.1 x₂.1 := fun h =>
          hnot ((huntouched_sameCycle x₁ x₂ h1.1 h1.2).mpr h)
        exact G.hface_disjoint x₁.1 x₂.1 hnot_M

private lemma exists_activeMap_aux {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∀ N : ℕ, ∀ {D : Type} [Fintype D] [DecidableEq D]
      (G : GeometricFaceMap (activeCorePts p) uOpt17 D),
      RotPolarOrdered (activeCorePts p) G.M →
      Fintype.card D ≤ N →
      ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D')
        (G' : GeometricFaceMap (activeCorePts p) uOpt17 D'),
        ∀ d : D', G'.M.src (G'.M.inv d) ∈ contactNeighbors (activeCorePts p) uOpt17 (G'.M.src d) := by
  intro N
  induction N with
  | zero =>
    intro D hfin hdec G _ hcard
    refine ⟨D, hfin, hdec, G, fun d => ?_⟩
    have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨d⟩
    omega
  | succ N ih =>
    intro D hfin hdec G hrot hcard
    rcases Classical.em
        (∀ d : D, G.M.src (G.M.inv d) ∈ contactNeighbors (activeCorePts p) uOpt17 (G.M.src d))
      with hall | hnot
    · exact ⟨D, hfin, hdec, G, hall⟩
    · push Not at hnot
      obtain ⟨d, hd_noncontact⟩ := hnot
      obtain ⟨G', hrot'⟩ := deleteEdge_geometricFaceMap hp G hrot d hd_noncontact
      have hlt : Fintype.card {x : D // x ≠ d ∧ x ≠ G.M.inv d} < Fintype.card D :=
        Fintype.card_subtype_lt (x := d) (by simp)
      exact ih G' hrot' (by omega)

/-- **Main Theorem (M5 Unit B-2)**: For any minimum-edge optimal 17-point spherical code `p`,
there exists a finite connected combinatorial map `M` of Euler characteristic `2` on the
active-vertex core `Fin (activeVertices p uOpt17).card` (in canonical bijection with
`activeVertices p uOpt17` via `activeCoreEquiv p`) whose edges coincide with the contact edges
of `p` at `uOpt17`, and whose face cycles bound strictly convex spherical polygons whose closed
regions cover `S²` and whose open regions are pairwise disjoint across distinct faces. -/
theorem exists_activeMap {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      (∀ i j : Fin (activeVertices p uOpt17).card,
        (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
          (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1) ∧
      M.isConnected ∧
      M.eulerChar = 2 ∧
      (∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d)) ∧
      (⋃ d : D, faceClosedSet (activeCorePts p) M d) = Set.univ ∧
      (∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
        Disjoint (faceOpenSet (activeCorePts p) M d₁) (faceOpenSet (activeCorePts p) M d₂)) := by
  let G₀ := initialGeometricFaceMap hp
  have hrot₀ := initial_rotPolarOrdered hp
  obtain ⟨D, hfin, hdec, G, hall⟩ :=
    exists_activeMap_aux hp (Fintype.card (HullDart (activeCorePts p))) G₀ hrot₀ le_rfl
  refine ⟨D, hfin, hdec, G.M, ?_, G.hconn, G.heuler, G.hface_convex, G.hface_cover,
    G.hface_disjoint⟩
  intro i j
  rw [← activeCore_mem_contactNeighbors_iff p i j]
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact hall d
  · exact G.hcontact_sub i j

end

end TammesContactGraphs.GlobalOpt
