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

end

end TammesContactGraphs.GlobalOpt
