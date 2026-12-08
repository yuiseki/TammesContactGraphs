import LeanGeodesy.Spherical.TriangleAngle
import TammesContactGraphs.GlobalOpt.Attainment
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Spherical Contact Graph Geometry: Law of Cosines, Degree ≤ 5, Non-Crossing & Rattler Bounds

Establishes the fundamental geometric theorems for spherical contact graphs on `S²`:

1. **General Spherical Law of Cosines & Corner Angles**:
   `cos_sphericalInteriorAngle_eq`, `cos_contact_corner_angle_le` (`≤ u / (1 + u)`),
   `contact_corner_angle_gt_pi_div_three`, and `contact_corner_angle_ge_alphaD`
   (`arccos (uD / (1 + uD)) ≤ θ` for `u ≤ uD`).
2. **Universal (`∀`) Degree Bound `deg(v) ≤ 5`** (`universal_contact_deg_le_five`):
   Via tangent-frame projection and 2D unit-circle angular gap pigeonhole
   (`exists_pair_cos_ge_two_pi_div`), **every** separated spherical code (`0 < u < 1`)
   satisfies `∀ i, contactDeg p u i ≤ 5` (without normalization or convex-face assumptions,
   and without placing `m ≤ 7` in the `∀` class).
3. **Exposed 1-Face & Geodesic Edge Non-Crossing**:
   `contact_edge_exposed_1face` and `contact_edges_noncrossing`.
4. **Rattler Exclusion in `3`-Gons, Convex `4`-Gons, and Convex `5`-Gons**:
   * `ear_no_rattler`: conic ear exclusion (`4`-line `nlinarith` proof).
   * `triangle_no_rattler` and `convex_quad_no_rattler`.
   * `convex_pentagon_no_rattler`: for `u ∈ [3 / 5, 629 / 1000]`, any point in a strictly
     globally convex spherical `5`-gon of contact edges violates `∀ i, ⟪r, v_i⟫ ≤ u`
     (`2π ≤ ∑ β_i < 5 · (2π / 5)`).
   * `rattler_dist_to_contact_edge_gt_half`: an open cap of radius `(arccos u) / 2` around any
     point `r` with `⟪r, a⟫ ≤ u` and `⟪r, b⟫ ≤ u` is strictly disjoint from the geodesic arc `[a, b]`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Geodesy.Spherical InnerProductGeometry

/-! ## Contact Graph Primitives & Spherical Polygons -/

/-- Set of contact neighbors of vertex `i` at inner-product threshold `u`. -/
def contactNeighbors {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) (i : Fin n) : Finset (Fin n) :=
  by
    classical
    exact Finset.univ.filter fun j => j ≠ i ∧ inner ℝ (p i).1 (p j).1 = u

/-- Contact degree of vertex `i` at inner-product threshold `u`. -/
def contactDeg {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) (i : Fin n) : ℕ :=
  (contactNeighbors p u i).card

theorem mem_contactNeighbors_iff {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ} {i j : Fin n} :
    j ∈ contactNeighbors p u i ↔ j ≠ i ∧ inner ℝ (p i).1 (p j).1 = u := by
  classical
  simp [contactNeighbors]

theorem contactNeighbors_symm {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ} {i j : Fin n} :
    j ∈ contactNeighbors p u i ↔ i ∈ contactNeighbors p u j := by
  simp only [mem_contactNeighbors_iff, real_inner_comm]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩

/-- Cyclic successor index in `Fin L`. -/
def cycNext {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ (Fin.pos i)⟩

/-- Cyclic predecessor index in `Fin L`. -/
def cycPrev {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.1 + L - 1) % L, Nat.mod_lt _ (Fin.pos i)⟩

theorem cycNext_pred {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycNext (cycPrev i) = i := by
  ext
  simp only [cycNext, cycPrev]
  have hi := i.2
  rw [Nat.mod_add_mod]
  have heq : i.1 + L - 1 + 1 = i.1 + L := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycPrev_succ {L : ℕ} (hL : 0 < L) (i : Fin L) :
    cycPrev (cycNext i) = i := by
  ext
  simp only [cycNext, cycPrev]
  have hi := i.2
  by_cases hlast : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hlast]
    have heq : i.1 + 1 + L - 1 = i.1 + L := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heqL : i.1 + 1 = L := by omega
    rw [heqL, Nat.mod_self, zero_add]
    have hL1 : L - 1 = i.1 := by omega
    rw [hL1, Nat.mod_eq_of_lt hi]

/-- Strict global convexity of a closed spherical polygon `(v_0, ..., v_{L-1})`:
every non-incident vertex lies strictly on the positive inward side of every oriented
great-circle edge `v_i × v_{cycNext i}`. -/
def StrictlyConvexSphPoly {L : ℕ} (v : Fin L → UnitSphere) : Prop :=
  3 ≤ L ∧ ∀ i j : Fin L, j ≠ i → j ≠ cycNext i →
    0 < inner ℝ (v j).1 (sphericalCross (v i).1 (v (cycNext i)).1)

/-- Closed conical convex hull of three unit vectors on `S²`. -/
def InSphericalCone3 (a b c r : UnitSphere) : Prop :=
  ∃ la lb lc : ℝ, 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc ∧
    r.1 = la • a.1 + lb • b.1 + lc • c.1

/-- Closed geodesic arc `[a, b]` on `S²`. -/
def OnGeodesicArc (a b x : UnitSphere) : Prop :=
  ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
    ∃ c : ℝ, 0 < c ∧ c • x.1 = α • a.1 + β • b.1

/-! ## Elementary Cross-Product & Cramer Identities -/

theorem inner_sphericalCross_E3 (a b c d : Danzer17.E3) :
    inner ℝ (sphericalCross a b) (sphericalCross c d) =
      inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    cross_dot_cross, dotProduct_comm]

theorem inner_left_cross_zero (a b : Danzer17.E3) :
    inner ℝ a (sphericalCross a b) = 0 := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, dot_self_cross]

theorem inner_right_cross_zero (a b : Danzer17.E3) :
    inner ℝ b (sphericalCross a b) = 0 := by
  simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, dot_cross_self]

theorem sphericalCross_anticomm_E3 (a b : Danzer17.E3) :
    sphericalCross a b = -sphericalCross b a := by
  ext m
  fin_cases m <;> simp [sphericalCross, cross_apply] <;> ring

theorem inner_triple_cyclic (a b c : Danzer17.E3) :
    inner ℝ a (sphericalCross b c) = inner ℝ b (sphericalCross c a) := by
  simp only [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact triple_product_permutation (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)

theorem sphericalCross_cross_E3 (a b c : Danzer17.E3) :
    sphericalCross a (sphericalCross b c) = inner ℝ a c • b - inner ℝ a b • c := by
  ext m
  fin_cases m <;>
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      cross_apply, Fin.sum_univ_three] <;> ring

theorem sphericalCross_cross_left_E3 (a b c : Danzer17.E3) :
    sphericalCross (sphericalCross a b) c = inner ℝ a c • b - inner ℝ b c • a := by
  ext m
  fin_cases m <;>
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      cross_apply, Fin.sum_univ_three] <;> ring

theorem cramer_triple_E3 (a b c x : Danzer17.E3) :
    inner ℝ a (sphericalCross b c) • x =
      inner ℝ x (sphericalCross b c) • a +
      inner ℝ x (sphericalCross c a) • b +
      inner ℝ x (sphericalCross a b) • c := by
  ext m
  fin_cases m <;>
    simp [sphericalCross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      cross_apply, Fin.sum_univ_three] <;> ring

theorem inSphericalCone3_of_triple_signs {a b c r : UnitSphere}
    (hdet : 0 < inner ℝ a.1 (sphericalCross b.1 c.1))
    (h1 : 0 ≤ inner ℝ r.1 (sphericalCross b.1 c.1))
    (h2 : 0 ≤ inner ℝ r.1 (sphericalCross c.1 a.1))
    (h3 : 0 ≤ inner ℝ r.1 (sphericalCross a.1 b.1)) :
    InSphericalCone3 a b c r := by
  set Δ := inner ℝ a.1 (sphericalCross b.1 c.1)
  refine ⟨inner ℝ r.1 (sphericalCross b.1 c.1) / Δ,
    inner ℝ r.1 (sphericalCross c.1 a.1) / Δ,
    inner ℝ r.1 (sphericalCross a.1 b.1) / Δ,
    div_nonneg h1 hdet.le, div_nonneg h2 hdet.le, div_nonneg h3 hdet.le, ?_⟩
  have hcr := cramer_triple_E3 a.1 b.1 c.1 r.1
  have hinv : Δ⁻¹ • (Δ • r.1) = r.1 := by rw [smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]
  conv_lhs => rw [← hinv, hcr]
  simp only [smul_add, smul_smul, div_eq_inv_mul]

theorem mem_vertexSphericalTriangle_inCone {a b c r : UnitSphere}
    (h : IsPositiveSphericalTriangle a b c)
    (hr : r ∈ vertexSphericalTriangle a b c h) :
    InSphericalCone3 a b c r := by
  rcases hr with ⟨⟨hab, hbc⟩, hca⟩
  have h1 : 0 ≤ inner ℝ r.1 (sphericalCross b.1 c.1) := by
    have hnorm : 0 ≤ ‖sphericalCross b.1 c.1‖ := norm_nonneg _
    have h' : 0 ≤ inner ℝ (inwardEdgeNormal b c h.2.2.1).1 r.1 := hbc
    simp only [inwardEdgeNormal, normalizeUnitSphere, real_inner_smul_left] at h'
    rw [real_inner_comm]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖sphericalCross b.1 c.1‖ := norm_pos_iff.mpr h.2.2.1
    nlinarith [inv_pos.mpr hpos]
  have h2 : 0 ≤ inner ℝ r.1 (sphericalCross c.1 a.1) := by
    have h' : 0 ≤ inner ℝ (inwardEdgeNormal c a h.2.2.2).1 r.1 := hca
    simp only [inwardEdgeNormal, normalizeUnitSphere, real_inner_smul_left] at h'
    rw [real_inner_comm]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖sphericalCross c.1 a.1‖ := norm_pos_iff.mpr h.2.2.2
    nlinarith [inv_pos.mpr hpos]
  have h3 : 0 ≤ inner ℝ r.1 (sphericalCross a.1 b.1) := by
    have h' : 0 ≤ inner ℝ (inwardEdgeNormal a b h.2.1).1 r.1 := hab
    simp only [inwardEdgeNormal, normalizeUnitSphere, real_inner_smul_left] at h'
    rw [real_inner_comm]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖sphericalCross a.1 b.1‖ := norm_pos_iff.mpr h.2.1
    nlinarith [inv_pos.mpr hpos]
  exact inSphericalCone3_of_triple_signs h.1 h1 h2 h3

theorem strictlyConvexSphPoly_rotate {L : ℕ} (v : Fin L → UnitSphere)
    (hv : StrictlyConvexSphPoly v) (k : Fin L) :
    StrictlyConvexSphPoly (fun i => v ⟨(i.1 + k.1) % L, Nat.mod_lt _ (Fin.pos i)⟩) := by
  refine ⟨hv.1, fun i j hji hjn => ?_⟩
  let σ : Fin L → Fin L := fun idx => ⟨(idx.1 + k.1) % L, Nat.mod_lt _ (Fin.pos idx)⟩
  have hL : 0 < L := by omega
  have hnext : σ (cycNext i) = cycNext (σ i) := by
    ext
    simp [σ, cycNext, Nat.mod_add_mod, add_assoc, add_comm 1 k.1]
  have hj1 : σ j ≠ σ i := by
    intro heq
    apply hji
    ext
    have hval := congrArg Fin.val heq
    simp only [σ] at hval
    have hadd : (j.1 + k.1) % L = (i.1 + k.1) % L → j.1 = i.1 := by
      intro hm
      have hjL := j.2; have hiL := i.2; have hkL := k.2
      by_cases hjm : j.1 + k.1 < L <;> by_cases him : i.1 + k.1 < L
      · rw [Nat.mod_eq_of_lt hjm, Nat.mod_eq_of_lt him] at hm; omega
      · rw [Nat.mod_eq_of_lt hjm, show (i.1 + k.1) % L = i.1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ i.1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)]] at hm
        omega
      · rw [Nat.mod_eq_of_lt him, show (j.1 + k.1) % L = j.1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ j.1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)]] at hm
        omega
      · rw [show (j.1 + k.1) % L = j.1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ j.1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)],
          show (i.1 + k.1) % L = i.1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ i.1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)]] at hm
        omega
    exact hadd hval
  have hj2 : σ j ≠ cycNext (σ i) := by
    rw [← hnext]
    intro heq
    apply hjn
    ext
    have hval := congrArg Fin.val heq
    simp only [σ] at hval
    have hadd : (j.1 + k.1) % L = ((cycNext i).1 + k.1) % L → j.1 = (cycNext i).1 := by
      intro hm
      have hjL := j.2; have hiL := (cycNext i).2; have hkL := k.2
      by_cases hjm : j.1 + k.1 < L <;> by_cases him : (cycNext i).1 + k.1 < L
      · rw [Nat.mod_eq_of_lt hjm, Nat.mod_eq_of_lt him] at hm; omega
      · rw [Nat.mod_eq_of_lt hjm, show ((cycNext i).1 + k.1) % L = (cycNext i).1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ (cycNext i).1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)]] at hm
        omega
      · rw [Nat.mod_eq_of_lt him, show (j.1 + k.1) % L = j.1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ j.1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)]] at hm
        omega
      · rw [show (j.1 + k.1) % L = j.1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ j.1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)],
          show ((cycNext i).1 + k.1) % L = (cycNext i).1 + k.1 - L by
          have := Nat.mod_eq_sub_mod (by omega : L ≤ (cycNext i).1 + k.1)
          rw [this, Nat.mod_eq_of_lt (by omega)]] at hm
        omega
    exact hadd hval
  simpa only [σ, hnext] using hv.2 (σ i) (σ j) hj1 hj2

theorem in_strictlyConvexSphPoly_iff_fan_cone {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) (r : UnitSphere)
    (hr : ∀ i : Fin L, 0 ≤ inner ℝ r.1 (sphericalCross (v i).1 (v (cycNext i)).1)) :
    ∃ k : Fin L, ∃ _hk1 : 1 ≤ k.1, ∃ hk2 : k.1 + 1 < L,
      InSphericalCone3 (v ⟨0, Nat.lt_of_lt_of_le (by decide) hv.1⟩) (v k) (v ⟨k.1 + 1, hk2⟩) r := by
  have hL : 3 ≤ L := hv.1
  have hL0 : 0 < L := by omega
  have hL1 : 1 < L := by omega
  let i0 : Fin L := ⟨0, hL0⟩
  let i1 : Fin L := ⟨1, hL1⟩
  let ilast : Fin L := ⟨L - 1, by omega⟩
  let v0 : UnitSphere := v i0
  let s : ℕ → ℝ := fun k =>
    if hk : k < L then inner ℝ r.1 (sphericalCross v0.1 (v ⟨k, hk⟩).1) else 0
  have hs1 : 0 ≤ s 1 := by
    have hs1_eq : s 1 = inner ℝ r.1 (sphericalCross v0.1 (v i1).1) := by
      dsimp [s, i1]
      split
      · rfl
      · contradiction
    have h0next : cycNext i0 = i1 := by
      ext; simp [cycNext, i0, i1, Nat.mod_eq_of_lt hL1]
    have h0 := hr i0
    rw [h0next] at h0
    linarith [hs1_eq]
  have hs_last : s (L - 1) ≤ 0 := by
    have hlast_lt : L - 1 < L := by omega
    have hsl_eq : s (L - 1) = inner ℝ r.1 (sphericalCross v0.1 (v ilast).1) := by
      dsimp [s, ilast]
      split
      · rfl
      · contradiction
    have hnext_last : cycNext ilast = i0 := by
      ext; simp [cycNext, i0, ilast, show L - 1 + 1 = L by omega]
    have hanti : sphericalCross v0.1 (v ilast).1 =
        -sphericalCross (v ilast).1 (v (cycNext ilast)).1 := by
      rw [hnext_last, sphericalCross_anticomm_E3]
    rw [hsl_eq, hanti, inner_neg_right, neg_nonpos]
    exact hr ilast
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k + 1 < L ∧ 0 ≤ s k ∧ s (k + 1) ≤ 0 := by
    let good : Finset ℕ := (Finset.Ico 1 (L - 1)).filter fun k => 0 ≤ s k
    have hgood : good.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hs1⟩⟩
    refine ⟨good.max' hgood, ?_, ?_, ?_, ?_⟩
    · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (good.max'_mem hgood)).1).1
    · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (good.max'_mem hgood)).1).2
      omega
    · exact (Finset.mem_filter.mp (good.max'_mem hgood)).2
    · set m := good.max' hgood
      have hm_lt : m < L - 1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (good.max'_mem hgood)).1).2
      by_cases hm_eq : m + 1 = L - 1
      · rw [hm_eq]; exact hs_last
      · have hnot : m + 1 ∉ good := by
          intro hmem
          have := good.le_max' (m + 1) hmem
          omega
        simp only [good, Finset.mem_filter, Finset.mem_Ico, not_and] at hnot
        exact le_of_not_ge (hnot ⟨by omega, by omega⟩)
  rcases hex with ⟨k, hk1, hk2, hsk, hsk1⟩
  let ik : Fin L := ⟨k, by omega⟩
  let ik1 : Fin L := ⟨k + 1, hk2⟩
  refine ⟨ik, hk1, hk2, ?_⟩
  have hknext : cycNext ik = ik1 := by
    ext; simp [cycNext, ik, ik1, Nat.mod_eq_of_lt hk2]
  have h1 : 0 ≤ inner ℝ r.1 (sphericalCross v0.1 (v ik).1) := by
    have hsk_eq : s k = inner ℝ r.1 (sphericalCross v0.1 (v ik).1) := by
      dsimp [s, ik]
      split
      · rfl
      · exact absurd ik.2 ‹_›
    linarith
  have h2 : 0 ≤ inner ℝ r.1 (sphericalCross (v ik).1 (v ik1).1) := by
    rw [← hknext]
    exact hr ik
  have h3 : 0 ≤ inner ℝ r.1 (sphericalCross (v ik1).1 v0.1) := by
    have hsk1_eq : s (k + 1) = inner ℝ r.1 (sphericalCross v0.1 (v ik1).1) := by
      dsimp [s, ik1]
      split
      · rfl
      · exact absurd hk2 ‹_›
    have hle : inner ℝ r.1 (sphericalCross v0.1 (v ik1).1) ≤ 0 := by linarith
    rw [sphericalCross_anticomm_E3, inner_neg_right, neg_nonneg]
    exact hle
  have hdet : 0 < inner ℝ v0.1 (sphericalCross (v ik).1 (v ik1).1) := by
    have hj1 : i0 ≠ ik := by
      intro h; have := congrArg Fin.val h; simp [i0, ik] at this; omega
    have hj2 : i0 ≠ cycNext ik := by
      rw [hknext]; intro h; have := congrArg Fin.val h; simp [i0, ik1] at this
    rw [← hknext]
    exact hv.2 ik i0 hj1 hj2
  exact inSphericalCone3_of_triple_signs hdet h2 h3 h1

/-! ## General Spherical Law of Cosines & Corner Angle Bounds -/

theorem inner_sphericalTangent_eq (a b c : UnitSphere) :
    inner ℝ (sphericalTangent a b) (sphericalTangent a c) =
      inner ℝ b.1 c.1 - inner ℝ a.1 b.1 * inner ℝ a.1 c.1 := by
  simp only [sphericalTangent, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  have ha : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
  rw [ha, real_inner_comm b.1 a.1, real_inner_comm c.1 a.1]
  ring

theorem norm_sq_sphericalTangent (a b : UnitSphere) :
    ‖sphericalTangent a b‖ ^ 2 = 1 - inner ℝ a.1 b.1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sphericalTangent_eq,
    real_inner_self_eq_norm_sq, b.2]
  ring

theorem norm_sphericalTangent (a b : UnitSphere) :
    ‖sphericalTangent a b‖ = Real.sqrt (1 - inner ℝ a.1 b.1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (sphericalTangent a b)), norm_sq_sphericalTangent]

theorem sphericalTangent_ne_zero_of_inner_lt_one {a b : UnitSphere}
    (hm1 : -1 < inner ℝ a.1 b.1) (h1 : inner ℝ a.1 b.1 < 1) :
    sphericalTangent a b ≠ 0 := by
  intro hz
  have hsq : ‖sphericalTangent a b‖ ^ 2 = 0 := by rw [hz, norm_zero, sq, mul_zero]
  rw [norm_sq_sphericalTangent] at hsq
  nlinarith

/-- General Spherical Law of Cosines in cosine-inner-product form. -/
theorem cos_sphericalInteriorAngle_eq (a b c : UnitSphere) :
    Real.cos (sphericalInteriorAngle a b c) =
      (inner ℝ b.1 c.1 - inner ℝ a.1 b.1 * inner ℝ a.1 c.1) /
        (Real.sqrt (1 - inner ℝ a.1 b.1 ^ 2) * Real.sqrt (1 - inner ℝ a.1 c.1 ^ 2)) := by
  unfold sphericalInteriorAngle
  rw [InnerProductGeometry.cos_angle, inner_sphericalTangent_eq,
    norm_sphericalTangent a b, norm_sphericalTangent a c]

/-- For any two contact neighbors `b, c` of `a` at threshold `u ∈ (0, 1)` with `⟪b, c⟫ ≤ u`,
`cos (sphericalInteriorAngle a b c) ≤ u / (1 + u)` and hence `π / 3 < sphericalInteriorAngle a b c`. -/
theorem cos_contact_corner_angle_le {a b c : UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hab : inner ℝ a.1 b.1 = u) (hac : inner ℝ a.1 c.1 = u) (hbc : inner ℝ b.1 c.1 ≤ u) :
    Real.cos (sphericalInteriorAngle a b c) ≤ u / (1 + u) := by
  rw [cos_sphericalInteriorAngle_eq, hab, hac]
  have h1u : 0 < 1 - u ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 :=
    Real.mul_self_sqrt h1u.le
  rw [hsq]
  have hnum : inner ℝ b.1 c.1 - u * u ≤ u - u ^ 2 := by nlinarith
  calc (inner ℝ b.1 c.1 - u * u) / (1 - u ^ 2)
      ≤ (u - u ^ 2) / (1 - u ^ 2) := div_le_div_of_nonneg_right hnum h1u.le
    _ = u / (1 + u) := by
        have hne1 : 1 - u ≠ 0 := by linarith
        have hne2 : 1 + u ≠ 0 := by linarith
        field_simp
        ring

theorem contact_corner_angle_gt_pi_div_three {a b c : UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hab : inner ℝ a.1 b.1 = u) (hac : inner ℝ a.1 c.1 = u) (hbc : inner ℝ b.1 c.1 ≤ u) :
    Real.pi / 3 < sphericalInteriorAngle a b c := by
  have hcos_le := cos_contact_corner_angle_le hu0 hu1 hab hac hbc
  have hlt_half : u / (1 + u) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hcos_lt : Real.cos (sphericalInteriorAngle a b c) < Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    exact lt_of_le_of_lt hcos_le hlt_half
  have h1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2 : sphericalInteriorAngle a b c ∈ Set.Icc 0 Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  by_contra hnot
  push Not at hnot
  exact (Real.antitoneOn_cos h2 h1 hnot).not_gt hcos_lt

theorem contact_corner_angle_ge_alphaD {a b c : UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (huD : u ≤ Danzer17.uD)
    (hab : inner ℝ a.1 b.1 = u) (hac : inner ℝ a.1 c.1 = u) (hbc : inner ℝ b.1 c.1 ≤ u) :
    Real.arccos (Danzer17.uD / (1 + Danzer17.uD)) ≤ sphericalInteriorAngle a b c := by
  have huD_lt1 : Danzer17.uD < 1 := by
    have : Danzer17.uD ≤ 629 / 1000 := by
      simpa [Danzer17.I_D, Danzer17.ID_hi] using Danzer17.uD_mem_ID.2
    linarith
  have hu1 : u < 1 := huD.trans_lt huD_lt1
  have huD0 : 0 < Danzer17.uD := hu0.trans_le huD
  have hcos_le := cos_contact_corner_angle_le hu0 hu1 hab hac hbc
  have hmono : u / (1 + u) ≤ Danzer17.uD / (1 + Danzer17.uD) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hm1 : -1 ≤ Danzer17.uD / (1 + Danzer17.uD) := by
    have : 0 ≤ Danzer17.uD / (1 + Danzer17.uD) := by positivity
    linarith
  have harc := Real.arccos_le_arccos (hcos_le.trans hmono)
  have h0 : 0 ≤ sphericalInteriorAngle a b c := angle_nonneg _ _
  have hpi : sphericalInteriorAngle a b c ≤ Real.pi := angle_le_pi _ _
  change Real.arccos (Danzer17.uD / (1 + Danzer17.uD)) ≤ Real.arccos (Real.cos (sphericalInteriorAngle a b c)) at harc
  rwa [Real.arccos_cos h0 hpi] at harc

/-! ## Universal (`∀`) Degree Bound `deg(v) ≤ 5` -/

/-- Polar angle representation on the unit circle in `[0, 2π)` via `Complex.arg`. -/
theorem exists_polarAngle_of_sq_add_sq_eq_one {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), Real.cos θ = x ∧ Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    norm_num at hz_norm
  have hcos : Real.cos z.arg = x := by
    simpa [z, hz_norm] using Complex.cos_arg hz_ne
  have hsin : Real.sin z.arg = y := by
    simpa [z, hz_norm] using Complex.sin_arg z
  by_cases h0 : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨h0, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩, hcos, hsin⟩
  · refine ⟨z.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_add_two_pi, hcos]
    · rw [Real.sin_add_two_pi, hsin]

/-- Circular pigeonhole principle: any `k ≥ 2` angles in `[0, 2π)` contain a distinct pair
whose cosine difference satisfies `cos (2π / k) ≤ cos (θ i - θ j)`. -/
theorem exists_pair_cos_ge_two_pi_div {k : ℕ} (hk : 2 ≤ k) (θ : Fin k → ℝ)
    (hθ : ∀ i, θ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    ∃ i j : Fin k, i ≠ j ∧ Real.cos (2 * Real.pi / k) ≤ Real.cos (θ i - θ j) := by
  classical
  by_cases hinj : Function.Injective θ
  · let S : Finset ℝ := Finset.univ.image θ
    have hcard : S.card = k := by
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    let e := S.orderEmbOfFin hcard
    have hk0 : 0 < k := by omega
    let f : ℕ → ℝ := fun t =>
      if ht : t < k then e ⟨t, ht⟩ else 2 * Real.pi + e ⟨0, hk0⟩
    have hsum : ∑ t ∈ Finset.range k, (f (t + 1) - f t) = 2 * Real.pi := by
      rw [Finset.sum_range_sub f k]
      simp [f, hk0]
    have hgap_nonneg : ∀ t ∈ Finset.range k, 0 ≤ f (t + 1) - f t := by
      intro t ht
      have htk : t < k := Finset.mem_range.mp ht
      by_cases ht1 : t + 1 < k
      · dsimp [f]
        simp only [htk, ht1, ↓reduceDIte]
        exact sub_nonneg.mpr (e.strictMono (by exact Fin.mk_lt_mk.mpr (by omega))).le
      · have htk1 : ¬ t + 1 < k := ht1
        dsimp [f]
        simp only [htk, htk1, ↓reduceDIte]
        have he_mem0 : e ⟨0, hk0⟩ ∈ S := Finset.orderEmbOfFin_mem S hcard ⟨0, hk0⟩
        have he_memt : e ⟨t, htk⟩ ∈ S := Finset.orderEmbOfFin_mem S hcard ⟨t, htk⟩
        obtain ⟨i0, -, hi0⟩ := Finset.mem_image.mp he_mem0
        obtain ⟨it, -, hit⟩ := Finset.mem_image.mp he_memt
        linarith [(hθ i0).1, (hθ it).2]
    have hex : ∃ t ∈ Finset.range k, f (t + 1) - f t ≤ 2 * Real.pi / k := by
      by_contra hnot
      push Not at hnot
      have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk0⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne fun t ht => hnot t ht
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
      have hmul : (k : ℝ) * (2 * Real.pi / (k : ℝ)) = 2 * Real.pi := by field_simp
      linarith
    obtain ⟨t, ht_mem, ht_le⟩ := hex
    have htk : t < k := Finset.mem_range.mp ht_mem
    have hgap_t0 : 0 ≤ f (t + 1) - f t := hgap_nonneg t ht_mem
    have hgap_pi : f (t + 1) - f t ≤ Real.pi := by
      refine ht_le.trans ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hcos_ge : Real.cos (2 * Real.pi / k) ≤ Real.cos (f (t + 1) - f t) := by
      apply Real.antitoneOn_cos
      · exact ⟨hgap_t0, hgap_pi⟩
      · constructor
        · positivity
        · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
      · exact ht_le
    by_cases ht1 : t + 1 < k
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard ⟨t, htk⟩)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard ⟨t + 1, ht1⟩)
      have hij : i ≠ j := by
        intro heq
        have he_eq : e ⟨t, htk⟩ = e ⟨t + 1, ht1⟩ := hi.symm.trans ((congrArg θ heq).trans hj)
        have hlt := e.strictMono (show (⟨t, htk⟩ : Fin k) < ⟨t + 1, ht1⟩ from Fin.mk_lt_mk.mpr (by omega))
        linarith
      refine ⟨i, j, hij, ?_⟩
      have hdiff : f (t + 1) - f t = θ j - θ i := by
        dsimp [f]; simp only [htk, ht1, ↓reduceDIte]; rw [hi, hj]
      rw [← Real.cos_neg (θ i - θ j), neg_sub, ← hdiff]
      exact hcos_ge
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard ⟨t, htk⟩)
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hcard ⟨0, hk0⟩)
      have hij : i ≠ j := by
        intro heq
        have he_eq : e ⟨t, htk⟩ = e ⟨0, hk0⟩ := hi.symm.trans ((congrArg θ heq).trans hj)
        have ht0 : 0 < t := by omega
        have hlt := e.strictMono (show (⟨0, hk0⟩ : Fin k) < ⟨t, htk⟩ from Fin.mk_lt_mk.mpr ht0)
        linarith
      refine ⟨i, j, hij, ?_⟩
      have hdiff : f (t + 1) - f t = 2 * Real.pi + (θ j - θ i) := by
        dsimp [f]; simp only [htk, ht1, ↓reduceDIte]; rw [hi, hj]; ring
      have hcos_eq : Real.cos (f (t + 1) - f t) = Real.cos (θ i - θ j) := by
        rw [hdiff, add_comm, Real.cos_add_two_pi, ← Real.cos_neg, neg_sub]
      rwa [← hcos_eq]
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, heq, hne⟩ := hinj
    refine ⟨i, j, hne, ?_⟩
    rw [heq, sub_self, Real.cos_zero]
    exact Real.cos_le_one _

/-- Any `k ≥ 2` points `q : Fin k → UnitSphere` non-collinear with `a` contain a distinct pair
making tangent angle at `a` satisfy `cos (2π / k) ≤ cos (sphericalInteriorAngle a (q m₁) (q m₂))`. -/
theorem exists_pair_tangent_cos_ge {k : ℕ} (hk : 2 ≤ k) (a : UnitSphere) (q : Fin k → UnitSphere)
    (hq : ∀ m : Fin k, -1 < inner ℝ a.1 (q m).1 ∧ inner ℝ a.1 (q m).1 < 1) :
    ∃ m₁ m₂ : Fin k, m₁ ≠ m₂ ∧
      Real.cos (2 * Real.pi / k) ≤ Real.cos (sphericalInteriorAngle a (q m₁) (q m₂)) := by
  obtain ⟨e₁, e₂, hframe⟩ := Geodesy.Spherical.exists_tangent_frame a
  have hnorm_sq : ∀ m : Fin k,
      (inner ℝ (sphericalTangent a (q m)) e₁ / ‖sphericalTangent a (q m)‖) ^ 2 +
      (inner ℝ (sphericalTangent a (q m)) e₂ / ‖sphericalTangent a (q m)‖) ^ 2 = 1 := by
    intro m
    have hta : inner ℝ a.1 e₁ = 0 → True := fun _ => trivial
    have hparseval := hframe (sphericalTangent a (q m)) (sphericalTangent a (q m))
    have h0 : inner ℝ a.1 (sphericalTangent a (q m)) = 0 := by
      simp only [sphericalTangent, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, a.2]; ring
    rw [h0, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hparseval
    have hpos : 0 < ‖sphericalTangent a (q m)‖ :=
      norm_pos_iff.mpr (sphericalTangent_ne_zero_of_inner_lt_one (hq m).1 (hq m).2)
    have hne : ‖sphericalTangent a (q m)‖ ≠ 0 := hpos.ne'
    field_simp
    linarith
  have hpol : ∀ m : Fin k, ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      Real.cos θ = inner ℝ (sphericalTangent a (q m)) e₁ / ‖sphericalTangent a (q m)‖ ∧
      Real.sin θ = inner ℝ (sphericalTangent a (q m)) e₂ / ‖sphericalTangent a (q m)‖ :=
    fun m => exists_polarAngle_of_sq_add_sq_eq_one (hnorm_sq m)
  choose θ hθ_mem hθ_cos hθ_sin using hpol
  obtain ⟨m₁, m₂, hmne, hcos⟩ := exists_pair_cos_ge_two_pi_div hk θ hθ_mem
  refine ⟨m₁, m₂, hmne, ?_⟩
  have hcos_ang :
      Real.cos (sphericalInteriorAngle a (q m₁) (q m₂)) = Real.cos (θ m₁ - θ m₂) := by
    rw [sphericalInteriorAngle, InnerProductGeometry.cos_angle, Real.cos_sub,
      hθ_cos m₁, hθ_cos m₂, hθ_sin m₁, hθ_sin m₂]
    have hparse := hframe (sphericalTangent a (q m₁)) (sphericalTangent a (q m₂))
    have h01 : inner ℝ a.1 (sphericalTangent a (q m₁)) = 0 := by
      simp only [sphericalTangent, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, a.2]; ring
    have h02 : inner ℝ a.1 (sphericalTangent a (q m₂)) = 0 := by
      simp only [sphericalTangent, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, a.2]; ring
    rw [h01, zero_mul, sub_zero] at hparse
    have hn1 : ‖sphericalTangent a (q m₁)‖ ≠ 0 :=
      (norm_pos_iff.mpr (sphericalTangent_ne_zero_of_inner_lt_one (hq m₁).1 (hq m₁).2)).ne'
    have hn2 : ‖sphericalTangent a (q m₂)‖ ≠ 0 :=
      (norm_pos_iff.mpr (sphericalTangent_ne_zero_of_inner_lt_one (hq m₂).1 (hq m₂).2)).ne'
    field_simp
    linarith
  linarith

/-- Right-handed orthonormal tangent frame `{e₁, e₂}` in `a⊥` with `sphericalCross e₁ e₂ = a`
and `sphericalCross a e₁ = e₂`. -/
theorem exists_rightHanded_tangent_frame (a : UnitSphere) :
    ∃ e₁ e₂ : Danzer17.E3,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ a.1 e₁ = 0 ∧ inner ℝ a.1 e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      sphericalCross e₁ e₂ = a.1 ∧ sphericalCross a.1 e₁ = e₂ ∧
      ∀ y z : Danzer17.E3,
        inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
          inner ℝ y z - inner ℝ a.1 y * inner ℝ a.1 z := by
  have hinner3 : ∀ u v : Danzer17.E3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 :=
    fun u v => by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  have ha_sq : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
    have h : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
    rw [hinner3] at h
    linarith
  have ha_self : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
  have mk_frame : ∀ e₁ : Danzer17.E3, ‖e₁‖ = 1 → inner ℝ a.1 e₁ = 0 →
      (∀ y z : Danzer17.E3,
        inner ℝ y e₁ * inner ℝ z e₁ +
            inner ℝ y (sphericalCross a.1 e₁) * inner ℝ z (sphericalCross a.1 e₁) =
          inner ℝ y z - inner ℝ a.1 y * inner ℝ a.1 z) →
      ∃ e₁' e₂' : Danzer17.E3,
        ‖e₁'‖ = 1 ∧ ‖e₂'‖ = 1 ∧
        inner ℝ a.1 e₁' = 0 ∧ inner ℝ a.1 e₂' = 0 ∧ inner ℝ e₁' e₂' = 0 ∧
        sphericalCross e₁' e₂' = a.1 ∧ sphericalCross a.1 e₁' = e₂' ∧
        ∀ y z : Danzer17.E3,
          inner ℝ y e₁' * inner ℝ z e₁' + inner ℝ y e₂' * inner ℝ z e₂' =
            inner ℝ y z - inner ℝ a.1 y * inner ℝ a.1 z := by
    intro e₁ he1_norm hae1 hparse
    refine ⟨e₁, sphericalCross a.1 e₁, he1_norm, ?_, hae1, inner_left_cross_zero _ _,
      inner_right_cross_zero _ _, ?_, rfl, hparse⟩
    · have h2 : ‖sphericalCross a.1 e₁‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_sphericalCross_E3, ha_self, hae1,
          real_inner_self_eq_norm_sq, he1_norm]
        ring
      nlinarith [norm_nonneg (sphericalCross a.1 e₁)]
    · rw [sphericalCross_cross_E3, real_inner_self_eq_norm_sq, he1_norm,
        real_inner_comm a.1 e₁, hae1]
      simp
  by_cases hr : a.1 0 ^ 2 + a.1 1 ^ 2 = 0
  · have ha0 : a.1 0 = 0 := by nlinarith [sq_nonneg (a.1 0), sq_nonneg (a.1 1)]
    have ha1 : a.1 1 = 0 := by nlinarith [sq_nonneg (a.1 0), sq_nonneg (a.1 1)]
    have ha2 : a.1 2 ^ 2 = 1 := by linarith
    let e₁ : Danzer17.E3 := !₂[(1 : ℝ), 0, 0]
    have he1_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner3]; simp [e₁]
      nlinarith [norm_nonneg e₁]
    have hae1 : inner ℝ a.1 e₁ = 0 := by rw [hinner3]; simp [e₁, ha0, ha1]
    refine mk_frame e₁ he1_norm hae1 fun y z => ?_
    have hcr : sphericalCross a.1 e₁ = !₂[(0 : ℝ), a.1 2, 0] := by
      have he0 : e₁ 0 = 1 := rfl
      have he1 : e₁ 1 = 0 := rfl
      have he2 : e₁ 2 = 0 := rfl
      ext m
      fin_cases m
      · change a.1 1 * e₁ 2 - a.1 2 * e₁ 1 = 0; rw [ha1, he2, he1]; ring
      · change a.1 2 * e₁ 0 - a.1 0 * e₁ 2 = a.1 2; rw [ha0, he0, he2]; ring
      · change a.1 0 * e₁ 1 - a.1 1 * e₁ 0 = 0; rw [ha0, ha1, he0, he1]; ring
    rw [hcr]
    simp only [hinner3, e₁, ha0, ha1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination (y.1 1 * z.1 1 + y.1 2 * z.1 2) * ha2
  · have hr_pos : 0 < a.1 0 ^ 2 + a.1 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hr)
    set r : ℝ := Real.sqrt (a.1 0 ^ 2 + a.1 1 ^ 2)
    have hr_sq : r ^ 2 = a.1 0 ^ 2 + a.1 1 ^ 2 := Real.sq_sqrt hr_pos.le
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    let e₁ : Danzer17.E3 := !₂[-a.1 1 / r, a.1 0 / r, 0]
    have he0 : e₁ 0 = -a.1 1 / r := rfl
    have he1 : e₁ 1 = a.1 0 / r := rfl
    have he2 : e₁ 2 = 0 := rfl
    have he1_norm : ‖e₁‖ = 1 := by
      have hsq : ‖e₁‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner3, he0, he1, he2]
        field_simp [hr_ne]
        nlinarith [hr_sq]
      nlinarith [norm_nonneg e₁]
    have hae1 : inner ℝ a.1 e₁ = 0 := by
      rw [hinner3, he0, he1, he2]
      ring
    refine mk_frame e₁ he1_norm hae1 fun y z => ?_
    have hcr : sphericalCross a.1 e₁ = !₂[-a.1 0 * a.1 2 / r, -a.1 1 * a.1 2 / r, r] := by
      ext m
      fin_cases m
      · change a.1 1 * e₁ 2 - a.1 2 * e₁ 1 = -a.1 0 * a.1 2 / r; rw [he1, he2]; ring
      · change a.1 2 * e₁ 0 - a.1 0 * e₁ 2 = -a.1 1 * a.1 2 / r; rw [he0, he2]; ring
      · change a.1 0 * e₁ 1 - a.1 1 * e₁ 0 = r
        rw [he0, he1]
        field_simp [hr_ne]
        linarith [hr_sq]
    rw [hcr]
    simp only [hinner3, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp [hr_ne]
    rw [hr_sq]
    linear_combination ((y.1 0 * a.1 0 + y.1 1 * a.1 1) * (z.1 0 * a.1 0 + z.1 1 * a.1 1) +
      (a.1 0 ^ 2 + a.1 1 ^ 2) * (y.1 2 * z.1 2)) * ha_sq

/-- **Universal (`∀`) contact-degree bound**: for **every** `(n, u)`-spherical code with
`0 < u < 1` (arbitrary configurations without normalization or convex faces), every vertex has
at most `5` contact neighbors. Notice this universal theorem explicitly makes NO claim about
polygon face sizes `m ≤ 7`. -/
theorem universal_contact_deg_le_five {n : ℕ} (p : Fin n → UnitSphere) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hp : IsSphericalCode p u) :
    ∀ i : Fin n, contactDeg p u i ≤ 5 := by
  intro i
  by_contra hgt
  push Not at hgt
  have h6 : 6 ≤ (contactNeighbors p u i).card := hgt
  let k := (contactNeighbors p u i).card
  let e : Fin k ≃ contactNeighbors p u i := (contactNeighbors p u i).equivFin.symm
  let q : Fin k → UnitSphere := fun m => p (e m).1
  have hq : ∀ m : Fin k, -1 < inner ℝ (p i).1 (q m).1 ∧ inner ℝ (p i).1 (q m).1 < 1 := by
    intro m
    have hm := (mem_contactNeighbors_iff.mp (e m).2).2
    rw [hm]
    exact ⟨by linarith, hu1⟩
  obtain ⟨m₁, m₂, hmne, hcos⟩ := exists_pair_tangent_cos_ge (by omega : 2 ≤ k) (p i) q hq
  have h1 : inner ℝ (p i).1 (q m₁).1 = u := (mem_contactNeighbors_iff.mp (e m₁).2).2
  have h2 : inner ℝ (p i).1 (q m₂).1 = u := (mem_contactNeighbors_iff.mp (e m₂).2).2
  have he_ne : (e m₁).1 ≠ (e m₂).1 := fun h => hmne (e.injective (Subtype.ext h))
  have h12 : inner ℝ (q m₁).1 (q m₂).1 ≤ u := hp _ _ he_ne
  have hangle := contact_corner_angle_gt_pi_div_three hu0 hu1 h1 h2 h12
  have hle_26 : 2 * Real.pi / (k : ℝ) ≤ Real.pi / 3 := by
    have hk6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h6
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hcos_26 : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi / k) := by
    apply Real.antitoneOn_cos
    · exact ⟨by positivity, hle_26.trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · exact hle_26
  have hlt_cos : Real.cos (sphericalInteriorAngle (p i) (q m₁) (q m₂)) < Real.cos (Real.pi / 3) := by
    apply Real.strictAntiOn_cos
    · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
    · exact ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    · exact hangle
  linarith

/-! ## Exposed 1-Face & Geodesic Edge Non-Crossing -/

/-- Every contact edge of a spherical code (`u < 1`) is a strictly exposed 1-face of `conv(p)`. -/
theorem contact_edge_exposed_1face {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ}
    (_hu1 : u < 1) (hp : IsSphericalCode p u) {i j : Fin n}
    (_hij : i ≠ j) (hdot : inner ℝ (p i).1 (p j).1 = u) :
    inner ℝ ((p i).1 + (p j).1) (p i).1 = 1 + u ∧
    inner ℝ ((p i).1 + (p j).1) (p j).1 = 1 + u ∧
    ∀ k : Fin n, k ≠ i → k ≠ j → inner ℝ ((p i).1 + (p j).1) (p k).1 < 1 + u := by
  have hi_self : inner ℝ (p i).1 (p i).1 = 1 := by
    rw [real_inner_self_eq_norm_sq, (p i).2]; norm_num
  have hj_self : inner ℝ (p j).1 (p j).1 = 1 := by
    rw [real_inner_self_eq_norm_sq, (p j).2]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_add_left, hi_self, real_inner_comm (p i).1 (p j).1, hdot]
  · rw [inner_add_left, hdot, hj_self, add_comm]
  · intro k hki hkj
    rw [inner_add_left]
    have h1 := hp i k hki.symm
    have h2 := hp j k hkj.symm
    linarith

/-- Two vertex-disjoint contact edges of any spherical code (`u < 1`, `1 + u > 0`) cannot intersect
along their closed geodesic arcs on `S²`. -/
theorem contact_edges_noncrossing {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ}
    (hu1 : u < 1) (hm1 : -1 < u) (hp : IsSphericalCode p u)
    {i j k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hij : inner ℝ (p i).1 (p j).1 = u) (hkl : inner ℝ (p k).1 (p l).1 = u) :
    ¬ ∃ x : UnitSphere, OnGeodesicArc (p i) (p j) x ∧ OnGeodesicArc (p k) (p l) x := by
  rintro ⟨x, ⟨α, β, hα, hβ, hαβ, c, hc, hcx⟩, ⟨γ, δ, hγ, hδ, hγδ, d, hd, hdx⟩⟩
  have hcsq : (1 + u) / 2 ≤ c ^ 2 := by
    have hx_self : inner ℝ (c • x.1) (c • x.1) = c ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, x.2]; ring
    rw [hcx, inner_add_left, inner_add_right, inner_add_right] at hx_self
    simp only [real_inner_smul_left, real_inner_smul_right] at hx_self
    have hii : inner ℝ (p i).1 (p i).1 = 1 := by rw [real_inner_self_eq_norm_sq, (p i).2]; norm_num
    have hjj : inner ℝ (p j).1 (p j).1 = 1 := by rw [real_inner_self_eq_norm_sq, (p j).2]; norm_num
    rw [hii, hjj, real_inner_comm (p i).1 (p j).1, hij] at hx_self
    have hnonneg : 0 ≤ (1 - u) * (α - β) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hsq1 : (α + β) ^ 2 = 1 := by rw [hαβ]; norm_num
    nlinarith
  have hdsq : (1 + u) / 2 ≤ d ^ 2 := by
    have hx_self : inner ℝ (d • x.1) (d • x.1) = d ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, x.2]; ring
    rw [hdx, inner_add_left, inner_add_right, inner_add_right] at hx_self
    simp only [real_inner_smul_left, real_inner_smul_right] at hx_self
    have hkk : inner ℝ (p k).1 (p k).1 = 1 := by rw [real_inner_self_eq_norm_sq, (p k).2]; norm_num
    have hll : inner ℝ (p l).1 (p l).1 = 1 := by rw [real_inner_self_eq_norm_sq, (p l).2]; norm_num
    rw [hkk, hll, real_inner_comm (p k).1 (p l).1, hkl] at hx_self
    have hnonneg : 0 ≤ (1 - u) * (γ - δ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hsq1 : (γ + δ) ^ 2 = 1 := by rw [hγδ]; norm_num
    nlinarith
  have hcd_ge : (1 + u) / 2 ≤ c * d := by
    have h0 : 0 ≤ (1 + u) / 2 := by linarith
    have h1 : ((1 + u) / 2) ^ 2 ≤ (c * d) ^ 2 := by
      have : (c * d) ^ 2 = c ^ 2 * d ^ 2 := by ring
      nlinarith
    nlinarith [mul_pos hc hd]
  have hcd_le : c * d ≤ u := by
    have hinner : inner ℝ (c • x.1) (d • x.1) = c * d := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, x.2]; ring
    rw [hcx, hdx, inner_add_left, inner_add_right, inner_add_right] at hinner
    simp only [real_inner_smul_left, real_inner_smul_right] at hinner
    have h_ik : α * (γ * inner ℝ (p i).1 (p k).1) ≤ α * (γ * u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp i k hik) hγ) hα
    have h_il : α * (δ * inner ℝ (p i).1 (p l).1) ≤ α * (δ * u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp i l hil) hδ) hα
    have h_jk : β * (γ * inner ℝ (p j).1 (p k).1) ≤ β * (γ * u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp j k hjk) hγ) hβ
    have h_jl : β * (δ * inner ℝ (p j).1 (p l).1) ≤ β * (δ * u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp j l hjl) hδ) hβ
    have hsum : γ * (α * u) + δ * (α * u) + (γ * (β * u) + δ * (β * u)) = u := by
      linear_combination (γ + δ) * u * hαβ + u * hγδ
    nlinarith
  linarith

/-! ## Rattler Exclusion in 3-Gons, Convex 4-Gons, and Convex 5-Gons -/

/-- Conic ear no-rattler lemma (`4`-line `nlinarith` proof):
if `b` is adjacent at cosine `u ∈ (0, 1)` to both `a` and `c`, then NO unit vector in `cone(a, b, c)`
can have inner products `≤ u` with `a`, `b`, and `c`. -/
theorem ear_no_rattler {a b c r : UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hab : inner ℝ a.1 b.1 = u) (hbc : inner ℝ b.1 c.1 = u)
    (hra : inner ℝ r.1 a.1 ≤ u) (hrb : inner ℝ r.1 b.1 ≤ u) (hrc : inner ℝ r.1 c.1 ≤ u)
    (hcone : InSphericalCone3 a b c r) : False := by
  rcases hcone with ⟨la, lb, lc, hla, hlb, hlc, hr_eq⟩
  have h1 : 1 ≤ (la + lb + lc) * u := by
    have hrr : inner ℝ r.1 r.1 = 1 := by rw [real_inner_self_eq_norm_sq, r.2]; norm_num
    have hrr' : inner ℝ (la • a.1 + lb • b.1 + lc • c.1) r.1 = 1 := by rwa [← hr_eq]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_comm r.1 a.1, real_inner_comm r.1 b.1,
      real_inner_comm r.1 c.1] at hrr'
    nlinarith
  have h2 : (la + lc) * u + lb ≤ u := by
    have hb_dot : inner ℝ r.1 b.1 = (la + lc) * u + lb := by
      rw [hr_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm b.1 c.1, real_inner_self_eq_norm_sq, b.2, hab, hbc]
      ring
    linarith
  have h3 : (la + lb + lc) * u ≤ u := by
    have hsub : (la + lb + lc) * u = (la + lc) * u + lb - lb * (1 - u) := by ring
    nlinarith
  linarith

theorem triangle_no_rattler {a b c r : UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hab : inner ℝ a.1 b.1 = u) (hbc : inner ℝ b.1 c.1 = u)
    (hra : inner ℝ r.1 a.1 ≤ u) (hrb : inner ℝ r.1 b.1 ≤ u) (hrc : inner ℝ r.1 c.1 ≤ u)
    (hpos : IsPositiveSphericalTriangle a b c) (hr : r ∈ vertexSphericalTriangle a b c hpos) :
    False :=
  ear_no_rattler hu0 hu1 hab hbc hra hrb hrc (mem_vertexSphericalTriangle_inCone hpos hr)

/-- Any strictly globally convex spherical `4`-gon of contact edges (`u ∈ (0, 1)`) holds `0`
rattlers. -/
theorem convex_quad_no_rattler {v : Fin 4 → UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hv : StrictlyConvexSphPoly v)
    (hedges : ∀ i : Fin 4, inner ℝ (v i).1 (v (cycNext i)).1 = u)
    {r : UnitSphere}
    (hr_in : ∀ i : Fin 4, 0 ≤ inner ℝ r.1 (sphericalCross (v i).1 (v (cycNext i)).1))
    (hr_sep : ∀ i : Fin 4, inner ℝ r.1 (v i).1 ≤ u) :
    False := by
  obtain ⟨k, hk1, hk2, hcone⟩ := in_strictlyConvexSphPoly_iff_fan_cone hv r hr_in
  have hk4 : k.1 < 4 := k.2
  have hk_cases : k.1 = 1 ∨ k.1 = 2 := by omega
  have hv0 : v ⟨0, Nat.lt_of_lt_of_le (by decide) hv.1⟩ = v 0 := rfl
  rcases hk_cases with h1 | h2
  · have hvk : v k = v 1 := congrArg v (Fin.ext h1)
    have hvk1 : v ⟨k.1 + 1, hk2⟩ = v 2 := congrArg v (Fin.ext (by simp [h1]))
    have hcone' : InSphericalCone3 (v 0) (v 1) (v 2) r := by simpa only [hv0, hvk, hvk1] using hcone
    exact ear_no_rattler hu0 hu1 (hedges 0) (hedges 1) (hr_sep 0) (hr_sep 1) (hr_sep 2) hcone'
  · have hvk : v k = v 2 := congrArg v (Fin.ext h2)
    have hvk1 : v ⟨k.1 + 1, hk2⟩ = v 3 := congrArg v (Fin.ext (by simp [h2]))
    have hcone0 : InSphericalCone3 (v 0) (v 2) (v 3) r := by simpa only [hv0, hvk, hvk1] using hcone
    rcases hcone0 with ⟨l0, l2, l3, hl0, hl2, hl3, hreq⟩
    have hcone' : InSphericalCone3 (v 2) (v 3) (v 0) r :=
      ⟨l2, l3, l0, hl2, hl3, hl0, by rw [hreq]; abel⟩
    exact ear_no_rattler hu0 hu1 (hedges 2) (hedges 3) (hr_sep 2) (hr_sep 3) (hr_sep 0) hcone'

/-- Proof that `cos (2π / 5) < 3 / 8` via `cos(2·2π/5) = cos(3·2π/5)` (`4c² + 2c - 1 = 0`). -/
theorem cos_two_pi_div_five_lt_three_eighths :
    Real.cos (2 * Real.pi / 5) < (3 / 8 : ℝ) := by
  set x : ℝ := 2 * Real.pi / 5
  set c : ℝ := Real.cos x
  have hx_pos : 0 < x := by positivity
  have hx_lt_pi2 : x < Real.pi / 2 := by dsimp [x]; linarith [Real.pi_pos]
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt_pi2⟩
  have hc_lt1 : c < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, (by linarith [Real.pi_pos] : 0 ≤ Real.pi)⟩
      ⟨hx_pos.le, by linarith [Real.pi_pos]⟩ hx_pos
    simpa [c] using this
  have hcos_eq : Real.cos (2 * x) = Real.cos (3 * x) := by
    have hsum : 3 * x = 2 * Real.pi - 2 * x := by dsimp [x]; ring
    rw [hsum, Real.cos_two_pi_sub]
  rw [Real.cos_two_mul, Real.cos_three_mul] at hcos_eq
  have hpoly : (c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by
    change 2 * c ^ 2 - 1 = 4 * c ^ 3 - 3 * c at hcos_eq
    linarith
  have hc_sub_ne : c - 1 ≠ 0 := by linarith
  have hquad : 4 * c ^ 2 + 2 * c - 1 = 0 := (mul_eq_zero.mp hpoly).resolve_left hc_sub_ne
  nlinarith

/-- If three unit vectors satisfy `α • a + β • b + γ • c = 0` (`α, β, γ ≥ 0`, `α + β + γ > 0`),
their pairwise angles sum to `2π`. -/
theorem angle_sum_eq_two_pi_of_pos_comb_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : 0 < α + β + γ)
    (hcomb : α • a + β • b + γ • c = 0) :
    angle a b + angle b c + angle c a = 2 * Real.pi := by
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha; norm_num at ha
  have hb0 : b ≠ 0 := fun h => by rw [h, norm_zero] at hb; norm_num at hb
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; norm_num at hc
  by_cases hα0 : α = 0
  · subst hα0
    have heq : β • b = (-γ) • c := by
      have : β • b + γ • c = 0 := by simpa using hcomb
      rw [eq_neg_of_add_eq_zero_left this, neg_smul]
    have hnorm := congrArg norm heq
    rw [norm_smul, norm_smul, hb, hc, mul_one, mul_one,
      Real.norm_of_nonneg hβ, norm_neg, Real.norm_of_nonneg hγ] at hnorm
    have hβ_pos : 0 < β := by linarith
    have hbc_neg : b = -c := by
      have : β • b = (-β) • c := by simpa [hnorm] using heq
      have h1 : β • (b + c) = 0 := by rw [smul_add, this, neg_smul]; abel
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1).resolve_left hβ_pos.ne')
    rw [hbc_neg, angle_neg_right, angle_neg_self_of_nonzero hc0, angle_comm c a]
    ring
  · by_cases hβ0 : β = 0
    · subst hβ0
      have heq : α • a = (-γ) • c := by
        have : α • a + γ • c = 0 := by simpa using hcomb
        rw [eq_neg_of_add_eq_zero_left this, neg_smul]
      have hnorm := congrArg norm heq
      rw [norm_smul, norm_smul, ha, hc, mul_one, mul_one,
        Real.norm_of_nonneg hα, norm_neg, Real.norm_of_nonneg hγ] at hnorm
      have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      have hac_neg : a = -c := by
        have : α • a = (-α) • c := by simpa [hnorm] using heq
        have h1 : α • (a + c) = 0 := by rw [smul_add, this, neg_smul]; abel
        exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1).resolve_left hα_pos.ne')
      rw [hac_neg, angle_neg_left, angle_neg_right, angle_comm b c]
      have : angle c c = 0 := angle_self hc0
      rw [this]
      ring
    · by_cases hγ0 : γ = 0
      · subst hγ0
        have heq : α • a = (-β) • b := by
          have : α • a + β • b = 0 := by simpa using hcomb
          rw [eq_neg_of_add_eq_zero_left this, neg_smul]
        have hnorm := congrArg norm heq
        rw [norm_smul, norm_smul, ha, hb, mul_one, mul_one,
          Real.norm_of_nonneg hα, norm_neg, Real.norm_of_nonneg hβ] at hnorm
        have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have hab_neg : a = -b := by
          have : α • a = (-α) • b := by simpa [hnorm] using heq
          have h1 : α • (a + b) = 0 := by rw [smul_add, this, neg_smul]; abel
          exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1).resolve_left hα_pos.ne')
        rw [hab_neg, angle_neg_self_of_nonzero hb0, angle_neg_right, angle_comm c b]
        ring
      · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
        have hγ_pos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
        set x := β / α
        set y := γ / α
        have hx : 0 < x := div_pos hβ_pos hα_pos
        have hy : 0 < y := div_pos hγ_pos hα_pos
        have hna_eq : -a = x • b + y • c := by
          have h0 : α⁻¹ • (α • a + β • b + γ • c) = α⁻¹ • (0 : V) := by rw [hcomb]
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul, smul_zero] at h0
          rw [neg_eq_iff_add_eq_zero]
          simpa [x, y, div_eq_inv_mul, add_assoc] using h0
        set u := inner ℝ b c
        have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
        have hcc : inner ℝ c c = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
        have hna_na : inner ℝ (-a) (-a) = 1 := by
          rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, ha]; norm_num
        have hxyu : x ^ 2 + 2 * x * y * u + y ^ 2 = 1 := by
          have h1 := hna_na
          conv_lhs at h1 => rw [hna_eq, inner_add_left, inner_add_right, inner_add_right]
          simp only [real_inner_smul_left, real_inner_smul_right] at h1
          rw [hbb, hcc, real_inner_comm b c] at h1
          change x * (x * 1) + y * (x * u) + (x * (y * u) + y * (y * 1)) = 1 at h1
          linarith
        have hb_na : inner ℝ b (-a) = x + y * u := by
          rw [hna_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hbb]
          ring
        have hc_na : inner ℝ (-a) c = x * u + y := by
          rw [hna_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hcc]
          dsimp [u]
          ring
        set θ₁ := angle b (-a)
        set θ₂ := angle (-a) c
        have hc1 : Real.cos θ₁ = x + y * u := by
          rw [cos_angle, hb, norm_neg, ha, mul_one, div_one, hb_na]
        have hc2 : Real.cos θ₂ = x * u + y := by
          rw [cos_angle, norm_neg, ha, hc, mul_one, div_one, hc_na]
        have hu_le1 : u ≤ 1 := by
          have := abs_real_inner_le_norm b c; rw [hb, hc, mul_one] at this; exact (abs_le.mp this).2
        have hm1_le_u : -1 ≤ u := by
          have := abs_real_inner_le_norm b c; rw [hb, hc, mul_one] at this; exact (abs_le.mp this).1
        have h1mu : 0 ≤ 1 - u ^ 2 := by nlinarith
        have hs1_sq : Real.sin θ₁ ^ 2 = (y * Real.sqrt (1 - u ^ 2)) ^ 2 := by
          have h := Real.sin_sq_add_cos_sq θ₁
          rw [hc1] at h
          rw [mul_pow, Real.sq_sqrt h1mu]
          linear_combination h - hxyu
        have hs1 : Real.sin θ₁ = y * Real.sqrt (1 - u ^ 2) := by
          have hsin_nn : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
          have hrhs_nn : 0 ≤ y * Real.sqrt (1 - u ^ 2) := mul_nonneg hy.le (Real.sqrt_nonneg _)
          exact (sq_eq_sq₀ hsin_nn hrhs_nn).mp hs1_sq
        have hs2_sq : Real.sin θ₂ ^ 2 = (x * Real.sqrt (1 - u ^ 2)) ^ 2 := by
          have h := Real.sin_sq_add_cos_sq θ₂
          rw [hc2] at h
          rw [mul_pow, Real.sq_sqrt h1mu]
          linear_combination h - hxyu
        have hs2 : Real.sin θ₂ = x * Real.sqrt (1 - u ^ 2) := by
          have hsin_nn : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
          have hrhs_nn : 0 ≤ x * Real.sqrt (1 - u ^ 2) := mul_nonneg hx.le (Real.sqrt_nonneg _)
          exact (sq_eq_sq₀ hsin_nn hrhs_nn).mp hs2_sq
        have hcos_sum : Real.cos (θ₁ + θ₂) = Real.cos (angle b c) := by
          rw [Real.cos_add, hc1, hc2, hs1, hs2, cos_angle, hb, hc, mul_one, div_one]
          have hr2 : Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2) = 1 - u ^ 2 := Real.mul_self_sqrt h1mu
          calc (x + y * u) * (x * u + y) - (y * Real.sqrt (1 - u ^ 2)) * (x * Real.sqrt (1 - u ^ 2))
              = (x + y * u) * (x * u + y) - x * y * (Real.sqrt (1 - u ^ 2) * Real.sqrt (1 - u ^ 2)) := by ring
            _ = (x + y * u) * (x * u + y) - x * y * (1 - u ^ 2) := by rw [hr2]
            _ = u * (x ^ 2 + 2 * x * y * u + y ^ 2) := by ring
            _ = u := by rw [hxyu, mul_one]
        have hsum_le_pi : θ₁ + θ₂ ≤ Real.pi := by
          have hsum_cos : 0 ≤ Real.cos θ₁ + Real.cos θ₂ := by
            rw [hc1, hc2]
            have : x + y * u + (x * u + y) = (x + y) * (1 + u) := by ring
            rw [this]
            exact mul_nonneg (by positivity) (by linarith)
          by_contra hgt
          push Not at hgt
          have hlt : Real.pi - θ₂ < θ₁ := by linarith
          have h1 : Real.pi - θ₂ ∈ Set.Icc 0 Real.pi := ⟨by linarith [angle_le_pi (-a) c], by linarith [angle_nonneg (-a) c]⟩
          have h2 : θ₁ ∈ Set.Icc 0 Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
          have hanti := Real.strictAntiOn_cos h1 h2 hlt
          rw [Real.cos_pi_sub] at hanti
          linarith
        have hθ_eq : θ₁ + θ₂ = angle b c := by
          have := congrArg Real.arccos hcos_sum
          rwa [Real.arccos_cos (add_nonneg (angle_nonneg _ _) (angle_nonneg _ _)) hsum_le_pi,
            Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at this
        have ha1 : angle a b = Real.pi - θ₁ := by
          rw [show θ₁ = angle (-a) b by exact angle_comm b (-a), angle_neg_left]; ring
        have ha2 : angle c a = Real.pi - θ₂ := by
          rw [show θ₂ = angle c (-a) by exact angle_comm (-a) c, angle_neg_right]; ring
        linarith

/-- Any strictly globally convex spherical `5`-gon of contact edges with `u ∈ [3 / 5, 629 / 1000]`
holds `0` rattlers (valid immediately under our Delsarte degree-11 bound `3/5 < uOpt17`). -/
theorem convex_pentagon_no_rattler {v : Fin 5 → UnitSphere} {u : ℝ}
    (hu_lo : (3 / 5 : ℝ) ≤ u) (hu_hi : u ≤ 629 / 1000)
    (hv : StrictlyConvexSphPoly v)
    (hedges : ∀ i : Fin 5, inner ℝ (v i).1 (v (cycNext i)).1 = u)
    {r : UnitSphere}
    (hr_in : ∀ i : Fin 5, 0 ≤ inner ℝ r.1 (sphericalCross (v i).1 (v (cycNext i)).1))
    (hr_sep : ∀ i : Fin 5, inner ℝ r.1 (v i).1 ≤ u) :
    False := by
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have harc_lt : Real.arccos u < Real.pi / 3 := by
    have hcos_lt : Real.cos (Real.pi / 3) < u := by rw [Real.cos_pi_div_three]; linarith
    have harc := Real.arccos_lt_arccos (by rw [Real.cos_pi_div_three]; norm_num) hcos_lt hu1.le
    rwa [Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
  -- Step 1: Rotate to show every v_i satisfies -u ≤ ⟪r, v_i⟫ and r lies in the middle cone of v_0
  have hlower : ∀ idx : Fin 5, -u ≤ inner ℝ r.1 (v idx).1 := by
    intro idx
    let w : Fin 5 → UnitSphere := fun i => v ⟨(i.1 + idx.1) % 5, Nat.mod_lt _ (Fin.pos i)⟩
    have hw : StrictlyConvexSphPoly w := strictlyConvexSphPoly_rotate v hv idx
    have hw_edges : ∀ i : Fin 5, inner ℝ (w i).1 (w (cycNext i)).1 = u := by
      intro i
      have hnext : (⟨((i.1 + idx.1) % 5 + 1) % 5, Nat.mod_lt _ (Fin.pos i)⟩ : Fin 5) =
          ⟨((cycNext i).1 + idx.1) % 5, Nat.mod_lt _ (Fin.pos i)⟩ := by
        ext; simp [cycNext, Nat.mod_add_mod, add_assoc, add_comm 1 idx.1]
      change inner ℝ (v ⟨(i.1 + idx.1) % 5, _⟩).1 (v ⟨((cycNext i).1 + idx.1) % 5, _⟩).1 = u
      rw [← hnext]
      exact hedges ⟨(i.1 + idx.1) % 5, Nat.mod_lt _ (Fin.pos i)⟩
    have hw_in : ∀ i : Fin 5, 0 ≤ inner ℝ r.1 (sphericalCross (w i).1 (w (cycNext i)).1) := by
      intro i
      have hnext : (⟨((i.1 + idx.1) % 5 + 1) % 5, Nat.mod_lt _ (Fin.pos i)⟩ : Fin 5) =
          ⟨((cycNext i).1 + idx.1) % 5, Nat.mod_lt _ (Fin.pos i)⟩ := by
        ext; simp [cycNext, Nat.mod_add_mod, add_assoc, add_comm 1 idx.1]
      change 0 ≤ inner ℝ r.1 (sphericalCross (v ⟨(i.1 + idx.1) % 5, _⟩).1
        (v ⟨((cycNext i).1 + idx.1) % 5, _⟩).1)
      rw [← hnext]
      exact hr_in ⟨(i.1 + idx.1) % 5, Nat.mod_lt _ (Fin.pos i)⟩
    have hw_sep : ∀ i : Fin 5, inner ℝ r.1 (w i).1 ≤ u := fun i => hr_sep _
    obtain ⟨k, hk1, hk2, hcone⟩ := in_strictlyConvexSphPoly_iff_fan_cone hw r hw_in
    have hk5 : k.1 < 5 := k.2
    have hk_cases : k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
    have hw0_fin : w ⟨0, Nat.lt_of_lt_of_le (by decide) hw.1⟩ = w 0 := rfl
    rcases hk_cases with h1 | h2 | h3
    · exfalso
      have hwk : w k = w 1 := congrArg w (Fin.ext h1)
      have hwk1 : w ⟨k.1 + 1, hk2⟩ = w 2 := congrArg w (Fin.ext (by simp [h1]))
      have hcone' : InSphericalCone3 (w 0) (w 1) (w 2) r := by simpa only [hw0_fin, hwk, hwk1] using hcone
      exact ear_no_rattler hu0 hu1 (hw_edges 0) (hw_edges 1) (hw_sep 0) (hw_sep 1) (hw_sep 2) hcone'
    · have hwk : w k = w 2 := congrArg w (Fin.ext h2)
      have hwk1 : w ⟨k.1 + 1, hk2⟩ = w 3 := congrArg w (Fin.ext (by simp [h2]))
      have hcone0 : InSphericalCone3 (w 0) (w 2) (w 3) r := by simpa only [hw0_fin, hwk, hwk1] using hcone
      rcases hcone0 with ⟨l0, l2, l3, hl0, hl2, hl3, hreq⟩
      have hp2 : 2 * u ^ 2 - 1 ≤ inner ℝ (w 0).1 (w 2).1 := by
        have htri : geoDist (w 0) (w 2) ≤ geoDist (w 0) (w 1) + geoDist (w 1) (w 2) :=
          geoDist_triangle (w 0) (w 1) (w 2)
        have hd01 : geoDist (w 0) (w 1) = Real.arccos u := by
          rw [geoDist_eq_arccos_inner, show (w 1) = w (cycNext 0) by rfl, hw_edges 0]
        have hd12 : geoDist (w 1) (w 2) = Real.arccos u := by
          rw [geoDist_eq_arccos_inner, show (w 2) = w (cycNext 1) by rfl, hw_edges 1]
        have hsum_pi : 2 * Real.arccos u ≤ Real.pi := by linarith [Real.pi_pos]
        have hle2 : geoDist (w 0) (w 2) ≤ 2 * Real.arccos u := by linarith
        have hcos := Real.antitoneOn_cos ⟨geoDist_nonneg _ _, geoDist_le_pi _ _⟩
          ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg _), hsum_pi⟩ hle2
        rw [cos_geoDist, Real.cos_two_mul, Real.cos_arccos (by linarith) hu1.le] at hcos
        exact hcos
      have hp3 : 2 * u ^ 2 - 1 ≤ inner ℝ (w 0).1 (w 3).1 := by
        have htri : geoDist (w 0) (w 3) ≤ geoDist (w 0) (w 4) + geoDist (w 4) (w 3) :=
          geoDist_triangle (w 0) (w 4) (w 3)
        have he4 : inner ℝ (w 4).1 (w 0).1 = u := by
          simpa [show cycNext (4 : Fin 5) = 0 by decide] using hw_edges 4
        have he3 : inner ℝ (w 3).1 (w 4).1 = u := by
          simpa [show cycNext (3 : Fin 5) = 4 by decide] using hw_edges 3
        have hd04 : geoDist (w 0) (w 4) = Real.arccos u := by
          rw [geoDist_eq_arccos_inner, real_inner_comm (w 4).1 (w 0).1, he4]
        have hd43 : geoDist (w 4) (w 3) = Real.arccos u := by
          rw [geoDist_eq_arccos_inner, real_inner_comm (w 3).1 (w 4).1, he3]
        have hsum_pi : 2 * Real.arccos u ≤ Real.pi := by linarith [Real.pi_pos]
        have hle3 : geoDist (w 0) (w 3) ≤ 2 * Real.arccos u := by linarith
        have hcos := Real.antitoneOn_cos ⟨geoDist_nonneg _ _, geoDist_le_pi _ _⟩
          ⟨mul_nonneg (by norm_num) (Real.arccos_nonneg _), hsum_pi⟩ hle3
        rw [cos_geoDist, Real.cos_two_mul, Real.cos_arccos (by linarith) hu1.le] at hcos
        exact hcos
      by_contra hlt
      push Not at hlt
      have hw0 : w 0 = v idx := congrArg v (Fin.ext (by simp [Nat.mod_eq_of_lt idx.2]))
      have hc0_eq : inner ℝ r.1 (w 0).1 = inner ℝ r.1 (v idx).1 := by rw [hw0]
      have h1_ineq : 1 ≤ -u * l0 + (l2 + l3) * u := by
        have hrr' : inner ℝ (l0 • (w 0).1 + l2 • (w 2).1 + l3 • (w 3).1) r.1 = 1 := by
          have hrr : inner ℝ r.1 r.1 = 1 := by rw [real_inner_self_eq_norm_sq, r.2]; norm_num
          rwa [← hreq]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_comm r.1 (w 0).1, real_inner_comm r.1 (w 2).1,
          real_inner_comm r.1 (w 3).1, hc0_eq] at hrr'
        have h2le := hw_sep 2; have h3le := hw_sep 3
        nlinarith
      have h23 : inner ℝ (w 2).1 (w 3).1 = u := by
        have := hw_edges 2; simpa [show cycNext (2 : Fin 5) = 3 by decide] using this
      have hc2_eq : inner ℝ r.1 (w 2).1 = l0 * inner ℝ (w 0).1 (w 2).1 + l2 + l3 * u := by
        rw [hreq, inner_add_left, inner_add_left]
        simp only [real_inner_smul_left]
        rw [real_inner_self_eq_norm_sq, (w 2).2, real_inner_comm (w 2).1 (w 3).1, h23]
        ring
      have hc3_eq : inner ℝ r.1 (w 3).1 = l0 * inner ℝ (w 0).1 (w 3).1 + l2 * u + l3 := by
        rw [hreq, inner_add_left, inner_add_left]
        simp only [real_inner_smul_left]
        rw [real_inner_self_eq_norm_sq, (w 3).2, h23]
        ring
      have hsum_23 : l0 * (inner ℝ (w 0).1 (w 2).1 + inner ℝ (w 0).1 (w 3).1) + (1 + u) * (l2 + l3) ≤ 2 * u := by
        linarith [hw_sep 2, hw_sep 3]
      have hm_pos : 0 < 1 + u + inner ℝ (w 0).1 (w 2).1 + inner ℝ (w 0).1 (w 3).1 := by nlinarith
      have hl0_prod : 0 ≤ u * l0 * (1 + u + inner ℝ (w 0).1 (w 2).1 + inner ℝ (w 0).1 (w 3).1) :=
        mul_nonneg (mul_nonneg hu0.le hl0) hm_pos.le
      have h1u : (1 + u) * (1 + u * l0) ≤ (1 + u) * ((l2 + l3) * u) :=
        mul_le_mul_of_nonneg_left (by linarith [h1_ineq]) (by linarith)
      have hsum_u := mul_le_mul_of_nonneg_left hsum_23 hu0.le
      have hbad : 1 + u ≤ 2 * u ^ 2 := by linarith
      nlinarith
    · exfalso
      have hwk : w k = w 3 := congrArg w (Fin.ext h3)
      have hwk1 : w ⟨k.1 + 1, hk2⟩ = w 4 := congrArg w (Fin.ext (by simp [h3]))
      have hcone0 : InSphericalCone3 (w 0) (w 3) (w 4) r := by simpa only [hw0_fin, hwk, hwk1] using hcone
      rcases hcone0 with ⟨l0, l3, l4, hl0, hl3, hl4, hreq⟩
      have hcone' : InSphericalCone3 (w 3) (w 4) (w 0) r :=
        ⟨l3, l4, l0, hl3, hl4, hl0, by rw [hreq]; abel⟩
      exact ear_no_rattler hu0 hu1 (hw_edges 3) (hw_edges 4) (hw_sep 3) (hw_sep 4) (hw_sep 0) hcone'
  -- Step 2: Every side angle from r satisfies cos β_i ≥ u/(1+u) ≥ 3/8 > cos(2π/5), so β_i < 2π/5
  have hβ_lt : ∀ i : Fin 5, sphericalInteriorAngle r (v i) (v (cycNext i)) < 2 * Real.pi / 5 := by
    intro i
    set x := inner ℝ r.1 (v i).1
    set y := inner ℝ r.1 (v (cycNext i)).1
    have hx_b : -u ≤ x ∧ x ≤ u := ⟨hlower i, hr_sep i⟩
    have hy_b : -u ≤ y ∧ y ≤ u := ⟨hlower (cycNext i), hr_sep (cycNext i)⟩
    have hxy_le : x * y ≤ u ^ 2 := by nlinarith [abs_le.mpr hx_b, abs_le.mpr hy_b]
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith
    have hy1 : 0 < 1 - y ^ 2 := by nlinarith
    have h1xy : 0 < 1 - x * y := by nlinarith
    have hsq_le : (1 - x ^ 2) * (1 - y ^ 2) ≤ (1 - x * y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr hx1) (Real.sqrt_pos.mpr hy1)
    have hsqrt_le : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤ 1 - x * y := by
      rw [← Real.sqrt_mul hx1.le, Real.sqrt_le_iff]
      exact ⟨h1xy.le, hsq_le⟩
    have hcos_lb : u / (1 + u) ≤ Real.cos (sphericalInteriorAngle r (v i) (v (cycNext i))) := by
      rw [cos_sphericalInteriorAngle_eq, hedges i]
      change u / (1 + u) ≤ (u - x * y) / (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2))
      rw [le_div_iff₀ hsqrt_pos]
      have hlin : (u / (1 + u)) * (1 - x * y) ≤ u - x * y := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        linarith
      exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans hlin
    have h38 : (3 / 8 : ℝ) ≤ u / (1 + u) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hcos_gt : Real.cos (2 * Real.pi / 5) < Real.cos (sphericalInteriorAngle r (v i) (v (cycNext i))) :=
      cos_two_pi_div_five_lt_three_eighths.trans_le (h38.trans hcos_lb)
    by_contra hge
    push Not at hge
    have hanti := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨angle_nonneg _ _, angle_le_pi _ _⟩ hge
    change Real.cos (sphericalInteriorAngle r (v i) (v (cycNext i))) ≤ Real.cos (2 * Real.pi / 5) at hanti
    linarith
  -- Step 3: Fan from v_0 puts r in cone(v_0, v_2, v_3), giving 2π ≤ ∑ β_i < 5 * (2π/5) = 2π!
  obtain ⟨k, hk1, hk2, hcone⟩ := in_strictlyConvexSphPoly_iff_fan_cone hv r hr_in
  have hk5 : k.1 < 5 := k.2
  have hk_cases : k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3 := by omega
  have hv0_fin : v ⟨0, Nat.lt_of_lt_of_le (by decide) hv.1⟩ = v 0 := rfl
  have hmid : InSphericalCone3 (v 0) (v 2) (v 3) r := by
    rcases hk_cases with h1 | h2 | h3
    · exfalso
      have hvk : v k = v 1 := congrArg v (Fin.ext h1)
      have hvk1 : v ⟨k.1 + 1, hk2⟩ = v 2 := congrArg v (Fin.ext (by simp [h1]))
      have hcone' : InSphericalCone3 (v 0) (v 1) (v 2) r := by simpa only [hv0_fin, hvk, hvk1] using hcone
      exact ear_no_rattler hu0 hu1 (hedges 0) (hedges 1) (hr_sep 0) (hr_sep 1) (hr_sep 2) hcone'
    · have hvk : v k = v 2 := congrArg v (Fin.ext h2)
      have hvk1 : v ⟨k.1 + 1, hk2⟩ = v 3 := congrArg v (Fin.ext (by simp [h2]))
      simpa only [hv0_fin, hvk, hvk1] using hcone
    · exfalso
      have hvk : v k = v 3 := congrArg v (Fin.ext h3)
      have hvk1 : v ⟨k.1 + 1, hk2⟩ = v 4 := congrArg v (Fin.ext (by simp [h3]))
      have hcone0 : InSphericalCone3 (v 0) (v 3) (v 4) r := by simpa only [hv0_fin, hvk, hvk1] using hcone
      rcases hcone0 with ⟨l0, l3, l4, hl0, hl3, hl4, hreq⟩
      have hcone' : InSphericalCone3 (v 3) (v 4) (v 0) r :=
        ⟨l3, l4, l0, hl3, hl4, hl0, by rw [hreq]; abel⟩
      exact ear_no_rattler hu0 hu1 (hedges 3) (hedges 4) (hr_sep 3) (hr_sep 4) (hr_sep 0) hcone'
  rcases hmid with ⟨l0, l2, l3, hl0, hl2, hl3, hreq⟩
  have ht_ne : ∀ i : Fin 5, sphericalTangent r (v i) ≠ 0 := fun i =>
    sphericalTangent_ne_zero_of_inner_lt_one (by linarith [hlower i]) (by linarith [hr_sep i])
  let w : Fin 5 → Danzer17.E3 := fun i => ‖sphericalTangent r (v i)‖⁻¹ • sphericalTangent r (v i)
  have hw_norm : ∀ i : Fin 5, ‖w i‖ = 1 := fun i => by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (ht_ne i))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ht_ne i))]
  have hw_eq : ∀ i : Fin 5, sphericalTangent r (v i) = ‖sphericalTangent r (v i)‖ • w i := fun i => by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ht_ne i)), one_smul]
  have hcomb_t : l0 • sphericalTangent r (v 0) + l2 • sphericalTangent r (v 2) +
      l3 • sphericalTangent r (v 3) = 0 := by
    have hrr : inner ℝ r.1 r.1 = 1 := by rw [real_inner_self_eq_norm_sq, r.2]; norm_num
    have hsum1 : l0 * inner ℝ r.1 (v 0).1 + l2 * inner ℝ r.1 (v 2).1 + l3 * inner ℝ r.1 (v 3).1 = 1 := by
      have h := congrArg (fun z => inner ℝ r.1 z) hreq
      rw [hrr, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right] at h
      exact h.symm
    simp only [sphericalTangent, smul_sub, smul_smul]
    calc (l0 • (v 0).1 - (l0 * inner ℝ r.1 (v 0).1) • r.1) +
         (l2 • (v 2).1 - (l2 * inner ℝ r.1 (v 2).1) • r.1) +
         (l3 • (v 3).1 - (l3 * inner ℝ r.1 (v 3).1) • r.1)
        = (l0 • (v 0).1 + l2 • (v 2).1 + l3 • (v 3).1) -
          (l0 * inner ℝ r.1 (v 0).1 + l2 * inner ℝ r.1 (v 2).1 + l3 * inner ℝ r.1 (v 3).1) • r.1 := by
            module
      _ = r.1 - (1 : ℝ) • r.1 := by rw [← hreq, hsum1]
      _ = 0 := by rw [one_smul, sub_self]
  set μ0 := l0 * ‖sphericalTangent r (v 0)‖
  set μ2 := l2 * ‖sphericalTangent r (v 2)‖
  set μ3 := l3 * ‖sphericalTangent r (v 3)‖
  have hμ_pos : 0 < μ0 + μ2 + μ3 := by
    have hμ0_nn : 0 ≤ μ0 := mul_nonneg hl0 (norm_nonneg _)
    have hμ2_nn : 0 ≤ μ2 := mul_nonneg hl2 (norm_nonneg _)
    have hμ3_nn : 0 ≤ μ3 := mul_nonneg hl3 (norm_nonneg _)
    by_contra hle
    push Not at hle
    have hμ0 : μ0 = 0 := by linarith
    have hμ2 : μ2 = 0 := by linarith
    have hμ3 : μ3 = 0 := by linarith
    have hl0' : l0 = 0 := (mul_eq_zero.mp hμ0).resolve_right (norm_ne_zero_iff.mpr (ht_ne 0))
    have hl2' : l2 = 0 := (mul_eq_zero.mp hμ2).resolve_right (norm_ne_zero_iff.mpr (ht_ne 2))
    have hl3' : l3 = 0 := (mul_eq_zero.mp hμ3).resolve_right (norm_ne_zero_iff.mpr (ht_ne 3))
    rw [hl0', hl2', hl3', zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hreq
    have hn := r.2
    rw [hreq, norm_zero] at hn
    norm_num at hn
  have hcomb_w : μ0 • w 0 + μ2 • w 2 + μ3 • w 3 = 0 := by
    calc μ0 • w 0 + μ2 • w 2 + μ3 • w 3
        = l0 • (‖sphericalTangent r (v 0)‖ • w 0) + l2 • (‖sphericalTangent r (v 2)‖ • w 2) +
          l3 • (‖sphericalTangent r (v 3)‖ • w 3) := by simp only [μ0, μ2, μ3, smul_smul]
      _ = l0 • sphericalTangent r (v 0) + l2 • sphericalTangent r (v 2) +
          l3 • sphericalTangent r (v 3) := by rw [← hw_eq 0, ← hw_eq 2, ← hw_eq 3]
      _ = 0 := hcomb_t
  have hsum_2pi := angle_sum_eq_two_pi_of_pos_comb_zero (hw_norm 0) (hw_norm 2) (hw_norm 3)
    (mul_nonneg hl0 (norm_nonneg _)) (mul_nonneg hl2 (norm_nonneg _)) (mul_nonneg hl3 (norm_nonneg _))
    hμ_pos hcomb_w
  have hang_eq : ∀ i j : Fin 5, sphericalInteriorAngle r (v i) (v j) = angle (w i) (w j) := by
    intro i j
    unfold sphericalInteriorAngle
    rw [hw_eq i, hw_eq j, angle_smul_left_of_pos _ _ (norm_pos_iff.mpr (ht_ne i)),
      angle_smul_right_of_pos _ _ (norm_pos_iff.mpr (ht_ne j))]
  have h02 : angle (w 0) (w 2) ≤ angle (w 0) (w 1) + angle (w 1) (w 2) :=
    InnerProductGeometry.angle_le_angle_add_angle (w 0) (w 1) (w 2)
  have h30 : angle (w 3) (w 0) ≤ angle (w 3) (w 4) + angle (w 4) (w 0) :=
    InnerProductGeometry.angle_le_angle_add_angle (w 3) (w 4) (w 0)
  have hb0 : sphericalInteriorAngle r (v 0) (v 1) < 2 * Real.pi / 5 := by
    simpa [show cycNext (0 : Fin 5) = 1 by decide] using hβ_lt 0
  have hb1 : sphericalInteriorAngle r (v 1) (v 2) < 2 * Real.pi / 5 := by
    simpa [show cycNext (1 : Fin 5) = 2 by decide] using hβ_lt 1
  have hb2 : sphericalInteriorAngle r (v 2) (v 3) < 2 * Real.pi / 5 := by
    simpa [show cycNext (2 : Fin 5) = 3 by decide] using hβ_lt 2
  have hb3 : sphericalInteriorAngle r (v 3) (v 4) < 2 * Real.pi / 5 := by
    simpa [show cycNext (3 : Fin 5) = 4 by decide] using hβ_lt 3
  have hb4 : sphericalInteriorAngle r (v 4) (v 0) < 2 * Real.pi / 5 := by
    simpa [show cycNext (4 : Fin 5) = 0 by decide] using hβ_lt 4
  rw [hang_eq] at hb0 hb1 hb2 hb3 hb4
  linarith

/-- Any unit point `r` with `⟪r, a⟫ ≤ u` and `⟪r, b⟫ ≤ u` (where `⟪a, b⟫ = u ∈ (-1, 1)`) lies at
distance strictly greater than `(arccos u) / 2` from every point of the geodesic arc `[a, b]`. -/
theorem rattler_dist_to_contact_edge_gt_half {a b r x : UnitSphere} {u : ℝ}
    (hm1 : -1 < u) (hu1 : u < 1) (hab : inner ℝ a.1 b.1 = u)
    (hra : inner ℝ r.1 a.1 ≤ u) (hrb : inner ℝ r.1 b.1 ≤ u)
    (hx : OnGeodesicArc a b x) :
    Real.arccos u / 2 < geoDist r x := by
  rcases hx with ⟨α, β, hα, hβ, hαβ, c, hc, hcx⟩
  have hcsq : (1 + u) / 2 ≤ c ^ 2 := by
    have hxx : inner ℝ (c • x.1) (c • x.1) = c ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, x.2]; ring
    rw [hcx, inner_add_left, inner_add_right, inner_add_right] at hxx
    simp only [real_inner_smul_left, real_inner_smul_right] at hxx
    have haa : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
    have hbb : inner ℝ b.1 b.1 = 1 := by rw [real_inner_self_eq_norm_sq, b.2]; norm_num
    rw [haa, hbb, real_inner_comm a.1 b.1, hab] at hxx
    have hnonneg : 0 ≤ (1 - u) * (α - β) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hsq1 : (α + β) ^ 2 = 1 := by rw [hαβ]; norm_num
    nlinarith
  have hcrx : c * inner ℝ r.1 x.1 ≤ u := by
    have hr := congrArg (fun z => inner ℝ r.1 z) hcx
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hr
    nlinarith
  have hc_pos_half : Real.cos (Real.arccos u / 2) = Real.sqrt ((1 + u) / 2) := by
    have hcos_sq : Real.cos (Real.arccos u / 2) ^ 2 = (1 + u) / 2 := by
      have h2 := Real.cos_two_mul (Real.arccos u / 2)
      rw [show 2 * (Real.arccos u / 2) = Real.arccos u by ring,
        Real.cos_arccos hm1.le hu1.le] at h2
      linarith
    have hnn : 0 ≤ Real.cos (Real.arccos u / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.arccos_nonneg u, Real.pi_pos],
        by linarith [Real.arccos_le_pi u, Real.pi_pos]⟩
    rw [← Real.sqrt_sq hnn, hcos_sq]
  have hc_ge : Real.cos (Real.arccos u / 2) ≤ c := by
    rw [hc_pos_half, Real.sqrt_le_iff]
    exact ⟨hc.le, hcsq⟩
  have hrx_lt : inner ℝ r.1 x.1 < Real.cos (Real.arccos u / 2) := by
    have h1u : 0 < (1 + u) / 2 := by linarith
    have hc_sq_gt_u : u < Real.cos (Real.arccos u / 2) ^ 2 := by
      rw [hc_pos_half, Real.sq_sqrt h1u.le]
      linarith
    have hc_gt0 : 0 < Real.cos (Real.arccos u / 2) := by
      rw [hc_pos_half]; exact Real.sqrt_pos.mpr h1u
    have h2 : c ^ 2 > u := lt_of_lt_of_le (by linarith) hcsq
    by_contra hnot
    push Not at hnot
    have hc_rx : c * Real.cos (Real.arccos u / 2) ≤ c * inner ℝ r.1 x.1 :=
      mul_le_mul_of_nonneg_left hnot hc.le
    have hcc : Real.cos (Real.arccos u / 2) ^ 2 ≤ c * Real.cos (Real.arccos u / 2) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hc_ge hc_gt0.le
    linarith
  rw [geoDist_eq_arccos_inner]
  have harc := Real.arccos_lt_arccos (neg_one_le_inner r x) hrx_lt (Real.cos_le_one _)
  rwa [Real.arccos_cos (by linarith [Real.arccos_nonneg u, Real.pi_pos])
    (by linarith [Real.arccos_le_pi u, Real.pi_pos])] at harc

end

end TammesContactGraphs.GlobalOpt
