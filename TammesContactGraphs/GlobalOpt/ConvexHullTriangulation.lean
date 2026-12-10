import TammesContactGraphs.GlobalOpt.CombinatorialMap
import TammesContactGraphs.GlobalOpt.ContactGeom
import LeanGeodesy.Spherical.TriangleAngle
import LeanGeodesy.Spherical.SurfaceMeasure
import LeanGeodesy.Spherical.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Active Convex-Hull Fan Triangulation and Euler Characteristic

Given an injective configuration `q : Fin n → UnitSphere` (`n ≥ 4`, in practice the active
vertices of a min-edge optimal 17-point Tammes configuration) whose convex hull contains an
open ball `Metric.ball 0 ε` around the origin (`ε > 0`), this file constructs:

1. Exact supporting facets `IsFacet q S` (`3 ≤ S.card`, unique outward normal `u_S : UnitSphere`,
   unique height `h_S ∈ (0, 1)`), with cyclic counterclockwise ordering `facetCycle q S` satisfying
   `StrictlyConvexSphPoly (fun k => q (facetCycle q S k))`.
2. Gift-wrapping (`giftWrap`) around any supporting edge `a → b` to the unique adjacent facet `S₁`,
   showing every vertex lies in some facet and every contact edge `(u ∈ (-1, 1))` bounds two
   distinct facets.
3. Fan triangulation (`HullTriangle q`, `HullDart q`) of every facet from `S.min' _`, proving:
   - pairwise disjointness of `openVertexSphericalTriangle`s,
   - almost-everywhere covering of `UnitSphere` off edge great circles `hullBadSet`,
   - combinatorial map `hullTriMap : CombMap (Fin n) (HullDart q)` with `hullTriMap.isConnected`
     and `hullTriMap.eulerChar = 2` (from Girard's formula and `4π` sphere area).
-/

namespace TammesContactGraphs.GlobalOpt

open scoped BigOperators
open Geodesy.Spherical MeasureTheory Topology

/-! ## Section 1: Cross-Product Algebra & Coplanar Circle Determinant -/

lemma sphericalCross_0 (a b : Danzer17.E3) :
    (sphericalCross a b).ofLp 0 = a.ofLp 1 * b.ofLp 2 - a.ofLp 2 * b.ofLp 1 := rfl

lemma sphericalCross_1 (a b : Danzer17.E3) :
    (sphericalCross a b).ofLp 1 = a.ofLp 2 * b.ofLp 0 - a.ofLp 0 * b.ofLp 2 := rfl

lemma sphericalCross_2 (a b : Danzer17.E3) :
    (sphericalCross a b).ofLp 2 = a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0 := rfl

lemma inner_E3_eq (a b : Danzer17.E3) :
    inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial]
  ring

lemma sphericalCross_self (x : Danzer17.E3) : sphericalCross x x = 0 := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma sphericalCross_anticomm (x y : Danzer17.E3) :
    sphericalCross x y = -sphericalCross y x := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma inner_sphericalCross_triple (a b c : Danzer17.E3) :
    inner ℝ a (sphericalCross b c) = inner ℝ b (sphericalCross c a) := by
  simp only [inner_E3_eq, sphericalCross_0, sphericalCross_1, sphericalCross_2]
  ring

lemma inner_sphericalCross_triple' (a b c : Danzer17.E3) :
    inner ℝ a (sphericalCross b c) = inner ℝ c (sphericalCross a b) := by
  rw [inner_sphericalCross_triple, inner_sphericalCross_triple]

lemma inner_sphericalCross_self_left (a b : Danzer17.E3) :
    inner ℝ a (sphericalCross a b) = 0 := by
  rw [inner_sphericalCross_triple', sphericalCross_self, inner_zero_right]

lemma inner_sphericalCross_self_right (a b : Danzer17.E3) :
    inner ℝ b (sphericalCross a b) = 0 := by
  rw [inner_sphericalCross_triple, sphericalCross_self, inner_zero_right]

lemma inner_sphericalCross_self_left' (a b : Danzer17.E3) :
    inner ℝ (sphericalCross a b) a = 0 := by
  rw [real_inner_comm, inner_sphericalCross_self_left]

lemma inner_sphericalCross_self_right' (a b : Danzer17.E3) :
    inner ℝ (sphericalCross a b) b = 0 := by
  rw [real_inner_comm, inner_sphericalCross_self_right]

lemma sphericalCross_add_left (a b c : Danzer17.E3) :
    sphericalCross (a + b) c = sphericalCross a c + sphericalCross b c := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma sphericalCross_add_right (a b c : Danzer17.E3) :
    sphericalCross a (b + c) = sphericalCross a b + sphericalCross a c := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma sphericalCross_smul_left (r : ℝ) (a b : Danzer17.E3) :
    sphericalCross (r • a) b = r • sphericalCross a b := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma sphericalCross_smul_right (r : ℝ) (a b : Danzer17.E3) :
    sphericalCross a (r • b) = r • sphericalCross a b := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma sphericalCross_sub_left (a b c : Danzer17.E3) :
    sphericalCross (a - b) c = sphericalCross a c - sphericalCross b c := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma sphericalCross_sub_right (a b c : Danzer17.E3) :
    sphericalCross a (b - c) = sphericalCross a b - sphericalCross a c := by
  ext i
  fin_cases i <;> simp [sphericalCross_0, sphericalCross_1, sphericalCross_2] <;> ring

lemma sphericalCross_bac_cab (a b c : Danzer17.E3) :
    sphericalCross a (sphericalCross b c) =
      inner ℝ a c • b - inner ℝ a b • c := by
  ext i
  fin_cases i <;>
    simp [sphericalCross_0, sphericalCross_1, sphericalCross_2, inner_E3_eq] <;>
    ring

lemma norm_sq_sphericalCross (a b : Danzer17.E3) :
    ‖sphericalCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq a,
    ← real_inner_self_eq_norm_sq b]
  simp only [inner_E3_eq, sphericalCross_0, sphericalCross_1, sphericalCross_2]
  ring

lemma sq_norm_sub_unit (x y : UnitSphere) :
    ‖x.1 - y.1‖ ^ 2 = 2 * (1 - inner ℝ x.1 y.1) := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, x.2, y.2]
  have hcomm : inner ℝ y.1 x.1 = inner ℝ x.1 y.1 := real_inner_comm _ _
  linarith

lemma sq_norm_add_unit (x y : UnitSphere) :
    ‖x.1 + y.1‖ ^ 2 = 2 * (1 + inner ℝ x.1 y.1) := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, x.2, y.2]
  have hcomm : inner ℝ y.1 x.1 = inner ℝ x.1 y.1 := real_inner_comm _ _
  linarith

lemma sphericalCross_ne_zero_of_abs_inner_lt_one {a b : UnitSphere}
    (hab : |inner ℝ a.1 b.1| < 1) : sphericalCross a.1 b.1 ≠ 0 := by
  intro h0
  have hsq : ‖sphericalCross a.1 b.1‖ ^ 2 = 1 - (inner ℝ a.1 b.1) ^ 2 := by
    rw [norm_sq_sphericalCross, a.2, b.2]; ring
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  have hab2 : (inner ℝ a.1 b.1) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (inner ℝ a.1 b.1)]
  linarith

lemma sphericalCross_ne_zero_of_ne_of_pos_dot {a b u : UnitSphere}
    (hab : a ≠ b) (ha : 0 < inner ℝ u.1 a.1) (hb : 0 < inner ℝ u.1 b.1) :
    sphericalCross a.1 b.1 ≠ 0 := by
  apply sphericalCross_ne_zero_of_abs_inner_lt_one
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hneg : ‖a.1 + b.1‖ ^ 2 = 0 := by
      have h1 : -1 ≤ inner ℝ a.1 b.1 := neg_one_le_inner a b
      rw [sq_norm_add_unit a b]
      linarith
    have hzero : a.1 + b.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hneg)
    have hsum : inner ℝ u.1 (a.1 + b.1) = inner ℝ u.1 a.1 + inner ℝ u.1 b.1 := inner_add_right _ _ _
    rw [hzero, inner_zero_right] at hsum
    linarith
  · by_contra hle
    push Not at hle
    have hle1 : inner ℝ a.1 b.1 ≤ 1 := inner_le_one a b
    have heq1 : inner ℝ a.1 b.1 = 1 := le_antisymm hle1 hle
    have hzero : ‖a.1 - b.1‖ ^ 2 = 0 := by
      rw [sq_norm_sub_unit a b, heq1]; ring
    apply hab
    apply Subtype.ext
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

lemma perp_cross_eq_smul {a b x : Danzer17.E3} (hcross : sphericalCross a b ≠ 0)
    (hxa : inner ℝ x a = 0) (hxb : inner ℝ x b = 0) :
    x = (inner ℝ x (sphericalCross a b) / ‖sphericalCross a b‖ ^ 2) • sphericalCross a b := by
  have hcr := cramer_triple_E3 a b (sphericalCross a b) x
  have hdet : inner ℝ a (sphericalCross b (sphericalCross a b)) = ‖sphericalCross a b‖ ^ 2 := by
    rw [inner_sphericalCross_triple', ← real_inner_self_eq_norm_sq]
  have h1 : inner ℝ x (sphericalCross b (sphericalCross a b)) = 0 := by
    rw [sphericalCross_bac_cab, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hxa, hxb]
    ring
  have h2 : inner ℝ x (sphericalCross (sphericalCross a b) a) = 0 := by
    rw [sphericalCross_anticomm (sphericalCross a b) a, inner_neg_right, sphericalCross_bac_cab,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right, hxa, hxb]
    ring
  rw [hdet, h1, h2, zero_smul, zero_smul, zero_add, zero_add] at hcr
  have hpos : ‖sphericalCross a b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hcross)
  calc
    x = (‖sphericalCross a b‖ ^ 2)⁻¹ • (‖sphericalCross a b‖ ^ 2 • x) :=
        (inv_smul_smul₀ hpos x).symm
    _ = (‖sphericalCross a b‖ ^ 2)⁻¹ • (inner ℝ x (sphericalCross a b) • sphericalCross a b) := by
        rw [hcr]
    _ = (inner ℝ x (sphericalCross a b) / ‖sphericalCross a b‖ ^ 2) • sphericalCross a b := by
        rw [smul_smul, div_eq_inv_mul]

lemma sin_sum_triple_eq (A B C : ℝ) :
    Real.sin (B - A) + Real.sin (A - C) + Real.sin (C - B) =
      4 * Real.sin ((B - A) / 2) * Real.sin ((C - B) / 2) * Real.sin ((C - A) / 2) := by
  set x : ℝ := (B - A) / 2
  set y : ℝ := (C - B) / 2
  have h1 : Real.sin (B - A) = Real.sin (2 * x) := by congr 1; dsimp [x]; ring
  have h2 : Real.sin (C - B) = Real.sin (2 * y) := by congr 1; dsimp [y]; ring
  have h3 : Real.sin (A - C) = -Real.sin (2 * (x + y)) := by
    rw [← Real.sin_neg]; congr 1; dsimp [x, y]; ring
  have h4 : (C - A) / 2 = x + y := by dsimp [x, y]; ring
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  rw [h1, h2, h3, h4, Real.sin_two_mul x, Real.sin_two_mul y, Real.sin_two_mul (x + y),
    Real.sin_add x y, Real.cos_add x y]
  ring_nf
  rw [hcx, hcy]
  ring

lemma coplanar_circle_triple_pos {u e₁ e₂ : Danzer17.E3}
    (hcross_e12 : sphericalCross e₁ e₂ = u)
    (hcross_ue1 : sphericalCross u e₁ = e₂)
    (hcross_e2u : sphericalCross e₂ u = e₁)
    (hu1 : inner ℝ u u = 1) (he11 : inner ℝ e₁ e₁ = 1) (he22 : inner ℝ e₂ e₂ = 1)
    (hue1 : inner ℝ u e₁ = 0) (hue2 : inner ℝ u e₂ = 0) (he12 : inner ℝ e₁ e₂ = 0)
    {h r θ₁ θ₂ θ₃ : ℝ} (hh : 0 < h) (hr : 0 < r)
    (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h31 : θ₃ - θ₁ < 2 * Real.pi) :
    let p := fun θ : ℝ => h • u + (r * Real.cos θ) • e₁ + (r * Real.sin θ) • e₂
    0 < inner ℝ (p θ₃) (sphericalCross (p θ₁) (p θ₂)) := by
  intro p
  have hu_e1 : inner ℝ e₁ u = 0 := by rw [real_inner_comm, hue1]
  have hu_e2 : inner ℝ e₂ u = 0 := by rw [real_inner_comm, hue2]
  have he2_1 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he12]
  have hcross_p : sphericalCross (p θ₁) (p θ₂) =
      (r ^ 2 * Real.sin (θ₂ - θ₁)) • u +
      (h * r * (Real.sin θ₁ - Real.sin θ₂)) • e₁ +
      (h * r * (Real.cos θ₂ - Real.cos θ₁)) • e₂ := by
    simp only [p]
    rw [sphericalCross_add_left, sphericalCross_add_left,
      sphericalCross_add_right, sphericalCross_add_right,
      sphericalCross_add_right, sphericalCross_add_right,
      sphericalCross_add_right, sphericalCross_add_right]
    simp only [sphericalCross_smul_left, sphericalCross_smul_right,
      sphericalCross_self, smul_zero, hcross_ue1, hcross_e12, hcross_e2u]
    have hc_e1u : sphericalCross e₁ u = -e₂ := by
      rw [sphericalCross_anticomm, hcross_ue1]
    have hc_e21 : sphericalCross e₂ e₁ = -u := by
      rw [sphericalCross_anticomm, hcross_e12]
    have hc_ue2 : sphericalCross u e₂ = -e₁ := by
      rw [sphericalCross_anticomm, hcross_e2u]
    rw [hc_e1u, hc_e21, hc_ue2, Real.sin_sub]
    ext k
    fin_cases k <;> simp [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] <;> ring
  have hdot : inner ℝ (p θ₃) (sphericalCross (p θ₁) (p θ₂)) =
      4 * h * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) *
        Real.sin ((θ₃ - θ₂) / 2) * Real.sin ((θ₃ - θ₁) / 2) := by
    rw [hcross_p]
    dsimp [p]
    have htri : Real.cos θ₃ * (Real.sin θ₁ - Real.sin θ₂) +
        Real.sin θ₃ * (Real.cos θ₂ - Real.cos θ₁) + Real.sin (θ₂ - θ₁) =
        Real.sin (θ₂ - θ₁) + Real.sin (θ₁ - θ₃) + Real.sin (θ₃ - θ₂) := by
      rw [Real.sin_sub θ₁ θ₃, Real.sin_sub θ₃ θ₂]
      ring
    have hexpand :
        inner ℝ (h • u + (r * Real.cos θ₃) • e₁ + (r * Real.sin θ₃) • e₂)
          ((r ^ 2 * Real.sin (θ₂ - θ₁)) • u + (h * r * (Real.sin θ₁ - Real.sin θ₂)) • e₁ +
            (h * r * (Real.cos θ₂ - Real.cos θ₁)) • e₂) =
        h * r ^ 2 * (Real.cos θ₃ * (Real.sin θ₁ - Real.sin θ₂) +
          Real.sin θ₃ * (Real.cos θ₂ - Real.cos θ₁) + Real.sin (θ₂ - θ₁)) := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hu1, he11, he22, hue1, hue2, he12, hu_e1, hu_e2, he2_1]
      ring
    calc
      inner ℝ (h • u + (r * Real.cos θ₃) • e₁ + (r * Real.sin θ₃) • e₂)
          ((r ^ 2 * Real.sin (θ₂ - θ₁)) • u + (h * r * (Real.sin θ₁ - Real.sin θ₂)) • e₁ +
            (h * r * (Real.cos θ₂ - Real.cos θ₁)) • e₂)
          = h * r ^ 2 * (Real.cos θ₃ * (Real.sin θ₁ - Real.sin θ₂) +
              Real.sin θ₃ * (Real.cos θ₂ - Real.cos θ₁) + Real.sin (θ₂ - θ₁)) := hexpand
      _ = h * r ^ 2 * (Real.sin (θ₂ - θ₁) + Real.sin (θ₁ - θ₃) + Real.sin (θ₃ - θ₂)) := by
          rw [htri]
      _ = h * r ^ 2 * (4 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₃ - θ₂) / 2) *
            Real.sin ((θ₃ - θ₁) / 2)) := by
          rw [sin_sum_triple_eq θ₁ θ₂ θ₃]
      _ = 4 * h * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₃ - θ₂) / 2) *
            Real.sin ((θ₃ - θ₁) / 2) := by ring
  rw [hdot]
  have hs1 : 0 < Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin ((θ₃ - θ₂) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin ((θ₃ - θ₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

/-! ## Section 2: Facets of Convex Hull & Cyclic Ordering -/

/-- A subset `S : Finset (Fin n)` is a facet vertex set of `conv(q)` if `3 ≤ S.card` and there is
a strictly positive-height supporting plane `(u, h)` touching `q i` exactly on `S`. -/
def IsFacet {n : ℕ} (q : Fin n → UnitSphere) (S : Finset (Fin n)) : Prop :=
  3 ≤ S.card ∧ ∃ (u : UnitSphere) (h : ℝ), 0 < h ∧
    (∀ i ∈ S, inner ℝ u.1 (q i).1 = h) ∧
    (∀ i ∉ S, inner ℝ u.1 (q i).1 < h)

noncomputable def facetNormal {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) : UnitSphere :=
  Classical.choose hS.2

noncomputable def facetHeight {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) : ℝ :=
  Classical.choose (Classical.choose_spec hS.2)

lemma facetHeight_pos {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) : 0 < facetHeight hS :=
  (Classical.choose_spec (Classical.choose_spec hS.2)).1

lemma facetNormal_eq {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) {i : Fin n} (hi : i ∈ S) :
    inner ℝ (facetNormal hS).1 (q i).1 = facetHeight hS :=
  (Classical.choose_spec (Classical.choose_spec hS.2)).2.1 i hi

lemma facetNormal_lt {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) {i : Fin n} (hi : i ∉ S) :
    inner ℝ (facetNormal hS).1 (q i).1 < facetHeight hS :=
  (Classical.choose_spec (Classical.choose_spec hS.2)).2.2 i hi

lemma facetNormal_le {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) (i : Fin n) :
    inner ℝ (facetNormal hS).1 (q i).1 ≤ facetHeight hS := by
  by_cases hi : i ∈ S
  · exact (facetNormal_eq hS hi).le
  · exact (facetNormal_lt hS hi).le

lemma facetHeight_lt_one {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) : facetHeight hS < 1 := by
  have h2 : 1 < S.card := by have := hS.1; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  have ha_eq := facetNormal_eq hS ha
  have hb_eq := facetNormal_eq hS hb
  have hle : facetHeight hS ≤ 1 := by rw [← ha_eq]; exact inner_le_one _ _
  refine lt_of_le_of_ne hle ?_
  intro heq1
  rw [heq1] at ha_eq hb_eq
  have hqa : (q a).1 = (facetNormal hS).1 := by
    have h0 : ‖(facetNormal hS).1 - (q a).1‖ ^ 2 = 0 := by
      rw [sq_norm_sub_unit (facetNormal hS) (q a), ha_eq]; ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  have hqb : (q b).1 = (facetNormal hS).1 := by
    have h0 : ‖(facetNormal hS).1 - (q b).1‖ ^ 2 = 0 := by
      rw [sq_norm_sub_unit (facetNormal hS) (q b), hb_eq]; ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  exact hab (hq_inj (Subtype.ext (hqa.trans hqb.symm)))

lemma facet_nonempty {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) : S.Nonempty :=
  Finset.card_pos.mp (by have := hS.1; omega : 0 < S.card)

private noncomputable def facetRadius {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) : ℝ :=
  Real.sqrt (1 - facetHeight hS ^ 2)

private lemma facetRadius_pos {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) : 0 < facetRadius hS := by
  have hpos := facetHeight_pos hS
  have hlt := facetHeight_lt_one hq_inj hS
  exact Real.sqrt_pos.mpr (by nlinarith)

private noncomputable def facetBasisE1 {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) : Danzer17.E3 :=
  let a₀ := S.min' (facet_nonempty hS)
  (1 / facetRadius hS) • ((q a₀).1 - facetHeight hS • (facetNormal hS).1)

private noncomputable def facetBasisE2 {n : ℕ} {q : Fin n → UnitSphere} {S : Finset (Fin n)}
    (hS : IsFacet q S) : Danzer17.E3 :=
  sphericalCross (facetNormal hS).1 (facetBasisE1 hS)

private lemma facetBasis_props {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) :
    let u := (facetNormal hS).1
    let e₁ := facetBasisE1 hS
    let e₂ := facetBasisE2 hS
    sphericalCross e₁ e₂ = u ∧
    sphericalCross u e₁ = e₂ ∧
    sphericalCross e₂ u = e₁ ∧
    inner ℝ u u = 1 ∧ inner ℝ e₁ e₁ = 1 ∧ inner ℝ e₂ e₂ = 1 ∧
    inner ℝ u e₁ = 0 ∧ inner ℝ u e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 := by
  intro u e₁ e₂
  let a₀ := S.min' (facet_nonempty hS)
  let h := facetHeight hS
  let r := facetRadius hS
  have hr_pos : 0 < r := facetRadius_pos hq_inj hS
  have hr_sq : r ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by
    have := facetHeight_pos hS; have := facetHeight_lt_one hq_inj hS; nlinarith)
  have hu_dot : inner ℝ (facetNormal hS).1 (q a₀).1 = h := facetNormal_eq hS (Finset.min'_mem S _)
  have huu : inner ℝ (facetNormal hS).1 (facetNormal hS).1 = 1 := by
    rw [real_inner_self_eq_norm_sq, (facetNormal hS).2]; norm_num
  have hqa0 : inner ℝ (q a₀).1 (q a₀).1 = 1 := by rw [real_inner_self_eq_norm_sq, (q a₀).2]; norm_num
  have hcomm_a0 : inner ℝ (q a₀).1 (facetNormal hS).1 = h := by rw [real_inner_comm, hu_dot]
  have hue1 : inner ℝ u e₁ = 0 := by
    dsimp [u, e₁, facetBasisE1, h, r]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hu_dot, huu]
    ring
  have he11 : inner ℝ e₁ e₁ = 1 := by
    dsimp [u, e₁, facetBasisE1]
    dsimp [a₀, h, r] at hu_dot hqa0 hcomm_a0 huu hr_pos hr_sq
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
    rw [hqa0, hu_dot, hcomm_a0, huu]
    have hr_ne : facetRadius hS ≠ 0 := hr_pos.ne'
    have hpow : facetRadius hS ^ 2 ≠ 0 := pow_ne_zero 2 hr_ne
    have h1 :
        1 / facetRadius hS *
            (1 / facetRadius hS * (1 - facetHeight hS * facetHeight hS) -
              facetHeight hS * (1 / facetRadius hS * (facetHeight hS - facetHeight hS * 1))) =
          (1 - facetHeight hS ^ 2) / facetRadius hS ^ 2 := by
      ring
    rw [h1, ← hr_sq, div_self hpow]
  have hcross_ue1 : sphericalCross u e₁ = e₂ := rfl
  have hcross_e12 : sphericalCross e₁ e₂ = u := by
    have he1u : inner ℝ e₁ u = 0 := by rw [real_inner_comm, hue1]
    rw [← hcross_ue1, sphericalCross_bac_cab, he1u, zero_smul, sub_zero, he11, one_smul]
  have hcross_e2u : sphericalCross e₂ u = e₁ := by
    rw [sphericalCross_anticomm, ← hcross_ue1, sphericalCross_bac_cab, hue1, zero_smul, zero_sub,
      huu, one_smul, neg_neg]
  have hue2 : inner ℝ u e₂ = 0 := by
    rw [← hcross_ue1]; exact inner_sphericalCross_self_left _ _
  have he12 : inner ℝ e₁ e₂ = 0 := by
    rw [← hcross_ue1]; exact inner_sphericalCross_self_right _ _
  have he22 : inner ℝ e₂ e₂ = 1 := by
    rw [← hcross_ue1, real_inner_self_eq_norm_sq, norm_sq_sphericalCross,
      ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq e₁, huu, he11, hue1]
    ring
  exact ⟨hcross_e12, hcross_ue1, hcross_e2u, huu, he11, he22, hue1, hue2, he12⟩

private lemma facet_point_eq_basis {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {i : Fin n} (hi : i ∈ S) :
    let u := (facetNormal hS).1
    let e₁ := facetBasisE1 hS
    let e₂ := facetBasisE2 hS
    (q i).1 = facetHeight hS • u + inner ℝ (q i).1 e₁ • e₁ + inner ℝ (q i).1 e₂ • e₂ := by
  intro u e₁ e₂
  obtain ⟨hc12, hcu1, hc2u, huu, he11, he22, hue1, hue2, he12⟩ := facetBasis_props hq_inj hS
  have hcr := cramer_triple_E3 u e₁ e₂ (q i).1
  have hdet : inner ℝ u (sphericalCross e₁ e₂) = 1 := by rw [hc12, huu]
  have hqu : inner ℝ (q i).1 u = facetHeight hS := by
    rw [real_inner_comm]; exact facetNormal_eq hS hi
  have hcr' : inner ℝ u (sphericalCross e₁ e₂) • (q i).1 =
      inner ℝ (q i).1 (sphericalCross e₁ e₂) • u +
      inner ℝ (q i).1 (sphericalCross e₂ u) • e₁ +
      inner ℝ (q i).1 (sphericalCross u e₁) • e₂ := hcr
  rw [hdet, one_smul, hc12, hc2u, hcu1, hqu] at hcr'
  exact hcr'

private lemma facet_angle_exists {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {i : Fin n} (hi : i ∈ S) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      Real.cos θ = inner ℝ (q i).1 (facetBasisE1 hS) / facetRadius hS ∧
      Real.sin θ = inner ℝ (q i).1 (facetBasisE2 hS) / facetRadius hS := by
  apply exists_polarAngle_of_sq_add_sq_eq_one
  obtain ⟨_, _, _, huu, he11, he22, hue1, hue2, he12⟩ := facetBasis_props hq_inj hS
  have hue1' : inner ℝ (facetBasisE1 hS) (facetNormal hS).1 = 0 := by rw [real_inner_comm, hue1]
  have hue2' : inner ℝ (facetBasisE2 hS) (facetNormal hS).1 = 0 := by rw [real_inner_comm, hue2]
  have he12' : inner ℝ (facetBasisE2 hS) (facetBasisE1 hS) = 0 := by rw [real_inner_comm, he12]
  have hqi_eq := facet_point_eq_basis hq_inj hS hi
  have h1 : inner ℝ (q i).1 (q i).1 = 1 := by rw [real_inner_self_eq_norm_sq, (q i).2]; norm_num
  have h2 : inner ℝ (q i).1 (q i).1 = facetHeight hS ^ 2 +
      inner ℝ (q i).1 (facetBasisE1 hS) ^ 2 + inner ℝ (q i).1 (facetBasisE2 hS) ^ 2 := by
    conv_lhs => rw [hqi_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, he11, he22, hue1, hue2, he12, hue1', hue2', he12']
    ring
  have hr_pos : 0 < facetRadius hS := facetRadius_pos hq_inj hS
  have hr_sq : facetRadius hS ^ 2 = 1 - facetHeight hS ^ 2 := by
    rw [facetRadius, Real.sq_sqrt]
    have := facetHeight_pos hS; have := facetHeight_lt_one hq_inj hS; nlinarith
  have hr_ne : facetRadius hS ≠ 0 := hr_pos.ne'
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hr_ne)]
  linarith

noncomputable def facetAngle {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) (i : Fin n) : ℝ :=
  if hi : i ∈ S then Classical.choose (facet_angle_exists hq_inj hS hi) else 0

lemma facetAngle_mem {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {i : Fin n} (hi : i ∈ S) :
    facetAngle hq_inj hS i ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
  simp only [facetAngle, hi, ↓reduceDIte]
  exact (Classical.choose_spec (facet_angle_exists hq_inj hS hi)).1

lemma facetAngle_cos_sin {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {i : Fin n} (hi : i ∈ S) :
    Real.cos (facetAngle hq_inj hS i) = inner ℝ (q i).1 (facetBasisE1 hS) / facetRadius hS ∧
    Real.sin (facetAngle hq_inj hS i) = inner ℝ (q i).1 (facetBasisE2 hS) / facetRadius hS := by
  simp only [facetAngle, hi, ↓reduceDIte]
  exact (Classical.choose_spec (facet_angle_exists hq_inj hS hi)).2

lemma facetPoint_eq_trig {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {i : Fin n} (hi : i ∈ S) :
    (q i).1 = facetHeight hS • (facetNormal hS).1 +
      (facetRadius hS * Real.cos (facetAngle hq_inj hS i)) • facetBasisE1 hS +
      (facetRadius hS * Real.sin (facetAngle hq_inj hS i)) • facetBasisE2 hS := by
  have h1 := facet_point_eq_basis hq_inj hS hi
  obtain ⟨hcos, hsin⟩ := facetAngle_cos_sin hq_inj hS hi
  have hr_ne : facetRadius hS ≠ 0 := (facetRadius_pos hq_inj hS).ne'
  have hc : inner ℝ (q i).1 (facetBasisE1 hS) =
      facetRadius hS * Real.cos (facetAngle hq_inj hS i) := by
    rw [hcos]; field_simp
  have hs : inner ℝ (q i).1 (facetBasisE2 hS) =
      facetRadius hS * Real.sin (facetAngle hq_inj hS i) := by
    rw [hsin]; field_simp
  rw [← hc, ← hs]
  exact h1

lemma facetAngle_injOn {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) :
    Set.InjOn (facetAngle hq_inj hS) S := by
  intro i hi j hj heq
  have hi_pt := facetPoint_eq_trig hq_inj hS hi
  have hj_pt := facetPoint_eq_trig hq_inj hS hj
  rw [heq, ← hj_pt] at hi_pt
  exact hq_inj (Subtype.ext hi_pt)

open Classical in
/-- Canonical cyclic order of vertices of facet `S` sorted by strictly increasing polar angle around
`facetNormal hS`. -/
noncomputable def facetCycle {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) : Fin S.card → Fin n :=
  fun k =>
    let img := S.image (facetAngle hq_inj hS)
    have hcard : img.card = S.card := Finset.card_image_of_injOn (facetAngle_injOn hq_inj hS)
    let _θ := img.orderEmbOfFin hcard k
    Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hcard k))

open Classical in
lemma facetCycle_spec {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) (k : Fin S.card) :
    facetCycle hq_inj hS k ∈ S ∧
    facetAngle hq_inj hS (facetCycle hq_inj hS k) =
      (S.image (facetAngle hq_inj hS)).orderEmbOfFin
        (Finset.card_image_of_injOn (facetAngle_injOn hq_inj hS)) k := by
  dsimp [facetCycle]
  exact Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ _ k))

lemma facetCycle_mem {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) (k : Fin S.card) :
    facetCycle hq_inj hS k ∈ S :=
  (facetCycle_spec hq_inj hS k).1

lemma facetCycle_angle_strictMono {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) :
    StrictMono (fun k : Fin S.card => facetAngle hq_inj hS (facetCycle hq_inj hS k)) := by
  intro a b hab
  dsimp only
  rw [(facetCycle_spec hq_inj hS a).2, (facetCycle_spec hq_inj hS b).2]
  exact ((S.image (facetAngle hq_inj hS)).orderEmbOfFin
    (Finset.card_image_of_injOn (facetAngle_injOn hq_inj hS))).strictMono hab

lemma facetCycle_inj {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) :
    Function.Injective (facetCycle hq_inj hS) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (facetCycle_angle_strictMono hq_inj hS hlt).ne (congrArg (facetAngle hq_inj hS) hab)
  · exact (facetCycle_angle_strictMono hq_inj hS hlt).ne (congrArg (facetAngle hq_inj hS) hab.symm)

lemma facetCycle_surj {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {i : Fin n} (hi : i ∈ S) :
    ∃ k : Fin S.card, facetCycle hq_inj hS k = i := by
  have himg : Finset.univ.image (facetCycle hq_inj hS : Fin S.card → Fin n) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      exact facetCycle_mem hq_inj hS k
    · rw [Finset.card_image_of_injective _ (facetCycle_inj hq_inj hS), Finset.card_fin]
  have hi' : i ∈ Finset.univ.image (facetCycle hq_inj hS) := by rwa [himg]
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hi'
  exact ⟨k, hk⟩

lemma facetCycle_triple_pos {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {i j k : Fin S.card}
    (hij : i < j) (hjk : j < k) :
    0 < inner ℝ (q (facetCycle hq_inj hS k)).1
      (sphericalCross (q (facetCycle hq_inj hS i)).1 (q (facetCycle hq_inj hS j)).1) := by
  obtain ⟨hc12, hcu1, hc2u, huu, he11, he22, hue1, hue2, he12⟩ := facetBasis_props hq_inj hS
  have h12 : facetAngle hq_inj hS (facetCycle hq_inj hS i) <
      facetAngle hq_inj hS (facetCycle hq_inj hS j) := facetCycle_angle_strictMono hq_inj hS hij
  have h23 : facetAngle hq_inj hS (facetCycle hq_inj hS j) <
      facetAngle hq_inj hS (facetCycle hq_inj hS k) := facetCycle_angle_strictMono hq_inj hS hjk
  have hi_mem := facetAngle_mem hq_inj hS (facetCycle_mem hq_inj hS i)
  have hk_mem := facetAngle_mem hq_inj hS (facetCycle_mem hq_inj hS k)
  have h31 : facetAngle hq_inj hS (facetCycle hq_inj hS k) -
      facetAngle hq_inj hS (facetCycle hq_inj hS i) < 2 * Real.pi := by
    linarith [hi_mem.1, hk_mem.2]
  have hi_eq := facetPoint_eq_trig hq_inj hS (facetCycle_mem hq_inj hS i)
  have hj_eq := facetPoint_eq_trig hq_inj hS (facetCycle_mem hq_inj hS j)
  have hk_eq := facetPoint_eq_trig hq_inj hS (facetCycle_mem hq_inj hS k)
  rw [hi_eq, hj_eq, hk_eq]
  exact coplanar_circle_triple_pos hc12 hcu1 hc2u huu he11 he22 hue1 hue2 he12
    (facetHeight_pos hS) (facetRadius_pos hq_inj hS) h12 h23 h31

lemma facetCycle_strictlyConvex {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) :
    StrictlyConvexSphPoly (fun k => q (facetCycle hq_inj hS k)) := by
  refine ⟨hS.1, fun i j hji hjnext => ?_⟩
  have h3 : 3 ≤ S.card := hS.1
  by_cases hi_last : i.1 + 1 < S.card
  · have hnext_eq : cycNext i = ⟨i.1 + 1, hi_last⟩ := by
      ext; simp [cycNext, Nat.mod_eq_of_lt hi_last]
    rw [hnext_eq] at hjnext ⊢
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · have hi1 : i < ⟨i.1 + 1, hi_last⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hp := facetCycle_triple_pos hq_inj hS hlt hi1
      dsimp only
      rwa [inner_sphericalCross_triple] at hp
    · have hi1 : i < ⟨i.1 + 1, hi_last⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hgt : (⟨i.1 + 1, hi_last⟩ : Fin S.card) < j := by
        apply Fin.mk_lt_mk.mpr
        have : j.1 ≠ i.1 + 1 := fun heq => hjnext (Fin.ext heq)
        omega
      exact facetCycle_triple_pos hq_inj hS hi1 hgt
  · have hi_val : i.1 = S.card - 1 := by omega
    have hnext_eq : cycNext i = ⟨0, by omega⟩ := by
      ext; simp [cycNext, hi_val, Nat.sub_add_cancel (by omega : 1 ≤ S.card)]
    rw [hnext_eq] at hjnext ⊢
    have hj0 : (⟨0, by omega⟩ : Fin S.card) < j := by
      apply Fin.mk_lt_mk.mpr; exact Nat.pos_of_ne_zero (fun h0 => hjnext (Fin.ext h0))
    have hji' : j < i := by
      apply Fin.mk_lt_mk.mpr; have : j.1 ≠ i.1 := fun heq => hji (Fin.ext heq); omega
    have hp := facetCycle_triple_pos hq_inj hS hj0 hji'
    dsimp only
    rwa [inner_sphericalCross_triple'] at hp

lemma facetNormal_unique {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {u' : UnitSphere} {h' : ℝ}
    (hh' : 0 < h') (heq : ∀ i ∈ S, inner ℝ u'.1 (q i).1 = h') :
    u' = facetNormal hS ∧ h' = facetHeight hS := by
  have h3 : 3 ≤ S.card := hS.1
  let i₀ := facetCycle hq_inj hS ⟨0, by omega⟩
  let i₁ := facetCycle hq_inj hS ⟨1, by omega⟩
  let i₂ := facetCycle hq_inj hS ⟨2, by omega⟩
  have hdet : 0 < inner ℝ (q i₂).1 (sphericalCross (q i₀).1 (q i₁).1) :=
    facetCycle_triple_pos hq_inj hS (Fin.mk_lt_mk.mpr (by decide)) (Fin.mk_lt_mk.mpr (by decide))
  let d : Danzer17.E3 := (1 / h') • u'.1 - (1 / facetHeight hS) • (facetNormal hS).1
  have hdot : ∀ i ∈ S, inner ℝ (q i).1 d = 0 := by
    intro i hi
    rw [real_inner_comm]
    dsimp [d]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      heq i hi, facetNormal_eq hS hi]
    have h1 : h' ≠ 0 := hh'.ne'
    have h2 : facetHeight hS ≠ 0 := (facetHeight_pos hS).ne'
    field_simp; ring
  have hd0 : inner ℝ (q i₀).1 d = 0 := hdot i₀ (facetCycle_mem hq_inj hS _)
  have hd1 : inner ℝ (q i₁).1 d = 0 := hdot i₁ (facetCycle_mem hq_inj hS _)
  have hd2 : inner ℝ (q i₂).1 d = 0 := hdot i₂ (facetCycle_mem hq_inj hS _)
  have hd_zero : d = 0 := by
    have hinner : ∀ x : Danzer17.E3, inner ℝ x d = 0 := by
      intro x
      have hcr := congrArg (fun v => inner ℝ v d)
        (cramer_triple_E3 (q i₀).1 (q i₁).1 (q i₂).1 x)
      rw [real_inner_smul_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hd0, hd1, hd2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hcr
      have hdet' : inner ℝ (q i₀).1 (sphericalCross (q i₁).1 (q i₂).1) ≠ 0 := by
        rw [inner_sphericalCross_triple']; exact hdet.ne'
      exact (mul_eq_zero.mp hcr).resolve_left hdet'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← real_inner_self_eq_norm_sq, hinner d]))
  have hu_smul : (1 / h') • u'.1 = (1 / facetHeight hS) • (facetNormal hS).1 := sub_eq_zero.mp hd_zero
  have hnorm : ‖(1 / h') • u'.1‖ = ‖(1 / facetHeight hS) • (facetNormal hS).1‖ := congrArg norm hu_smul
  simp only [norm_smul, u'.2, (facetNormal hS).2, mul_one, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hh'), abs_of_pos (one_div_pos.mpr (facetHeight_pos hS))] at hnorm
  have hh_eq : h' = facetHeight hS := by
    have h1 : h' ≠ 0 := hh'.ne'
    have h2 : facetHeight hS ≠ 0 := (facetHeight_pos hS).ne'
    have := congrArg (· ⁻¹) hnorm
    simpa [one_div] using this
  rw [hh_eq] at hu_smul
  have hu_eq : u' = facetNormal hS := Subtype.ext (smul_right_injective Danzer17.E3
    (one_div_ne_zero (facetHeight_pos hS).ne') hu_smul)
  exact ⟨hu_eq, hh_eq⟩

lemma facet_boundary_edge_char {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    (∃ k : Fin S.card, facetCycle hq_inj hS k = a ∧ facetCycle hq_inj hS (cycNext k) = b) ↔
      (∀ c ∈ S, c ≠ a → c ≠ b → 0 < inner ℝ (q c).1 (sphericalCross (q a).1 (q b).1)) := by
  have hsc := facetCycle_strictlyConvex hq_inj hS
  constructor
  · rintro ⟨k, hka, hkb⟩ c hc hca hcb
    obtain ⟨m, rfl⟩ := facetCycle_surj hq_inj hS hc
    have hmk : m ≠ k := fun heq => hca (by rw [← hka, heq])
    have hmk1 : m ≠ cycNext k := fun heq => hcb (by rw [← hkb, heq])
    simpa only [hka, hkb] using hsc.2 k m hmk hmk1
  · intro hpos
    obtain ⟨ka, hka⟩ := facetCycle_surj hq_inj hS ha
    obtain ⟨kb, hkb⟩ := facetCycle_surj hq_inj hS hb
    refine ⟨ka, hka, ?_⟩
    by_contra hne
    set kc := cycNext ka
    have hkc_mem := facetCycle_mem hq_inj hS kc
    have hkc_a : facetCycle hq_inj hS kc ≠ a := fun heq => by
      have hk_eq := facetCycle_inj hq_inj hS (heq.trans hka.symm)
      have h3 : 3 ≤ S.card := hS.1
      have hkc_val : kc.1 = ka.1 := congrArg Fin.val hk_eq
      dsimp [kc, cycNext] at hkc_val
      have hka_lt : ka.1 < S.card := ka.2
      by_cases hlt : ka.1 + 1 < S.card
      · rw [Nat.mod_eq_of_lt hlt] at hkc_val; omega
      · have hmod : (ka.1 + 1) % S.card = 0 := by
          have : ka.1 + 1 = S.card := by omega
          rw [this, Nat.mod_self]
        rw [hmod] at hkc_val; omega
    have hkc_b : facetCycle hq_inj hS kc ≠ b := fun heq => hne heq
    have h1 := hpos (facetCycle hq_inj hS kc) hkc_mem hkc_a hkc_b
    have hka_kb : kb ≠ ka := fun heq => hab (hka.symm.trans ((congrArg (facetCycle hq_inj hS) heq.symm).trans hkb))
    have hkb_kc : kb ≠ kc := fun heq => hne (by rw [← heq, hkb])
    have h2 := hsc.2 ka kb hka_kb hkb_kc
    dsimp only at h2
    rw [hka, hkb] at h2
    change 0 < inner ℝ (q b).1 (sphericalCross (q a).1 (q (facetCycle hq_inj hS kc)).1) at h2
    rw [inner_sphericalCross_triple', sphericalCross_anticomm (q b).1 (q a).1,
      inner_neg_right] at h2
    linarith

/-! ## Section 3: Gift Wrapping (`giftWrap`) & Contact Edge Facets -/

private lemma exists_neg_dot_in_ball {n : ℕ} {q : Fin n → UnitSphere}
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    {w : Danzer17.E3} (hw : w ≠ 0) :
    ∃ i : Fin n, inner ℝ (q i).1 w < 0 := by
  obtain ⟨ε, hε, hball⟩ := hball
  set y : Danzer17.E3 := (-(ε / (2 * ‖w‖))) • w
  have hy_norm : ‖y‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    calc
      ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hy_mem : y ∈ convexHull ℝ (Set.range fun i => (q i).1) := hball y hy_norm
  by_contra hnot
  push Not at hnot
  have hy_nonneg : 0 ≤ inner ℝ y w := by
    have hsub : convexHull ℝ (Set.range fun i => (q i).1) ⊆
        {x : Danzer17.E3 | 0 ≤ inner ℝ x w} := by
      apply convexHull_min
      · rintro x ⟨i, rfl⟩
        exact hnot i
      · intro x hx y hy a b ha hb _
        change 0 ≤ inner ℝ (a • x + b • y) w
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    exact hsub hy_mem
  have hy_neg : inner ℝ y w < 0 := by
    dsimp [y]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have : 0 < ε / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
    linarith
  linarith


lemma exists_pos_dot_in_ball {n : ℕ} {q : Fin n → UnitSphere}
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    {w : Danzer17.E3} (hw : w ≠ 0) :
    ∃ i : Fin n, 0 < inner ℝ (q i).1 w := by
  obtain ⟨i, hi⟩ := exists_neg_dot_in_ball hball (neg_ne_zero.mpr hw)
  refine ⟨i, ?_⟩
  rw [inner_neg_right] at hi
  linarith

open Classical in
/-- Unified gift-wrapping step: given any supporting hyperplane `(u₀, h₀)` (`0 < h₀`) touching `q`
precisely on `S₀` with `a, b ∈ S₀` (`a ≠ b`) and all remaining points of `S₀` strictly on the
positive side of `q a × q b`, there exists a UNIQUE facet `S₁` containing `a, b` with all other
points of `S₁` strictly on the positive side of `q b × q a`. Moreover `S₁ ≠ S₀`. -/
lemma giftWrap_unique {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    (u₀ : UnitSphere) (h₀ : ℝ) (hh0 : 0 < h₀)
    (S₀ : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S₀) (hb : b ∈ S₀) (hab : a ≠ b)
    (hS0_eq : ∀ i ∈ S₀, inner ℝ u₀.1 (q i).1 = h₀)
    (hS0_lt : ∀ i ∉ S₀, inner ℝ u₀.1 (q i).1 < h₀)
    (hS0_side : ∀ c ∈ S₀, c ≠ a → c ≠ b →
      0 < inner ℝ (q c).1 (sphericalCross (q a).1 (q b).1)) :
    ∃! S₁ : Finset (Fin n), IsFacet q S₁ ∧ a ∈ S₁ ∧ b ∈ S₁ ∧
      ∀ d ∈ S₁, d ≠ a → d ≠ b → 0 < inner ℝ (q d).1 (sphericalCross (q b).1 (q a).1) := by
  set n_in : Danzer17.E3 := sphericalCross (q a).1 (q b).1
  have ha_pos : 0 < inner ℝ u₀.1 (q a).1 := (hS0_eq a ha).symm ▸ hh0
  have hb_pos : 0 < inner ℝ u₀.1 (q b).1 := (hS0_eq b hb).symm ▸ hh0
  have hqa_ne_qb : q a ≠ q b := fun heq => hab (hq_inj heq)
  have hn_ne : n_in ≠ 0 := sphericalCross_ne_zero_of_ne_of_pos_dot hqa_ne_qb ha_pos hb_pos
  set negSet : Finset (Fin n) := Finset.univ.filter (fun i => inner ℝ (q i).1 n_in < 0)
  have hneg_ne : negSet.Nonempty := by
    obtain ⟨i, hi⟩ := exists_neg_dot_in_ball hball hn_ne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let tRatio : Fin n → ℝ := fun i => (h₀ - inner ℝ u₀.1 (q i).1) / (-inner ℝ (q i).1 n_in)
  have hneg_not_mem : ∀ i ∈ negSet, i ∉ S₀ := by
    intro i hi hiS
    have hlt := (Finset.mem_filter.mp hi).2
    by_cases hia : i = a
    · rw [hia] at hlt; simp only [n_in, inner_sphericalCross_self_left] at hlt; linarith
    · by_cases hib : i = b
      · rw [hib] at hlt; simp only [n_in, inner_sphericalCross_self_right] at hlt; linarith
      · exact absurd (hS0_side i hiS hia hib) (not_lt_of_gt hlt)
  have htRatio_pos : ∀ i ∈ negSet, 0 < tRatio i := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    have hu_lt : inner ℝ u₀.1 (q i).1 < h₀ := hS0_lt i (hneg_not_mem i hi)
    exact div_pos (sub_pos.mpr hu_lt) (neg_pos.mpr hlt)
  let img := negSet.image tRatio
  have himg_ne : img.Nonempty := Finset.image_nonempty.mpr hneg_ne
  let t₀ : ℝ := img.min' himg_ne
  obtain ⟨c_min, hc_neg, hc_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
  have ht0_pos : 0 < t₀ := by
    change 0 < img.min' himg_ne
    rw [← hc_eq]
    exact htRatio_pos c_min hc_neg
  have ht0_le : ∀ i ∈ negSet, t₀ ≤ tRatio i := fun i hi =>
    Finset.min'_le img _ (Finset.mem_image_of_mem _ hi)
  set w : Danzer17.E3 := u₀.1 - t₀ • n_in
  have hw_dot : ∀ i : Fin n,
      inner ℝ w (q i).1 = inner ℝ u₀.1 (q i).1 - t₀ * inner ℝ (q i).1 n_in := by
    intro i
    dsimp [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm n_in (q i).1]
  have hw_a : inner ℝ w (q a).1 = h₀ := by
    rw [hw_dot, hS0_eq a ha]; simp only [n_in, inner_sphericalCross_self_left]; ring
  have hw_b : inner ℝ w (q b).1 = h₀ := by
    rw [hw_dot, hS0_eq b hb]; simp only [n_in, inner_sphericalCross_self_right]; ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, inner_zero_left] at hw_a
    linarith
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u₁ : UnitSphere := ⟨(1 / ‖w‖) • w, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_norm_pos)]
    field_simp⟩
  let h₁ : ℝ := h₀ / ‖w‖
  have hh1_pos : 0 < h₁ := div_pos hh0 hw_norm_pos
  have hw_le : ∀ i : Fin n, inner ℝ w (q i).1 ≤ h₀ := by
    intro i
    rw [hw_dot]
    by_cases hi : i ∈ negSet
    · have hdot_neg : inner ℝ (q i).1 n_in < 0 := (Finset.mem_filter.mp hi).2
      have hden_pos : 0 < -inner ℝ (q i).1 n_in := neg_pos.mpr hdot_neg
      have hmul : t₀ * (-inner ℝ (q i).1 n_in) ≤ tRatio i * (-inner ℝ (q i).1 n_in) :=
        mul_le_mul_of_nonneg_right (ht0_le i hi) hden_pos.le
      have hcancel : tRatio i * (-inner ℝ (q i).1 n_in) = h₀ - inner ℝ u₀.1 (q i).1 := by
        dsimp [tRatio]
        exact div_mul_cancel₀ _ hden_pos.ne'
      linarith
    · have hge : 0 ≤ inner ℝ (q i).1 n_in := by
        by_contra hlt
        push Not at hlt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hu_le : inner ℝ u₀.1 (q i).1 ≤ h₀ := by
        by_cases hiS : i ∈ S₀
        · exact (hS0_eq i hiS).le
        · exact (hS0_lt i hiS).le
      nlinarith
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i => inner ℝ u₁.1 (q i).1 = h₁)
  have hu1_eq_iff : ∀ i : Fin n, inner ℝ u₁.1 (q i).1 = h₁ ↔ inner ℝ w (q i).1 = h₀ := by
    intro i
    change inner ℝ ((1 / ‖w‖) • w) (q i).1 = h₀ / ‖w‖ ↔ _
    rw [real_inner_smul_left, one_div_mul_eq_div, div_left_inj' hw_norm_pos.ne']
  have hu1_lt_iff : ∀ i : Fin n, inner ℝ u₁.1 (q i).1 < h₁ ↔ inner ℝ w (q i).1 < h₀ := by
    intro i
    change inner ℝ ((1 / ‖w‖) • w) (q i).1 < h₀ / ‖w‖ ↔ _
    rw [real_inner_smul_left, one_div_mul_eq_div, div_lt_div_iff_of_pos_right hw_norm_pos]
  have ha1 : a ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu1_eq_iff a).mpr hw_a⟩
  have hb1 : b ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu1_eq_iff b).mpr hw_b⟩
  have hc_w : inner ℝ w (q c_min).1 = h₀ := by
    rw [hw_dot]
    have hc_lt : inner ℝ (q c_min).1 n_in < 0 := (Finset.mem_filter.mp hc_neg).2
    have hc_den : (-inner ℝ (q c_min).1 n_in) ≠ 0 := (neg_pos.mpr hc_lt).ne'
    have hmul : t₀ * (-inner ℝ (q c_min).1 n_in) = h₀ - inner ℝ u₀.1 (q c_min).1 := by
      change img.min' himg_ne * (-inner ℝ (q c_min).1 n_in) = _
      rw [← hc_eq]
      exact div_mul_cancel₀ _ hc_den
    linarith
  have hc1 : c_min ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu1_eq_iff c_min).mpr hc_w⟩
  have hc_ne_a : c_min ≠ a := fun h => hneg_not_mem c_min hc_neg (h ▸ ha)
  have hc_ne_b : c_min ≠ b := fun h => hneg_not_mem c_min hc_neg (h ▸ hb)
  have hS1_card : 3 ≤ S₁.card := by
    have hsub : ({a, b, c_min} : Finset (Fin n)) ⊆ S₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha1
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hb1
        · rw [Finset.mem_singleton.mp hx]; exact hc1
    have hc3 : ({a, b, c_min} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hc_ne_a.symm]),
        Finset.card_insert_of_notMem (by simp [hc_ne_b.symm]), Finset.card_singleton]
    exact hc3 ▸ Finset.card_le_card hsub
  have hS1_facet : IsFacet q S₁ := by
    refine ⟨hS1_card, u₁, h₁, hh1_pos, ?_, ?_⟩
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi
      have hne : inner ℝ w (q i).1 ≠ h₀ := fun heq =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu1_eq_iff i).mpr heq⟩)
      exact (hu1_lt_iff i).mpr (lt_of_le_of_ne (hw_le i) hne)
  have hS1_side : ∀ d ∈ S₁, d ≠ a → d ≠ b →
      0 < inner ℝ (q d).1 (sphericalCross (q b).1 (q a).1) := by
    intro d hd hda hdb
    have hwd : inner ℝ w (q d).1 = h₀ := (hu1_eq_iff d).mp (Finset.mem_filter.mp hd).2
    rw [sphericalCross_anticomm (q b).1 (q a).1, inner_neg_right, neg_pos]
    change inner ℝ (q d).1 n_in < 0
    by_contra hge
    push Not at hge
    rw [hw_dot] at hwd
    by_cases hd0 : d ∈ S₀
    · have hpos : 0 < inner ℝ (q d).1 n_in := hS0_side d hd0 hda hdb
      have := hS0_eq d hd0
      nlinarith
    · have hlt := hS0_lt d hd0
      nlinarith
  refine ⟨S₁, ⟨hS1_facet, ha1, hb1, hS1_side⟩, ?_⟩
  rintro S₁' ⟨hS1', ha1', hb1', hS1'_side⟩
  let u₁' := facetNormal hS1'
  let h₁' := facetHeight hS1'
  have hh1'_pos : 0 < h₁' := facetHeight_pos hS1'
  let dx : Danzer17.E3 := (1 / h₁') • u₁'.1 - (1 / h₁) • u₁.1
  have hda : inner ℝ dx (q a).1 = 0 := by
    dsimp [dx]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      facetNormal_eq hS1' ha1', (Finset.mem_filter.mp ha1).2]
    field_simp [hh1'_pos.ne', hh1_pos.ne']
    ring
  have hdb : inner ℝ dx (q b).1 = 0 := by
    dsimp [dx]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      facetNormal_eq hS1' hb1', (Finset.mem_filter.mp hb1).2]
    field_simp [hh1'_pos.ne', hh1_pos.ne']
    ring
  have hba_ne : sphericalCross (q b).1 (q a).1 ≠ 0 := by
    rw [sphericalCross_anticomm (q b).1 (q a).1]
    exact neg_ne_zero.mpr hn_ne
  set α : ℝ := inner ℝ dx (sphericalCross (q b).1 (q a).1) /
      ‖sphericalCross (q b).1 (q a).1‖ ^ 2
  have hdx_eq : dx = α • sphericalCross (q b).1 (q a).1 :=
    perp_cross_eq_smul hba_ne hdb hda
  have halpha_nonneg : 0 ≤ α := by
    have h3 : 2 < S₁'.card := by linarith [hS1'.1]
    obtain ⟨d', hd', hd'a, hd'b⟩ : ∃ d' ∈ S₁', d' ≠ a ∧ d' ≠ b := by
      have hsub_ne : (S₁' \ {a, b}).Nonempty := by
        rw [← Finset.card_pos]
        have hle := Finset.card_sdiff_add_card_inter S₁' {a, b}
        have hinter : (S₁' ∩ {a, b}).card ≤ ({a, b} : Finset (Fin n)).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hpair : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨d', hd'⟩ := hsub_ne
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd'
      exact ⟨d', hd'.1, hd'.2.1, hd'.2.2⟩
    have hdot_pos : 0 < inner ℝ (q d').1 (sphericalCross (q b).1 (q a).1) :=
      hS1'_side d' hd' hd'a hd'b
    have h1_le : inner ℝ u₁.1 (q d').1 ≤ h₁ := by
      change inner ℝ ((1 / ‖w‖) • w) (q d').1 ≤ h₀ / ‖w‖
      rw [real_inner_smul_left, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hw_le d') hw_norm_pos.le
    have hlhs : 0 ≤ inner ℝ dx (q d').1 := by
      dsimp [dx]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, facetNormal_eq hS1' hd']
      have hterm1 : (1 / h₁') * h₁' = 1 := by field_simp [hh1'_pos.ne']
      have hterm2 : (1 / h₁) * inner ℝ u₁.1 (q d').1 ≤ (1 / h₁) * h₁ :=
        mul_le_mul_of_nonneg_left h1_le (one_div_nonneg.mpr hh1_pos.le)
      have hterm3 : (1 / h₁) * h₁ = 1 := by field_simp [hh1_pos.ne']
      linarith
    have hrhs : inner ℝ dx (q d').1 = α * inner ℝ (q d').1 (sphericalCross (q b).1 (q a).1) := by
      rw [hdx_eq, real_inner_smul_left, real_inner_comm]
    rw [hrhs] at hlhs
    exact nonneg_of_mul_nonneg_left hlhs hdot_pos
  -- Symmetric check for α ≤ 0 using c_min ∈ S₁ \ {a, b}
  have halpha_nonpos : α ≤ 0 := by
    have hdot_pos : 0 < inner ℝ (q c_min).1 (sphericalCross (q b).1 (q a).1) :=
      hS1_side c_min hc1 hc_ne_a hc_ne_b
    have hlhs : inner ℝ dx (q c_min).1 ≤ 0 := by
      dsimp [dx]
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        (Finset.mem_filter.mp hc1).2]
      have hle' : inner ℝ u₁'.1 (q c_min).1 ≤ h₁' := facetNormal_le hS1' c_min
      have hterm1 : (1 / h₁') * inner ℝ u₁'.1 (q c_min).1 ≤ (1 / h₁') * h₁' :=
        mul_le_mul_of_nonneg_left hle' (one_div_nonneg.mpr hh1'_pos.le)
      have hterm2 : (1 / h₁') * h₁' = 1 := by field_simp [hh1'_pos.ne']
      have hterm3 : (1 / h₁) * h₁ = 1 := by field_simp [hh1_pos.ne']
      linarith
    have hrhs : inner ℝ dx (q c_min).1 = α * inner ℝ (q c_min).1 (sphericalCross (q b).1 (q a).1) := by
      rw [hdx_eq, real_inner_smul_left, real_inner_comm]
    rw [hrhs] at hlhs
    exact nonpos_of_mul_nonpos_left hlhs hdot_pos
  have halpha0 : α = 0 := le_antisymm halpha_nonpos halpha_nonneg
  rw [halpha0, zero_smul] at hdx_eq
  have hu_smul : (1 / h₁') • u₁'.1 = (1 / h₁) • u₁.1 := sub_eq_zero.mp hdx_eq
  have hnorm := congrArg norm hu_smul
  simp only [norm_smul, u₁'.2, u₁.2, mul_one, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hh1'_pos), abs_of_pos (one_div_pos.mpr hh1_pos)] at hnorm
  have hh_eq : h₁' = h₁ := by
    have := congrArg (· ⁻¹) hnorm
    simpa [one_div] using this
  rw [hh_eq] at hu_smul
  have hu_eq : u₁' = u₁ := Subtype.ext (smul_right_injective Danzer17.E3
    (one_div_ne_zero hh1_pos.ne') hu_smul)
  ext i
  constructor
  · intro hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hu_eq, ← hh_eq]
    exact facetNormal_eq hS1' hi
  · intro hi
    have heq : inner ℝ u₁'.1 (q i).1 = h₁' := by
      rw [hu_eq, hh_eq]
      exact (Finset.mem_filter.mp hi).2
    by_contra hi'
    exact absurd heq (ne_of_lt (facetNormal_lt hS1' hi'))

lemma exists_unique_adjacent_facet {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    {S : Finset (Fin n)} (hS : IsFacet q S) (k : Fin S.card) :
    let a := facetCycle hq_inj hS k
    let b := facetCycle hq_inj hS (cycNext k)
    ∃! S₁ : Finset (Fin n), IsFacet q S₁ ∧ S₁ ≠ S ∧ a ∈ S₁ ∧ b ∈ S₁ ∧
      ∀ d ∈ S₁, d ≠ a → d ≠ b → 0 < inner ℝ (q d).1 (sphericalCross (q b).1 (q a).1) := by
  intro a b
  have ha : a ∈ S := facetCycle_mem hq_inj hS k
  have hb : b ∈ S := facetCycle_mem hq_inj hS (cycNext k)
  have hk_ne : k ≠ cycNext k := by
    intro heq
    have h3 : 3 ≤ S.card := hS.1
    have hk_val : k.1 = (cycNext k).1 := congrArg Fin.val heq
    dsimp [cycNext] at hk_val
    by_cases hlt : k.1 + 1 < S.card
    · rw [Nat.mod_eq_of_lt hlt] at hk_val; omega
    · have hmod : (k.1 + 1) % S.card = 0 := by
        have : k.1 + 1 = S.card := by omega
        rw [this, Nat.mod_self]
      rw [hmod] at hk_val; omega
  have hab : a ≠ b := fun heq => hk_ne (facetCycle_inj hq_inj hS heq)
  have hside : ∀ c ∈ S, c ≠ a → c ≠ b →
      0 < inner ℝ (q c).1 (sphericalCross (q a).1 (q b).1) :=
    (facet_boundary_edge_char hq_inj hS ha hb hab).mp ⟨k, rfl, rfl⟩
  obtain ⟨S₁, ⟨hS1, ha1, hb1, hS1_side⟩, huniq⟩ := giftWrap_unique hq_inj hball
    (facetNormal hS) (facetHeight hS) (facetHeight_pos hS) S a b ha hb hab
    (fun i hi => facetNormal_eq hS hi) (fun i hi => facetNormal_lt hS hi) hside
  have hne : S₁ ≠ S := by
    intro heq
    have h3 : 2 < S₁.card := by linarith [hS1.1]
    have hsub : (S₁ \ {a, b}).Nonempty := by
      rw [← Finset.card_pos]
      have hle := Finset.card_sdiff_add_card_inter S₁ {a, b}
      have hinter : (S₁ ∩ {a, b}).card ≤ ({a, b} : Finset (Fin n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hpair : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨d, hd⟩ := hsub
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    have hpos1 := hS1_side d hd.1 hd.2.1 hd.2.2
    rw [heq] at hd
    have hpos0 := hside d hd.1 hd.2.1 hd.2.2
    rw [sphericalCross_anticomm (q b).1 (q a).1, inner_neg_right] at hpos1
    linarith
  exact ⟨S₁, ⟨hS1, hne, ha1, hb1, hS1_side⟩, fun S₁' h => huniq S₁' ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

lemma vertex_mem_some_facet {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    (v : Fin n) : ∃ S : Finset (Fin n), IsFacet q S ∧ v ∈ S := by
  obtain ⟨e₁, e₂, he1_norm, -, hve1, -, -, -, -, -⟩ := exists_rightHanded_tangent_frame (q v)
  have he1_ne : e₁ ≠ 0 := by intro h; rw [h, norm_zero] at he1_norm; norm_num at he1_norm
  obtain ⟨j0, hj0⟩ := exists_pos_dot_in_ball hball he1_ne
  have hj0_ne : j0 ≠ v := by
    intro h
    rw [h] at hj0
    linarith
  let posSet : Finset (Fin n) := Finset.univ.filter (fun i => 0 < inner ℝ (q i).1 e₁)
  have hpos_ne : posSet.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  have hpos_ne_v : ∀ i ∈ posSet, i ≠ v := by
    intro i hi heq
    have hlt := (Finset.mem_filter.mp hi).2
    rw [heq] at hlt
    linarith
  let tRatio : Fin n → ℝ := fun i => (1 - inner ℝ (q v).1 (q i).1) / inner ℝ (q i).1 e₁
  have hv_lt : ∀ i : Fin n, i ≠ v → inner ℝ (q v).1 (q i).1 < 1 := by
    intro i hi
    refine lt_of_le_of_ne (inner_le_one _ _) ?_
    intro heq1
    have h0 : ‖(q v).1 - (q i).1‖ ^ 2 = 0 := by
      rw [sq_norm_sub_unit (q v) (q i), heq1]; ring
    exact hi (hq_inj (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0)))).symm)
  let img := posSet.image tRatio
  have himg_ne : img.Nonempty := Finset.image_nonempty.mpr hpos_ne
  let t₀ : ℝ := img.min' himg_ne
  obtain ⟨b_min, hb_pos, hb_eq⟩ := Finset.mem_image.mp (Finset.min'_mem img himg_ne)
  have hb_ne_v : b_min ≠ v := hpos_ne_v b_min hb_pos
  have ht0_pos : 0 < t₀ := by
    change 0 < img.min' himg_ne
    rw [← hb_eq]
    exact div_pos (sub_pos.mpr (hv_lt b_min hb_ne_v)) (Finset.mem_filter.mp hb_pos).2
  set w : Danzer17.E3 := (q v).1 + t₀ • e₁
  have hw_dot : ∀ i : Fin n, inner ℝ w (q i).1 = inner ℝ (q v).1 (q i).1 + t₀ * inner ℝ (q i).1 e₁ := by
    intro i; dsimp [w]; rw [inner_add_left, real_inner_smul_left, real_inner_comm e₁ (q i).1]
  have hw_v : inner ℝ w (q v).1 = 1 := by
    rw [hw_dot, real_inner_self_eq_norm_sq, (q v).2]
    have he1v : inner ℝ (q v).1 e₁ = 0 := hve1
    rw [he1v]; ring
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at hw_v; norm_num at hw_v
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u₀ : UnitSphere := ⟨(1 / ‖w‖) • w, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hw_norm_pos)]; field_simp⟩
  let h₀ : ℝ := 1 / ‖w‖
  have hh0_pos : 0 < h₀ := one_div_pos.mpr hw_norm_pos
  have hw_le : ∀ i : Fin n, inner ℝ w (q i).1 ≤ 1 := by
    intro i
    rw [hw_dot]
    by_cases hi : i ∈ posSet
    · have hid : 0 < inner ℝ (q i).1 e₁ := (Finset.mem_filter.mp hi).2
      have hle := Finset.min'_le img _ (Finset.mem_image_of_mem _ hi)
      have hmul := mul_le_mul_of_nonneg_right hle hid.le
      have hcancel : tRatio i * inner ℝ (q i).1 e₁ = 1 - inner ℝ (q v).1 (q i).1 := by
        dsimp [tRatio]; exact div_mul_cancel₀ _ hid.ne'
      linarith
    · have hle0 : inner ℝ (q i).1 e₁ ≤ 0 := by
        by_contra hlt; push Not at hlt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hqi_le := inner_le_one (q v) (q i)
      nlinarith
  let S₀ : Finset (Fin n) := Finset.univ.filter (fun i => inner ℝ u₀.1 (q i).1 = h₀)
  have hu0_eq_iff : ∀ i : Fin n, inner ℝ u₀.1 (q i).1 = h₀ ↔ inner ℝ w (q i).1 = 1 := by
    intro i; change inner ℝ ((1 / ‖w‖) • w) (q i).1 = 1 / ‖w‖ ↔ _
    rw [real_inner_smul_left, one_div_mul_eq_div, div_left_inj' hw_norm_pos.ne']
  have hu0_lt_iff : ∀ i : Fin n, inner ℝ u₀.1 (q i).1 < h₀ ↔ inner ℝ w (q i).1 < 1 := by
    intro i; change inner ℝ ((1 / ‖w‖) • w) (q i).1 < 1 / ‖w‖ ↔ _
    rw [real_inner_smul_left, one_div_mul_eq_div, div_lt_div_iff_of_pos_right hw_norm_pos]
  have hv0 : v ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu0_eq_iff v).mpr hw_v⟩
  have hb0_w : inner ℝ w (q b_min).1 = 1 := by
    rw [hw_dot]
    have hbd : inner ℝ (q b_min).1 e₁ ≠ 0 := (Finset.mem_filter.mp hb_pos).2.ne'
    have hmul : t₀ * inner ℝ (q b_min).1 e₁ = 1 - inner ℝ (q v).1 (q b_min).1 := by
      change img.min' himg_ne * inner ℝ (q b_min).1 e₁ = _
      rw [← hb_eq]
      exact div_mul_cancel₀ _ hbd
    linarith
  have hb0 : b_min ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu0_eq_iff b_min).mpr hb0_w⟩
  by_cases h3 : 3 ≤ S₀.card
  · refine ⟨S₀, ⟨h3, u₀, h₀, hh0_pos, ?_, ?_⟩, hv0⟩
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi
      exact (hu0_lt_iff i).mpr (lt_of_le_of_ne (hw_le i) (fun heq =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu0_eq_iff i).mpr heq⟩)))
  · have h2_le : 2 ≤ S₀.card := by
      have : ({v, b_min} : Finset (Fin n)) ⊆ S₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv0
        · rw [Finset.mem_singleton.mp hx]; exact hb0
      have hc2 : ({v, b_min} : Finset (Fin n)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hb_ne_v.symm]), Finset.card_singleton]
      exact hc2 ▸ Finset.card_le_card this
    have hcard2 : S₀.card = 2 := by omega
    have hS0_pair : S₀ = {v, b_min} := by
      apply Finset.eq_of_subset_of_card_le
      · -- reverse subset is enough since cards are equal:
        exact (Finset.eq_of_subset_of_card_le (by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv0
          · rw [Finset.mem_singleton.mp hx]; exact hb0) (by
          rw [Finset.card_insert_of_notMem (by simp [hb_ne_v.symm]), Finset.card_singleton, hcard2])).symm.subset
      · rw [Finset.card_insert_of_notMem (by simp [hb_ne_v.symm]), Finset.card_singleton, hcard2]
    have hside : ∀ c ∈ S₀, c ≠ v → c ≠ b_min →
        0 < inner ℝ (q c).1 (sphericalCross (q v).1 (q b_min).1) := by
      intro c hc hcv hcb
      rw [hS0_pair, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> contradiction
    obtain ⟨S₁, ⟨hS1, hv1, _, _⟩, -⟩ := giftWrap_unique hq_inj hball u₀ h₀ hh0_pos
      S₀ v b_min hv0 hb0 hb_ne_v.symm
      (fun i hi => (Finset.mem_filter.mp hi).2)
      (fun i hi => (hu0_lt_iff i).mpr (lt_of_le_of_ne (hw_le i) (fun heq =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu0_eq_iff i).mpr heq⟩))))
      hside
    exact ⟨S₁, hS1, hv1⟩

lemma contact_edge_is_facet_boundary {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    {u : ℝ} (hu_lo : -1 < u) (hu_hi : u < 1) (hq : IsSphericalCode q u)
    {a b : Fin n} (hab : a ≠ b) (hdot : inner ℝ (q a).1 (q b).1 = u) :
    ∃ (S_L S_R : Finset (Fin n)) (hL : IsFacet q S_L) (hR : IsFacet q S_R),
      S_L ≠ S_R ∧
      (∃ k : Fin S_L.card, facetCycle hq_inj hL k = a ∧ facetCycle hq_inj hL (cycNext k) = b) ∧
      (∃ k : Fin S_R.card, facetCycle hq_inj hR k = b ∧ facetCycle hq_inj hR (cycNext k) = a) := by
  set sum_ab : Danzer17.E3 := (q a).1 + (q b).1
  have hsum_sq : ‖sum_ab‖ ^ 2 = 2 * (1 + u) := by
    dsimp [sum_ab]
    rw [sq_norm_add_unit (q a) (q b), hdot]
  have hsum_pos : 0 < ‖sum_ab‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖sum_ab‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow two_ne_zero] at hsum_sq
    linarith
  let u₀ : UnitSphere := ⟨(1 / ‖sum_ab‖) • sum_ab, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsum_pos)]; field_simp⟩
  let h₀ : ℝ := (1 + u) / ‖sum_ab‖
  have hh0_pos : 0 < h₀ := div_pos (by linarith) hsum_pos
  have ha0 : inner ℝ u₀.1 (q a).1 = h₀ := by
    change inner ℝ ((1 / ‖sum_ab‖) • sum_ab) (q a).1 = (1 + u) / ‖sum_ab‖
    dsimp [sum_ab]
    rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, (q a).2,
      real_inner_comm (q a).1 (q b).1, hdot]
    ring
  have hb0 : inner ℝ u₀.1 (q b).1 = h₀ := by
    change inner ℝ ((1 / ‖sum_ab‖) • sum_ab) (q b).1 = (1 + u) / ‖sum_ab‖
    dsimp [sum_ab]
    rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, (q b).2, hdot]
    ring
  have hlt0 : ∀ i : Fin n, i ∉ ({a, b} : Finset (Fin n)) → inner ℝ u₀.1 (q i).1 < h₀ := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    change inner ℝ ((1 / ‖sum_ab‖) • sum_ab) (q i).1 < (1 + u) / ‖sum_ab‖
    dsimp [sum_ab]
    rw [real_inner_smul_left, inner_add_left, one_div_mul_eq_div, div_lt_div_iff_of_pos_right hsum_pos]
    have ha_i : inner ℝ (q a).1 (q i).1 ≤ u := hq a i (Ne.symm hi.1)
    have hb_i : inner ℝ (q b).1 (q i).1 ≤ u := hq b i (Ne.symm hi.2)
    linarith
  have hS0_side1 : ∀ c ∈ ({a, b} : Finset (Fin n)), c ≠ b → c ≠ a →
      0 < inner ℝ (q c).1 (sphericalCross (q b).1 (q a).1) := by
    intro c hc hcb hca
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> contradiction
  obtain ⟨S_L, ⟨hL, hbL, haL, hL_side⟩, -⟩ := giftWrap_unique hq_inj hball u₀ h₀ hh0_pos
    {a, b} b a (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    (Finset.mem_insert_self a {b}) hab.symm
    (fun i hi => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption)
    hlt0 hS0_side1
  have hside_L : ∀ c ∈ S_L, c ≠ a → c ≠ b →
      0 < inner ℝ (q c).1 (sphericalCross (q a).1 (q b).1) := fun c hc hca hcb => hL_side c hc hcb hca
  obtain ⟨S_R, ⟨hR, haR, hbR, hR_side⟩, -⟩ := giftWrap_unique hq_inj hball
    (facetNormal hL) (facetHeight hL) (facetHeight_pos hL) S_L a b haL hbL hab
    (fun i hi => facetNormal_eq hL hi) (fun i hi => facetNormal_lt hL hi) hside_L
  have hne : S_L ≠ S_R := by
    intro heq
    have h3 : 2 < S_R.card := by linarith [hR.1]
    have hsub : (S_R \ {a, b}).Nonempty := by
      rw [← Finset.card_pos]
      have hle := Finset.card_sdiff_add_card_inter S_R {a, b}
      have hinter : (S_R ∩ {a, b}).card ≤ ({a, b} : Finset (Fin n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hpair : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨d, hd⟩ := hsub
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    have hposR := hR_side d hd.1 hd.2.1 hd.2.2
    rw [← heq] at hd
    have hposL := hside_L d hd.1 hd.2.1 hd.2.2
    rw [sphericalCross_anticomm (q b).1 (q a).1, inner_neg_right] at hposR
    linarith
  exact ⟨S_L, S_R, hL, hR, hne,
    (facet_boundary_edge_char hq_inj hL haL hbL hab).mpr hside_L,
    (facet_boundary_edge_char hq_inj hR hbR haR hab.symm).mpr (fun c hc hcb hca => hR_side c hc hca hcb)⟩


/-! ## Section 4: Fan Triangulation, Open-Triangle Partition & Combinatorial Map -/

private lemma inner_inwardEdgeNormal_pos_iff (x y r : UnitSphere)
    (hxy : sphericalCross x.1 y.1 ≠ 0) :
    0 < inner ℝ (inwardEdgeNormal x y hxy).1 r.1 ↔
      0 < inner ℝ r.1 (sphericalCross x.1 y.1) := by
  dsimp [inwardEdgeNormal, normalizeUnitSphere]
  rw [real_inner_smul_left, real_inner_comm (sphericalCross x.1 y.1) r.1,
    mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hxy))]

private lemma inner_inwardEdgeNormal_nonneg_iff (x y r : UnitSphere)
    (hxy : sphericalCross x.1 y.1 ≠ 0) :
    0 ≤ inner ℝ (inwardEdgeNormal x y hxy).1 r.1 ↔
      0 ≤ inner ℝ r.1 (sphericalCross x.1 y.1) := by
  dsimp [inwardEdgeNormal, normalizeUnitSphere]
  rw [real_inner_smul_left, real_inner_comm (sphericalCross x.1 y.1) r.1,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hxy))]

lemma mem_openVertexSphericalTriangle_iff {a b c r : UnitSphere}
    (h : IsPositiveSphericalTriangle a b c) :
    r ∈ openVertexSphericalTriangle a b c h ↔
      0 < inner ℝ r.1 (sphericalCross a.1 b.1) ∧
      0 < inner ℝ r.1 (sphericalCross b.1 c.1) ∧
      0 < inner ℝ r.1 (sphericalCross c.1 a.1) := by
  change ((0 < inner ℝ (inwardEdgeNormal a b h.2.1).1 r.1 ∧
      0 < inner ℝ (inwardEdgeNormal b c h.2.2.1).1 r.1) ∧
      0 < inner ℝ (inwardEdgeNormal c a h.2.2.2).1 r.1) ↔ _
  rw [inner_inwardEdgeNormal_pos_iff, inner_inwardEdgeNormal_pos_iff,
    inner_inwardEdgeNormal_pos_iff]
  tauto

lemma mem_vertexSphericalTriangle_iff {a b c r : UnitSphere}
    (h : IsPositiveSphericalTriangle a b c) :
    r ∈ vertexSphericalTriangle a b c h ↔
      0 ≤ inner ℝ r.1 (sphericalCross a.1 b.1) ∧
      0 ≤ inner ℝ r.1 (sphericalCross b.1 c.1) ∧
      0 ≤ inner ℝ r.1 (sphericalCross c.1 a.1) := by
  change ((0 ≤ inner ℝ (inwardEdgeNormal a b h.2.1).1 r.1 ∧
      0 ≤ inner ℝ (inwardEdgeNormal b c h.2.2.1).1 r.1) ∧
      0 ≤ inner ℝ (inwardEdgeNormal c a h.2.2.2).1 r.1) ↔ _
  rw [inner_inwardEdgeNormal_nonneg_iff, inner_inwardEdgeNormal_nonneg_iff,
    inner_inwardEdgeNormal_nonneg_iff]
  tauto

lemma openVertexSphericalTriangle_subset_closed {a b c : UnitSphere}
    (h : IsPositiveSphericalTriangle a b c) :
    openVertexSphericalTriangle a b c h ⊆ vertexSphericalTriangle a b c h := by
  intro r hr
  rw [mem_openVertexSphericalTriangle_iff h] at hr
  rw [mem_vertexSphericalTriangle_iff h]
  exact ⟨hr.1.le, hr.2.1.le, hr.2.2.le⟩

lemma openVertexSphericalTriangle_eq_cone {a b c r : UnitSphere}
    (h : IsPositiveSphericalTriangle a b c) :
    r ∈ openVertexSphericalTriangle a b c h ↔
      ∃ l₁ l₂ l₃ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧
        r.1 = l₁ • a.1 + l₂ • b.1 + l₃ • c.1 := by
  constructor
  · intro hr
    have hr_cl := openVertexSphericalTriangle_subset_closed h hr
    obtain ⟨l₁, l₂, l₃, hl1, hl2, hl3, hreq⟩ := mem_vertexSphericalTriangle_inCone h hr_cl
    rw [mem_openVertexSphericalTriangle_iff h] at hr
    have hdet : 0 < inner ℝ a.1 (sphericalCross b.1 c.1) := h.1
    have hdet_ca : inner ℝ b.1 (sphericalCross c.1 a.1) = inner ℝ a.1 (sphericalCross b.1 c.1) :=
      (inner_sphericalCross_triple a.1 b.1 c.1).symm
    have hdet_ab : inner ℝ c.1 (sphericalCross a.1 b.1) = inner ℝ a.1 (sphericalCross b.1 c.1) :=
      (inner_sphericalCross_triple' a.1 b.1 c.1).symm
    have h1 : inner ℝ r.1 (sphericalCross b.1 c.1) = l₁ * inner ℝ a.1 (sphericalCross b.1 c.1) := by
      rw [hreq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sphericalCross_self_left, inner_sphericalCross_self_right]
      ring
    have h2 : inner ℝ r.1 (sphericalCross c.1 a.1) = l₂ * inner ℝ b.1 (sphericalCross c.1 a.1) := by
      rw [hreq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sphericalCross_self_right, inner_sphericalCross_self_left]
      ring
    have h3 : inner ℝ r.1 (sphericalCross a.1 b.1) = l₃ * inner ℝ c.1 (sphericalCross a.1 b.1) := by
      rw [hreq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sphericalCross_self_left, inner_sphericalCross_self_right]
      ring
    have hl1_pos : 0 < l₁ := by nlinarith [hr.2.1]
    have hl2_pos : 0 < l₂ := by rw [hdet_ca] at h2; nlinarith [hr.2.2]
    have hl3_pos : 0 < l₃ := by rw [hdet_ab] at h3; nlinarith [hr.1]
    exact ⟨l₁, l₂, l₃, hl1_pos, hl2_pos, hl3_pos, hreq⟩
  · rintro ⟨l₁, l₂, l₃, hl1, hl2, hl3, hreq⟩
    rw [mem_openVertexSphericalTriangle_iff h]
    have hdet : 0 < inner ℝ a.1 (sphericalCross b.1 c.1) := h.1
    have hdet_ca : 0 < inner ℝ b.1 (sphericalCross c.1 a.1) := by
      rw [← inner_sphericalCross_triple]; exact hdet
    have hdet_ab : 0 < inner ℝ c.1 (sphericalCross a.1 b.1) := by
      rw [← inner_sphericalCross_triple']; exact hdet
    have h1 : inner ℝ r.1 (sphericalCross a.1 b.1) = l₃ * inner ℝ c.1 (sphericalCross a.1 b.1) := by
      rw [hreq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sphericalCross_self_left, inner_sphericalCross_self_right]
      ring
    have h2 : inner ℝ r.1 (sphericalCross b.1 c.1) = l₁ * inner ℝ a.1 (sphericalCross b.1 c.1) := by
      rw [hreq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sphericalCross_self_left, inner_sphericalCross_self_right]
      ring
    have h3 : inner ℝ r.1 (sphericalCross c.1 a.1) = l₂ * inner ℝ b.1 (sphericalCross c.1 a.1) := by
      rw [hreq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sphericalCross_self_right, inner_sphericalCross_self_left]
      ring
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

open Classical in
/-- A triangle `(S, k)` (`1 ≤ k`, `k + 1 < S.card`) in the canonical fan triangulation of facet `S`
from `facetCycle q S 0`. -/
@[ext]
structure HullTriangle {n : ℕ} (q : Fin n → UnitSphere) where
  facet : Finset (Fin n)
  hfacet : IsFacet q facet
  diagIdx : ℕ
  hdiag1 : 1 ≤ diagIdx
  hdiag2 : diagIdx + 1 < facet.card

open Classical in
noncomputable instance instDecidableEqHullTriangle {n : ℕ} (q : Fin n → UnitSphere) :
    DecidableEq (HullTriangle q) :=
  Classical.decEq _

open Classical in
noncomputable instance instFintypeHullTriangle {n : ℕ} (q : Fin n → UnitSphere) :
    Fintype (HullTriangle q) := by
  let sub : Type := {p : Finset (Fin n) × Fin n //
    IsFacet q p.1 ∧ 1 ≤ p.2.1 ∧ p.2.1 + 1 < p.1.card}
  have e : HullTriangle q ≃ sub :=
    { toFun := fun t =>
        ⟨(t.facet, ⟨t.diagIdx, lt_of_lt_of_le (Nat.lt_of_succ_lt t.hdiag2) (by
          simpa using Finset.card_le_univ t.facet)⟩),
          t.hfacet, t.hdiag1, t.hdiag2⟩
      invFun := fun p => ⟨p.1.1, p.2.1, p.1.2.1, p.2.2.1, p.2.2.2⟩
      left_inv := fun t => by cases t; rfl
      right_inv := fun p => by
        rcases p with ⟨⟨f, ⟨d, hd⟩⟩, hp⟩
        rfl }
  exact Fintype.ofEquiv sub e.symm

open Classical in
@[ext]
structure HullDart {n : ℕ} (q : Fin n → UnitSphere) where
  tri : HullTriangle q
  side : Fin 3

open Classical in
noncomputable instance instDecidableEqHullDart {n : ℕ} (q : Fin n → UnitSphere) :
    DecidableEq (HullDart q) :=
  Classical.decEq _

open Classical in
noncomputable instance instFintypeHullDart {n : ℕ} (q : Fin n → UnitSphere) :
    Fintype (HullDart q) := by
  have e : HullDart q ≃ HullTriangle q × Fin 3 :=
    { toFun := fun d => (d.tri, d.side)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun d => by cases d; rfl
      right_inv := fun p => by cases p; rfl }
  exact Fintype.ofEquiv (HullTriangle q × Fin 3) e.symm

lemma card_hullDart {n : ℕ} (q : Fin n → UnitSphere) :
    Fintype.card (HullDart q) = 3 * Fintype.card (HullTriangle q) := by
  have e : HullDart q ≃ HullTriangle q × Fin 3 :=
    { toFun := fun d => (d.tri, d.side)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun d => by cases d; rfl
      right_inv := fun p => by cases p; rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, mul_comm]

noncomputable def triV0 {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : Fin n :=
  facetCycle hq_inj t.hfacet ⟨0, by have := t.hfacet.1; omega⟩

noncomputable def triV1 {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : Fin n :=
  facetCycle hq_inj t.hfacet ⟨t.diagIdx, by have := t.hdiag2; omega⟩

noncomputable def triV2 {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : Fin n :=
  facetCycle hq_inj t.hfacet ⟨t.diagIdx + 1, t.hdiag2⟩

lemma triV0_mem {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : triV0 hq_inj t ∈ t.facet :=
  facetCycle_mem hq_inj t.hfacet _

lemma triV1_mem {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : triV1 hq_inj t ∈ t.facet :=
  facetCycle_mem hq_inj t.hfacet _

lemma triV2_mem {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : triV2 hq_inj t ∈ t.facet :=
  facetCycle_mem hq_inj t.hfacet _

lemma triV_distinct {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) :
    triV0 hq_inj t ≠ triV1 hq_inj t ∧
    triV1 hq_inj t ≠ triV2 hq_inj t ∧
    triV2 hq_inj t ≠ triV0 hq_inj t := by
  have h1 : 1 ≤ t.diagIdx := t.hdiag1
  have h2 : t.diagIdx + 1 < t.facet.card := t.hdiag2
  refine ⟨?_, ?_, ?_⟩
  · intro heq; have := facetCycle_inj hq_inj t.hfacet heq; simp only [Fin.ext_iff] at this; omega
  · intro heq; have := facetCycle_inj hq_inj t.hfacet heq; simp only [Fin.ext_iff] at this; omega
  · intro heq; have := facetCycle_inj hq_inj t.hfacet heq; simp only [Fin.ext_iff] at this; omega

lemma tri_isPositiveSphericalTriangle {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q) (t : HullTriangle q) :
    IsPositiveSphericalTriangle (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) := by
  have h1 : 1 ≤ t.diagIdx := t.hdiag1
  have h2 : t.diagIdx + 1 < t.facet.card := t.hdiag2
  have h3 : 3 ≤ t.facet.card := t.hfacet.1
  have hdet := facetCycle_triple_pos hq_inj t.hfacet
    (show (⟨0, by omega⟩ : Fin t.facet.card) < ⟨t.diagIdx, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    (show (⟨t.diagIdx, by omega⟩ : Fin t.facet.card) < ⟨t.diagIdx + 1, h2⟩ from
      Fin.mk_lt_mk.mpr (by omega))
  change 0 < inner ℝ (q (triV2 hq_inj t)).1
      (sphericalCross (q (triV0 hq_inj t)).1 (q (triV1 hq_inj t)).1) at hdet
  have hdet0 : 0 < inner ℝ (q (triV0 hq_inj t)).1
      (sphericalCross (q (triV1 hq_inj t)).1 (q (triV2 hq_inj t)).1) := by
    rw [inner_sphericalCross_triple']; exact hdet
  have hdet1 : 0 < inner ℝ (q (triV1 hq_inj t)).1
      (sphericalCross (q (triV2 hq_inj t)).1 (q (triV0 hq_inj t)).1) := by
    rw [inner_sphericalCross_triple]; exact hdet
  refine ⟨hdet0, ?_, ?_, ?_⟩
  · intro h0; rw [h0, inner_zero_right] at hdet; exact lt_irrefl 0 hdet
  · intro h0; rw [h0, inner_zero_right] at hdet0; exact lt_irrefl 0 hdet0
  · intro h0; rw [h0, inner_zero_right] at hdet1; exact lt_irrefl 0 hdet1

noncomputable def triOpenSet {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : Set UnitSphere :=
  openVertexSphericalTriangle (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) (q (triV2 hq_inj t))
    (tri_isPositiveSphericalTriangle hq_inj t)

noncomputable def triClosedSet {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : Set UnitSphere :=
  vertexSphericalTriangle (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) (q (triV2 hq_inj t))
    (tri_isPositiveSphericalTriangle hq_inj t)

lemma triOpen_subset_triClosed {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : triOpenSet hq_inj t ⊆ triClosedSet hq_inj t :=
  openVertexSphericalTriangle_subset_closed _

lemma three_facet_pts_determine_normal {n : ℕ} {q : Fin n → UnitSphere}
    {a b c : Fin n} {u₁ u₂ : UnitSphere} {h₁ h₂ : ℝ}
    (hdet : inner ℝ (q c).1 (sphericalCross (q a).1 (q b).1) ≠ 0)
    (hh1 : 0 < h₁) (hh2 : 0 < h₂)
    (ha1 : inner ℝ u₁.1 (q a).1 = h₁) (hb1 : inner ℝ u₁.1 (q b).1 = h₁)
    (hc1 : inner ℝ u₁.1 (q c).1 = h₁)
    (ha2 : inner ℝ u₂.1 (q a).1 = h₂) (hb2 : inner ℝ u₂.1 (q b).1 = h₂)
    (hc2 : inner ℝ u₂.1 (q c).1 = h₂) :
    u₁ = u₂ ∧ h₁ = h₂ := by
  let d : Danzer17.E3 := (1 / h₁) • u₁.1 - (1 / h₂) • u₂.1
  have hda : inner ℝ (q a).1 d = 0 := by
    rw [real_inner_comm]; dsimp [d]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, ha1, ha2]
    field_simp [hh1.ne', hh2.ne']; ring
  have hdb : inner ℝ (q b).1 d = 0 := by
    rw [real_inner_comm]; dsimp [d]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hb1, hb2]
    field_simp [hh1.ne', hh2.ne']; ring
  have hdc : inner ℝ (q c).1 d = 0 := by
    rw [real_inner_comm]; dsimp [d]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hc1, hc2]
    field_simp [hh1.ne', hh2.ne']; ring
  have hd_zero : d = 0 := by
    have hinner : ∀ x : Danzer17.E3, inner ℝ x d = 0 := by
      intro x
      have hcr := congrArg (fun v => inner ℝ v d) (cramer_triple_E3 (q a).1 (q b).1 (q c).1 x)
      rw [real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hda, hdb, hdc,
        mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hcr
      have hdet' : inner ℝ (q a).1 (sphericalCross (q b).1 (q c).1) ≠ 0 := by
        rw [inner_sphericalCross_triple']; exact hdet
      exact (mul_eq_zero.mp hcr).resolve_left hdet'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← real_inner_self_eq_norm_sq, hinner d]))
  have hsmul : (1 / h₁) • u₁.1 = (1 / h₂) • u₂.1 := sub_eq_zero.mp hd_zero
  have hnorm := congrArg norm hsmul
  simp only [norm_smul, u₁.2, u₂.2, mul_one, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hh1), abs_of_pos (one_div_pos.mpr hh2)] at hnorm
  have hh : h₁ = h₂ := by
    have := congrArg (· ⁻¹) hnorm
    simpa [one_div] using this
  rw [hh] at hsmul
  exact ⟨Subtype.ext (smul_right_injective Danzer17.E3 (one_div_ne_zero hh2.ne') hsmul), hh⟩

private lemma fan_triangles_disjoint_same_facet {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q) {S : Finset (Fin n)} (hS : IsFacet q S)
    {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk1' : k₁ + 1 < S.card)
    (hk2 : 1 ≤ k₂) (hk2' : k₂ + 1 < S.card) (hk_lt : k₁ < k₂)
    {r : UnitSphere}
    {l₀ l₁ l₂ m₀ m₁ m₂ : ℝ} (hl1 : 0 < l₁) (hl2 : 0 ≤ l₂) (_hm1 : 0 ≤ m₁) (hm2 : 0 < m₂)
    (hr1 : r.1 = l₀ • (q (facetCycle hq_inj hS ⟨0, by have := hS.1; omega⟩)).1 +
        l₁ • (q (facetCycle hq_inj hS ⟨k₁, by omega⟩)).1 +
        l₂ • (q (facetCycle hq_inj hS ⟨k₁ + 1, hk1'⟩)).1)
    (hr2 : r.1 = m₀ • (q (facetCycle hq_inj hS ⟨0, by have := hS.1; omega⟩)).1 +
        m₁ • (q (facetCycle hq_inj hS ⟨k₂, by omega⟩)).1 +
        m₂ • (q (facetCycle hq_inj hS ⟨k₂ + 1, hk2'⟩)).1) : False := by
  have hS3 : 3 ≤ S.card := hS.1
  let a0 := facetCycle hq_inj hS ⟨0, by omega⟩
  let b2 := facetCycle hq_inj hS ⟨k₂, by omega⟩
  let c2 := facetCycle hq_inj hS ⟨k₂ + 1, hk2'⟩
  let w2 := sphericalCross (q a0).1 (q b2).1
  have hv1_lt : inner ℝ (q (facetCycle hq_inj hS ⟨k₁, by omega⟩)).1 w2 < 0 := by
    have hpos := facetCycle_triple_pos hq_inj hS
      (show (⟨0, by omega⟩ : Fin S.card) < ⟨k₁, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨k₁, by omega⟩ : Fin S.card) < ⟨k₂, by omega⟩ from Fin.mk_lt_mk.mpr hk_lt)
    dsimp only [w2, a0, b2]
    rw [← inner_sphericalCross_triple, sphericalCross_anticomm (q _).1 (q _).1, inner_neg_right]
      at hpos
    linarith
  have hv2_le : inner ℝ (q (facetCycle hq_inj hS ⟨k₁ + 1, hk1'⟩)).1 w2 ≤ 0 := by
    by_cases heq12 : k₁ + 1 = k₂
    · have hsame : (⟨k₁ + 1, hk1'⟩ : Fin S.card) = ⟨k₂, by omega⟩ := Fin.ext heq12
      rw [hsame]; exact (inner_sphericalCross_self_right _ _).le
    · have hpos := facetCycle_triple_pos hq_inj hS
        (show (⟨0, by omega⟩ : Fin S.card) < ⟨k₁ + 1, hk1'⟩ from Fin.mk_lt_mk.mpr (by omega))
        (show (⟨k₁ + 1, hk1'⟩ : Fin S.card) < ⟨k₂, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      dsimp only [w2, a0, b2]
      rw [← inner_sphericalCross_triple, sphericalCross_anticomm (q _).1 (q _).1, inner_neg_right]
        at hpos
      linarith
  have hr_neg : inner ℝ r.1 w2 < 0 := by
    rw [hr1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    have h0 : inner ℝ (q (facetCycle hq_inj hS ⟨0, by omega⟩)).1 w2 = 0 :=
      inner_sphericalCross_self_left _ _
    rw [h0, mul_zero, zero_add]
    nlinarith
  have hc2_pos : 0 < inner ℝ (q c2).1 w2 :=
    facetCycle_triple_pos hq_inj hS
      (show (⟨0, by omega⟩ : Fin S.card) < ⟨k₂, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨k₂, by omega⟩ : Fin S.card) < ⟨k₂ + 1, hk2'⟩ from Fin.mk_lt_mk.mpr (by omega))
  have hr_pos : 0 < inner ℝ r.1 w2 := by
    rw [hr2, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
    have h0 : inner ℝ (q (facetCycle hq_inj hS ⟨0, by omega⟩)).1 w2 = 0 :=
      inner_sphericalCross_self_left _ _
    have h1 : inner ℝ (q (facetCycle hq_inj hS ⟨k₂, by omega⟩)).1 w2 = 0 :=
      inner_sphericalCross_self_right _ _
    dsimp only [c2] at hc2_pos
    rw [h0, h1, mul_zero, mul_zero, add_zero, zero_add]
    nlinarith
  linarith

lemma pairwise_disjoint_openTriangles {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q) {t₁ t₂ : HullTriangle q} (hne : t₁ ≠ t₂) :
    Disjoint (triOpenSet hq_inj t₁) (triOpenSet hq_inj t₂) := by
  rw [Set.disjoint_left]
  intro r hr1 hr2
  obtain ⟨l₀, l₁, l₂, hl0, hl1, hl2, hreq1⟩ :=
    (openVertexSphericalTriangle_eq_cone (tri_isPositiveSphericalTriangle hq_inj t₁)).mp hr1
  obtain ⟨m₀, m₁, m₂, hm0, hm1, hm2, hreq2⟩ :=
    (openVertexSphericalTriangle_eq_cone (tri_isPositiveSphericalTriangle hq_inj t₂)).mp hr2
  set L := l₀ + l₁ + l₂
  set M := m₀ + m₁ + m₂
  have hL : 0 < L := by positivity
  have hM : 0 < M := by positivity
  let u₁ := facetNormal t₁.hfacet
  let h₁ := facetHeight t₁.hfacet
  let u₂ := facetNormal t₂.hfacet
  let h₂ := facetHeight t₂.hfacet
  have h1_r1 : inner ℝ u₁.1 r.1 = L * h₁ := by
    rw [hreq1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, facetNormal_eq t₁.hfacet (triV0_mem hq_inj t₁),
      facetNormal_eq t₁.hfacet (triV1_mem hq_inj t₁),
      facetNormal_eq t₁.hfacet (triV2_mem hq_inj t₁)]
    dsimp [L, u₁, h₁]; ring
  have h1_r2 : inner ℝ u₁.1 r.1 ≤ M * h₁ := by
    rw [hreq2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
    have ha := mul_le_mul_of_nonneg_left (facetNormal_le t₁.hfacet (triV0 hq_inj t₂)) hm0.le
    have hb := mul_le_mul_of_nonneg_left (facetNormal_le t₁.hfacet (triV1 hq_inj t₂)) hm1.le
    have hc := mul_le_mul_of_nonneg_left (facetNormal_le t₁.hfacet (triV2 hq_inj t₂)) hm2.le
    dsimp [M, u₁, h₁]; linarith
  have h2_r2 : inner ℝ u₂.1 r.1 = M * h₂ := by
    rw [hreq2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, facetNormal_eq t₂.hfacet (triV0_mem hq_inj t₂),
      facetNormal_eq t₂.hfacet (triV1_mem hq_inj t₂),
      facetNormal_eq t₂.hfacet (triV2_mem hq_inj t₂)]
    dsimp [M, u₂, h₂]; ring
  have h2_r1 : inner ℝ u₂.1 r.1 ≤ L * h₂ := by
    rw [hreq1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
    have ha := mul_le_mul_of_nonneg_left (facetNormal_le t₂.hfacet (triV0 hq_inj t₁)) hl0.le
    have hb := mul_le_mul_of_nonneg_left (facetNormal_le t₂.hfacet (triV1 hq_inj t₁)) hl1.le
    have hc := mul_le_mul_of_nonneg_left (facetNormal_le t₂.hfacet (triV2 hq_inj t₁)) hl2.le
    dsimp [L, u₂, h₂]; linarith
  have hLM_eq : L = M := by
    have hL_le : L ≤ M := by
      have hh1 := facetHeight_pos t₁.hfacet
      change inner ℝ u₁.1 r.1 = L * h₁ at h1_r1
      nlinarith
    have hM_le : M ≤ L := by
      have hh2 := facetHeight_pos t₂.hfacet
      change inner ℝ u₂.1 r.1 = M * h₂ at h2_r2
      nlinarith
    exact le_antisymm hL_le hM_le
  have h_eq1_0 : inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1 = h₁ := by
    have ha := facetNormal_le t₁.hfacet (triV0 hq_inj t₂)
    have hb := facetNormal_le t₁.hfacet (triV1 hq_inj t₂)
    have hc := facetNormal_le t₁.hfacet (triV2 hq_inj t₂)
    have hcomb : m₀ * inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1 +
        m₁ * inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1 +
        m₂ * inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1 = M * h₁ := by
      rw [← hLM_eq, ← h1_r1, hreq2, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
    have hta0 : m₀ * (h₁ - inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1) = 0 := by
      have htb : 0 ≤ m₁ * (h₁ - inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1) :=
        mul_nonneg hm1.le (sub_nonneg.mpr hb)
      have htc : 0 ≤ m₂ * (h₁ - inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1) :=
        mul_nonneg hm2.le (sub_nonneg.mpr hc)
      dsimp [M] at hcomb; nlinarith
    rcases mul_eq_zero.mp hta0 with hm0_0 | hdiff0 <;> linarith
  have h_eq1_1 : inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1 = h₁ := by
    have ha := facetNormal_le t₁.hfacet (triV0 hq_inj t₂)
    have hb := facetNormal_le t₁.hfacet (triV1 hq_inj t₂)
    have hc := facetNormal_le t₁.hfacet (triV2 hq_inj t₂)
    have hcomb : m₀ * inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1 +
        m₁ * inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1 +
        m₂ * inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1 = M * h₁ := by
      rw [← hLM_eq, ← h1_r1, hreq2, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
    have htb0 : m₁ * (h₁ - inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1) = 0 := by
      have hta : 0 ≤ m₀ * (h₁ - inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1) :=
        mul_nonneg hm0.le (sub_nonneg.mpr ha)
      have htc : 0 ≤ m₂ * (h₁ - inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1) :=
        mul_nonneg hm2.le (sub_nonneg.mpr hc)
      dsimp [M] at hcomb; nlinarith
    rcases mul_eq_zero.mp htb0 with hm1_0 | hdiff0 <;> linarith
  have h_eq1_2 : inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1 = h₁ := by
    have ha := facetNormal_le t₁.hfacet (triV0 hq_inj t₂)
    have hb := facetNormal_le t₁.hfacet (triV1 hq_inj t₂)
    have hc := facetNormal_le t₁.hfacet (triV2 hq_inj t₂)
    have hcomb : m₀ * inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1 +
        m₁ * inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1 +
        m₂ * inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1 = M * h₁ := by
      rw [← hLM_eq, ← h1_r1, hreq2, inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
    have htc0 : m₂ * (h₁ - inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1) = 0 := by
      have hta : 0 ≤ m₀ * (h₁ - inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1) :=
        mul_nonneg hm0.le (sub_nonneg.mpr ha)
      have htb : 0 ≤ m₁ * (h₁ - inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1) :=
        mul_nonneg hm1.le (sub_nonneg.mpr hb)
      dsimp [M] at hcomb; nlinarith
    rcases mul_eq_zero.mp htc0 with hm2_0 | hdiff0 <;> linarith
  have hdet2 : inner ℝ (q (triV2 hq_inj t₂)).1
      (sphericalCross (q (triV0 hq_inj t₂)).1 (q (triV1 hq_inj t₂)).1) ≠ 0 := by
    rw [← inner_sphericalCross_triple']
    exact (tri_isPositiveSphericalTriangle hq_inj t₂).1.ne'
  obtain ⟨hu_eq, hh_eq⟩ := three_facet_pts_determine_normal hdet2
    (facetHeight_pos t₁.hfacet) (facetHeight_pos t₂.hfacet)
    h_eq1_0 h_eq1_1 h_eq1_2
    (facetNormal_eq t₂.hfacet (triV0_mem hq_inj t₂))
    (facetNormal_eq t₂.hfacet (triV1_mem hq_inj t₂))
    (facetNormal_eq t₂.hfacet (triV2_mem hq_inj t₂))
  have hfacet_eq : t₁.facet = t₂.facet := by
    ext i
    constructor <;> intro hi
    · by_contra hi2
      have hlt2 := facetNormal_lt t₂.hfacet hi2
      have h1 := facetNormal_eq t₁.hfacet hi
      dsimp [u₁, h₁, u₂, h₂] at hu_eq hh_eq
      rw [hu_eq, hh_eq] at h1
      linarith
    · by_contra hi1
      have hlt1 := facetNormal_lt t₁.hfacet hi1
      have h2 := facetNormal_eq t₂.hfacet hi
      dsimp [u₁, h₁, u₂, h₂] at hu_eq hh_eq
      rw [← hu_eq, ← hh_eq] at h2
      linarith
  have hk_ne : t₁.diagIdx ≠ t₂.diagIdx := fun heq => hne (HullTriangle.ext hfacet_eq heq)
  rcases t₁ with ⟨S₁, hS1, k₁, hk1, hk1'⟩
  rcases t₂ with ⟨S₂, hS2, k₂, hk2, hk2'⟩
  dsimp only at hfacet_eq hk_ne hreq1 hreq2
  subst hfacet_eq
  rcases lt_or_gt_of_ne hk_ne with hlt | hlt
  · exact fan_triangles_disjoint_same_facet hq_inj hS1 hk1 hk1' hk2 hk2' hlt hl1 hl2.le hm1.le hm2 hreq1 hreq2
  · exact fan_triangles_disjoint_same_facet hq_inj hS1 hk2 hk2' hk1 hk1' hlt hm1 hm2.le hl1.le hl2 hreq2 hreq1


/-- Union of all nonzero pairwise great circles spanned by `{q a, q b}`. -/
def hullBadSet {n : ℕ} (q : Fin n → UnitSphere) : Set UnitSphere :=
  ⋃ (p : {p : Fin n × Fin n // sphericalCross (q p.1).1 (q p.2).1 ≠ 0}),
    {x : UnitSphere | inner ℝ (sphericalCross (q p.1.1).1 (q p.1.2).1) x.1 = 0}

lemma surfaceAreaMeasure_hullBadSet_zero {n : ℕ} (q : Fin n → UnitSphere) :
    surfaceAreaMeasure (hullBadSet q) = 0 := by
  dsimp [hullBadSet]
  rw [measure_iUnion_null]
  intro p
  exact surfaceAreaMeasure_greatCircle_zero p.2

private lemma convexHull_range_norm_le_one {n : ℕ} (q : Fin n → UnitSphere) :
    ∀ x ∈ convexHull ℝ (Set.range fun i => (q i).1), ‖x‖ ≤ 1 := by
  have hsub : convexHull ℝ (Set.range fun i => (q i).1) ⊆ Metric.closedBall (0 : Danzer17.E3) 1 := by
    apply convexHull_min
    · rintro x ⟨i, rfl⟩
      simp [Metric.mem_closedBall, dist_zero_right, (q i).2]
    · exact convex_closedBall (0 : Danzer17.E3) 1
  intro x hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx

private lemma exists_convex_weights_of_mem_convexHull {n : ℕ} (q : Fin n → UnitSphere)
    {x : Danzer17.E3} (hx : x ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • (q i).1 = x) := by
  let C : Set Danzer17.E3 := {y | ∃ w : Fin n → ℝ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • (q i).1 = y)}
  have hsub : convexHull ℝ (Set.range fun i => (q i).1) ⊆ C := by
    apply convexHull_min
    · rintro y ⟨i, rfl⟩
      refine ⟨Pi.single i 1, fun j => ?_, ?_, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · simp
      · simp
    · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      obtain ⟨w₁, hw1_nn, hw1_sum, hw1_pt⟩ := hy₁
      obtain ⟨w₂, hw2_nn, hw2_sum, hw2_pt⟩ := hy₂
      refine ⟨fun i => a * w₁ i + b * w₂ i, fun i => add_nonneg (mul_nonneg ha (hw1_nn i))
          (mul_nonneg hb (hw2_nn i)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw1_sum, hw2_sum, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hw1_pt, hw2_pt]
  exact hsub hx

private lemma ray_exit_supporting_plane {n : ℕ} (q : Fin n → UnitSphere)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    (y : UnitSphere) :
    ∃ (u : UnitSphere) (h tMax : ℝ), 0 < tMax ∧ 0 < h ∧
      (∀ i : Fin n, inner ℝ u.1 (q i).1 ≤ h) ∧
      inner ℝ u.1 (tMax • y.1) = h ∧
      tMax • y.1 ∈ convexHull ℝ (Set.range fun i => (q i).1) := by
  obtain ⟨ε, hε, hball'⟩ := hball
  let K : Set Danzer17.E3 := convexHull ℝ (Set.range fun i => (q i).1)
  let I : Set ℝ := {t : ℝ | t • y.1 ∈ K}
  have hK_compact : IsCompact K := (Set.finite_range _).isCompact_convexHull ℝ
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hI_closed : IsClosed I :=
    hK_closed.preimage (continuous_id.smul continuous_const)
  have hI_ne : I.Nonempty := ⟨0, by simp only [I, Set.mem_ofPred_eq, zero_smul]; exact hball' 0 (by simpa using hε)⟩
  have hI_bdd : BddAbove I := by
    refine ⟨1, fun t ht => ?_⟩
    have hnorm := convexHull_range_norm_le_one q (t • y.1) ht
    rw [norm_smul, Real.norm_eq_abs, y.2, mul_one] at hnorm
    exact le_trans (le_abs_self t) hnorm
  set tMax : ℝ := sSup I
  have htMax_mem : tMax ∈ I := hI_closed.csSup_mem hI_ne hI_bdd
  have htMax_pos : 0 < tMax := by
    have hhalf : (ε / 2) ∈ I := by
      apply hball'
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), y.2, mul_one]
      linarith
    have hle : ε / 2 ≤ tMax := le_csSup hI_bdd hhalf
    linarith
  let z : Danzer17.E3 := tMax • y.1
  have hz_mem : z ∈ K := htMax_mem
  have hsep : ∀ k : ℕ, ∃ u : UnitSphere, ∀ x ∈ K,
      inner ℝ u.1 x < inner ℝ u.1 z + 1 / ((k : ℝ) + 1) := by
    intro k
    let p_out : Danzer17.E3 := z + (1 / ((k : ℝ) + 1)) • y.1
    have hp_out : p_out ∉ K := by
      intro hmem
      have hmemI : tMax + 1 / ((k : ℝ) + 1) ∈ I := by
        change (tMax + 1 / ((k : ℝ) + 1)) • y.1 ∈ K
        rwa [add_smul]
      have hle := le_csSup hI_bdd hmemI
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨f, c, hp_lt_c, hc_lt_K⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
      hK_closed hp_out
    let v : Danzer17.E3 := -((InnerProductSpace.toDual ℝ Danzer17.E3).symm f)
    have hv_eq : ∀ x : Danzer17.E3, inner ℝ v x = -f x := fun x => by
      dsimp [v]
      rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hfz : inner ℝ v z < -c := by rw [hv_eq]; exact neg_lt_neg (hc_lt_K z hz_mem)
      have hfp : -c < inner ℝ v p_out := by rw [hv_eq]; exact neg_lt_neg hp_lt_c
      rw [hv0, inner_zero_left] at hfz hfp
      linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : UnitSphere := ⟨(1 / ‖v‖) • v, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hv_pos)]; field_simp⟩
    refine ⟨u, fun x hx => ?_⟩
    have hfx : inner ℝ v x < inner ℝ v p_out := by
      rw [hv_eq, hv_eq]; exact neg_lt_neg (lt_trans hp_lt_c (hc_lt_K x hx))
    have hp_dot : inner ℝ v p_out = inner ℝ v z + (1 / ((k : ℝ) + 1)) * inner ℝ v y.1 := by
      simp only [p_out, inner_add_right, real_inner_smul_right]
    have hvy_le : inner ℝ v y.1 ≤ ‖v‖ := by
      have h := real_inner_le_norm v y.1
      rwa [y.2, mul_one] at h
    have hlt_v : inner ℝ v x < inner ℝ v z + (1 / ((k : ℝ) + 1)) * ‖v‖ := by
      have hpos_k : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      nlinarith
    change inner ℝ ((1 / ‖v‖) • v) x < inner ℝ ((1 / ‖v‖) • v) z + 1 / ((k : ℝ) + 1)
    rw [real_inner_smul_left, real_inner_smul_left]
    have hinv : 0 < 1 / ‖v‖ := one_div_pos.mpr hv_pos
    have hmul := mul_lt_mul_of_pos_left hlt_v hinv
    have h1 : 1 / ‖v‖ * (1 / ((k : ℝ) + 1) * ‖v‖) = 1 / ((k : ℝ) + 1) := by
      field_simp [hv_pos.ne']
    linarith
  choose u_seq hu_seq using hsep
  obtain ⟨u₀, -, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun k : ℕ => Set.mem_univ (u_seq k))
  have hu₀_le_z : ∀ x ∈ K, inner ℝ u₀.1 x ≤ inner ℝ u₀.1 z := by
    intro x hx
    have ht1 : Filter.Tendsto (fun m : ℕ => inner ℝ (u_seq (φ m)).1 x) Filter.atTop
        (𝓝 (inner ℝ u₀.1 x)) :=
      ((continuous_subtype_val.comp continuous_id).inner continuous_const).continuousAt.tendsto.comp hφ_tend
    have hnat : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have ht2 : Filter.Tendsto (fun m : ℕ => inner ℝ (u_seq (φ m)).1 z + 1 / ((φ m : ℝ) + 1))
        Filter.atTop (𝓝 (inner ℝ u₀.1 z + 0)) :=
      (((continuous_subtype_val.comp continuous_id).inner continuous_const).continuousAt.tendsto.comp hφ_tend).add hnat
    rw [add_zero] at ht2
    exact le_of_tendsto_of_tendsto' ht1 ht2 (fun m => (hu_seq (φ m) x hx).le)
  have hpos_h : 0 < inner ℝ u₀.1 z := by
    have hball_pt : (ε / 2) • u₀.1 ∈ K := by
      apply hball'
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), u₀.2, mul_one]
      linarith
    have hle := hu₀_le_z ((ε / 2) • u₀.1) hball_pt
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, u₀.2] at hle
    linarith
  exact ⟨u₀, inner ℝ u₀.1 z, tMax, htMax_pos, hpos_h,
    fun i => hu₀_le_z (q i).1 (subset_convexHull _ _ ⟨i, rfl⟩), rfl, hz_mem⟩

lemma univ_diff_badSet_subset_iUnion_openTriangles {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    Set.univ \ hullBadSet q ⊆ ⋃ t : HullTriangle q, triOpenSet hq_inj t := by
  intro y hy
  have hy_not_bad : y ∉ hullBadSet q := hy.2
  have hq_mem_bad : ∀ a : Fin n, q a ∈ hullBadSet q := by
    intro a
    obtain ⟨S, hS, haS⟩ := vertex_mem_some_facet hq_inj hball a
    have h2 : 1 < S.card := by have := hS.1; omega
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
      obtain ⟨x, hx, y', hy', hxy⟩ := Finset.one_lt_card.mp h2
      by_cases hxa : x = a
      · exact ⟨y', hy', fun heq => hxy (hxa.trans heq.symm)⟩
      · exact ⟨x, hx, hxa⟩
    have hcross : sphericalCross (q a).1 (q b).1 ≠ 0 :=
      sphericalCross_ne_zero_of_ne_of_pos_dot (fun heq => hba (hq_inj heq).symm)
        ((facetNormal_eq hS haS).symm ▸ facetHeight_pos hS)
        ((facetNormal_eq hS hb).symm ▸ facetHeight_pos hS)
    refine Set.mem_iUnion.mpr ⟨⟨(a, b), hcross⟩, ?_⟩
    change inner ℝ (sphericalCross (q a).1 (q b).1) (q a).1 = 0
    rw [real_inner_comm]
    exact inner_sphericalCross_self_left _ _
  have hq_neg_mem_bad : ∀ a : Fin n, ∀ z : UnitSphere, z.1 = -(q a).1 → z ∈ hullBadSet q := by
    intro a z hz
    obtain ⟨S, hS, haS⟩ := vertex_mem_some_facet hq_inj hball a
    have h2 : 1 < S.card := by have := hS.1; omega
    obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
      obtain ⟨x, hx, y', hy', hxy⟩ := Finset.one_lt_card.mp h2
      by_cases hxa : x = a
      · exact ⟨y', hy', fun heq => hxy (hxa.trans heq.symm)⟩
      · exact ⟨x, hx, hxa⟩
    have hcross : sphericalCross (q a).1 (q b).1 ≠ 0 :=
      sphericalCross_ne_zero_of_ne_of_pos_dot (fun heq => hba (hq_inj heq).symm)
        ((facetNormal_eq hS haS).symm ▸ facetHeight_pos hS)
        ((facetNormal_eq hS hb).symm ▸ facetHeight_pos hS)
    refine Set.mem_iUnion.mpr ⟨⟨(a, b), hcross⟩, ?_⟩
    change inner ℝ (sphericalCross (q a).1 (q b).1) z.1 = 0
    rw [hz, inner_neg_right, real_inner_comm, inner_sphericalCross_self_left, neg_zero]
  obtain ⟨u, h, tMax, htMax_pos, hh_pos, hu_le, hu_z, hz_K⟩ :=
    ray_exit_supporting_plane q hball y
  obtain ⟨w, hw_nn, hw_sum, hw_pt⟩ := exists_convex_weights_of_mem_convexHull q hz_K
  let supp : Finset (Fin n) := Finset.univ.filter (fun i => 0 < w i)
  let S : Finset (Fin n) := Finset.univ.filter (fun i => inner ℝ u.1 (q i).1 = h)
  have hsupp_sub : supp ⊆ S := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
    have hsum_eq : ∑ j : Fin n, w j * (h - inner ℝ u.1 (q j).1) = 0 := by
      have h1 : ∑ j : Fin n, w j * inner ℝ u.1 (q j).1 = h := by
        calc
          ∑ j : Fin n, w j * inner ℝ u.1 (q j).1
              = inner ℝ u.1 (∑ j : Fin n, w j • (q j).1) := by
                rw [inner_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [real_inner_smul_right]
          _ = inner ℝ u.1 (tMax • y.1) := by rw [hw_pt]
          _ = h := hu_z
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, h1, sub_self]
    have hterm_nn : ∀ j ∈ Finset.univ, 0 ≤ w j * (h - inner ℝ u.1 (q j).1) := fun j _ =>
      mul_nonneg (hw_nn j) (sub_nonneg.mpr (hu_le j))
    have hterm0 : w i * (h - inner ℝ u.1 (q i).1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_eq i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm0 with hw0 | hdiff0
    · linarith
    · linarith
  have hsupp_card3 : 3 ≤ supp.card := by
    by_contra hlt3
    have hle2 : supp.card ≤ 2 := by omega
    have hw_outside : ∀ i : Fin n, i ∉ supp → w i = 0 := by
      intro i hi
      have hle0 : w i ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      exact le_antisymm hle0 (hw_nn i)
    have hpt_supp : tMax • y.1 = ∑ i ∈ supp, w i • (q i).1 := by
      rw [← hw_pt, ← Finset.sum_subset (Finset.subset_univ supp)]
      intro i _ hi
      rw [hw_outside i hi, zero_smul]
    have hsum_supp : ∑ i ∈ supp, w i = 1 := by
      rw [← hw_sum, ← Finset.sum_subset (Finset.subset_univ supp)]
      intro i _ hi
      exact hw_outside i hi
    rcases Nat.lt_trichotomy supp.card 1 with h0 | h1 | hgt1
    · have hemp : supp = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp, Finset.sum_empty] at hsum_supp
      norm_num at hsum_supp
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      rw [ha_eq, Finset.sum_singleton] at hsum_supp hpt_supp
      rw [hsum_supp, one_smul] at hpt_supp
      have hnorm := congrArg norm hpt_supp
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htMax_pos, y.2, mul_one, (q a).2] at hnorm
      rw [hnorm, one_smul] at hpt_supp
      have hy_eq : y = q a := Subtype.ext hpt_supp
      exact hy_not_bad (hy_eq ▸ hq_mem_bad a)
    · have hcard2 : supp.card = 2 := by omega
      obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hcard2
      rw [hab_eq, Finset.sum_pair hab] at hpt_supp
      by_cases hcross : sphericalCross (q a).1 (q b).1 = 0
      · have hnorm_sq : (inner ℝ (q a).1 (q b).1) ^ 2 = 1 := by
          have h0 := norm_sq_sphericalCross (q a).1 (q b).1
          rw [hcross, norm_zero, zero_pow two_ne_zero, (q a).2, (q b).2] at h0
          linarith
        have hdot_abs : inner ℝ (q a).1 (q b).1 = 1 ∨ inner ℝ (q a).1 (q b).1 = -1 := by
          have := sq_eq_one_iff.mp hnorm_sq; exact this
        rcases hdot_abs with h1' | hm1
        · have hdiff0 : ‖(q a).1 - (q b).1‖ ^ 2 = 0 := by rw [sq_norm_sub_unit (q a) (q b), h1']; ring
          exact hab (hq_inj (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)))))
        · have hadd0 : ‖(q a).1 + (q b).1‖ ^ 2 = 0 := by rw [sq_norm_add_unit (q a) (q b), hm1]; ring
          have hneg : (q b).1 = -(q a).1 := by
            have := norm_eq_zero.mp (sq_eq_zero_iff.mp hadd0)
            exact eq_neg_of_add_eq_zero_right this
          rw [hneg, smul_neg] at hpt_supp
          have hsub_pt : w a • (q a).1 + -(w b • (q a).1) = (w a - w b) • (q a).1 := by
            rw [sub_smul, sub_eq_add_neg]
          rw [hsub_pt] at hpt_supp
          by_cases hc_pos : 0 ≤ w a - w b
          · have hy_eq : y.1 = (q a).1 := by
              have hsc : (1 / tMax * (w a - w b)) • (q a).1 = y.1 := by
                rw [mul_smul, ← hpt_supp, smul_smul]; field_simp [htMax_pos.ne']; rw [one_smul]
              have hnorm := congrArg norm hsc
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), (q a).2, y.2, mul_one]
                at hnorm
              rw [hnorm, one_smul] at hsc; exact hsc.symm
            exact hy_not_bad (Subtype.ext hy_eq ▸ hq_mem_bad a)
          · have hc_neg : 0 < w b - w a := by linarith
            have hy_eq : y.1 = -(q a).1 := by
              have hneg_smul : (-(w a - w b)) • (-(q a).1) = (w a - w b) • (q a).1 := by
                rw [neg_smul, smul_neg, neg_neg]
              have hsc : (1 / tMax * (w b - w a)) • (-(q a).1) = y.1 := by
                have h2 : (w b - w a) • (-(q a).1) = tMax • y.1 := by
                  rw [show w b - w a = -(w a - w b) by ring, hneg_smul, ← hpt_supp]
                rw [mul_smul, h2, smul_smul]; field_simp [htMax_pos.ne']; rw [one_smul]
              have hnorm := congrArg norm hsc
              have hnorm_neg : ‖-(q a).1‖ = 1 := by rw [norm_neg, (q a).2]
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hnorm_neg, y.2, mul_one]
                at hnorm
              rw [hnorm, one_smul] at hsc; exact hsc.symm
            exact hy_not_bad (hq_neg_mem_bad a y hy_eq)
      · have hdot0 : inner ℝ (sphericalCross (q a).1 (q b).1) y.1 = 0 := by
          have hscale : inner ℝ (sphericalCross (q a).1 (q b).1) (tMax • y.1) = 0 := by
            rw [hpt_supp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              inner_sphericalCross_self_left', inner_sphericalCross_self_right']
            ring
          rw [real_inner_smul_right] at hscale
          exact (mul_eq_zero.mp hscale).resolve_left htMax_pos.ne'
        exact hy_not_bad (Set.mem_iUnion.mpr ⟨⟨(a, b), hcross⟩, hdot0⟩)
  have hS_facet : IsFacet q S := by
    refine ⟨le_trans hsupp_card3 (Finset.card_le_card hsupp_sub), u, h, hh_pos, ?_, ?_⟩
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i hi
      refine lt_of_le_of_ne (hu_le i) ?_
      intro heq
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
  have hy_in_poly : ∀ e : Fin S.card,
      0 ≤ inner ℝ y.1 (sphericalCross (q (facetCycle hq_inj hS_facet e)).1
        (q (facetCycle hq_inj hS_facet (cycNext e))).1) := by
    intro e
    have hy_eq : y.1 = (1 / tMax) • ∑ i ∈ S, w i • (q i).1 := by
      have hw_out : ∀ i : Fin n, i ∉ S → w i = 0 := fun i hi =>
        le_antisymm (by by_contra hgt; push Not at hgt; exact hi (hsupp_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))) (hw_nn i)
      have hsum_S : ∑ i ∈ S, w i • (q i).1 = tMax • y.1 := by
        rw [← hw_pt]
        exact Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
          change w i • (q i).1 = 0
          rw [hw_out i hi, zero_smul])
      rw [hsum_S, smul_smul]; field_simp [htMax_pos.ne']; rw [one_smul]
    rw [hy_eq, real_inner_smul_left, sum_inner]
    refine mul_nonneg (one_div_nonneg.mpr htMax_pos.le) (Finset.sum_nonneg fun i hi => ?_)
    rw [real_inner_smul_left]
    refine mul_nonneg (hw_nn i) ?_
    obtain ⟨m, rfl⟩ := facetCycle_surj hq_inj hS_facet hi
    by_cases hm1 : m = e
    · rw [hm1]; exact (inner_sphericalCross_self_left _ _).ge
    · by_cases hm2 : m = cycNext e
      · rw [hm2]; exact (inner_sphericalCross_self_right _ _).ge
      · exact ((facetCycle_strictlyConvex hq_inj hS_facet).2 e m hm1 hm2).le
  obtain ⟨k, hk1, hk2, hcone⟩ :=
    in_strictlyConvexSphPoly_iff_fan_cone (facetCycle_strictlyConvex hq_inj hS_facet) y hy_in_poly
  let t : HullTriangle q := ⟨S, hS_facet, k.1, hk1, hk2⟩
  obtain ⟨l₀, l₁, l₂, hl0, hl1, hl2, hreq⟩ := hcone
  change y.1 = l₀ • (q (triV0 hq_inj t)).1 + l₁ • (q (triV1 hq_inj t)).1 +
      l₂ • (q (triV2 hq_inj t)).1 at hreq
  have hpos_tri := tri_isPositiveSphericalTriangle hq_inj t
  have hl0_pos : 0 < l₀ := by
    by_contra hle; push Not at hle
    have hl00 : l₀ = 0 := le_antisymm hle hl0
    rw [hl00, zero_smul, zero_add] at hreq
    have hne0 := hpos_tri.2.2.1
    have hdot0 : inner ℝ (sphericalCross (q (triV1 hq_inj t)).1 (q (triV2 hq_inj t)).1) y.1 = 0 := by
      rw [hreq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_sphericalCross_self_left', inner_sphericalCross_self_right']
      ring
    exact hy_not_bad (Set.mem_iUnion.mpr ⟨⟨(triV1 hq_inj t, triV2 hq_inj t), hne0⟩, hdot0⟩)
  have hl1_pos : 0 < l₁ := by
    by_contra hle; push Not at hle
    have hl10 : l₁ = 0 := le_antisymm hle hl1
    rw [hl10, zero_smul, add_zero] at hreq
    have hne0 := hpos_tri.2.2.2
    have hdot0 : inner ℝ (sphericalCross (q (triV2 hq_inj t)).1 (q (triV0 hq_inj t)).1) y.1 = 0 := by
      rw [hreq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_sphericalCross_self_right', inner_sphericalCross_self_left']
      ring
    exact hy_not_bad (Set.mem_iUnion.mpr ⟨⟨(triV2 hq_inj t, triV0 hq_inj t), hne0⟩, hdot0⟩)
  have hl2_pos : 0 < l₂ := by
    by_contra hle; push Not at hle
    have hl20 : l₂ = 0 := le_antisymm hle hl2
    rw [hl20, zero_smul, add_zero] at hreq
    have hne0 := hpos_tri.2.1
    have hdot0 : inner ℝ (sphericalCross (q (triV0 hq_inj t)).1 (q (triV1 hq_inj t)).1) y.1 = 0 := by
      rw [hreq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_sphericalCross_self_left', inner_sphericalCross_self_right']
      ring
    exact hy_not_bad (Set.mem_iUnion.mpr ⟨⟨(triV0 hq_inj t, triV1 hq_inj t), hne0⟩, hdot0⟩)
  refine Set.mem_iUnion.mpr ⟨t, (openVertexSphericalTriangle_eq_cone hpos_tri).mpr ?_⟩
  exact ⟨l₀, l₁, l₂, hl0_pos, hl1_pos, hl2_pos, hreq⟩


/-! ### Dart incidence, twin involution, and `no_multi_edge` on `HullDart q` -/

noncomputable def hullSrc {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : Fin n :=
  if d.side = 0 then triV0 hq_inj d.tri
  else if d.side = 1 then triV1 hq_inj d.tri
  else triV2 hq_inj d.tri

noncomputable def hullDst {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : Fin n :=
  if d.side = 0 then triV1 hq_inj d.tri
  else if d.side = 1 then triV2 hq_inj d.tri
  else triV0 hq_inj d.tri

noncomputable def hullThird {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : Fin n :=
  if d.side = 0 then triV2 hq_inj d.tri
  else if d.side = 1 then triV0 hq_inj d.tri
  else triV1 hq_inj d.tri

def nextTriFun {n : ℕ} {q : Fin n → UnitSphere} (d : HullDart q) : HullDart q :=
  ⟨d.tri, if d.side = 0 then 1 else if d.side = 1 then 2 else 0⟩

def prevTriFun {n : ℕ} {q : Fin n → UnitSphere} (d : HullDart q) : HullDart q :=
  ⟨d.tri, if d.side = 0 then 2 else if d.side = 1 then 0 else 1⟩

def nextTriPerm {n : ℕ} (q : Fin n → UnitSphere) : Equiv.Perm (HullDart q) where
  toFun := nextTriFun
  invFun := prevTriFun
  left_inv d := by
    rcases d with ⟨t, s⟩; fin_cases s <;> simp [nextTriFun, prevTriFun]
  right_inv d := by
    rcases d with ⟨t, s⟩; fin_cases s <;> simp [nextTriFun, prevTriFun]

lemma hullSrc_nextTri {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : hullSrc hq_inj (nextTriPerm q d) = hullDst hq_inj d := by
  rcases d with ⟨t, s⟩; fin_cases s <;> simp [nextTriPerm, nextTriFun, hullSrc, hullDst]

lemma hullDst_prevTri {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : hullDst hq_inj (prevTriFun d) = hullSrc hq_inj d := by
  rcases d with ⟨t, s⟩; fin_cases s <;> simp [prevTriFun, hullSrc, hullDst]

lemma hullSrc_prevTri {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : hullSrc hq_inj (prevTriFun d) = hullThird hq_inj d := by
  rcases d with ⟨t, s⟩; fin_cases s <;> simp [prevTriFun, hullSrc, hullThird]

lemma hullDst_nextTri {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : hullDst hq_inj (nextTriFun d) = hullThird hq_inj d := by
  rcases d with ⟨t, s⟩; fin_cases s <;> simp [nextTriFun, hullDst, hullThird]

lemma hullDart_tri_positive {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) :
    IsPositiveSphericalTriangle (q (hullSrc hq_inj d)) (q (hullDst hq_inj d))
      (q (hullThird hq_inj d)) := by
  have ht := tri_isPositiveSphericalTriangle hq_inj d.tri
  rcases d with ⟨t, s⟩
  fin_cases s
  · simpa [hullSrc, hullDst, hullThird] using ht
  · refine ⟨?_, ht.2.2.1, ht.2.2.2, ht.2.1⟩
    change 0 < inner ℝ (q (triV1 hq_inj t)).1
      (sphericalCross (q (triV2 hq_inj t)).1 (q (triV0 hq_inj t)).1)
    rw [← inner_sphericalCross_triple]; exact ht.1
  · refine ⟨?_, ht.2.2.2, ht.2.1, ht.2.2.1⟩
    change 0 < inner ℝ (q (triV2 hq_inj t)).1
      (sphericalCross (q (triV0 hq_inj t)).1 (q (triV1 hq_inj t)).1)
    rw [← inner_sphericalCross_triple']; exact ht.1

lemma hullDart_src_ne_dst {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) : hullSrc hq_inj d ≠ hullDst hq_inj d := by
  rcases d with ⟨t, s⟩
  have hd := triV_distinct hq_inj t
  fin_cases s <;> simp [hullSrc, hullDst, hd.1, hd.2.1, hd.2.2]

lemma mem_triOpen_iff_dart {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (d : HullDart q) (r : UnitSphere) :
    r ∈ triOpenSet hq_inj d.tri ↔
      0 < inner ℝ r.1 (sphericalCross (q (hullSrc hq_inj d)).1 (q (hullDst hq_inj d)).1) ∧
      0 < inner ℝ r.1 (sphericalCross (q (hullDst hq_inj d)).1 (q (hullThird hq_inj d)).1) ∧
      0 < inner ℝ r.1 (sphericalCross (q (hullThird hq_inj d)).1 (q (hullSrc hq_inj d)).1) := by
  dsimp [triOpenSet]
  rw [mem_openVertexSphericalTriangle_iff]
  rcases d with ⟨t, s⟩
  fin_cases s <;> simp [hullSrc, hullDst, hullThird] <;> tauto

lemma hullDart_inj_of_src_dst {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {d₁ d₂ : HullDart q} (hsrc : hullSrc hq_inj d₁ = hullSrc hq_inj d₂)
    (hdst : hullDst hq_inj d₁ = hullDst hq_inj d₂) : d₁ = d₂ := by
  let a := hullSrc hq_inj d₁
  let b := hullDst hq_inj d₁
  let c₁ := hullThird hq_inj d₁
  let c₂ := hullThird hq_inj d₂
  have hp1 := hullDart_tri_positive hq_inj d₁
  have hp2 := hullDart_tri_positive hq_inj d₂
  have hdet1 : 0 < inner ℝ (q c₁).1 (sphericalCross (q a).1 (q b).1) := by
    rw [← inner_sphericalCross_triple']; exact hp1.1
  have hdet2 : 0 < inner ℝ (q c₂).1 (sphericalCross (q a).1 (q b).1) := by
    change 0 < inner ℝ (q (hullThird hq_inj d₂)).1
      (sphericalCross (q (hullSrc hq_inj d₁)).1 (q (hullDst hq_inj d₁)).1)
    rw [hsrc, hdst, ← inner_sphericalCross_triple']
    exact hp2.1
  have hab_ne : sphericalCross (q a).1 (q b).1 ≠ 0 := hp1.2.1
  let nvec := sphericalCross (q a).1 (q b).1
  have hn_sq : 0 < ‖nvec‖ ^ 2 := pow_pos (norm_pos_iff.mpr hab_ne) 2
  have hdet1_bc : 0 < inner ℝ (q a).1 (sphericalCross (q b).1 (q c₁).1) := hp1.1
  have hdet1_ca : 0 < inner ℝ (q b).1 (sphericalCross (q c₁).1 (q a).1) := by
    rw [← inner_sphericalCross_triple]; exact hp1.1
  have hdet2_bc : 0 < inner ℝ (q a).1 (sphericalCross (q b).1 (q c₂).1) := by
    change 0 < inner ℝ (q (hullSrc hq_inj d₁)).1
      (sphericalCross (q (hullDst hq_inj d₁)).1 (q (hullThird hq_inj d₂)).1)
    rw [hsrc, hdst]; exact hp2.1
  have hdet2_ca : 0 < inner ℝ (q b).1 (sphericalCross (q c₂).1 (q a).1) := by
    change 0 < inner ℝ (q (hullDst hq_inj d₁)).1
      (sphericalCross (q (hullThird hq_inj d₂)).1 (q (hullSrc hq_inj d₁)).1)
    rw [hsrc, hdst, ← inner_sphericalCross_triple]; exact hp2.1
  let B := max
    (max (‖nvec‖ * ‖sphericalCross (q b).1 (q c₁).1‖ / inner ℝ (q a).1 (sphericalCross (q b).1 (q c₁).1))
         (‖nvec‖ * ‖sphericalCross (q c₁).1 (q a).1‖ / inner ℝ (q b).1 (sphericalCross (q c₁).1 (q a).1)))
    (max (‖nvec‖ * ‖sphericalCross (q b).1 (q c₂).1‖ / inner ℝ (q a).1 (sphericalCross (q b).1 (q c₂).1))
         (‖nvec‖ * ‖sphericalCross (q c₂).1 (q a).1‖ / inner ℝ (q b).1 (sphericalCross (q c₂).1 (q a).1)))
  have hB_nonneg : 0 ≤ B := by
    have : 0 ≤ ‖nvec‖ * ‖sphericalCross (q b).1 (q c₁).1‖ / inner ℝ (q a).1 (sphericalCross (q b).1 (q c₁).1) := by
      positivity
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  set s : ℝ := 1 / (2 * (B + 1))
  have hs_pos : 0 < s := by positivity
  have hs_mul_lt : ∀ {m d : ℝ}, 0 < d → ‖nvec‖ * m / d ≤ B → s * (‖nvec‖ * m) < d := by
    intro m d hd hle
    have h1 : ‖nvec‖ * m ≤ B * d := (div_le_iff₀ hd).mp hle
    have hsB : s * B < 1 := by
      dsimp [s]
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      linarith
    calc
      s * (‖nvec‖ * m) ≤ s * (B * d) := mul_le_mul_of_nonneg_left h1 hs_pos.le
      _ = (s * B) * d := by ring
      _ < 1 * d := mul_lt_mul_of_pos_right hsB hd
      _ = d := one_mul d
  let v : Danzer17.E3 := (q a).1 + (q b).1 + s • nvec
  have hv_n : inner ℝ v nvec = s * ‖nvec‖ ^ 2 := by
    dsimp [v, nvec]
    rw [inner_add_left, inner_add_left, real_inner_smul_left,
      inner_sphericalCross_self_left, inner_sphericalCross_self_right,
      real_inner_self_eq_norm_sq]
    ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, inner_zero_left] at hv_n
    linarith [mul_pos hs_pos hn_sq]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let r : UnitSphere := ⟨(1 / ‖v‖) • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hv_norm_pos)]; field_simp⟩
  have hr_open : ∀ {x y : Fin n} (h0 : 0 < inner ℝ (q a).1 (sphericalCross (q b).1 (q y).1))
      (h1 : 0 < inner ℝ (q b).1 (sphericalCross (q y).1 (q a).1)),
      ‖nvec‖ * ‖sphericalCross (q b).1 (q y).1‖ / inner ℝ (q a).1 (sphericalCross (q b).1 (q y).1) ≤ B →
      ‖nvec‖ * ‖sphericalCross (q y).1 (q a).1‖ / inner ℝ (q b).1 (sphericalCross (q y).1 (q a).1) ≤ B →
      x = b →
      0 < inner ℝ r.1 (sphericalCross (q a).1 (q b).1) ∧
      0 < inner ℝ r.1 (sphericalCross (q b).1 (q y).1) ∧
      0 < inner ℝ r.1 (sphericalCross (q y).1 (q a).1) := by
    intro x y h0 h1 hb1 hb2 _
    have hs1 := hs_mul_lt h0 hb1
    have hs2 := hs_mul_lt h1 hb2
    have hdot_ab : 0 < inner ℝ v (sphericalCross (q a).1 (q b).1) := by
      change 0 < inner ℝ v nvec; rw [hv_n]; exact mul_pos hs_pos hn_sq
    have hdot_by : 0 < inner ℝ v (sphericalCross (q b).1 (q y).1) := by
      dsimp [v]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, inner_sphericalCross_self_left,
        add_zero]
      have hbd : |inner ℝ nvec (sphericalCross (q b).1 (q y).1)| ≤
          ‖nvec‖ * ‖sphericalCross (q b).1 (q y).1‖ := abs_real_inner_le_norm _ _
      have hneg := neg_le_abs (inner ℝ nvec (sphericalCross (q b).1 (q y).1))
      have hge : -(‖nvec‖ * ‖sphericalCross (q b).1 (q y).1‖) ≤
          inner ℝ nvec (sphericalCross (q b).1 (q y).1) := by linarith
      nlinarith
    have hdot_ya : 0 < inner ℝ v (sphericalCross (q y).1 (q a).1) := by
      dsimp [v]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, inner_sphericalCross_self_right,
        zero_add]
      have hbd : |inner ℝ nvec (sphericalCross (q y).1 (q a).1)| ≤
          ‖nvec‖ * ‖sphericalCross (q y).1 (q a).1‖ := abs_real_inner_le_norm _ _
      have hge : -(‖nvec‖ * ‖sphericalCross (q y).1 (q a).1‖) ≤
          inner ℝ nvec (sphericalCross (q y).1 (q a).1) := by linarith [neg_le_abs (inner ℝ nvec (sphericalCross (q y).1 (q a).1))]
      nlinarith
    refine ⟨?_, ?_, ?_⟩ <;>
    · change 0 < inner ℝ ((1 / ‖v‖) • v) _
      rw [real_inner_smul_left]
      exact mul_pos (one_div_pos.mpr hv_norm_pos) (by assumption)
  have hr1 : r ∈ triOpenSet hq_inj d₁.tri := by
    rw [mem_triOpen_iff_dart]
    exact hr_open hdet1_bc hdet1_ca
      (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _)) rfl
  have hr2 : r ∈ triOpenSet hq_inj d₂.tri := by
    rw [mem_triOpen_iff_dart, ← hsrc, ← hdst]
    exact hr_open hdet2_bc hdet2_ca
      (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _)) rfl
  have htri_eq : d₁.tri = d₂.tri := by
    by_contra hne
    exact (Set.disjoint_left.mp (pairwise_disjoint_openTriangles hq_inj hne)) hr1 hr2
  have hsides : d₁.side = d₂.side := by
    have hdist := triV_distinct hq_inj d₂.tri
    rcases d₁ with ⟨t₁, s₁⟩
    rcases d₂ with ⟨t₂, s₂⟩
    dsimp only at htri_eq hsrc
    subst htri_eq
    fin_cases s₁ <;> fin_cases s₂ <;> simp [hullSrc] at hsrc ⊢
    all_goals first
      | exact absurd hsrc hdist.1
      | exact absurd hsrc hdist.2.2.symm
      | exact absurd hsrc hdist.1.symm
      | exact absurd hsrc hdist.2.1
      | exact absurd hsrc hdist.2.2
      | exact absurd hsrc hdist.2.1.symm
  exact HullDart.ext htri_eq hsides

private lemma facet_boundary_dart_of_edge {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q) {S : Finset (Fin n)} (hS : IsFacet q S)
    (k : Fin S.card) :
    ∃ d : HullDart q, d.tri.facet = S ∧
      hullSrc hq_inj d = facetCycle hq_inj hS k ∧
      hullDst hq_inj d = facetCycle hq_inj hS (cycNext k) := by
  have h3 : 3 ≤ S.card := hS.1
  by_cases hk0 : k.1 = 0
  · refine ⟨⟨⟨S, hS, 1, le_rfl, by omega⟩, 0⟩, rfl, ?_, ?_⟩
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk_eq]; rfl
    · have hk_eq : cycNext k = ⟨1, by omega⟩ := by
        ext; simp [cycNext, hk0, Nat.mod_eq_of_lt (by omega : 1 < S.card)]
      rw [hk_eq]; rfl
  · by_cases hklast : k.1 + 1 < S.card
    · refine ⟨⟨⟨S, hS, k.1, by omega, hklast⟩, 1⟩, rfl, ?_, ?_⟩
      · rfl
      · have hk_eq : cycNext k = ⟨k.1 + 1, hklast⟩ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt hklast]
        rw [hk_eq]; rfl
    · have hk_val : k.1 = S.card - 1 := by omega
      refine ⟨⟨⟨S, hS, S.card - 2, by omega, by omega⟩, 2⟩, rfl, ?_, ?_⟩
      · have h_eq : (⟨S.card - 2 + 1, by omega⟩ : Fin S.card) = k := Fin.ext (by simp; omega)
        simp [hullSrc, triV2, h_eq]
      · have h_eq : cycNext k = ⟨0, by omega⟩ := by
          ext; simp [cycNext, hk_val, Nat.sub_add_cancel (by omega : 1 ≤ S.card)]
        rw [h_eq]; rfl

/-- Public wrapper around `facet_boundary_dart_of_edge`: every directed boundary edge of a
convex-hull facet is realized by a dart of `HullDart q`. -/
lemma exists_facet_boundary_dart {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q) {S : Finset (Fin n)} (hS : IsFacet q S)
    (k : Fin S.card) :
    ∃ d : HullDart q, d.tri.facet = S ∧
      hullSrc hq_inj d = facetCycle hq_inj hS k ∧
      hullDst hq_inj d = facetCycle hq_inj hS (cycNext k) :=
  facet_boundary_dart_of_edge hq_inj hS k

private lemma facetCycle_cycNext_ne {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    {S : Finset (Fin n)} (hS : IsFacet q S) (k : Fin S.card) :
    facetCycle hq_inj hS (cycNext k) ≠ facetCycle hq_inj hS k := by
  intro heq
  have h3 : 3 ≤ S.card := hS.1
  have hk_eq := congrArg Fin.val (facetCycle_inj hq_inj hS heq)
  dsimp [cycNext] at hk_eq
  by_cases hlt : k.1 + 1 < S.card
  · rw [Nat.mod_eq_of_lt hlt] at hk_eq; omega
  · have : k.1 + 1 = S.card := by omega
    rw [this, Nat.mod_self] at hk_eq; omega

lemma exists_unique_twin_hullDart {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    (d : HullDart q) :
    ∃! d' : HullDart q, hullSrc hq_inj d' = hullDst hq_inj d ∧
      hullDst hq_inj d' = hullSrc hq_inj d := by
  suffices h : ∃ d' : HullDart q, hullSrc hq_inj d' = hullDst hq_inj d ∧
      hullDst hq_inj d' = hullSrc hq_inj d by
    obtain ⟨d', hd1, hd2⟩ := h
    exact ⟨d', ⟨hd1, hd2⟩, fun d'' ⟨h1, h2⟩ =>
      hullDart_inj_of_src_dst hq_inj (h1.trans hd1.symm) (h2.trans hd2.symm)⟩
  rcases d with ⟨⟨S, hS, k, hk1, hk2⟩, s⟩
  have h3 : 3 ≤ S.card := hS.1
  fin_cases s
  · by_cases hk_eq1 : k = 1
    · obtain ⟨S₁, ⟨hS1, -, ha1, hb1, hside1⟩, -⟩ :=
        exists_unique_adjacent_facet hq_inj hball hS ⟨0, by omega⟩
      obtain ⟨j, hj1, hj2⟩ := (facet_boundary_edge_char hq_inj hS1 hb1 ha1
        (facetCycle_cycNext_ne hq_inj hS ⟨0, by omega⟩)).mpr (fun c hc h1 h2 => hside1 c hc h2 h1)
      obtain ⟨d', -, hd'1, hd'2⟩ := facet_boundary_dart_of_edge hq_inj hS1 j
      refine ⟨d', hd'1.trans hj1 |>.trans ?_, hd'2.trans hj2 |>.trans ?_⟩
      · have hnxt : (⟨k, by omega⟩ : Fin S.card) = cycNext ⟨0, by omega⟩ := by
          ext; simp [cycNext, hk_eq1, Nat.mod_eq_of_lt (by omega : 1 < S.card)]
        rw [← hnxt]; rfl
      · rfl
    · refine ⟨⟨⟨S, hS, k - 1, by omega, by omega⟩, 2⟩, ?_, ?_⟩
      · simp [hullSrc, hullDst, triV2, triV1]
        congr 1; ext; simp; omega
      · rfl
  · obtain ⟨S₁, ⟨hS1, -, ha1, hb1, hside1⟩, -⟩ :=
      exists_unique_adjacent_facet hq_inj hball hS ⟨k, by omega⟩
    obtain ⟨j, hj1, hj2⟩ := (facet_boundary_edge_char hq_inj hS1 hb1 ha1
      (facetCycle_cycNext_ne hq_inj hS ⟨k, by omega⟩)).mpr (fun c hc h1 h2 => hside1 c hc h2 h1)
    obtain ⟨d', -, hd'1, hd'2⟩ := facet_boundary_dart_of_edge hq_inj hS1 j
    refine ⟨d', hd'1.trans hj1 |>.trans ?_, hd'2.trans hj2 |>.trans ?_⟩
    · have hnxt : (⟨k + 1, hk2⟩ : Fin S.card) = cycNext ⟨k, by omega⟩ := by
        ext; simp [cycNext, Nat.mod_eq_of_lt hk2]
      rw [← hnxt]; rfl
    · rfl
  · by_cases hk_last : k + 2 < S.card
    · refine ⟨⟨⟨S, hS, k + 1, by omega, hk_last⟩, 0⟩, rfl, ?_⟩
      simp [hullDst, hullSrc, triV1, triV2]
    · have hkl : k + 2 = S.card := by omega
      obtain ⟨S₁, ⟨hS1, -, ha1, hb1, hside1⟩, -⟩ :=
        exists_unique_adjacent_facet hq_inj hball hS ⟨k + 1, hk2⟩
      obtain ⟨j, hj1, hj2⟩ := (facet_boundary_edge_char hq_inj hS1 hb1 ha1
        (facetCycle_cycNext_ne hq_inj hS ⟨k + 1, hk2⟩)).mpr (fun c hc h1 h2 => hside1 c hc h2 h1)
      obtain ⟨d', -, hd'1, hd'2⟩ := facet_boundary_dart_of_edge hq_inj hS1 j
      refine ⟨d', hd'1.trans hj1 |>.trans ?_, hd'2.trans hj2 |>.trans ?_⟩
      · have hnxt : (⟨0, by omega⟩ : Fin S.card) = cycNext ⟨k + 1, hk2⟩ := by
          ext; simp [cycNext, hkl]
        rw [← hnxt]; rfl
      · rfl

noncomputable def hullInvFun {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    (d : HullDart q) : HullDart q :=
  Classical.choose (exists_unique_twin_hullDart hq_inj hball d)

lemma hullInvFun_spec {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (d : HullDart q) :
    hullSrc hq_inj (hullInvFun hq_inj hball d) = hullDst hq_inj d ∧
    hullDst hq_inj (hullInvFun hq_inj hball d) = hullSrc hq_inj d :=
  (Classical.choose_spec (exists_unique_twin_hullDart hq_inj hball d)).1

lemma hullInvFun_invol {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (d : HullDart q) :
    hullInvFun hq_inj hball (hullInvFun hq_inj hball d) = d := by
  have hspec := hullInvFun_spec hq_inj hball d
  have huniq := (Classical.choose_spec (exists_unique_twin_hullDart hq_inj hball
    (hullInvFun hq_inj hball d))).2
  exact (huniq d ⟨hspec.2.symm, hspec.1.symm⟩).symm

noncomputable def hullInvPerm {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) : Equiv.Perm (HullDart q) where
  toFun := hullInvFun hq_inj hball
  invFun := hullInvFun hq_inj hball
  left_inv := hullInvFun_invol hq_inj hball
  right_inv := hullInvFun_invol hq_inj hball

noncomputable def hullRotPerm {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) : Equiv.Perm (HullDart q) :=
  hullInvPerm hq_inj hball * (nextTriPerm q).symm

lemma hullRotPerm_apply {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (d : HullDart q) :
    hullRotPerm hq_inj hball d = hullInvPerm hq_inj hball (prevTriFun d) := rfl

lemma hullSrc_rot {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (d : HullDart q) :
    hullSrc hq_inj (hullRotPerm hq_inj hball d) = hullSrc hq_inj d := by
  rw [hullRotPerm_apply]
  exact (hullInvFun_spec hq_inj hball (prevTriFun d)).1.trans (hullDst_prevTri hq_inj d)

lemma hullDst_rot {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (d : HullDart q) :
    hullDst hq_inj (hullRotPerm hq_inj hball d) = hullThird hq_inj d := by
  rw [hullRotPerm_apply]
  exact (hullInvFun_spec hq_inj hball (prevTriFun d)).2.trans (hullSrc_prevTri hq_inj d)

lemma hullFacePerm_eq_nextTri {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (d : HullDart q) :
    ((hullRotPerm hq_inj hball).symm * hullInvPerm hq_inj hball) d = nextTriPerm q d := by
  simp only [hullRotPerm, Equiv.Perm.mul_apply]
  change (nextTriPerm q) ((hullInvPerm hq_inj hball).symm (hullInvPerm hq_inj hball d)) = _
  rw [Equiv.symm_apply_apply]

lemma hullSrc_surj {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    Function.Surjective (hullSrc hq_inj) := by
  intro v
  obtain ⟨S, hS, hvS⟩ := vertex_mem_some_facet hq_inj hball v
  obtain ⟨k, hk⟩ := facetCycle_surj hq_inj hS hvS
  obtain ⟨d, -, hd_src, -⟩ := facet_boundary_dart_of_edge hq_inj hS k
  exact ⟨d, hd_src.trans hk⟩

/-! ### Section 4b-2 (First Lemma): Modular Angle-Sum on Permutation Orbits -/

/-- On any finite orbit `C` of a permutation `σ : Equiv.Perm D`, if `α d > 0` matches the
forward angular step `φ (σ d) - φ d` modulo `2π` for every `d ∈ C`, then the sum `∑ d ∈ C, α d`
is a positive integer multiple of `2π`. -/
lemma perm_orbit_pos_angle_sum_eq_mul_two_pi {D : Type*} (σ : Equiv.Perm D) (d₀ : D)
    {C : Finset D} (hC : ∀ d : D, d ∈ C ↔ σ.SameCycle d₀ d)
    (φ α : D → ℝ)
    (hα_pos : ∀ d ∈ C, 0 < α d)
    (hstep : ∀ d ∈ C, ∃ m : ℤ, α d = φ (σ d) - φ d + (m : ℝ) * (2 * Real.pi)) :
    ∃ k : ℕ, 1 ≤ k ∧ (∑ d ∈ C, α d) = (k : ℝ) * (2 * Real.pi) := by
  classical
  have hC_ne : C.Nonempty := ⟨d₀, (hC d₀).mpr (Equiv.Perm.SameCycle.refl σ d₀)⟩
  have hC_inv : ∀ d ∈ C, σ d ∈ C := fun d hd =>
    (hC (σ d)).mpr (((hC d).mp hd).trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl))
  let m : D → ℤ := fun d => if hd : d ∈ C then Classical.choose (hstep d hd) else 0
  have hm : ∀ d ∈ C, α d = φ (σ d) - φ d + (m d : ℝ) * (2 * Real.pi) := by
    intro d hd
    have hmeq : m d = Classical.choose (hstep d hd) := by
      dsimp only [m]
      simp [hd]
    rw [hmeq]
    exact Classical.choose_spec (hstep d hd)
  have himg_sub : C.image σ ⊆ C := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    exact hC_inv d hd
  have himg : C.image σ = C :=
    Finset.eq_of_subset_of_card_le himg_sub (Finset.card_image_of_injective C σ.injective).ge
  have hsum_rot : (∑ d ∈ C, φ (σ d)) = ∑ d ∈ C, φ d := by
    calc
      (∑ d ∈ C, φ (σ d)) = ∑ y ∈ C.image σ, φ y :=
        (Finset.sum_image σ.injective.injOn).symm
      _ = ∑ d ∈ C, φ d := by rw [himg]
  let M : ℤ := ∑ d ∈ C, m d
  have hsum_M : (∑ d ∈ C, α d) = (M : ℝ) * (2 * Real.pi) := by
    calc
      (∑ d ∈ C, α d)
          = ∑ d ∈ C, (φ (σ d) - φ d + (m d : ℝ) * (2 * Real.pi)) :=
              Finset.sum_congr rfl fun d hd => hm d hd
      _ = (∑ d ∈ C, (φ (σ d) - φ d)) + ∑ d ∈ C, (m d : ℝ) * (2 * Real.pi) :=
              Finset.sum_add_distrib
      _ = (∑ d ∈ C, φ (σ d)) - (∑ d ∈ C, φ d) + (∑ d ∈ C, (m d : ℝ)) * (2 * Real.pi) := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = (∑ d ∈ C, (m d : ℝ)) * (2 * Real.pi) := by
              rw [hsum_rot, sub_self, zero_add]
      _ = (M : ℝ) * (2 * Real.pi) := by
              dsimp only [M]
              push_cast
              rfl
  have hsum_pos : 0 < ∑ d ∈ C, α d := Finset.sum_pos hα_pos hC_ne
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by
    rw [hsum_M] at hsum_pos
    exact pos_of_mul_pos_left hsum_pos (by positivity)
  have hM_pos : (0 : ℤ) < M := by exact_mod_cast hM_real_pos
  refine ⟨M.toNat, by omega, ?_⟩
  rw [hsum_M, ← Int.cast_natCast, Int.toNat_of_nonneg hM_pos.le]

/-- Positive-direction open arc of angular length `α` starting at `φ` on the circle unwrapped to
`[0, 2π)`. Boundary-crossing arcs (`φ + α > 2π`) wrap around `2π ≡ 0` as
`(φ, 2π) ∪ [0, φ + α - 2π)`, correctly including `0`. -/
noncomputable def openCircleArc (φ α : ℝ) : Set ℝ :=
  if φ + α ≤ 2 * Real.pi then
    Set.Ioo φ (φ + α)
  else
    Set.Ioo φ (2 * Real.pi) ∪ Set.Ico 0 (φ + α - 2 * Real.pi)

/-- For finitely many pairwise disjoint positive-direction open arcs on the circle unwrapped to
`[0, 2π)` (including arcs that wrap across `2π ≡ 0`), the sum of their angular lengths is at most
`2π`. -/
lemma sum_disjoint_openCircleArc_le_two_pi {ι : Type*} (S : Finset ι)
    (φ α : ι → ℝ)
    (hφ : ∀ i ∈ S, φ i ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hα_nonneg : ∀ i ∈ S, 0 ≤ α i)
    (hα_le : ∀ i ∈ S, α i ≤ 2 * Real.pi)
    (hdisj : (S : Set ι).PairwiseDisjoint (fun i => openCircleArc (φ i) (α i))) :
    (∑ i ∈ S, α i) ≤ 2 * Real.pi := by
  have hmeas : ∀ i ∈ S, MeasurableSet (openCircleArc (φ i) (α i)) := by
    intro i _
    dsimp only [openCircleArc]
    split_ifs
    · exact measurableSet_Ioo
    · exact measurableSet_Ioo.union measurableSet_Ico
  have hsub : (⋃ i ∈ S, openCircleArc (φ i) (α i)) ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    refine Set.iUnion₂_subset fun i hi => ?_
    have hφi := hφ i hi
    have hαle := hα_le i hi
    dsimp only [openCircleArc]
    split_ifs with hwrap
    · intro x hx
      exact ⟨le_trans hφi.1 hx.1.le, lt_of_lt_of_le hx.2 hwrap⟩
    · intro x hx
      rcases hx with hx1 | hx2
      · exact ⟨le_trans hφi.1 hx1.1.le, hx1.2⟩
      · exact ⟨hx2.1, by linarith [hx2.2, hφi.2, hαle]⟩
  have hvol : ∀ i ∈ S, volume (openCircleArc (φ i) (α i)) = ENNReal.ofReal (α i) := by
    intro i hi
    have hφi := hφ i hi
    have hαle := hα_le i hi
    dsimp only [openCircleArc]
    split_ifs with hwrap
    · rw [Real.volume_Ioo]
      congr 1
      ring
    · have hdisj_pieces : Disjoint (Set.Ioo (φ i) (2 * Real.pi))
          (Set.Ico (0 : ℝ) (φ i + α i - 2 * Real.pi)) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        linarith [hx1.1, hx2.2, hαle]
      rw [measure_union hdisj_pieces measurableSet_Ico, Real.volume_Ioo, Real.volume_Ico,
        ← ENNReal.ofReal_add (by linarith [hφi.2]) (by linarith [not_le.mp hwrap])]
      congr 1
      ring
  have hle_enn : ENNReal.ofReal (∑ i ∈ S, α i) ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc
      ENNReal.ofReal (∑ i ∈ S, α i)
          = ∑ i ∈ S, ENNReal.ofReal (α i) := ENNReal.ofReal_sum_of_nonneg hα_nonneg
      _ = ∑ i ∈ S, volume (openCircleArc (φ i) (α i)) :=
          Finset.sum_congr rfl fun i hi => (hvol i hi).symm
      _ = volume (⋃ i ∈ S, openCircleArc (φ i) (α i)) :=
          (measure_biUnion_finset hdisj hmeas).symm
      _ ≤ volume (Set.Ico (0 : ℝ) (2 * Real.pi)) := measure_mono hsub
      _ = ENNReal.ofReal (2 * Real.pi) := by
          rw [Real.volume_Ico, sub_zero]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn

/-- Combining `perm_orbit_pos_angle_sum_eq_mul_two_pi` and `sum_disjoint_openCircleArc_le_two_pi`:
on any finite nonempty `σ`-invariant set `S : Finset D`, if positive forward angular steps `α`
agree with `φ (σ d) - φ d` modulo `2π` and the open circle arcs `openCircleArc (φ d) (α d)`
are pairwise disjoint, then `σ` acts as a single cycle on `S` and `∑ d ∈ S, α d = 2 * Real.pi`. -/
theorem perm_single_orbit_and_angle_sum_eq_two_pi {D : Type*} (σ : Equiv.Perm D)
    {S : Finset D} (hS_ne : S.Nonempty) (hS_inv : ∀ d ∈ S, σ d ∈ S)
    (φ α : D → ℝ)
    (hφ : ∀ d ∈ S, φ d ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hα_pos : ∀ d ∈ S, 0 < α d)
    (hα_le : ∀ d ∈ S, α d ≤ 2 * Real.pi)
    (hstep : ∀ d ∈ S, ∃ m : ℤ, α d = φ (σ d) - φ d + (m : ℝ) * (2 * Real.pi))
    (hdisj : (S : Set D).PairwiseDisjoint (fun d => openCircleArc (φ d) (α d))) :
    (∀ d₁ ∈ S, ∀ d₂ ∈ S, σ.SameCycle d₁ d₂) ∧ (∑ d ∈ S, α d) = 2 * Real.pi := by
  classical
  obtain ⟨d₀, hd₀⟩ := hS_ne
  have himg_sub : S.image σ ⊆ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
    exact hS_inv d hd
  have himg : S.image σ = S :=
    Finset.eq_of_subset_of_card_le himg_sub (Finset.card_image_of_injective S σ.injective).ge
  have hS_inv_symm : ∀ d ∈ S, σ⁻¹ d ∈ S := by
    intro d hd
    have hd' : d ∈ S.image σ := himg.symm ▸ hd
    rcases Finset.mem_image.mp hd' with ⟨x, hx, hxe⟩
    rw [Equiv.Perm.inv_def, ← hxe, Equiv.symm_apply_apply]
    exact hx
  have hS_pow : ∀ (n : ℕ) (d : D), d ∈ S → (σ ^ n) d ∈ S := by
    intro n
    induction n with
    | zero => intro d hd; simpa using hd
    | succ n ih =>
        intro d hd
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hS_inv _ (ih d hd)
  have hS_pow_inv : ∀ (n : ℕ) (d : D), d ∈ S → (σ⁻¹ ^ n) d ∈ S := by
    intro n
    induction n with
    | zero => intro d hd; simpa using hd
    | succ n ih =>
        intro d hd
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hS_inv_symm _ (ih d hd)
  have hS_zpow : ∀ (z : ℤ) (d : D), d ∈ S → (σ ^ z) d ∈ S := by
    intro z d hd
    rcases z with n | n
    · simpa using hS_pow n d hd
    · rw [zpow_negSucc, ← inv_pow]
      exact hS_pow_inv (n + 1) d hd
  let C : Finset D := S.filter (fun d => σ.SameCycle d₀ d)
  have hC_sub : C ⊆ S := Finset.filter_subset _ S
  have hC_iff : ∀ d : D, d ∈ C ↔ σ.SameCycle d₀ d := by
    intro d
    simp only [C, Finset.mem_filter]
    refine ⟨fun h => h.2, fun hsc => ⟨?_, hsc⟩⟩
    rcases hsc with ⟨z, rfl⟩
    exact hS_zpow z d₀ hd₀
  obtain ⟨k, hk1, hsum_C⟩ := perm_orbit_pos_angle_sum_eq_mul_two_pi σ d₀ hC_iff φ α
    (fun d hd => hα_pos d (hC_sub hd))
    (fun d hd => hstep d (hC_sub hd))
  have htwo_pi_le_C : 2 * Real.pi ≤ ∑ d ∈ C, α d := by
    rw [hsum_C]
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith [Real.pi_pos]
  have hsum_S_le : (∑ d ∈ S, α d) ≤ 2 * Real.pi :=
    sum_disjoint_openCircleArc_le_two_pi S φ α hφ
      (fun d hd => (hα_pos d hd).le) hα_le hdisj
  have hsplit : (∑ d ∈ S \ C, α d) + (∑ d ∈ C, α d) = ∑ d ∈ S, α d :=
    Finset.sum_sdiff hC_sub
  have hsdiff_nonneg : 0 ≤ ∑ d ∈ S \ C, α d :=
    Finset.sum_nonneg fun d hd => (hα_pos d (Finset.sdiff_subset hd)).le
  have hsum_S_eq : (∑ d ∈ S, α d) = 2 * Real.pi := by linarith
  have hsdiff_zero : (∑ d ∈ S \ C, α d) = 0 := by linarith
  have hS_sub_C : S ⊆ C := by
    intro d hd
    by_contra hd_not
    have hne : (S \ C).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hd, hd_not⟩⟩
    have hpos : 0 < ∑ x ∈ S \ C, α x :=
      Finset.sum_pos (fun x hx => hα_pos x (Finset.sdiff_subset hx)) hne
    linarith
  refine ⟨fun d₁ hd₁ d₂ hd₂ => ?_, hsum_S_eq⟩
  exact ((hC_iff d₁).mp (hS_sub_C hd₁)).symm.trans ((hC_iff d₂).mp (hS_sub_C hd₂))

/-- For a positively oriented spherical triangle `IsPositiveSphericalTriangle a b c` and a
right-handed tangent frame `(e₁, e₂)` at `a` (as given by `exists_rightHanded_tangent_frame a`),
if `φ_b, φ_c` are polar angles of the unit tangent directions toward `b, c` (as given by
`exists_polarAngle_of_sq_add_sq_eq_one`), then `α = sphericalInteriorAngle a b c` satisfies
`0 < α < π` and `∃ m : ℤ, α = φ_c - φ_b + (m : ℝ) * (2 * Real.pi)`. -/
lemma positiveSphericalTriangle_interiorAngle_step {a b c : UnitSphere}
    (ht : IsPositiveSphericalTriangle a b c)
    {e₁ e₂ : Danzer17.E3}
    (hcross_e12 : sphericalCross e₁ e₂ = a.1)
    (hproj : ∀ y z : Danzer17.E3,
      inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
        inner ℝ y z - inner ℝ a.1 y * inner ℝ a.1 z)
    {φ_b φ_c : ℝ}
    (hφb_cos : Real.cos φ_b = inner ℝ b.1 e₁ / ‖sphericalTangent a b‖)
    (hφb_sin : Real.sin φ_b = inner ℝ b.1 e₂ / ‖sphericalTangent a b‖)
    (hφc_cos : Real.cos φ_c = inner ℝ c.1 e₁ / ‖sphericalTangent a c‖)
    (hφc_sin : Real.sin φ_c = inner ℝ c.1 e₂ / ‖sphericalTangent a c‖) :
    0 < sphericalInteriorAngle a b c ∧ sphericalInteriorAngle a b c < Real.pi ∧
      ∃ m : ℤ, sphericalInteriorAngle a b c = φ_c - φ_b + (m : ℝ) * (2 * Real.pi) := by
  let α : ℝ := sphericalInteriorAngle a b c
  have htb_sq : ‖sphericalTangent a b‖ ^ 2 = ‖sphericalCross a.1 b.1‖ ^ 2 := by
    rw [norm_sq_sphericalTangent, norm_sq_sphericalCross, a.2, b.2]
    ring
  have htb_pos : 0 < ‖sphericalTangent a b‖ := by
    have hsq : 0 < ‖sphericalTangent a b‖ ^ 2 := by
      rw [htb_sq]
      exact pow_pos (norm_pos_iff.mpr ht.2.1) 2
    nlinarith [norm_nonneg (sphericalTangent a b)]
  have htc_sq : ‖sphericalTangent a c‖ ^ 2 = ‖sphericalCross c.1 a.1‖ ^ 2 := by
    rw [norm_sq_sphericalTangent, norm_sq_sphericalCross, c.2, a.2, real_inner_comm a.1 c.1]
    ring
  have htc_pos : 0 < ‖sphericalTangent a c‖ := by
    have hsq : 0 < ‖sphericalTangent a c‖ ^ 2 := by
      rw [htc_sq]
      exact pow_pos (norm_pos_iff.mpr ht.2.2.2) 2
    nlinarith [norm_nonneg (sphericalTangent a c)]
  have hcos : Real.cos (φ_c - φ_b) = Real.cos α := by
    rw [Real.cos_sub, hφc_cos, hφb_cos, hφc_sin, hφb_sin]
    have hnum :
        inner ℝ c.1 e₁ / ‖sphericalTangent a c‖ * (inner ℝ b.1 e₁ / ‖sphericalTangent a b‖) +
          inner ℝ c.1 e₂ / ‖sphericalTangent a c‖ * (inner ℝ b.1 e₂ / ‖sphericalTangent a b‖) =
        (inner ℝ b.1 e₁ * inner ℝ c.1 e₁ + inner ℝ b.1 e₂ * inner ℝ c.1 e₂) /
          (‖sphericalTangent a b‖ * ‖sphericalTangent a c‖) := by
      ring
    rw [hnum, hproj b.1 c.1, ← inner_sphericalTangent_eq a b c]
    dsimp only [α]
    unfold sphericalInteriorAngle
    rw [InnerProductGeometry.cos_angle]
  have hsin_eq :
      Real.sin (φ_c - φ_b) =
        inner ℝ a.1 (sphericalCross b.1 c.1) /
          (‖sphericalTangent a b‖ * ‖sphericalTangent a c‖) := by
    rw [Real.sin_sub, hφc_sin, hφb_cos, hφc_cos, hφb_sin]
    have hnum :
        inner ℝ c.1 e₂ / ‖sphericalTangent a c‖ * (inner ℝ b.1 e₁ / ‖sphericalTangent a b‖) -
          inner ℝ c.1 e₁ / ‖sphericalTangent a c‖ * (inner ℝ b.1 e₂ / ‖sphericalTangent a b‖) =
        (inner ℝ b.1 e₁ * inner ℝ c.1 e₂ - inner ℝ b.1 e₂ * inner ℝ c.1 e₁) /
          (‖sphericalTangent a b‖ * ‖sphericalTangent a c‖) := by
      ring
    rw [hnum, ← inner_sphericalCross_E3 b.1 c.1 e₁ e₂, hcross_e12, real_inner_comm]
  have hsin_pos : 0 < Real.sin (φ_c - φ_b) := by
    rw [hsin_eq]
    exact div_pos ht.1 (mul_pos htb_pos htc_pos)
  have hα_nonneg : 0 ≤ α := InnerProductGeometry.angle_nonneg _ _
  have hα_le_pi : α ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nonneg ?_
    intro h0
    have hc1 : Real.cos (φ_c - φ_b) = 1 := by
      rw [hcos, ← h0, Real.cos_zero]
    have hsq := Real.sin_sq_add_cos_sq (φ_c - φ_b)
    rw [hc1] at hsq
    nlinarith [hsin_pos]
  have hα_lt_pi : α < Real.pi := by
    refine lt_of_le_of_ne hα_le_pi ?_
    intro hpi
    have hcm1 : Real.cos (φ_c - φ_b) = -1 := by
      rw [hcos, hpi, Real.cos_pi]
    have hsq := Real.sin_sq_add_cos_sq (φ_c - φ_b)
    rw [hcm1] at hsq
    nlinarith [hsin_pos]
  have hsin_α_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  have hsin : Real.sin (φ_c - φ_b) = Real.sin α := by
    have h1 := Real.sin_sq_add_cos_sq (φ_c - φ_b)
    have h2 := Real.sin_sq_add_cos_sq α
    rw [hcos] at h1
    have hprod : (Real.sin (φ_c - φ_b) - Real.sin α) * (Real.sin (φ_c - φ_b) + Real.sin α) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hprod with hsub | hadd
    · linarith
    · linarith
  have hcos_diff : Real.cos (α - (φ_c - φ_b)) = 1 := by
    rw [Real.cos_sub, ← hcos, ← hsin, ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff (α - (φ_c - φ_b))).mp hcos_diff
  exact ⟨hα_pos, hα_lt_pi, m, by linarith⟩

/-- For a positively oriented spherical triangle `IsPositiveSphericalTriangle a b c`, a
right-handed orthonormal tangent frame `(e₁, e₂)` at `a`, and any angle
`θ ∈ openCircleArc φ_b (sphericalInteriorAngle a b c)`, there exists a uniform threshold `ε₀ > 0`
such that for every `0 < ε < ε₀`, `normalizeUnitSphere (a.1 + ε • (cos θ • e₁ + sin θ • e₂))`
lies strictly inside `openVertexSphericalTriangle a b c ht`. -/
lemma openCircleArc_nudge_mem_openVertexSphericalTriangle {a b c : UnitSphere}
    (ht : IsPositiveSphericalTriangle a b c)
    {e₁ e₂ : Danzer17.E3}
    (he1_norm : ‖e₁‖ = 1) (he2_norm : ‖e₂‖ = 1)
    (ha_e1 : inner ℝ a.1 e₁ = 0) (ha_e2 : inner ℝ a.1 e₂ = 0) (he1_e2 : inner ℝ e₁ e₂ = 0)
    (hcross_e12 : sphericalCross e₁ e₂ = a.1)
    (hproj : ∀ y z : Danzer17.E3,
      inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
        inner ℝ y z - inner ℝ a.1 y * inner ℝ a.1 z)
    {φ_b θ : ℝ}
    (hφb_mem : φ_b ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hφb_cos : Real.cos φ_b = inner ℝ b.1 e₁ / ‖sphericalTangent a b‖)
    (hφb_sin : Real.sin φ_b = inner ℝ b.1 e₂ / ‖sphericalTangent a b‖)
    (hθ : θ ∈ openCircleArc φ_b (sphericalInteriorAngle a b c)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ h : a.1 + ε • (Real.cos θ • e₁ + Real.sin θ • e₂) ≠ 0,
        normalizeUnitSphere (a.1 + ε • (Real.cos θ • e₁ + Real.sin θ • e₂)) h ∈
          openVertexSphericalTriangle a b c ht := by
  let α : ℝ := sphericalInteriorAngle a b c
  let w : Danzer17.E3 := Real.cos θ • e₁ + Real.sin θ • e₂
  have htb_sq : ‖sphericalTangent a b‖ ^ 2 = ‖sphericalCross a.1 b.1‖ ^ 2 := by
    rw [norm_sq_sphericalTangent, norm_sq_sphericalCross, a.2, b.2]
    ring
  have htb_pos : 0 < ‖sphericalTangent a b‖ := by
    have hsq : 0 < ‖sphericalTangent a b‖ ^ 2 := by
      rw [htb_sq]
      exact pow_pos (norm_pos_iff.mpr ht.2.1) 2
    by_contra hle
    push Not at hle
    have h0 : ‖sphericalTangent a b‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow (by decide)] at hsq
    exact lt_irrefl 0 hsq
  have htc_sq : ‖sphericalTangent a c‖ ^ 2 = ‖sphericalCross c.1 a.1‖ ^ 2 := by
    rw [norm_sq_sphericalTangent, norm_sq_sphericalCross, c.2, a.2, real_inner_comm a.1 c.1]
    ring
  have htc_pos : 0 < ‖sphericalTangent a c‖ := by
    have hsq : 0 < ‖sphericalTangent a c‖ ^ 2 := by
      rw [htc_sq]
      exact pow_pos (norm_pos_iff.mpr ht.2.2.2) 2
    by_contra hle
    push Not at hle
    have h0 : ‖sphericalTangent a c‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, zero_pow (by decide)] at hsq
    exact lt_irrefl 0 hsq
  have htc_unit :
      (inner ℝ c.1 e₁ / ‖sphericalTangent a c‖) ^ 2 +
        (inner ℝ c.1 e₂ / ‖sphericalTangent a c‖) ^ 2 = 1 := by
    have hcc := hproj c.1 c.1
    have hc_norm : inner ℝ c.1 c.1 = 1 := by
      rw [real_inner_self_eq_norm_sq, c.2]; norm_num
    have hnum : inner ℝ c.1 e₁ ^ 2 + inner ℝ c.1 e₂ ^ 2 = ‖sphericalTangent a c‖ ^ 2 := by
      rw [norm_sq_sphericalTangent]
      linarith only [hcc, hc_norm]
    have hne : ‖sphericalTangent a c‖ ^ 2 ≠ 0 := (pow_pos htc_pos 2).ne'
    rw [div_pow, div_pow, ← add_div, hnum, div_self hne]
  obtain ⟨φ_c, -, hφc_cos, hφc_sin⟩ := exists_polarAngle_of_sq_add_sq_eq_one htc_unit
  obtain ⟨hα_pos, hα_lt_pi, m, hm⟩ :=
    positiveSphericalTriangle_interiorAngle_step ht hcross_e12 hproj
      hφb_cos hφb_sin hφc_cos hφc_sin
  change 0 < α at hα_pos
  change α < Real.pi at hα_lt_pi
  change α = φ_c - φ_b + (m : ℝ) * (2 * Real.pi) at hm
  have ht_step : ∃ t : ℝ, 0 < t ∧ t < α ∧ ∃ j : ℤ, θ - φ_b = t + (j : ℝ) * (2 * Real.pi) := by
    change θ ∈ openCircleArc φ_b α at hθ
    dsimp only [openCircleArc] at hθ
    split_ifs at hθ with hwrap
    · refine ⟨θ - φ_b, by linarith only [hθ.1], by linarith only [hθ.2], 0, by simp⟩
    · rcases hθ with h1 | h2
      · refine ⟨θ - φ_b, by linarith only [h1.1], by linarith only [h1.2, not_le.mp hwrap],
          0, by simp⟩
      · refine ⟨θ - φ_b + 2 * Real.pi, by linarith only [h2.1, hφb_mem.2],
          by linarith only [h2.2], -1, by push_cast; ring⟩
  obtain ⟨t, ht_pos, ht_lt, j, hj⟩ := ht_step
  have hsin_tb : 0 < Real.sin (θ - φ_b) := by
    rw [hj, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi ht_pos (ht_lt.trans hα_lt_pi)
  have hct_eq : φ_c - θ = (α - t) + ((-m - j : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith only [hm, hj]
  have hsin_ct : 0 < Real.sin (φ_c - θ) := by
    rw [hct_eq, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith only [ht_lt]) (by linarith only [ht_pos, hα_lt_pi])
  have he1_sq : inner ℝ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm]; norm_num
  have he2_sq : inner ℝ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, he2_norm]; norm_num
  have he2_e1 : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he1_e2]
  have hw_e1 : inner ℝ w e₁ = Real.cos θ := by
    dsimp only [w]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he1_sq, he2_e1]
    ring
  have hw_e2 : inner ℝ w e₂ = Real.sin θ := by
    dsimp only [w]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he1_e2, he2_sq]
    ring
  have ha_w : inner ℝ a.1 w = 0 := by
    dsimp only [w]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha_e1, ha_e2]
    ring
  have hw_sq : inner ℝ w w = 1 := by
    change inner ℝ w (Real.cos θ • e₁ + Real.sin θ • e₂) = 1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hw_e1, hw_e2,
      ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq]
  have hav_ne : ∀ ε : ℝ, a.1 + ε • w ≠ 0 := by
    intro ε h0
    have hsq : inner ℝ (a.1 + ε • w) (a.1 + ε • w) = 1 + ε ^ 2 := by
      have ha_sq : inner ℝ a.1 a.1 = 1 := by rw [real_inner_self_eq_norm_sq, a.2]; norm_num
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [ha_sq, hw_sq, real_inner_comm a.1 w, ha_w]
      ring
    have hpos : 0 < 1 + ε ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg ε)
    rw [h0, inner_zero_left] at hsq
    exact hpos.ne' hsq.symm
  have hb_e1 : inner ℝ b.1 e₁ = ‖sphericalTangent a b‖ * Real.cos φ_b := by
    rw [hφb_cos, mul_div_cancel₀ _ htb_pos.ne']
  have hb_e2 : inner ℝ b.1 e₂ = ‖sphericalTangent a b‖ * Real.sin φ_b := by
    rw [hφb_sin, mul_div_cancel₀ _ htb_pos.ne']
  have hc_e1 : inner ℝ c.1 e₁ = ‖sphericalTangent a c‖ * Real.cos φ_c := by
    rw [hφc_cos, mul_div_cancel₀ _ htc_pos.ne']
  have hc_e2 : inner ℝ c.1 e₂ = ‖sphericalTangent a c‖ * Real.sin φ_c := by
    rw [hφc_sin, mul_div_cancel₀ _ htc_pos.ne']
  have hw_ab_eq : inner ℝ w (sphericalCross a.1 b.1) =
      ‖sphericalTangent a b‖ * Real.sin (θ - φ_b) := by
    calc
      inner ℝ w (sphericalCross a.1 b.1)
          = inner ℝ a.1 (sphericalCross b.1 w) := (inner_sphericalCross_triple' a.1 b.1 w).symm
      _ = inner ℝ (sphericalCross b.1 w) (sphericalCross e₁ e₂) := by
          rw [← hcross_e12, real_inner_comm]
      _ = inner ℝ b.1 e₁ * inner ℝ w e₂ - inner ℝ b.1 e₂ * inner ℝ w e₁ :=
          inner_sphericalCross_E3 b.1 w e₁ e₂
      _ = ‖sphericalTangent a b‖ * Real.sin (θ - φ_b) := by
          rw [hb_e1, hb_e2, hw_e1, hw_e2, Real.sin_sub]
          ring
  have hw_ab : 0 < inner ℝ w (sphericalCross a.1 b.1) := by
    rw [hw_ab_eq]
    exact mul_pos htb_pos hsin_tb
  have hw_ca_eq : inner ℝ w (sphericalCross c.1 a.1) =
      ‖sphericalTangent a c‖ * Real.sin (φ_c - θ) := by
    calc
      inner ℝ w (sphericalCross c.1 a.1)
          = inner ℝ a.1 (sphericalCross w c.1) := (inner_sphericalCross_triple a.1 w c.1).symm
      _ = inner ℝ (sphericalCross w c.1) (sphericalCross e₁ e₂) := by
          rw [← hcross_e12, real_inner_comm]
      _ = inner ℝ w e₁ * inner ℝ c.1 e₂ - inner ℝ w e₂ * inner ℝ c.1 e₁ :=
          inner_sphericalCross_E3 w c.1 e₁ e₂
      _ = ‖sphericalTangent a c‖ * Real.sin (φ_c - θ) := by
          rw [hc_e1, hc_e2, hw_e1, hw_e2, Real.sin_sub]
          ring
  have hw_ca : 0 < inner ℝ w (sphericalCross c.1 a.1) := by
    rw [hw_ca_eq]
    exact mul_pos htc_pos hsin_ct
  let D : ℝ := inner ℝ a.1 (sphericalCross b.1 c.1)
  let M : ℝ := |inner ℝ w (sphericalCross b.1 c.1)| + 1
  have hD_pos : 0 < D := ht.1
  have hM_pos : 0 < M := by positivity
  refine ⟨D / M, div_pos hD_pos hM_pos, fun ε hε_pos hε_lt => ?_⟩
  refine ⟨hav_ne ε, ?_⟩
  rw [mem_openVertexSphericalTriangle_iff ht]
  have hnorm_inv_pos : 0 < ‖a.1 + ε • w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hav_ne ε))
  have hscale : ∀ u : Danzer17.E3, 0 < inner ℝ (a.1 + ε • w) u →
      0 < inner ℝ (normalizeUnitSphere (a.1 + ε • w) (hav_ne ε)).1 u := by
    intro u hu
    change 0 < inner ℝ (‖a.1 + ε • w‖⁻¹ • (a.1 + ε • w)) u
    rw [real_inner_smul_left]
    exact mul_pos hnorm_inv_pos hu
  refine ⟨hscale _ ?_, hscale _ ?_, hscale _ ?_⟩
  · rw [inner_add_left, real_inner_smul_left, inner_sphericalCross_self_left, zero_add]
    exact mul_pos hε_pos hw_ab
  · rw [inner_add_left, real_inner_smul_left]
    have hεM : ε * M < D := (lt_div_iff₀ hM_pos).mp hε_lt
    have habs : -(ε * |inner ℝ w (sphericalCross b.1 c.1)|) ≤
        ε * inner ℝ w (sphericalCross b.1 c.1) := by
      simpa [mul_neg] using mul_le_mul_of_nonneg_left
        (neg_abs_le (inner ℝ w (sphericalCross b.1 c.1))) hε_pos.le
    have hlt_M : |inner ℝ w (sphericalCross b.1 c.1)| < M := lt_add_one _
    have hεabs : ε * |inner ℝ w (sphericalCross b.1 c.1)| < D :=
      lt_trans (mul_lt_mul_of_pos_left hlt_M hε_pos) hεM
    change ε * |inner ℝ w (sphericalCross b.1 c.1)| < inner ℝ a.1 (sphericalCross b.1 c.1) at hεabs
    linarith only [habs, hεabs]
  · rw [inner_add_left, real_inner_smul_left, inner_sphericalCross_self_right, zero_add]
    exact mul_pos hε_pos hw_ca

/-- For any finite set `S` of hull darts sharing the same source vertex `v`, the positive-direction
open angular arcs `openCircleArc (φ d) (α d)` around `q v` in a common right-handed tangent frame
`(e₁, e₂)` are pairwise disjoint. -/
lemma hullDart_openCircleArc_pairwiseDisjoint {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q) (v : Fin n) {S : Finset (HullDart q)}
    (hS_src : ∀ d ∈ S, hullSrc hq_inj d = v)
    {e₁ e₂ : Danzer17.E3}
    (he1_norm : ‖e₁‖ = 1) (he2_norm : ‖e₂‖ = 1)
    (hv_e1 : inner ℝ (q v).1 e₁ = 0) (hv_e2 : inner ℝ (q v).1 e₂ = 0)
    (he1_e2 : inner ℝ e₁ e₂ = 0)
    (hcross_e12 : sphericalCross e₁ e₂ = (q v).1)
    (hproj : ∀ y z : Danzer17.E3,
      inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
        inner ℝ y z - inner ℝ (q v).1 y * inner ℝ (q v).1 z)
    {φ : HullDart q → ℝ}
    (hφ_mem : ∀ d ∈ S, φ d ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hφ_cos : ∀ d ∈ S,
      Real.cos (φ d) =
        inner ℝ (q (hullDst hq_inj d)).1 e₁ / ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖)
    (hφ_sin : ∀ d ∈ S,
      Real.sin (φ d) =
        inner ℝ (q (hullDst hq_inj d)).1 e₂ / ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖) :
    (S : Set (HullDart q)).PairwiseDisjoint
      (fun d => openCircleArc (φ d)
        (sphericalInteriorAngle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d)))) := by
  intro d₁ hd₁ d₂ hd₂ hne
  rw [Finset.mem_coe] at hd₁ hd₂
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro θ hθ₁ hθ₂
  have hsrc1 : hullSrc hq_inj d₁ = v := hS_src d₁ hd₁
  have hsrc2 : hullSrc hq_inj d₂ = v := hS_src d₂ hd₂
  have ht1 : IsPositiveSphericalTriangle (q v) (q (hullDst hq_inj d₁)) (q (hullThird hq_inj d₁)) := by
    rw [← hsrc1]
    exact hullDart_tri_positive hq_inj d₁
  have ht2 : IsPositiveSphericalTriangle (q v) (q (hullDst hq_inj d₂)) (q (hullThird hq_inj d₂)) := by
    rw [← hsrc2]
    exact hullDart_tri_positive hq_inj d₂
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    openCircleArc_nudge_mem_openVertexSphericalTriangle ht1
      he1_norm he2_norm hv_e1 hv_e2 he1_e2 hcross_e12 hproj
      (hφ_mem d₁ hd₁) (hφ_cos d₁ hd₁) (hφ_sin d₁ hd₁) hθ₁
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
    openCircleArc_nudge_mem_openVertexSphericalTriangle ht2
      he1_norm he2_norm hv_e1 hv_e2 he1_e2 hcross_e12 hproj
      (hφ_mem d₂ hd₂) (hφ_cos d₂ hd₂) (hφ_sin d₂ hd₂) hθ₂
  let ε : ℝ := min ε₁ ε₂ / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact half_pos (lt_min hε₁_pos hε₂_pos)
  have hε_lt1 : ε < ε₁ := by
    dsimp only [ε]
    have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁_pos hε₂_pos
    have hmin_le : min ε₁ ε₂ ≤ ε₁ := min_le_left ε₁ ε₂
    linarith only [hmin_pos, hmin_le]
  have hε_lt2 : ε < ε₂ := by
    dsimp only [ε]
    have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁_pos hε₂_pos
    have hmin_le : min ε₁ ε₂ ≤ ε₂ := min_le_right ε₁ ε₂
    linarith only [hmin_pos, hmin_le]
  obtain ⟨h1, hr1_open⟩ := hε₁ ε hε_pos hε_lt1
  obtain ⟨_, hr2_open⟩ := hε₂ ε hε_pos hε_lt2
  let r : UnitSphere := normalizeUnitSphere ((q v).1 + ε • (Real.cos θ • e₁ + Real.sin θ • e₂)) h1
  have hr1 : r ∈ triOpenSet hq_inj d₁.tri := by
    rw [mem_triOpen_iff_dart, hsrc1]
    exact (mem_openVertexSphericalTriangle_iff ht1).mp hr1_open
  have hr2 : r ∈ triOpenSet hq_inj d₂.tri := by
    rw [mem_triOpen_iff_dart, hsrc2]
    exact (mem_openVertexSphericalTriangle_iff ht2).mp hr2_open
  have htri_eq : d₁.tri = d₂.tri := by
    by_contra htri_ne
    exact (Set.disjoint_left.mp (pairwise_disjoint_openTriangles hq_inj htri_ne)) hr1 hr2
  have hsrc_eq : hullSrc hq_inj d₁ = hullSrc hq_inj d₂ := hsrc1.trans hsrc2.symm
  have hsides : d₁.side = d₂.side := by
    have hdist := triV_distinct hq_inj d₂.tri
    rcases d₁ with ⟨t₁, s₁⟩
    rcases d₂ with ⟨t₂, s₂⟩
    dsimp only at htri_eq hsrc_eq
    subst htri_eq
    fin_cases s₁ <;> fin_cases s₂ <;> simp [hullSrc] at hsrc_eq ⊢
    all_goals first
      | exact absurd hsrc_eq hdist.1
      | exact absurd hsrc_eq hdist.2.2.symm
      | exact absurd hsrc_eq hdist.1.symm
      | exact absurd hsrc_eq hdist.2.1
      | exact absurd hsrc_eq hdist.2.2
      | exact absurd hsrc_eq hdist.2.1.symm
  exact hne (HullDart.ext htri_eq hsides)

/-- For any non-degenerate spherical direction `sphericalCross a.1 b.1 ≠ 0` and an orthonormal
tangent frame `(e₁, e₂)` at `a` satisfying the projection identity `hproj`, there exists a polar
angle `φ ∈ [0, 2π)` whose cosine and sine match the unit tangent coordinates
`inner ℝ b.1 eᵢ / ‖sphericalTangent a b‖` used by `hullDart_openCircleArc_pairwiseDisjoint`. -/
lemma exists_tangent_polarAngle {a b : UnitSphere}
    (hab : sphericalCross a.1 b.1 ≠ 0)
    {e₁ e₂ : Danzer17.E3}
    (hproj : ∀ y z : Danzer17.E3,
      inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
        inner ℝ y z - inner ℝ a.1 y * inner ℝ a.1 z) :
    ∃ φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      Real.cos φ = inner ℝ b.1 e₁ / ‖sphericalTangent a b‖ ∧
      Real.sin φ = inner ℝ b.1 e₂ / ‖sphericalTangent a b‖ := by
  have hsq : ‖sphericalTangent a b‖ ^ 2 = ‖sphericalCross a.1 b.1‖ ^ 2 := by
    rw [norm_sq_sphericalTangent, norm_sq_sphericalCross, a.2, b.2]
    ring
  have hne : ‖sphericalTangent a b‖ ^ 2 ≠ 0 := by
    rw [hsq]
    exact (pow_pos (norm_pos_iff.mpr hab) 2).ne'
  have hbb := hproj b.1 b.1
  have hb_norm : inner ℝ b.1 b.1 = 1 := by
    rw [real_inner_self_eq_norm_sq, b.2]
    norm_num
  have hnum : inner ℝ b.1 e₁ ^ 2 + inner ℝ b.1 e₂ ^ 2 = ‖sphericalTangent a b‖ ^ 2 := by
    rw [norm_sq_sphericalTangent]
    calc
      inner ℝ b.1 e₁ ^ 2 + inner ℝ b.1 e₂ ^ 2
          = inner ℝ b.1 e₁ * inner ℝ b.1 e₁ + inner ℝ b.1 e₂ * inner ℝ b.1 e₂ := by ring
      _ = inner ℝ b.1 b.1 - inner ℝ a.1 b.1 * inner ℝ a.1 b.1 := hbb
      _ = 1 - inner ℝ a.1 b.1 ^ 2 := by rw [hb_norm]; ring
  have hunit :
      (inner ℝ b.1 e₁ / ‖sphericalTangent a b‖) ^ 2 +
        (inner ℝ b.1 e₂ / ‖sphericalTangent a b‖) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hnum, div_self hne]
  exact exists_polarAngle_of_sq_add_sq_eq_one hunit

private lemma hullTriMap_rot_orbit_and_angle_sum {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (v : Fin n) :
    let S : Finset (HullDart q) :=
      Finset.univ.filter (fun d : HullDart q => hullSrc hq_inj d = v)
    (∀ d₁ ∈ S, ∀ d₂ ∈ S, (hullRotPerm hq_inj hball).SameCycle d₁ d₂) ∧
    (∑ d ∈ S,
      sphericalInteriorAngle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d))) =
      2 * Real.pi := by
  intro S
  have hS_src : ∀ d ∈ S, hullSrc hq_inj d = v := fun d hd => (Finset.mem_filter.mp hd).2
  have hS_ne : S.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hullSrc_surj hq_inj hball v
    exact ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀⟩⟩
  have hS_inv : ∀ d ∈ S, hullRotPerm hq_inj hball d ∈ S := fun d hd =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hullSrc_rot hq_inj hball d).trans (hS_src d hd)⟩
  obtain ⟨e₁, e₂, he1_norm, he2_norm, hv_e1, hv_e2, he1_e2, hcross_e12, -, hproj⟩ :=
    exists_rightHanded_tangent_frame (q v)
  have htri : ∀ d ∈ S,
      IsPositiveSphericalTriangle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d)) := by
    intro d hd
    rw [← hS_src d hd]
    exact hullDart_tri_positive hq_inj d
  have hφ_ex : ∀ d ∈ S,
      ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        Real.cos θ =
          inner ℝ (q (hullDst hq_inj d)).1 e₁ / ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖ ∧
        Real.sin θ =
          inner ℝ (q (hullDst hq_inj d)).1 e₂ / ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖ :=
    fun d hd => exists_tangent_polarAngle (htri d hd).2.1 hproj
  let φ : HullDart q → ℝ := fun d => if hd : d ∈ S then Classical.choose (hφ_ex d hd) else 0
  have hφ_mem : ∀ d ∈ S, φ d ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun d hd => by
    simp only [φ, hd, ↓reduceDIte]
    exact (Classical.choose_spec (hφ_ex d hd)).1
  have hφ_cos : ∀ d ∈ S,
      Real.cos (φ d) =
        inner ℝ (q (hullDst hq_inj d)).1 e₁ / ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖ :=
    fun d hd => by
      simp only [φ, hd, ↓reduceDIte]
      exact (Classical.choose_spec (hφ_ex d hd)).2.1
  have hφ_sin : ∀ d ∈ S,
      Real.sin (φ d) =
        inner ℝ (q (hullDst hq_inj d)).1 e₂ / ‖sphericalTangent (q v) (q (hullDst hq_inj d))‖ :=
    fun d hd => by
      simp only [φ, hd, ↓reduceDIte]
      exact (Classical.choose_spec (hφ_ex d hd)).2.2
  let α : HullDart q → ℝ := fun d =>
    sphericalInteriorAngle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d))
  have hstep_all : ∀ d ∈ S,
      0 < α d ∧ α d < Real.pi ∧
        ∃ m : ℤ, α d = φ (hullRotPerm hq_inj hball d) - φ d + (m : ℝ) * (2 * Real.pi) := by
    intro d hd
    have hd' : hullRotPerm hq_inj hball d ∈ S := hS_inv d hd
    have hφc_cos :
        Real.cos (φ (hullRotPerm hq_inj hball d)) =
          inner ℝ (q (hullThird hq_inj d)).1 e₁ /
            ‖sphericalTangent (q v) (q (hullThird hq_inj d))‖ := by
      simpa only [hullDst_rot hq_inj hball d] using hφ_cos (hullRotPerm hq_inj hball d) hd'
    have hφc_sin :
        Real.sin (φ (hullRotPerm hq_inj hball d)) =
          inner ℝ (q (hullThird hq_inj d)).1 e₂ /
            ‖sphericalTangent (q v) (q (hullThird hq_inj d))‖ := by
      simpa only [hullDst_rot hq_inj hball d] using hφ_sin (hullRotPerm hq_inj hball d) hd'
    exact positiveSphericalTriangle_interiorAngle_step (htri d hd) hcross_e12 hproj
      (hφ_cos d hd) (hφ_sin d hd) hφc_cos hφc_sin
  have hdisj :
      (S : Set (HullDart q)).PairwiseDisjoint (fun d => openCircleArc (φ d) (α d)) :=
    hullDart_openCircleArc_pairwiseDisjoint hq_inj v hS_src
      he1_norm he2_norm hv_e1 hv_e2 he1_e2 hcross_e12 hproj hφ_mem hφ_cos hφ_sin
  exact perm_single_orbit_and_angle_sum_eq_two_pi (hullRotPerm hq_inj hball)
    hS_ne hS_inv φ α hφ_mem
    (fun d hd => (hstep_all d hd).1)
    (fun d hd => by linarith [(hstep_all d hd).2.1, Real.pi_pos])
    (fun d hd => (hstep_all d hd).2.2)
    hdisj

lemma hullTriMap_rot_transitive {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    ∀ d₁ d₂ : HullDart q, hullSrc hq_inj d₁ = hullSrc hq_inj d₂ →
      (hullRotPerm hq_inj hball).SameCycle d₁ d₂ := by
  intro d₁ d₂ hsrc
  have hmain := (hullTriMap_rot_orbit_and_angle_sum hq_inj hball (hullSrc hq_inj d₁)).1
  exact hmain d₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    d₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc.symm⟩)

lemma hullTriMap_vertex_angle_sum_eq_two_pi {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) (v : Fin n) :
    (∑ d ∈ Finset.univ.filter (fun d : HullDart q => hullSrc hq_inj d = v),
      sphericalInteriorAngle (q v) (q (hullDst hq_inj d)) (q (hullThird hq_inj d))) =
      2 * Real.pi :=
  (hullTriMap_rot_orbit_and_angle_sum hq_inj hball v).2

/-- The combinatorial map of the canonical fan triangulation of the convex hull of `q`. -/
noncomputable def hullTriMap {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    CombMap (Fin n) (HullDart q) where
  src := hullSrc hq_inj
  rot := hullRotPerm hq_inj hball
  inv := hullInvPerm hq_inj hball
  inv_inv := Equiv.ext fun d => hullInvFun_invol hq_inj hball d
  inv_ne := by
    intro d h
    have hsrc : hullSrc hq_inj (hullInvPerm hq_inj hball d) = hullSrc hq_inj d :=
      congrArg (hullSrc hq_inj) h
    have hdst : hullSrc hq_inj (hullInvPerm hq_inj hball d) = hullDst hq_inj d :=
      (hullInvFun_spec hq_inj hball d).1
    exact hullDart_src_ne_dst hq_inj d (hsrc.symm.trans hdst)
  src_rot := hullSrc_rot hq_inj hball
  rot_transitive := hullTriMap_rot_transitive hq_inj hball
  src_surj := hullSrc_surj hq_inj hball
  no_self_loop := by
    intro d h
    have hdst : hullSrc hq_inj (hullInvPerm hq_inj hball d) = hullDst hq_inj d :=
      (hullInvFun_spec hq_inj hball d).1
    exact hullDart_src_ne_dst hq_inj d (h.symm.trans hdst)
  no_multi_edge := by
    intro d₁ d₂ h1 h2
    have hdst1 : hullSrc hq_inj (hullInvPerm hq_inj hball d₁) = hullDst hq_inj d₁ :=
      (hullInvFun_spec hq_inj hball d₁).1
    have hdst2 : hullSrc hq_inj (hullInvPerm hq_inj hball d₂) = hullDst hq_inj d₂ :=
      (hullInvFun_spec hq_inj hball d₂).1
    exact hullDart_inj_of_src_dst hq_inj h1 (hdst1.symm.trans (h2.trans hdst2))

/-- The face count of `hullTriMap` equals the number of fan triangles `HullTriangle q`. -/
lemma hullTriMap_faceCount_eq {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (hullTriMap hq_inj hball).faceCount = Fintype.card (HullTriangle q) := by
  have hface : (hullTriMap hq_inj hball).facePerm = nextTriPerm q :=
    Equiv.ext (hullFacePerm_eq_nextTri hq_inj hball)
  have hpow_tri : ∀ (k : ℕ) (d : HullDart q), ((nextTriPerm q ^ k) d).tri = d.tri := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
        intro d
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih d
  have hpow_inv_tri : ∀ (k : ℕ) (d : HullDart q), (((nextTriPerm q)⁻¹ ^ k) d).tri = d.tri := by
    intro k
    induction k with
    | zero => intro d; rfl
    | succ k ih =>
        intro d
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih d
  have hzpow_tri : ∀ (z : ℤ) (d : HullDart q), ((nextTriPerm q ^ z) d).tri = d.tri := by
    intro z d
    rcases z with k | k
    · simpa using hpow_tri k d
    · rw [zpow_negSucc, ← inv_pow]
      exact hpow_inv_tri (k + 1) d
  have hsame_of_tri : ∀ {d₁ d₂ : HullDart q}, d₁.tri = d₂.tri →
      (nextTriPerm q).SameCycle d₁ d₂ := by
    intro d₁ d₂ htri
    rcases d₁ with ⟨t₁, s₁⟩
    rcases d₂ with ⟨t₂, s₂⟩
    dsimp only at htri
    subst htri
    fin_cases s₁ <;> fin_cases s₂
    · exact ⟨0, rfl⟩
    · exact ⟨1, by rw [zpow_one]; simp [nextTriPerm, nextTriFun]⟩
    · exact ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_def]; simp [nextTriPerm, prevTriFun]⟩
    · exact ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_def]; simp [nextTriPerm, prevTriFun]⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, by rw [zpow_one]; simp [nextTriPerm, nextTriFun]⟩
    · exact ⟨1, by rw [zpow_one]; simp [nextTriPerm, nextTriFun]⟩
    · exact ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_def]; simp [nextTriPerm, prevTriFun]⟩
    · exact ⟨0, rfl⟩
  let e : Quotient (Equiv.Perm.SameCycle.setoid (nextTriPerm q)) ≃ HullTriangle q :=
    { toFun := Quotient.lift (fun d : HullDart q => d.tri) (fun _ _ h => by
        rcases h with ⟨z, rfl⟩
        exact (hzpow_tri z _).symm)
      invFun := fun t => Quotient.mk _ ⟨t, 0⟩
      left_inv := fun c => by
        refine Quotient.inductionOn c fun d => ?_
        exact Quotient.sound (hsame_of_tri rfl)
      right_inv := fun _ => rfl }
  rw [CombMap.faceCount, hface]
  unfold cycleCount
  classical
  convert Fintype.card_congr e

/-- Every closed fan triangle `triClosedSet hq_inj t` is a closed subset of `UnitSphere`. -/
lemma isClosed_triClosedSet {n : ℕ} {q : Fin n → UnitSphere} (hq_inj : Function.Injective q)
    (t : HullTriangle q) : IsClosed (triClosedSet hq_inj t) := by
  have hcont : ∀ v : Danzer17.E3, IsClosed {r : UnitSphere | 0 ≤ inner ℝ r.1 v} := fun v =>
    isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have heq : triClosedSet hq_inj t =
      {r : UnitSphere | 0 ≤ inner ℝ r.1
        (sphericalCross (q (triV0 hq_inj t)).1 (q (triV1 hq_inj t)).1)} ∩
      ({r : UnitSphere | 0 ≤ inner ℝ r.1
        (sphericalCross (q (triV1 hq_inj t)).1 (q (triV2 hq_inj t)).1)} ∩
       {r : UnitSphere | 0 ≤ inner ℝ r.1
        (sphericalCross (q (triV2 hq_inj t)).1 (q (triV0 hq_inj t)).1)}) := by
    ext r
    exact mem_vertexSphericalTriangle_iff (tri_isPositiveSphericalTriangle hq_inj t)
  rw [heq]
  exact (hcont _).inter ((hcont _).inter (hcont _))

/-- The complement of `hullBadSet q` is dense in the unit sphere. -/
lemma dense_univ_diff_hullBadSet {n : ℕ} (q : Fin n → UnitSphere) :
    Dense (Set.univ \ hullBadSet q) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨c, hc⟩
  obtain ⟨ε, hε_pos, hball_U⟩ := Metric.isOpen_iff.mp hU c hc
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  let a : ℝ := Real.arccos (1 - δ ^ 2 / 2)
  have hcos_a : Real.cos a = 1 - δ ^ 2 / 2 :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have ha_nonneg : 0 ≤ a := Real.arccos_nonneg _
  have ha_le_pi : a ≤ Real.pi := Real.arccos_le_pi _
  have hcap_sub : openCap c a ⊆ U := by
    intro x hx
    apply hball_U
    rw [Metric.mem_ball]
    have hlt_cos : Real.cos a < Real.cos (geoDist c x) :=
      Real.strictAntiOn_cos ⟨geoDist_nonneg c x, geoDist_le_pi c x⟩ ⟨ha_nonneg, ha_le_pi⟩ hx
    have hcos_geo : Real.cos (geoDist c x) = inner ℝ c.1 x.1 := by
      rw [geoDist_eq_arccos_inner]
      exact Real.cos_arccos (neg_one_le_inner c x) (inner_le_one c x)
    rw [hcos_a, hcos_geo] at hlt_cos
    have hdist_sq : dist x c ^ 2 < δ ^ 2 := by
      have hdx : dist x c = ‖c.1 - x.1‖ := by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      rw [hdx, sq_norm_sub_unit c x]
      linarith
    have hdist_lt_δ : dist x c < δ := by
      nlinarith [dist_nonneg (x := x) (y := c)]
    exact lt_trans hdist_lt_δ hδ_lt_ε
  have hcap_pos : 0 < surfaceAreaMeasure (openCap c a) := by
    rw [surfaceAreaMeasure_openCap_ennreal ha_nonneg ha_le_pi, hcos_a]
    have harea_eq : 2 * Real.pi * (1 - (1 - δ ^ 2 / 2)) = Real.pi * δ ^ 2 := by ring
    rw [harea_eq]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  by_contra hnot
  have hU_sub : U ⊆ hullBadSet q := by
    intro x hxU
    by_contra hxnot
    exact hnot ⟨x, hxU, Set.mem_univ x, hxnot⟩
  have hle_zero : surfaceAreaMeasure (openCap c a) ≤ 0 := by
    calc
      surfaceAreaMeasure (openCap c a)
          ≤ surfaceAreaMeasure U := measure_mono hcap_sub
      _ ≤ surfaceAreaMeasure (hullBadSet q) := measure_mono hU_sub
      _ = 0 := surfaceAreaMeasure_hullBadSet_zero q
  exact (not_le_of_gt hcap_pos) hle_zero

/-- The finite union of closed fan triangles `triClosedSet hq_inj t` covers the entire sphere. -/
lemma iUnion_triClosedSet_eq_univ {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (⋃ t : HullTriangle q, triClosedSet hq_inj t) = Set.univ := by
  have hclosed : IsClosed (⋃ t : HullTriangle q, triClosedSet hq_inj t) :=
    isClosed_iUnion_of_finite (isClosed_triClosedSet hq_inj)
  have hdense : Dense (Set.univ \ hullBadSet q) := dense_univ_diff_hullBadSet q
  have hsub : Set.univ \ hullBadSet q ⊆ ⋃ t : HullTriangle q, triClosedSet hq_inj t :=
    (univ_diff_badSet_subset_iUnion_openTriangles hq_inj hball).trans
      (Set.iUnion_mono (triOpen_subset_triClosed hq_inj))
  exact Set.Subset.antisymm (Set.subset_univ _) (hdense.closure_eq ▸ closure_minimal hsub hclosed)

/-- If two closed fan triangles intersect on the unit sphere, then their underlying convex-hull
facets share at least one vertex. -/
lemma triClosedSet_inter_nonempty_implies_facet_inter_nonempty {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q) {t₁ t₂ : HullTriangle q}
    (hinter : (triClosedSet hq_inj t₁ ∩ triClosedSet hq_inj t₂).Nonempty) :
    (t₁.facet ∩ t₂.facet).Nonempty := by
  obtain ⟨r, hr1, hr2⟩ := hinter
  obtain ⟨l₀, l₁, l₂, hl0, hl1, hl2, hreq1⟩ :=
    mem_vertexSphericalTriangle_inCone (tri_isPositiveSphericalTriangle hq_inj t₁) hr1
  obtain ⟨m₀, m₁, m₂, hm0, hm1, hm2, hreq2⟩ :=
    mem_vertexSphericalTriangle_inCone (tri_isPositiveSphericalTriangle hq_inj t₂) hr2
  set L := l₀ + l₁ + l₂
  set M := m₀ + m₁ + m₂
  have _hL : 0 < L := by
    by_contra hle
    push Not at hle
    have hl00 : l₀ = 0 := by dsimp [L] at hle; linarith
    have hl10 : l₁ = 0 := by dsimp [L] at hle; linarith
    have hl20 : l₂ = 0 := by dsimp [L] at hle; linarith
    rw [hl00, hl10, hl20, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hreq1
    have hnorm := r.2
    rw [hreq1, norm_zero] at hnorm
    norm_num at hnorm
  have hM : 0 < M := by
    by_contra hle
    push Not at hle
    have hm00 : m₀ = 0 := by dsimp [M] at hle; linarith
    have hm10 : m₁ = 0 := by dsimp [M] at hle; linarith
    have hm20 : m₂ = 0 := by dsimp [M] at hle; linarith
    rw [hm00, hm10, hm20, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hreq2
    have hnorm := r.2
    rw [hreq2, norm_zero] at hnorm
    norm_num at hnorm
  let u₁ := facetNormal t₁.hfacet
  let h₁ := facetHeight t₁.hfacet
  let u₂ := facetNormal t₂.hfacet
  let h₂ := facetHeight t₂.hfacet
  have h1_r1 : inner ℝ u₁.1 r.1 = L * h₁ := by
    rw [hreq1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, facetNormal_eq t₁.hfacet (triV0_mem hq_inj t₁),
      facetNormal_eq t₁.hfacet (triV1_mem hq_inj t₁),
      facetNormal_eq t₁.hfacet (triV2_mem hq_inj t₁)]
    dsimp [L, u₁, h₁]; ring
  have h1_r2 : inner ℝ u₁.1 r.1 ≤ M * h₁ := by
    rw [hreq2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
    have ha := mul_le_mul_of_nonneg_left (facetNormal_le t₁.hfacet (triV0 hq_inj t₂)) hm0
    have hb := mul_le_mul_of_nonneg_left (facetNormal_le t₁.hfacet (triV1 hq_inj t₂)) hm1
    have hc := mul_le_mul_of_nonneg_left (facetNormal_le t₁.hfacet (triV2 hq_inj t₂)) hm2
    dsimp [M, u₁, h₁]; linarith
  have h2_r2 : inner ℝ u₂.1 r.1 = M * h₂ := by
    rw [hreq2, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, facetNormal_eq t₂.hfacet (triV0_mem hq_inj t₂),
      facetNormal_eq t₂.hfacet (triV1_mem hq_inj t₂),
      facetNormal_eq t₂.hfacet (triV2_mem hq_inj t₂)]
    dsimp [M, u₂, h₂]; ring
  have h2_r1 : inner ℝ u₂.1 r.1 ≤ L * h₂ := by
    rw [hreq1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
    have ha := mul_le_mul_of_nonneg_left (facetNormal_le t₂.hfacet (triV0 hq_inj t₁)) hl0
    have hb := mul_le_mul_of_nonneg_left (facetNormal_le t₂.hfacet (triV1 hq_inj t₁)) hl1
    have hc := mul_le_mul_of_nonneg_left (facetNormal_le t₂.hfacet (triV2 hq_inj t₁)) hl2
    dsimp [L, u₂, h₂]; linarith
  have hLM_eq : L = M := by
    have hL_le : L ≤ M := by
      have hh1 := facetHeight_pos t₁.hfacet
      change inner ℝ u₁.1 r.1 = L * h₁ at h1_r1
      nlinarith
    have hM_le : M ≤ L := by
      have hh2 := facetHeight_pos t₂.hfacet
      change inner ℝ u₂.1 r.1 = M * h₂ at h2_r2
      nlinarith
    exact le_antisymm hL_le hM_le
  have hcomb : m₀ * inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1 +
      m₁ * inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1 +
      m₂ * inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1 = M * h₁ := by
    rw [← hLM_eq, ← h1_r1, hreq2, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
  have hta : 0 ≤ m₀ * (h₁ - inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1) :=
    mul_nonneg hm0 (sub_nonneg.mpr (facetNormal_le t₁.hfacet (triV0 hq_inj t₂)))
  have htb : 0 ≤ m₁ * (h₁ - inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1) :=
    mul_nonneg hm1 (sub_nonneg.mpr (facetNormal_le t₁.hfacet (triV1 hq_inj t₂)))
  have htc : 0 ≤ m₂ * (h₁ - inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1) :=
    mul_nonneg hm2 (sub_nonneg.mpr (facetNormal_le t₁.hfacet (triV2 hq_inj t₂)))
  have hsum0 : m₀ * (h₁ - inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1) +
      m₁ * (h₁ - inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1) +
      m₂ * (h₁ - inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1) = 0 := by
    dsimp [M] at hcomb
    linarith
  have hpos_m : 0 < m₀ ∨ 0 < m₁ ∨ 0 < m₂ := by
    by_contra hnot
    push Not at hnot
    dsimp [M] at hM
    linarith
  have hmem_of_eq : ∀ {v : Fin n}, inner ℝ u₁.1 (q v).1 = h₁ → v ∈ t₁.facet := by
    intro v hv
    by_contra hv_not
    exact absurd hv (ne_of_lt (facetNormal_lt t₁.hfacet hv_not))
  rcases hpos_m with hm0_pos | hm1_pos | hm2_pos
  · have h0 : m₀ * (h₁ - inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1) = 0 := by linarith
    have heq : inner ℝ u₁.1 (q (triV0 hq_inj t₂)).1 = h₁ := by
      rcases mul_eq_zero.mp h0 with h | h <;> linarith
    exact ⟨triV0 hq_inj t₂, Finset.mem_inter.mpr ⟨hmem_of_eq heq, triV0_mem hq_inj t₂⟩⟩
  · have h0 : m₁ * (h₁ - inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1) = 0 := by linarith
    have heq : inner ℝ u₁.1 (q (triV1 hq_inj t₂)).1 = h₁ := by
      rcases mul_eq_zero.mp h0 with h | h <;> linarith
    exact ⟨triV1 hq_inj t₂, Finset.mem_inter.mpr ⟨hmem_of_eq heq, triV1_mem hq_inj t₂⟩⟩
  · have h0 : m₂ * (h₁ - inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1) = 0 := by linarith
    have heq : inner ℝ u₁.1 (q (triV2 hq_inj t₂)).1 = h₁ := by
      rcases mul_eq_zero.mp h0 with h | h <;> linarith
    exact ⟨triV2 hq_inj t₂, Finset.mem_inter.mpr ⟨hmem_of_eq heq, triV2_mem hq_inj t₂⟩⟩

/-- Any two vertices belonging to the same convex-hull facet are connected by a path of darts
in `hullTriMap`. -/
lemma hullTriMap_facet_vertex_connected
    {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Danzer17.E3, ‖y‖ < ε →
        y ∈ convexHull ℝ (Set.range fun i => (q i).1))
    {S : Finset (Fin n)}
    (hS : IsFacet q S)
    {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ S) :
    Relation.ReflTransGen
      (fun u v => ∃ d : HullDart q,
        (hullTriMap hq_inj hball).src d = u ∧
        (hullTriMap hq_inj hball).src
          ((hullTriMap hq_inj hball).inv d) = v)
      a b := by
  let E : Fin n → Fin n → Prop := fun u v =>
    ∃ d : HullDart q,
      (hullTriMap hq_inj hball).src d = u ∧
      (hullTriMap hq_inj hball).src ((hullTriMap hq_inj hball).inv d) = v
  have hE_symm : ∀ {u v : Fin n}, E u v → E v u := by
    rintro u v ⟨d, hdu, hdv⟩
    refine ⟨(hullTriMap hq_inj hball).inv d, hdv, ?_⟩
    change hullSrc hq_inj (hullInvFun hq_inj hball (hullInvFun hq_inj hball d)) = u
    rw [hullInvFun_invol hq_inj hball d]
    exact hdu
  have hR_symm : ∀ {u v : Fin n}, Relation.ReflTransGen E u v → Relation.ReflTransGen E v u := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hE_symm hstep)) ih
  have hstep_cyc : ∀ k : Fin S.card,
      E (facetCycle hq_inj hS k) (facetCycle hq_inj hS (cycNext k)) := by
    intro k
    obtain ⟨d, -, hd_src, hd_dst⟩ := facet_boundary_dart_of_edge hq_inj hS k
    refine ⟨d, hd_src, ?_⟩
    change hullSrc hq_inj (hullInvFun hq_inj hball d) = facetCycle hq_inj hS (cycNext k)
    exact (hullInvFun_spec hq_inj hball d).1.trans hd_dst
  have h0_lt : 0 < S.card := by have := hS.1; omega
  have hfrom0 : ∀ (m : ℕ) (hm : m < S.card),
      Relation.ReflTransGen E
        (facetCycle hq_inj hS ⟨0, h0_lt⟩)
        (facetCycle hq_inj hS ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ih =>
        intro hm
        have hm' : m < S.card := Nat.lt_of_succ_lt hm
        have hnxt : cycNext (⟨m, hm'⟩ : Fin S.card) = ⟨m + 1, hm⟩ := by
          ext; simp [cycNext, Nat.mod_eq_of_lt hm]
        have hstep : E (facetCycle hq_inj hS ⟨m, hm'⟩) (facetCycle hq_inj hS ⟨m + 1, hm⟩) := by
          rw [← hnxt]; exact hstep_cyc ⟨m, hm'⟩
        exact Relation.ReflTransGen.tail (ih hm') hstep
  obtain ⟨i, rfl⟩ := facetCycle_surj hq_inj hS ha
  obtain ⟨j, rfl⟩ := facetCycle_surj hq_inj hS hb
  exact Relation.ReflTransGen.trans (hR_symm (hfrom0 i.1 i.2)) (hfrom0 j.1 j.2)

/-- The combinatorial map `hullTriMap` is connected. -/
lemma hullTriMap_isConnected
    {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Danzer17.E3, ‖y‖ < ε →
        y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (hullTriMap hq_inj hball).isConnected := by
  have hcover := iUnion_triClosedSet_eq_univ hq_inj hball
  obtain ⟨x₀⟩ := (inferInstance : Nonempty UnitSphere)
  have hx₀ : x₀ ∈ ⋃ t : HullTriangle q, triClosedSet hq_inj t := hcover.symm ▸ Set.mem_univ x₀
  obtain ⟨t₀, -⟩ := Set.mem_iUnion.mp hx₀
  have : Nonempty (HullDart q) := ⟨⟨t₀, 0⟩⟩
  apply CombMap.isConnected_of_vertex_connected (hullTriMap hq_inj hball)
  intro a b
  let E : Fin n → Fin n → Prop := fun u v =>
    ∃ d : HullDart q,
      (hullTriMap hq_inj hball).src d = u ∧
      (hullTriMap hq_inj hball).src ((hullTriMap hq_inj hball).inv d) = v
  let R : Fin n → Fin n → Prop := Relation.ReflTransGen E
  change R a b
  have hrank : 1 < Module.rank ℝ Danzer17.E3 := by
    have hfin : Module.finrank ℝ Danzer17.E3 = 3 := finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank, hfin]
    norm_cast
  have hpre_sphere : IsPreconnected (Metric.sphere (0 : Danzer17.E3) 1) :=
    isPreconnected_sphere hrank 0 1
  have : PreconnectedSpace (Metric.sphere (0 : Danzer17.E3) 1) :=
    isPreconnected_iff_preconnectedSpace.mp hpre_sphere
  let toSphere : Metric.sphere (0 : Danzer17.E3) 1 → UnitSphere :=
    fun x => ⟨x.1, by simp⟩
  have hto_cont : Continuous toSphere := continuous_subtype_val.subtype_mk _
  have hto_surj : Function.Surjective toSphere := fun y =>
    ⟨⟨y.1, by simpa [Metric.mem_sphere, dist_zero_right] using y.2⟩, rfl⟩
  have hpre_univ : IsPreconnected (Set.univ : Set UnitSphere) := by
    rw [← hto_surj.range_eq, ← Set.image_univ]
    exact isPreconnected_univ.image toSphere hto_cont.continuousOn
  by_contra hab
  let P : HullTriangle q → Prop := fun t => R a (triV0 hq_inj t)
  let A : Set UnitSphere := ⋃ (t : HullTriangle q) (_ : P t), triClosedSet hq_inj t
  let B : Set UnitSphere := ⋃ (t : HullTriangle q) (_ : ¬ P t), triClosedSet hq_inj t
  have hA_closed : IsClosed A :=
    isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      isClosed_triClosedSet hq_inj t
  have hB_closed : IsClosed B :=
    isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ =>
      isClosed_triClosedSet hq_inj t
  have hAB_univ : A ∪ B = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro x _
    have hx : x ∈ ⋃ t : HullTriangle q, triClosedSet hq_inj t := hcover.symm ▸ Set.mem_univ x
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
    by_cases hPt : P t
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, hPt, ht⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, hPt, ht⟩)
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro r hrA hrB
    obtain ⟨t₁, hPt₁, hr₁⟩ := Set.mem_iUnion₂.mp hrA
    obtain ⟨t₂, hPt₂, hr₂⟩ := Set.mem_iUnion₂.mp hrB
    obtain ⟨v, hv⟩ :=
      triClosedSet_inter_nonempty_implies_facet_inter_nonempty hq_inj ⟨r, hr₁, hr₂⟩
    rw [Finset.mem_inter] at hv
    have h1 : R (triV0 hq_inj t₁) v :=
      hullTriMap_facet_vertex_connected hq_inj hball t₁.hfacet (triV0_mem hq_inj t₁) hv.1
    have h2 : R v (triV0 hq_inj t₂) :=
      hullTriMap_facet_vertex_connected hq_inj hball t₂.hfacet hv.2 (triV0_mem hq_inj t₂)
    exact hPt₂ (Relation.ReflTransGen.trans hPt₁ (Relation.ReflTransGen.trans h1 h2))
  have hv0_mem_closed : ∀ t : HullTriangle q, q (triV0 hq_inj t) ∈ triClosedSet hq_inj t := by
    intro t
    have hpos := tri_isPositiveSphericalTriangle hq_inj t
    rw [triClosedSet, mem_vertexSphericalTriangle_iff hpos]
    exact ⟨(inner_sphericalCross_self_left _ _).ge, hpos.1.le,
      (inner_sphericalCross_self_right _ _).ge⟩
  have hsrc_mem_facet : ∀ d : HullDart q, hullSrc hq_inj d ∈ d.tri.facet := by
    intro d
    rcases d with ⟨t, s⟩
    fin_cases s
    · simpa [hullSrc] using triV0_mem hq_inj t
    · simpa [hullSrc] using triV1_mem hq_inj t
    · simpa [hullSrc] using triV2_mem hq_inj t
  obtain ⟨dₐ, hdₐ⟩ := hullSrc_surj hq_inj hball a
  have hPa : P dₐ.tri := by
    have ha_mem : a ∈ dₐ.tri.facet := hdₐ ▸ hsrc_mem_facet dₐ
    exact hullTriMap_facet_vertex_connected hq_inj hball dₐ.tri.hfacet ha_mem
      (triV0_mem hq_inj dₐ.tri)
  have hA_ne : A.Nonempty :=
    ⟨q (triV0 hq_inj dₐ.tri), Set.mem_iUnion₂.mpr ⟨dₐ.tri, hPa, hv0_mem_closed dₐ.tri⟩⟩
  obtain ⟨dᵦ, hdᵦ⟩ := hullSrc_surj hq_inj hball b
  have hPb : ¬ P dᵦ.tri := by
    intro hP
    have hb_mem : b ∈ dᵦ.tri.facet := hdᵦ ▸ hsrc_mem_facet dᵦ
    have hconn : R (triV0 hq_inj dᵦ.tri) b :=
      hullTriMap_facet_vertex_connected hq_inj hball dᵦ.tri.hfacet (triV0_mem hq_inj dᵦ.tri)
        hb_mem
    exact hab (Relation.ReflTransGen.trans hP hconn)
  have hB_ne : B.Nonempty :=
    ⟨q (triV0 hq_inj dᵦ.tri), Set.mem_iUnion₂.mpr ⟨dᵦ.tri, hPb, hv0_mem_closed dᵦ.tri⟩⟩
  have hinter : (Set.univ ∩ (A ∩ B)).Nonempty :=
    isPreconnected_closed_iff.mp hpre_univ A B hA_closed hB_closed (by rw [hAB_univ])
      (by simpa using hA_ne) (by simpa using hB_ne)
  obtain ⟨r, -, hrA, hrB⟩ := hinter
  exact Set.disjoint_left.mp hAB_disj hrA hrB

/-- The sum of the spherical surface areas of all open fan triangles equals `4π`. -/
lemma sum_surfaceAreaMeasure_triOpenSet_eq_four_pi
    {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Danzer17.E3, ‖y‖ < ε →
        y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (∑ t : HullTriangle q, (surfaceAreaMeasure (triOpenSet hq_inj t)).toReal) = 4 * Real.pi := by
  have hdisj :
      ((Finset.univ : Finset (HullTriangle q)) : Set (HullTriangle q)).PairwiseDisjoint
        (triOpenSet hq_inj) :=
    fun _ _ _ _ hne => pairwise_disjoint_openTriangles hq_inj hne
  have hmeas :
      ∀ t ∈ (Finset.univ : Finset (HullTriangle q)), MeasurableSet (triOpenSet hq_inj t) :=
    fun t _ => measurableSet_openVertexSphericalTriangle _ _ _ (tri_isPositiveSphericalTriangle hq_inj t)
  have hU_eq :
      surfaceAreaMeasure (⋃ t ∈ (Finset.univ : Finset (HullTriangle q)), triOpenSet hq_inj t) =
        surfaceAreaMeasure Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    have hsub :
        (Set.univ : Set UnitSphere) ⊆
          (⋃ t ∈ (Finset.univ : Finset (HullTriangle q)), triOpenSet hq_inj t) ∪ hullBadSet q := by
      intro x hx
      by_cases hbad : x ∈ hullBadSet q
      · exact Or.inr hbad
      · left
        have hx' : x ∈ ⋃ t : HullTriangle q, triOpenSet hq_inj t :=
          univ_diff_badSet_subset_iUnion_openTriangles hq_inj hball ⟨hx, hbad⟩
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx'
        exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_univ t, ht⟩
    calc
      surfaceAreaMeasure Set.univ
          ≤ surfaceAreaMeasure
              ((⋃ t ∈ (Finset.univ : Finset (HullTriangle q)), triOpenSet hq_inj t) ∪
                hullBadSet q) := measure_mono hsub
      _ ≤ surfaceAreaMeasure
              (⋃ t ∈ (Finset.univ : Finset (HullTriangle q)), triOpenSet hq_inj t) +
            surfaceAreaMeasure (hullBadSet q) := measure_union_le _ _
      _ = surfaceAreaMeasure
              (⋃ t ∈ (Finset.univ : Finset (HullTriangle q)), triOpenSet hq_inj t) := by
          rw [surfaceAreaMeasure_hullBadSet_zero q, add_zero]
  have hsum_enn :
      (∑ t : HullTriangle q, surfaceAreaMeasure (triOpenSet hq_inj t)) =
        ENNReal.ofReal (4 * Real.pi) := by
    calc
      (∑ t : HullTriangle q, surfaceAreaMeasure (triOpenSet hq_inj t))
          = surfaceAreaMeasure
              (⋃ t ∈ (Finset.univ : Finset (HullTriangle q)), triOpenSet hq_inj t) :=
            (measure_biUnion_finset hdisj hmeas).symm
      _ = surfaceAreaMeasure Set.univ := hU_eq
      _ = ENNReal.ofReal (4 * Real.pi) := surfaceAreaMeasure_univ_ennreal
  rw [← ENNReal.toReal_sum (fun t _ => (surfaceAreaMeasure_apply_lt_top _).ne),
    hsum_enn, ENNReal.toReal_ofReal (by positivity)]

/-- Combining Girard's formula with the `2π` vertex angle sums yields
`4π = 2π n - π F`, where `F = Fintype.card (HullTriangle q)`. -/
lemma hullTriMap_area_angle_sum_eq
    {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Danzer17.E3, ‖y‖ < ε →
        y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    4 * Real.pi =
      2 * Real.pi * (n : ℝ) - Real.pi * (Fintype.card (HullTriangle q) : ℝ) := by
  have hgirard : ∀ t : HullTriangle q,
      (surfaceAreaMeasure (triOpenSet hq_inj t)).toReal =
        sphericalInteriorAngle (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) +
        sphericalInteriorAngle (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) +
        sphericalInteriorAngle (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) -
        Real.pi := by
    intro t
    rw [triOpenSet, ← surfaceAreaMeasure_vertexSphericalTriangle_eq_open,
      surfaceAreaMeasure_vertexSphericalTriangle_girard]
    rfl
  let e : HullDart q ≃ HullTriangle q × Fin 3 :=
    { toFun := fun d => (d.tri, d.side)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun d => by cases d; rfl
      right_inv := fun p => by cases p; rfl }
  have hangle_darts :
      (∑ t : HullTriangle q,
        (sphericalInteriorAngle (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) +
         sphericalInteriorAngle (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) +
         sphericalInteriorAngle (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) (q (triV1 hq_inj t)))) =
      ∑ d : HullDart q,
        sphericalInteriorAngle (q (hullSrc hq_inj d)) (q (hullDst hq_inj d))
          (q (hullThird hq_inj d)) := by
    symm
    rw [Fintype.sum_equiv e _ (fun p =>
      sphericalInteriorAngle (q (hullSrc hq_inj ⟨p.1, p.2⟩))
        (q (hullDst hq_inj ⟨p.1, p.2⟩)) (q (hullThird hq_inj ⟨p.1, p.2⟩)))
      (fun d => by cases d; rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_three]
    simp [hullSrc, hullDst, hullThird]
  have hangle_verts :
      (∑ d : HullDart q,
        sphericalInteriorAngle (q (hullSrc hq_inj d)) (q (hullDst hq_inj d))
          (q (hullThird hq_inj d))) =
      2 * Real.pi * (n : ℝ) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (HullDart q)) (hullSrc hq_inj)]
    calc
      (∑ v : Fin n,
        ∑ d ∈ Finset.univ.filter (fun d : HullDart q => hullSrc hq_inj d = v),
          sphericalInteriorAngle (q (hullSrc hq_inj d)) (q (hullDst hq_inj d))
            (q (hullThird hq_inj d)))
          = ∑ v : Fin n,
              ∑ d ∈ Finset.univ.filter (fun d : HullDart q => hullSrc hq_inj d = v),
                sphericalInteriorAngle (q v) (q (hullDst hq_inj d))
                  (q (hullThird hq_inj d)) := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun d hd => ?_
            rw [(Finset.mem_filter.mp hd).2]
      _ = ∑ _v : Fin n, (2 * Real.pi) := by
            refine Finset.sum_congr rfl fun v _ =>
              hullTriMap_vertex_angle_sum_eq_two_pi hq_inj hball v
      _ = 2 * Real.pi * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have harea := sum_surfaceAreaMeasure_triOpenSet_eq_four_pi hq_inj hball
  calc
    4 * Real.pi
        = ∑ t : HullTriangle q, (surfaceAreaMeasure (triOpenSet hq_inj t)).toReal := harea.symm
    _ = ∑ t : HullTriangle q,
          (sphericalInteriorAngle (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) +
           sphericalInteriorAngle (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) +
           sphericalInteriorAngle (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) -
           Real.pi) := Finset.sum_congr rfl fun t _ => hgirard t
    _ = (∑ t : HullTriangle q,
          (sphericalInteriorAngle (q (triV0 hq_inj t)) (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) +
           sphericalInteriorAngle (q (triV1 hq_inj t)) (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) +
           sphericalInteriorAngle (q (triV2 hq_inj t)) (q (triV0 hq_inj t)) (q (triV1 hq_inj t)))) -
        ∑ _t : HullTriangle q, Real.pi := Finset.sum_sub_distrib _ _
    _ = 2 * Real.pi * (n : ℝ) - Real.pi * (Fintype.card (HullTriangle q) : ℝ) := by
          rw [hangle_darts, hangle_verts, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- The combinatorial map `hullTriMap` has Euler characteristic `2`. -/
lemma hullTriMap_euler_eq_two
    {n : ℕ} {q : Fin n → UnitSphere}
    (hq_inj : Function.Injective q)
    (hball : ∃ ε : ℝ, 0 < ε ∧
      ∀ y : Danzer17.E3, ‖y‖ < ε →
        y ∈ convexHull ℝ (Set.range fun i => (q i).1)) :
    (hullTriMap hq_inj hball).eulerChar = 2 := by
  have harea := hullTriMap_area_angle_sum_eq hq_inj hball
  have hF_real : (Fintype.card (HullTriangle q) : ℝ) + 4 = 2 * (n : ℝ) := by
    nlinarith [Real.pi_pos]
  have hF_nat : Fintype.card (HullTriangle q) + 4 = 2 * n := by
    exact_mod_cast hF_real
  have hF_eq : (hullTriMap hq_inj hball).faceCount = Fintype.card (HullTriangle q) :=
    hullTriMap_faceCount_eq hq_inj hball
  have hE_eq : 2 * (hullTriMap hq_inj hball).edgeCount = 3 * Fintype.card (HullTriangle q) := by
    rw [(hullTriMap hq_inj hball).card_darts_eq_two_mul_edgeCount, card_hullDart q]
  unfold CombMap.eulerChar
  rw [Fintype.card_fin, hF_eq]
  omega
