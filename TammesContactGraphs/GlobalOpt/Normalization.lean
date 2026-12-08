import TammesContactGraphs.GlobalOpt.ContactGeom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Minimal-Edge Optimal Normalization, Unshiftability, Hemisphere Escape & Connectivity

Proves the Stage 1 normalization theorems for Tammes `N = 17` on a common minimal-edge
globally optimal configuration `X_opt`:

1. **Minimal-edge optimum attainment**:
   `exists_minEdge_optimal17 : ∃ p : Fin 17 → UnitSphere, IsMinEdgeOptimal17 p`.
2. **Weak-inequality shiftability (`≤ 0`) & edge reduction**:
   `IsShiftable`, `exists_nudge_strictly_fewer_edges`, and `minEdge_optimal17_unshiftable`.
3. **Local consequences of unshiftability**:
   * `unshiftable_deg_ge_three` (`3 ≤ contactDeg ≤ 5`),
   * `unshiftable_consecutive_angle_lt_pi` (all cyclic consecutive tangent gaps `< π`),
   * `unshiftable_deg3_neighbor_at_most_one_edge`.
4. **Hemisphere escape & interior convex hull**:
   * `hemisphere_escape_of_component`: every active connected component escapes every closed
     hemisphere (`∀ w ≠ 0, ∃ i ∈ C, ⟪p i, w⟫ < 0`),
   * `hemisphere_escape_uniform`: uniform margin `∃ ε > 0, ∀ w : UnitSphere, ∃ i ∈ C, ⟪w, p i⟫ ≤ -ε`,
   * `zero_mem_convexHull_of_component` and `ball_subset_convexHull_of_component`.
5. **Component cardinality `≥ 9` & global connectivity of `G_act`**:
   * `exists_far_pair_of_zero_mem_convexHull` (`∃ a b ∈ C, ⟪p a, p b⟫ ≤ -1 / 3` via Carathéodory),
   * `active_component_card_ge_nine` (`9 ≤ C.card`, ruling out `≤ 7` and `= 8` via `3 / 5 < u`),
   * `minEdge_optimal17_active_nonempty`, `minEdge_optimal17_active_connected`,
   * `minEdge_optimal17_active_card_ge_nine`, and `minEdge_optimal17_rattlers_le_eight`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Geodesy.Spherical

/-! ## Active Vertices, Rattlers, Minimal-Edge Optimum & Shiftability -/

/-- Vertices of `p` with positive contact degree at threshold `u`. -/
def activeVertices {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => 0 < contactDeg p u i

/-- Isolated rattler vertices of `p` (`contactDeg = 0`) at threshold `u`. -/
def rattlerVertices {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => contactDeg p u i = 0

/-- Twice the number of contact edges (`∑ deg(v)`). -/
def contactEdgeCount {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) : ℕ :=
  ∑ i : Fin n, contactDeg p u i

/-- Globally optimal 17-point configuration attaining the minimal contact-edge count. -/
def IsMinEdgeOptimal17 (p : Fin 17 → UnitSphere) : Prop :=
  IsOptimal17 p ∧ ∀ q : Fin 17 → UnitSphere, IsOptimal17 q → contactEdgeCount p uOpt17 ≤ contactEdgeCount q uOpt17

/-- **Weak-inequality shiftability**: vertex `i` can be nudged along a nonzero tangent vector `v`
with nonpositive inner product `⟪p j, v⟫ ≤ 0` on ALL contact neighbors `j ∈ N(i)`. -/
def IsShiftable {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) (i : Fin n) : Prop :=
  ∃ v : Danzer17.E3, v ≠ 0 ∧ inner ℝ (p i).1 v = 0 ∧
    ∀ j ∈ contactNeighbors p u i, inner ℝ (p j).1 v ≤ 0

theorem mem_activeVertices_iff {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ} {i : Fin n} :
    i ∈ activeVertices p u ↔ 0 < contactDeg p u i := by
  classical
  simp [activeVertices]

theorem mem_rattlerVertices_iff {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ} {i : Fin n} :
    i ∈ rattlerVertices p u ↔ contactDeg p u i = 0 := by
  classical
  simp [rattlerVertices]

theorem active_disjoint_rattlers {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) :
    Disjoint (activeVertices p u) (rattlerVertices p u) := by
  rw [Finset.disjoint_left]
  intro i ha hr
  rw [mem_activeVertices_iff] at ha
  rw [mem_rattlerVertices_iff] at hr
  omega

theorem active_card_add_rattlers_card {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) :
    (activeVertices p u).card + (rattlerVertices p u).card = n := by
  classical
  have hpart : activeVertices p u ∪ rattlerVertices p u = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_activeVertices_iff, mem_rattlerVertices_iff,
      Finset.mem_univ, iff_true]
    omega
  rw [← Finset.card_union_of_disjoint (active_disjoint_rattlers p u), hpart, Finset.card_univ,
    Fintype.card_fin]

/-- Existence of a globally optimal 17-point configuration with minimal contact-edge count. -/
theorem exists_minEdge_optimal17 :
    ∃ p : Fin 17 → UnitSphere, IsMinEdgeOptimal17 p := by
  classical
  let P : ℕ → Prop := fun k => ∃ p : Fin 17 → UnitSphere, IsOptimal17 p ∧ contactEdgeCount p uOpt17 = k
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨p₀, hp₀⟩ := exists_optimal_tammes17
    exact ⟨contactEdgeCount p₀ uOpt17, p₀, hp₀, rfl⟩
  let kmin := Nat.find hex
  obtain ⟨p, hp_opt, hp_cnt⟩ := Nat.find_spec hex
  refine ⟨p, hp_opt, fun q hq => ?_⟩
  rw [hp_cnt]
  exact Nat.find_min' hex ⟨q, hq, rfl⟩

/-- Helper: given finitely many upper bounds `0 < b x` on `Finset α`, there exists `t ∈ (0, bound)`
strictly satisfying all of them. -/
private theorem exists_pos_lt_finset {α : Type*} (S : Finset α) {B : α → ℝ}
    (hB : ∀ a ∈ S, 0 < B a) (top : ℝ) (htop : 0 < top) :
    ∃ t : ℝ, 0 < t ∧ t < top ∧ ∀ a ∈ S, t < B a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨top / 2, by positivity, by linarith, by simp⟩
  | @insert a S ha ih =>
    have hBS : ∀ x ∈ S, 0 < B x := fun x hx => hB x (Finset.mem_insert_of_mem hx)
    obtain ⟨t₀, ht0_pos, ht0_top, ht0_mem⟩ := ih hBS
    have ha_pos : 0 < B a := hB a (Finset.mem_insert_self a S)
    refine ⟨min t₀ (B a / 2), lt_min ht0_pos (by positivity),
      (min_le_left _ _).trans_lt ht0_top, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (ht0_mem x hxS)

/-- **Weak-inequality shiftability reduction**: if vertex `i` has at least one contact neighbor
and is shiftable at `u ∈ (0, 1)`, nudging `i` preserves `IsSphericalCode · u` and strictly
reduces `contactEdgeCount · u`. -/
theorem exists_nudge_strictly_fewer_edges {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (_hu1 : u < 1) (hp : IsSphericalCode p u) {i : Fin n}
    (hi_deg : 0 < contactDeg p u i) (hshift : IsShiftable p u i) :
    ∃ q : Fin n → UnitSphere, IsSphericalCode q u ∧ contactEdgeCount q u < contactEdgeCount p u := by
  classical
  rcases hshift with ⟨v, hv_ne, hv_perp, hv_le⟩
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let nonNbrs : Finset (Fin n) := Finset.univ.filter fun j => j ≠ i ∧ j ∉ contactNeighbors p u i
  have hB : ∀ j ∈ nonNbrs, 0 < (u - inner ℝ (p i).1 (p j).1) / ‖v‖ := by
    intro j hj
    have hj_mem := Finset.mem_filter.mp hj
    have hji : i ≠ j := hj_mem.2.1.symm
    have hle : inner ℝ (p i).1 (p j).1 ≤ u := hp i j hji
    have hne : inner ℝ (p i).1 (p j).1 ≠ u := by
      intro heq
      exact hj_mem.2.2 (mem_contactNeighbors_iff.mpr ⟨hj_mem.2.1, heq⟩)
    exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle hne)) hv_norm_pos
  obtain ⟨t, ht_pos, _, ht_lt⟩ := exists_pos_lt_finset nonNbrs hB 1 one_pos
  let w : Danzer17.E3 := (p i).1 + t • v
  have hw_sq : ‖w‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, (p i).2, real_inner_self_eq_norm_sq,
      real_inner_comm (p i).1 v, hv_perp]
    ring
  have hw_gt_one : 1 < ‖w‖ := by
    have hsq : 1 < ‖w‖ ^ 2 := by
      rw [hw_sq]
      have : 0 < t ^ 2 * ‖v‖ ^ 2 := mul_pos (pow_pos ht_pos 2) (pow_pos hv_norm_pos 2)
      linarith
    nlinarith [norm_nonneg w]
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let qi : UnitSphere := normalizeUnitSphere w hw_ne
  let q : Fin n → UnitSphere := fun k => if k = i then qi else p k
  have hq_i_lt : ∀ j : Fin n, j ≠ i → inner ℝ (q i).1 (q j).1 < u := by
    intro j hji
    have hqi_eq : (q i).1 = ‖w‖⁻¹ • w := by simp [q, qi, normalizeUnitSphere]
    have hqj_eq : (q j).1 = (p j).1 := by simp [q, hji]
    rw [hqi_eq, hqj_eq, real_inner_smul_left]
    have hw_dot : inner ℝ w (p j).1 = inner ℝ (p i).1 (p j).1 + t * inner ℝ v (p j).1 := by
      simp [w, inner_add_left, real_inner_smul_left]
    rw [hw_dot]
    by_cases hnbr : j ∈ contactNeighbors p u i
    · have hij_eq : inner ℝ (p i).1 (p j).1 = u := (mem_contactNeighbors_iff.mp hnbr).2
      have hvj_le : inner ℝ v (p j).1 ≤ 0 := by
        rw [real_inner_comm]
        exact hv_le j hnbr
      have hnum_le : inner ℝ (p i).1 (p j).1 + t * inner ℝ v (p j).1 ≤ u := by
        nlinarith
      rw [inv_mul_lt_iff₀ (by linarith)]
      nlinarith
    · have hj_non : j ∈ nonNbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hnbr⟩
      have hcs : inner ℝ v (p j).1 ≤ ‖v‖ := by
        have h := (abs_le.mp (abs_real_inner_le_norm v (p j).1)).2
        rw [(p j).2, mul_one] at h
        exact h
      have ht_small : t * ‖v‖ < u - inner ℝ (p i).1 (p j).1 := by
        have hlt := ht_lt j hj_non
        rwa [lt_div_iff₀ hv_norm_pos] at hlt
      have hnum_lt : inner ℝ (p i).1 (p j).1 + t * inner ℝ v (p j).1 < u := by
        have : t * inner ℝ v (p j).1 ≤ t * ‖v‖ := mul_le_mul_of_nonneg_left hcs ht_pos.le
        linarith
      rw [inv_mul_lt_iff₀ (by linarith)]
      nlinarith [hw_gt_one, hu0]
  have hq_code : IsSphericalCode q u := by
    intro a b hab
    by_cases hai : a = i
    · subst hai
      exact (hq_i_lt b hab.symm).le
    · by_cases hbi : b = i
      · subst hbi
        rw [real_inner_comm]
        exact (hq_i_lt a hab).le
      · simp [q, hai, hbi]
        exact hp a b hab
  have hdeg_i : contactDeg q u i = 0 := by
    rw [contactDeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hji, hdot⟩ := mem_contactNeighbors_iff.mp hj
    exact (hq_i_lt j hji).ne hdot
  have hdeg_le : ∀ k : Fin n, contactDeg q u k ≤ contactDeg p u k := by
    intro k
    by_cases hki : k = i
    · subst hki; omega
    · apply Finset.card_le_card
      intro j hj
      obtain ⟨hjk, hdot⟩ := mem_contactNeighbors_iff.mp hj
      by_cases hji : j = i
      · subst hji
        exfalso
        rw [real_inner_comm] at hdot
        exact (hq_i_lt k hki).ne hdot
      · exact mem_contactNeighbors_iff.mpr ⟨hjk, by simpa [q, hki, hji] using hdot⟩
  refine ⟨q, hq_code, ?_⟩
  exact Finset.sum_lt_sum (fun k _ => hdeg_le k) ⟨i, Finset.mem_univ i, by omega⟩

theorem minEdge_optimal17_unshiftable {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∀ i ∈ activeVertices p uOpt17, ¬ IsShiftable p uOpt17 i := by
  intro i hi hshift
  have hu0 : 0 < uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu1 : uOpt17 < 1 := by
    have : Danzer17.uD ≤ 629 / 1000 := uOpt17_bounds.2.2.2
    linarith [uOpt17_bounds.2.1]
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  obtain ⟨q, hq_code, hlt⟩ :=
    exists_nudge_strictly_fewer_edges hu0 hu1 hcode (mem_activeVertices_iff.mp hi) hshift
  have hq_opt : IsOptimal17 q := (isOptimal17_iff_isSphericalCode q).mpr hq_code
  exact hlt.not_ge (hp.2 q hq_opt)

/-! ## Local Consequences of Unshiftability -/

private theorem tangent_cos_formula {a b : UnitSphere} {e₁ e₂ : Danzer17.E3} {θ φ : ℝ}
    (ha1 : inner ℝ a.1 e₁ = 0) (ha2 : inner ℝ a.1 e₂ = 0)
    (hcos : Real.cos θ = inner ℝ (sphericalTangent a b) e₁ / ‖sphericalTangent a b‖)
    (hsin : Real.sin θ = inner ℝ (sphericalTangent a b) e₂ / ‖sphericalTangent a b‖) :
    inner ℝ b.1 (Real.cos φ • e₁ + Real.sin φ • e₂) =
      ‖sphericalTangent a b‖ * Real.cos (θ - φ) := by
  have hb1 : inner ℝ b.1 e₁ = inner ℝ (sphericalTangent a b) e₁ := by
    simp only [sphericalTangent, inner_sub_left, real_inner_smul_left, ha1]; ring
  have hb2 : inner ℝ b.1 e₂ = inner ℝ (sphericalTangent a b) e₂ := by
    simp only [sphericalTangent, inner_sub_left, real_inner_smul_left, ha2]; ring
  by_cases htn : ‖sphericalTangent a b‖ = 0
  · have ht0 : sphericalTangent a b = 0 := norm_eq_zero.mp htn
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hb1, hb2, ht0]
    simp
  · have h1 : inner ℝ (sphericalTangent a b) e₁ = ‖sphericalTangent a b‖ * Real.cos θ := by
      rw [hcos, mul_div_cancel₀ _ htn]
    have h2 : inner ℝ (sphericalTangent a b) e₂ = ‖sphericalTangent a b‖ * Real.sin θ := by
      rw [hsin, mul_div_cancel₀ _ htn]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hb1, hb2, h1, h2,
      Real.cos_sub]
    ring

/-- Auxiliary: if `k ≥ 1` points `q : Fin k → UnitSphere` around `a` leave some cyclic angular gap
`≥ π`, then `a` admits a tangent vector `v ≠ 0` with `⟪a, v⟫ = 0` and `∀ m, ⟪q m, v⟫ ≤ 0`. -/
private theorem exists_tangent_halfspace_of_gap_ge_pi {k : ℕ} (a : UnitSphere)
    (q : Fin k → UnitSphere)
    (e₁ e₂ : Danzer17.E3) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hae1 : inner ℝ a.1 e₁ = 0) (hae2 : inner ℝ a.1 e₂ = 0) (he12 : inner ℝ e₁ e₂ = 0)
    (θ : Fin k → ℝ)
    (hθ_cos : ∀ m : Fin k, Real.cos (θ m) = inner ℝ (sphericalTangent a (q m)) e₁ / ‖sphericalTangent a (q m)‖)
    (hθ_sin : ∀ m : Fin k, Real.sin (θ m) = inner ℝ (sphericalTangent a (q m)) e₂ / ‖sphericalTangent a (q m)‖)
    (hgap : ∃ φ : ℝ, ∀ m : Fin k, Real.cos (θ m - φ) ≤ 0) :
    ∃ v : Danzer17.E3, v ≠ 0 ∧ inner ℝ a.1 v = 0 ∧ ∀ m : Fin k, inner ℝ (q m).1 v ≤ 0 := by
  rcases hgap with ⟨φ, hφ⟩
  let v : Danzer17.E3 := Real.cos φ • e₁ + Real.sin φ • e₂
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, he1, real_inner_self_eq_norm_sq, he2,
        real_inner_comm e₁ e₂, he12]
      linear_combination Real.cos_sq_add_sin_sq φ
    nlinarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hv_perp : inner ℝ a.1 v = 0 := by
    simp only [v, inner_add_right, real_inner_smul_right, hae1, hae2]; ring
  refine ⟨v, hv_ne, hv_perp, fun m => ?_⟩
  rw [show inner ℝ (q m).1 v = ‖sphericalTangent a (q m)‖ * Real.cos (θ m - φ) from
    tangent_cos_formula hae1 hae2 (hθ_cos m) (hθ_sin m)]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (hφ m)

private theorem exists_polar_tangent_data {k : ℕ} (a : UnitSphere) (q : Fin k → UnitSphere)
    (hq : ∀ m : Fin k, -1 < inner ℝ a.1 (q m).1 ∧ inner ℝ a.1 (q m).1 < 1) :
    ∃ e₁ e₂ : Danzer17.E3, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      inner ℝ a.1 e₁ = 0 ∧ inner ℝ a.1 e₂ = 0 ∧ inner ℝ e₁ e₂ = 0 ∧
      sphericalCross e₁ e₂ = a.1 ∧
      (∀ y z : Danzer17.E3,
        inner ℝ y e₁ * inner ℝ z e₁ + inner ℝ y e₂ * inner ℝ z e₂ =
          inner ℝ y z - inner ℝ a.1 y * inner ℝ a.1 z) ∧
      ∃ θ : Fin k → ℝ,
        (∀ m : Fin k, θ m ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
        (∀ m : Fin k, Real.cos (θ m) = inner ℝ (sphericalTangent a (q m)) e₁ / ‖sphericalTangent a (q m)‖) ∧
        (∀ m : Fin k, Real.sin (θ m) = inner ℝ (sphericalTangent a (q m)) e₂ / ‖sphericalTangent a (q m)‖) := by
  obtain ⟨e₁, e₂, he1, he2, hae1, hae2, he12, hcr, _, hframe⟩ := exists_rightHanded_tangent_frame a
  have hnorm_sq : ∀ m : Fin k,
      (inner ℝ (sphericalTangent a (q m)) e₁ / ‖sphericalTangent a (q m)‖) ^ 2 +
      (inner ℝ (sphericalTangent a (q m)) e₂ / ‖sphericalTangent a (q m)‖) ^ 2 = 1 := by
    intro m
    have hparse := hframe (sphericalTangent a (q m)) (sphericalTangent a (q m))
    have h0 : inner ℝ a.1 (sphericalTangent a (q m)) = 0 := by
      simp only [sphericalTangent, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, a.2]; ring
    rw [h0, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at hparse
    have hne : ‖sphericalTangent a (q m)‖ ≠ 0 :=
      (norm_pos_iff.mpr (sphericalTangent_ne_zero_of_inner_lt_one (hq m).1 (hq m).2)).ne'
    field_simp
    linarith
  have hpol : ∀ m : Fin k, ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      Real.cos θ = inner ℝ (sphericalTangent a (q m)) e₁ / ‖sphericalTangent a (q m)‖ ∧
      Real.sin θ = inner ℝ (sphericalTangent a (q m)) e₂ / ‖sphericalTangent a (q m)‖ :=
    fun m => exists_polarAngle_of_sq_add_sq_eq_one (hnorm_sq m)
  choose θ hθ_mem hθ_cos hθ_sin using hpol
  exact ⟨e₁, e₂, he1, he2, hae1, hae2, he12, hcr, hframe, θ, hθ_mem, hθ_cos, hθ_sin⟩

private theorem exists_angle_all_cos_nonpos_of_gap {k : ℕ} (hk : 1 ≤ k) (θ : Fin k → ℝ)
    (hθ : ∀ m : Fin k, θ m ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    (∀ m : Fin k, Real.cos (θ m - (θ ⟨0, hk⟩ + Real.pi)) ≤ 0) ∨
    (∃ m₁ m₂ : Fin k, θ m₁ < θ m₂ ∧
      ((Real.pi ≤ θ m₂ - θ m₁ ∧ ∀ m, θ m ≤ θ m₁ ∨ θ m₂ ≤ θ m) ∨
       (θ m₂ - θ m₁ ≤ Real.pi ∧ ∀ m, θ m₁ ≤ θ m ∧ θ m ≤ θ m₂))) →
    ∃ φ : ℝ, ∀ m : Fin k, Real.cos (θ m - φ) ≤ 0 := by
  rintro (hsingle | ⟨m₁, m₂, hlt, hgap | hwrap⟩)
  · exact ⟨θ ⟨0, hk⟩ + Real.pi, hsingle⟩
  · refine ⟨(θ m₁ + θ m₂) / 2, fun m => ?_⟩
    rcases hgap.2 m with hm1 | hm2
    · have hlo : Real.pi / 2 ≤ θ m - (θ m₁ + θ m₂) / 2 + 2 * Real.pi := by
        linarith [(hθ m).1, (hθ m₁).1, (hθ m₂).2, hgap.1]
      have hhi : θ m - (θ m₁ + θ m₂) / 2 + 2 * Real.pi ≤ Real.pi + Real.pi / 2 := by
        linarith [hm1, hgap.1]
      rw [← Real.cos_add_two_pi (θ m - (θ m₁ + θ m₂) / 2)]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi
    · have hlo : Real.pi / 2 ≤ θ m - (θ m₁ + θ m₂) / 2 := by linarith [hm2, hgap.1]
      have hhi : θ m - (θ m₁ + θ m₂) / 2 ≤ Real.pi + Real.pi / 2 := by
        linarith [(hθ m).2, (hθ m₁).1, hgap.1]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi
  · refine ⟨(θ m₁ + θ m₂) / 2 + Real.pi, fun m => ?_⟩
    have hlo : Real.pi / 2 ≤ ((θ m₁ + θ m₂) / 2 + Real.pi) - θ m := by
      linarith [(hwrap.2 m).2, hwrap.1]
    have hhi : ((θ m₁ + θ m₂) / 2 + Real.pi) - θ m ≤ Real.pi + Real.pi / 2 := by
      linarith [(hwrap.2 m).1, hwrap.1]
    rw [← Real.cos_neg, neg_sub]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi

/-- Every active vertex of an unshiftable spherical code (`0 < u < 1`) has degree `3 ≤ deg ≤ 5`. -/
theorem unshiftable_deg_ge_three {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hp : IsSphericalCode p u) {i : Fin n}
    (hi_deg : 0 < contactDeg p u i) (hunshift : ¬ IsShiftable p u i) :
    3 ≤ contactDeg p u i ∧ contactDeg p u i ≤ 5 := by
  refine ⟨?_, universal_contact_deg_le_five p hu0 hu1 hp i⟩
  by_contra hlt
  push Not at hlt
  have h12 : contactDeg p u i = 1 ∨ contactDeg p u i = 2 := by omega
  let k := contactDeg p u i
  let e : Fin k ≃ contactNeighbors p u i := (contactNeighbors p u i).equivFin.symm
  let q : Fin k → UnitSphere := fun m => p (e m).1
  have hq : ∀ m : Fin k, -1 < inner ℝ (p i).1 (q m).1 ∧ inner ℝ (p i).1 (q m).1 < 1 := fun m => by
    have hm := (mem_contactNeighbors_iff.mp (e m).2).2
    rw [hm]
    exact ⟨by linarith, hu1⟩
  obtain ⟨e₁, e₂, he1, he2, hae1, hae2, he12, _, hframe, θ, hθ_mem, hθ_cos, hθ_sin⟩ :=
    exists_polar_tangent_data (p i) q hq
  have hgap_exist : ∃ φ : ℝ, ∀ m : Fin k, Real.cos (θ m - φ) ≤ 0 := by
    apply exists_angle_all_cos_nonpos_of_gap hi_deg θ hθ_mem
    rcases h12 with hk1 | hk2
    · left
      intro m
      have hm0 : m = ⟨0, hi_deg⟩ := by ext; omega
      subst hm0
      simp [Real.cos_pi]
    · have hk2' : k = 2 := hk2
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hcases : ∀ m : Fin k, m = i0 ∨ m = i1 := fun m => by
        have hm : m.1 < 2 := by rw [← hk2']; exact m.2
        by_cases h0 : m.1 = 0
        · left; ext; dsimp [i0]; exact h0
        · right; ext; dsimp [i1]; omega
      by_cases heq : θ i0 = θ i1
      · left
        intro m
        rcases hcases m with hm | hm <;> subst hm
        · have : i0 = ⟨0, hi_deg⟩ := rfl
          simp [this, Real.cos_pi]
        · have hi0' : i0 = ⟨0, hi_deg⟩ := rfl
          rw [← hi0', ← heq]
          simp [Real.cos_pi]
      · right
        rcases lt_or_gt_of_ne heq with hlt01 | hlt10
        · by_cases hbig : Real.pi ≤ θ i1 - θ i0
          · exact ⟨i0, i1, hlt01, Or.inl ⟨hbig, fun m => by
              rcases hcases m with rfl | rfl; exact Or.inl le_rfl; exact Or.inr le_rfl⟩⟩
          · exact ⟨i0, i1, hlt01, Or.inr ⟨by linarith, fun m => by
              rcases hcases m with rfl | rfl
              · exact ⟨le_rfl, hlt01.le⟩
              · exact ⟨hlt01.le, le_rfl⟩⟩⟩
        · by_cases hbig : Real.pi ≤ θ i0 - θ i1
          · exact ⟨i1, i0, hlt10, Or.inl ⟨hbig, fun m => by
              rcases hcases m with rfl | rfl; exact Or.inr le_rfl; exact Or.inl le_rfl⟩⟩
          · exact ⟨i1, i0, hlt10, Or.inr ⟨by linarith, fun m => by
              rcases hcases m with rfl | rfl
              · exact ⟨hlt10.le, le_rfl⟩
              · exact ⟨le_rfl, hlt10.le⟩⟩⟩
  obtain ⟨v, hv_ne, hv_perp, hv_q⟩ := exists_tangent_halfspace_of_gap_ge_pi (p i) q
    e₁ e₂ he1 he2 hae1 hae2 he12 θ hθ_cos hθ_sin hgap_exist
  apply hunshift
  refine ⟨v, hv_ne, hv_perp, fun j hj => ?_⟩
  let m := e.symm ⟨j, hj⟩
  have hqm : q m = p j := by simp [q, m]
  rw [← hqm]
  exact hv_q m

/-- Every cyclic consecutive tangent-angle gap around an unshiftable vertex is strictly `< π`. -/
theorem unshiftable_consecutive_angle_lt_pi {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ}
    {i : Fin n} (hunshift : ¬ IsShiftable p u i)
    (e₁ e₂ : Danzer17.E3) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (hae1 : inner ℝ (p i).1 e₁ = 0) (hae2 : inner ℝ (p i).1 e₂ = 0) (he12 : inner ℝ e₁ e₂ = 0)
    {k : ℕ} (hk : 1 ≤ k) (b : Fin k → Fin n)
    (_hb_nbr : ∀ m : Fin k, b m ∈ contactNeighbors p u i)
    (hb_surj : ∀ j ∈ contactNeighbors p u i, ∃ m : Fin k, b m = j)
    (θ : Fin k → ℝ)
    (hθ_mem : ∀ m : Fin k, θ m ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hθ_cos : ∀ m : Fin k, Real.cos (θ m) = inner ℝ (sphericalTangent (p i) (p (b m))) e₁ /
      ‖sphericalTangent (p i) (p (b m))‖)
    (hθ_sin : ∀ m : Fin k, Real.sin (θ m) = inner ℝ (sphericalTangent (p i) (p (b m))) e₂ /
      ‖sphericalTangent (p i) (p (b m))‖)
    (hθ_mono : ∀ m₁ m₂ : Fin k, m₁ < m₂ → θ m₁ ≤ θ m₂) :
    (∀ m : Fin k, (hm1_lt : m.1 + 1 < k) → θ ⟨m.1 + 1, hm1_lt⟩ - θ m < Real.pi) ∧
    2 * Real.pi + θ ⟨0, hk⟩ - θ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ < Real.pi := by
  let q : Fin k → UnitSphere := fun m => p (b m)
  constructor
  · intro m hm1_lt
    by_contra hge
    push Not at hge
    have hgap_exist : ∃ φ : ℝ, ∀ r : Fin k, Real.cos (θ r - φ) ≤ 0 := by
      apply exists_angle_all_cos_nonpos_of_gap hk θ hθ_mem
      have hθ_lt : θ m < θ ⟨m.1 + 1, hm1_lt⟩ := by linarith [Real.pi_pos]
      refine Or.inr ⟨m, ⟨m.1 + 1, hm1_lt⟩, hθ_lt, Or.inl ⟨hge, fun r => ?_⟩⟩
      by_cases hrm : r ≤ m
      · exact Or.inl (by
          rcases eq_or_lt_of_le hrm with rfl | hlt; exact le_rfl; exact hθ_mono r m hlt)
      · have hm1_le : ⟨m.1 + 1, hm1_lt⟩ ≤ r := Fin.mk_le_mk.mpr (by omega)
        exact Or.inr (by
          rcases eq_or_lt_of_le hm1_le with heq | hlt
          · rw [← heq]
          · exact hθ_mono _ r hlt)
    obtain ⟨v, hv_ne, hv_perp, hv_q⟩ := exists_tangent_halfspace_of_gap_ge_pi (p i) q
      e₁ e₂ he1 he2 hae1 hae2 he12 θ hθ_cos hθ_sin hgap_exist
    apply hunshift
    refine ⟨v, hv_ne, hv_perp, fun j hj => ?_⟩
    obtain ⟨m', rfl⟩ := hb_surj j hj
    exact hv_q m'
  · by_contra hge
    push Not at hge
    have hgap_exist : ∃ φ : ℝ, ∀ r : Fin k, Real.cos (θ r - φ) ≤ 0 := by
      apply exists_angle_all_cos_nonpos_of_gap hk θ hθ_mem
      let i0 : Fin k := ⟨0, hk⟩
      let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
      by_cases heq : θ i0 = θ ilast
      · left
        intro r
        have hr0 : θ i0 ≤ θ r := by
          rcases eq_or_lt_of_le (Fin.mk_le_mk.mpr (Nat.zero_le r.1) : i0 ≤ r) with h | h
          · rw [show i0 = r from Fin.ext (congrArg Fin.val h)]
          · exact hθ_mono i0 r h
        have hrl : θ r ≤ θ ilast := by
          have hle : r ≤ ilast := Fin.mk_le_mk.mpr (by have := r.2; omega)
          rcases eq_or_lt_of_le hle with h | h
          · rw [show r = ilast from Fin.ext (congrArg Fin.val h)]
          · exact hθ_mono r ilast h
        have hreq : θ r = θ i0 := le_antisymm (hrl.trans heq.symm.le) hr0
        rw [hreq]
        dsimp [i0]
        rw [sub_add_cancel_left, Real.cos_neg, Real.cos_pi]
        norm_num
      · right
        have hlt0last : θ i0 < θ ilast := lt_of_le_of_ne (by
          by_cases h0last : i0 = ilast
          · rw [h0last]
          · exact hθ_mono i0 ilast (lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le ilast.1)) h0last)) heq
        refine ⟨i0, ilast, hlt0last, Or.inr ⟨by linarith, fun r => ?_⟩⟩
        constructor
        · rcases eq_or_lt_of_le (Fin.mk_le_mk.mpr (Nat.zero_le r.1) : i0 ≤ r) with h | h
          · rw [show i0 = r from Fin.ext (congrArg Fin.val h)]
          · exact hθ_mono i0 r h
        · have hle : r ≤ ilast := Fin.mk_le_mk.mpr (by have := r.2; omega)
          rcases eq_or_lt_of_le hle with h | h
          · rw [show r = ilast from Fin.ext (congrArg Fin.val h)]
          · exact hθ_mono r ilast h
    obtain ⟨v, hv_ne, hv_perp, hv_q⟩ := exists_tangent_halfspace_of_gap_ge_pi (p i) q
      e₁ e₂ he1 he2 hae1 hae2 he12 θ hθ_cos hθ_sin hgap_exist
    apply hunshift
    refine ⟨v, hv_ne, hv_perp, fun j hj => ?_⟩
    obtain ⟨m', rfl⟩ := hb_surj j hj
    exact hv_q m'

/-- If vertex `v` is unshiftable of degree `3` (`0 < u < 1`), no neighbor `x ∈ N(v)` can be
adjacent to both other neighbors `y, z ∈ N(v)`. -/
theorem unshiftable_deg3_neighbor_at_most_one_edge {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {v x y z : Fin n}
    (hdeg : contactDeg p u v = 3) (hunshift : ¬ IsShiftable p u v)
    (hxv : x ∈ contactNeighbors p u v)
    (hyv : y ∈ contactNeighbors p u v)
    (hzv : z ∈ contactNeighbors p u v)
    (hxy_ne : x ≠ y) (hxz_ne : x ≠ z) (hyz_ne : y ≠ z)
    (hxy : inner ℝ (p x).1 (p y).1 = u)
    (hxz : inner ℝ (p x).1 (p z).1 = u) : False := by
  have hvx : inner ℝ (p v).1 (p x).1 = u := (mem_contactNeighbors_iff.mp hxv).2
  have hvy : inner ℝ (p v).1 (p y).1 = u := (mem_contactNeighbors_iff.mp hyv).2
  have hvz : inner ℝ (p v).1 (p z).1 = u := (mem_contactNeighbors_iff.mp hzv).2
  let w : Danzer17.E3 := -sphericalTangent (p v) (p x)
  have hw_perp : inner ℝ (p v).1 w = 0 := by
    simp only [w, inner_neg_right, sphericalTangent, inner_sub_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, (p v).2]
    ring
  have hwx : inner ℝ (p x).1 w = -(1 - u ^ 2) := by
    simp only [w, inner_neg_right, sphericalTangent, inner_sub_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, (p x).2, real_inner_comm (p v).1 (p x).1, hvx]
    ring
  have hwy : inner ℝ (p y).1 w = -(u * (1 - u)) := by
    simp only [w, inner_neg_right, sphericalTangent, inner_sub_right, real_inner_smul_right,
      real_inner_comm (p x).1 (p y).1, hxy, real_inner_comm (p v).1 (p y).1, hvx, hvy]
    ring
  have hwz : inner ℝ (p z).1 w = -(u * (1 - u)) := by
    simp only [w, inner_neg_right, sphericalTangent, inner_sub_right, real_inner_smul_right,
      real_inner_comm (p x).1 (p z).1, hxz, real_inner_comm (p v).1 (p z).1, hvx, hvz]
    ring
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hwx
    nlinarith
  have hsub : {x, y, z} = contactNeighbors p u v := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha1
      · exact hxv
      · rcases Finset.mem_insert.mp ha1 with rfl | ha2
        · exact hyv
        · rw [Finset.mem_singleton.mp ha2]; exact hzv
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact hdeg.le
      · simp [hyz_ne]
      · simp [hxy_ne, hxz_ne]
  apply hunshift
  refine ⟨w, hw_ne, hw_perp, fun j hj => ?_⟩
  rw [← hsub] at hj
  rcases Finset.mem_insert.mp hj with rfl | hj1
  · rw [hwx]; nlinarith
  · rcases Finset.mem_insert.mp hj1 with rfl | hj2
    · rw [hwy]; nlinarith
    · rw [Finset.mem_singleton.mp hj2, hwz]; nlinarith

/-! ## Contact Graph Connected Components & Hemisphere Escape -/

/-- Reflexive-transitive closure of contact adjacency at threshold `u`. -/
def ContactReachable {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (fun i j => j ∈ contactNeighbors p u i)

theorem contactReachable_refl {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ} (i : Fin n) :
    ContactReachable p u i i := Relation.ReflTransGen.refl

theorem contactReachable_symm {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ} {i j : Fin n}
    (h : ContactReachable p u i j) : ContactReachable p u j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (contactNeighbors_symm.mp hab)) ih

theorem contactReachable_trans {n : ℕ} {p : Fin n → UnitSphere} {u : ℝ} {i j k : Fin n}
    (hij : ContactReachable p u i j) (hjk : ContactReachable p u j k) :
    ContactReachable p u i k := Relation.ReflTransGen.trans hij hjk

/-- Predicate characterizing a connected component `C` of `activeVertices p u`. -/
def IsContactComponent {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) (C : Finset (Fin n)) : Prop :=
  C.Nonempty ∧
  (∀ i ∈ C, i ∈ activeVertices p u) ∧
  (∀ i ∈ C, ∀ j ∈ contactNeighbors p u i, j ∈ C) ∧
  (∀ i ∈ C, ∀ j ∈ C, ContactReachable p u i j)

theorem exists_contactComponent_of_active {n : ℕ} (p : Fin n → UnitSphere) (u : ℝ) {i : Fin n}
    (hi : i ∈ activeVertices p u) :
    ∃ C : Finset (Fin n), i ∈ C ∧ IsContactComponent p u C := by
  classical
  let C : Finset (Fin n) := Finset.univ.filter fun j => ContactReachable p u i j
  refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, contactReachable_refl i⟩, ?_⟩
  refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, contactReachable_refl i⟩⟩, ?_, ?_, ?_⟩
  · intro j hj
    have hreach := (Finset.mem_filter.mp hj).2
    by_cases hij : i = j
    · subst hij; exact hi
    · cases Relation.ReflTransGen.cases_tail hreach with
      | inl h => exact absurd h (Ne.symm hij)
      | inr h =>
        rcases h with ⟨k, _, hkj⟩
        exact mem_activeVertices_iff.mpr (Finset.card_pos.mpr ⟨k, contactNeighbors_symm.mp hkj⟩)
  · intro a ha b hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      contactReachable_trans (Finset.mem_filter.mp ha).2 (Relation.ReflTransGen.single hab)⟩
  · intro a ha b hb
    exact contactReachable_trans (contactReachable_symm (Finset.mem_filter.mp ha).2)
      (Finset.mem_filter.mp hb).2

/-- **Hemisphere escape**: on a minimal-edge optimal `17`-point configuration, NO active contact
component `C` can be contained in a closed hemisphere `{x | 0 ≤ ⟪x, w⟫}` (`w ≠ 0`). -/
theorem hemisphere_escape_of_component {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {C : Finset (Fin 17)} (hC : IsContactComponent p uOpt17 C) :
    ∀ w : Danzer17.E3, w ≠ 0 → ∃ i ∈ C, inner ℝ (p i).1 w < 0 := by
  classical
  intro w hw_ne
  have hu0 : 0 < uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu1 : uOpt17 < 1 := by
    have : Danzer17.uD ≤ 629 / 1000 := uOpt17_bounds.2.2.2
    linarith [uOpt17_bounds.2.1]
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  let w0 : Danzer17.E3 := (‖w‖)⁻¹ • w
  have hw0_norm : ‖w0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  by_contra hnot
  push Not at hnot
  have hnn : ∀ i ∈ C, 0 ≤ inner ℝ (p i).1 w0 := fun i hi => by
    dsimp [w0]
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg w)) (hnot i hi)
  by_cases hzero : ∃ i ∈ C, inner ℝ (p i).1 w0 = 0
  · obtain ⟨i, hiC, hiz⟩ := hzero
    apply minEdge_optimal17_unshiftable hp i (hC.2.1 i hiC)
    refine ⟨-w0, ?_, by rw [inner_neg_right, hiz, neg_zero], fun j hj => ?_⟩
    · intro h0
      have h0' : w0 = 0 := neg_eq_zero.mp h0
      rw [h0', norm_zero] at hw0_norm
      norm_num at hw0_norm
    · rw [inner_neg_right, neg_nonpos]
      exact hnn j (hC.2.2.1 i hiC j hj)
  · push Not at hzero
    have hpos : ∀ i ∈ C, 0 < inner ℝ (p i).1 w0 := fun i hi =>
      lt_of_le_of_ne (hnn i hi) (Ne.symm (hzero i hi))
    let a : Fin 17 → ℝ := fun i => inner ℝ (p i).1 w0
    have ha_le1 : ∀ i : Fin 17, |a i| ≤ 1 := fun i => by
      have h := abs_real_inner_le_norm (p i).1 w0
      rwa [(p i).2, hw0_norm, mul_one] at h
    -- Non-contact pairs where at least one endpoint lies in `C`
    let crossPairs : Finset (Fin 17 × Fin 17) :=
      Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧ (ij.1 ∈ C ∨ ij.2 ∈ C) ∧
        ij.2 ∉ contactNeighbors p uOpt17 ij.1
    -- For contact pairs (i, j) inside C: 0 < 2 * uOpt17 * (1 - uOpt17) * (a i + a j)
    let edgePairs : Finset (Fin 17 × Fin 17) :=
      Finset.univ.filter fun ij => ij.1 ∈ C ∧ ij.2 ∈ contactNeighbors p uOpt17 ij.1
    have hedge_nonempty : edgePairs.Nonempty := by
      obtain ⟨i0, hi0⟩ := hC.1
      have hdeg := mem_activeVertices_iff.mp (hC.2.1 i0 hi0)
      obtain ⟨j0, hj0⟩ := Finset.card_pos.mp hdeg
      exact ⟨(i0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hj0⟩⟩
    -- Require:
    -- 1. t < 1/2 (so N_i = ‖p i - t • w0‖ ≥ 1 - t > 1/2 > 0)
    -- 2. For every (i, j) ∈ edgePairs: t * (40 : ℝ) < 2 * uOpt17 * (1 - uOpt17) * (a i + a j)
    --    and t * (a i + a j) < uOpt17 (so numerator u - t(a_i+a_j) + t^2 > 0)
    -- 3. For every (i, j) ∈ crossPairs: t * (3 : ℝ) < (uOpt17 - inner (p i) (p j)) / 2
    have hB_edge : ∀ ij ∈ edgePairs, 0 < min (uOpt17 * (1 - uOpt17) * (a ij.1 + a ij.2) / 20) (uOpt17 / 4) := by
      intro ij hij
      have h1 : ij.1 ∈ C := (Finset.mem_filter.mp hij).2.1
      have h2 : ij.2 ∈ C := hC.2.2.1 ij.1 h1 ij.2 (Finset.mem_filter.mp hij).2.2
      have ha12 : 0 < a ij.1 + a ij.2 := add_pos (hpos _ h1) (hpos _ h2)
      exact lt_min (by positivity) (by positivity)
    have hB_cross : ∀ ij ∈ crossPairs, 0 < (uOpt17 - inner ℝ (p ij.1).1 (p ij.2).1) / 6 := by
      intro ij hij
      have hf := Finset.mem_filter.mp hij
      have hle := hcode ij.1 ij.2 hf.2.1
      have hne : inner ℝ (p ij.1).1 (p ij.2).1 ≠ uOpt17 := fun heq =>
        hf.2.2.2 (mem_contactNeighbors_iff.mpr ⟨hf.2.1.symm, heq⟩)
      exact div_pos (sub_pos.mpr (lt_of_le_of_ne hle hne)) (by norm_num)
    obtain ⟨t1, ht1_pos, ht1_top, ht1_edge⟩ := exists_pos_lt_finset edgePairs hB_edge (1 / 2) (by norm_num)
    obtain ⟨t2, ht2_pos, _ht2_top, ht2_cross⟩ := exists_pos_lt_finset crossPairs hB_cross (1 / 2) (by norm_num)
    set t := min t1 t2
    have ht_pos : 0 < t := lt_min ht1_pos ht2_pos
    have ht_half : t < 1 / 2 := (min_le_left _ _).trans_lt ht1_top
    let shiftVec : Fin 17 → Danzer17.E3 := fun i => (p i).1 - t • w0
    have hN_ge : ∀ i : Fin 17, 1 - t ≤ ‖shiftVec i‖ := fun i => by
      have := norm_sub_norm_le (p i).1 (t • w0)
      rw [(p i).2, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hw0_norm, mul_one] at this
      linarith
    have hN_pos : ∀ i : Fin 17, 0 < ‖shiftVec i‖ := fun i => by linarith [hN_ge i]
    have hsv_ne : ∀ i : Fin 17, shiftVec i ≠ 0 := fun i => norm_ne_zero_iff.mp (hN_pos i).ne'
    let q : Fin 17 → UnitSphere := fun i =>
      if i ∈ C then normalizeUnitSphere (shiftVec i) (hsv_ne i) else p i
    have hN_sq : ∀ i : Fin 17, ‖shiftVec i‖ ^ 2 = 1 - 2 * t * a i + t ^ 2 := fun i => by
      rw [← real_inner_self_eq_norm_sq]
      simp only [shiftVec, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, (p i).2, real_inner_self_eq_norm_sq, hw0_norm,
        real_inner_comm (p i).1 w0]
      dsimp [a]
      ring
    have hedge_lt : ∀ ij ∈ edgePairs, inner ℝ (q ij.1).1 (q ij.2).1 < uOpt17 := by
      intro ij hij
      have h1 : ij.1 ∈ C := (Finset.mem_filter.mp hij).2.1
      have h2 : ij.2 ∈ C := hC.2.2.1 ij.1 h1 ij.2 (Finset.mem_filter.mp hij).2.2
      have hdot : inner ℝ (p ij.1).1 (p ij.2).1 = uOpt17 := (mem_contactNeighbors_iff.mp (Finset.mem_filter.mp hij).2.2).2
      have hqi : (q ij.1).1 = ‖shiftVec ij.1‖⁻¹ • shiftVec ij.1 := by simp [q, h1, normalizeUnitSphere]
      have hqj : (q ij.2).1 = ‖shiftVec ij.2‖⁻¹ • shiftVec ij.2 := by simp [q, h2, normalizeUnitSphere]
      rw [hqi, hqj, real_inner_smul_left, real_inner_smul_right]
      have hnum : inner ℝ (shiftVec ij.1) (shiftVec ij.2) =
          uOpt17 - t * (a ij.1 + a ij.2) + t ^ 2 := by
        simp only [shiftVec, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, hw0_norm, hdot, real_inner_comm (p ij.2).1 w0]
        dsimp [a]
        ring
      have hni := hN_pos ij.1
      have hnj := hN_pos ij.2
      have ht_min : t < min (uOpt17 * (1 - uOpt17) * (a ij.1 + a ij.2) / 20) (uOpt17 / 4) :=
        (min_le_left t1 t2).trans_lt (ht1_edge ij hij)
      have ht_20 : t < uOpt17 * (1 - uOpt17) * (a ij.1 + a ij.2) / 20 :=
        ht_min.trans_le (min_le_left _ _)
      have ht_u4 : t < uOpt17 / 4 := ht_min.trans_le (min_le_right _ _)
      have ha12_le : a ij.1 + a ij.2 ≤ 2 := by linarith only [(abs_le.mp (ha_le1 ij.1)).2, (abs_le.mp (ha_le1 ij.2)).2]
      have ha1_le : |a ij.1| ≤ 1 := ha_le1 ij.1
      have ha2_le : |a ij.2| ≤ 1 := ha_le1 ij.2
      have ha1a2 : |a ij.1 * a ij.2| ≤ 1 := by
        rw [abs_mul]
        nlinarith only [ha1_le, ha2_le, abs_nonneg (a ij.1), abs_nonneg (a ij.2)]
      have hnum_nn : 0 ≤ inner ℝ (shiftVec ij.1) (shiftVec ij.2) := by
        rw [hnum]
        have hta : t * (a ij.1 + a ij.2) ≤ 2 * t := by nlinarith only [ht_pos, ha12_le]
        linarith only [hu0, hta, ht_u4, sq_nonneg t]
      have hdiff_sq : (inner ℝ (shiftVec ij.1) (shiftVec ij.2)) ^ 2 <
          (uOpt17 * ‖shiftVec ij.1‖ * ‖shiftVec ij.2‖) ^ 2 := by
        have hsq_eq : (uOpt17 * ‖shiftVec ij.1‖ * ‖shiftVec ij.2‖) ^ 2 -
            (inner ℝ (shiftVec ij.1) (shiftVec ij.2)) ^ 2 =
            2 * uOpt17 * (1 - uOpt17) * (a ij.1 + a ij.2) * t +
              t ^ 2 * (uOpt17 ^ 2 * (2 + 4 * a ij.1 * a ij.2) - (2 * uOpt17 + (a ij.1 + a ij.2) ^ 2) +
                2 * (1 - uOpt17 ^ 2) * (a ij.1 + a ij.2) * t - (1 - uOpt17 ^ 2) * t ^ 2) := by
          rw [show (uOpt17 * ‖shiftVec ij.1‖ * ‖shiftVec ij.2‖) ^ 2 =
            uOpt17 ^ 2 * ‖shiftVec ij.1‖ ^ 2 * ‖shiftVec ij.2‖ ^ 2 by ring,
            hN_sq ij.1, hN_sq ij.2, hnum]
          ring
        have ha_prod_lb : -1 ≤ a ij.1 * a ij.2 := (abs_le.mp ha1a2).1
        have ha_pos12 : 0 < a ij.1 + a ij.2 := add_pos (hpos _ h1) (hpos _ h2)
        have ha_sum_sq : (a ij.1 + a ij.2) ^ 2 ≤ 4 := by nlinarith only [ha_pos12, ha12_le]
        have hu_sq : uOpt17 ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
        have h1m_u2 : 0 ≤ 1 - uOpt17 ^ 2 := sub_nonneg.mpr hu_sq
        have hcoef_lb : -10 ≤ uOpt17 ^ 2 * (2 + 4 * a ij.1 * a ij.2) -
            (2 * uOpt17 + (a ij.1 + a ij.2) ^ 2) +
            2 * (1 - uOpt17 ^ 2) * (a ij.1 + a ij.2) * t - (1 - uOpt17 ^ 2) * t ^ 2 := by
          have h1' : 0 ≤ 2 * (1 - uOpt17 ^ 2) * (a ij.1 + a ij.2) * t :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1m_u2) ha_pos12.le) ht_pos.le
          have ht_sq_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht_pos, ht_half]
          have h2' : -1 ≤ -((1 - uOpt17 ^ 2) * t ^ 2) := by
            have : (1 - uOpt17 ^ 2) * t ^ 2 ≤ 1 * 1 := by
              have h1m_le1 : 1 - uOpt17 ^ 2 ≤ 1 := by linarith only [sq_nonneg uOpt17]
              nlinarith only [h1m_u2, h1m_le1, sq_nonneg t, ht_sq_le1]
            linarith only [this]
          have h3' : -2 ≤ uOpt17 ^ 2 * (2 + 4 * a ij.1 * a ij.2) := by
            have h3a : 0 ≤ 2 * (1 - uOpt17 ^ 2) + 4 * uOpt17 ^ 2 * (1 + a ij.1 * a ij.2) :=
              add_nonneg (mul_nonneg (by norm_num) h1m_u2)
                (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg uOpt17)) (by linarith only [ha_prod_lb]))
            linarith only [h3a]
          have h4' : -6 ≤ -(2 * uOpt17 + (a ij.1 + a ij.2) ^ 2) := by
            linarith only [hu1, ha_sum_sq]
          linarith only [h1', h2', h3', h4']
        have hb_mul : 20 * t < uOpt17 * (1 - uOpt17) * (a ij.1 + a ij.2) := by linarith only [ht_20]
        have hmul : 20 * t ^ 2 < uOpt17 * (1 - uOpt17) * (a ij.1 + a ij.2) * t := by
          nlinarith only [hb_mul, ht_pos]
        have hquad_pos : 0 < 2 * uOpt17 * (1 - uOpt17) * (a ij.1 + a ij.2) * t + t ^ 2 * (-10) := by
          linarith only [hmul, pow_pos ht_pos 2]
        have hprod_t2 : t ^ 2 * (-10) ≤ t ^ 2 * (uOpt17 ^ 2 * (2 + 4 * a ij.1 * a ij.2) -
            (2 * uOpt17 + (a ij.1 + a ij.2) ^ 2) +
            2 * (1 - uOpt17 ^ 2) * (a ij.1 + a ij.2) * t - (1 - uOpt17 ^ 2) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hcoef_lb (sq_nonneg t)
        linarith only [hsq_eq, hquad_pos, hprod_t2]
      have hprod_lt : inner ℝ (shiftVec ij.1) (shiftVec ij.2) < uOpt17 * ‖shiftVec ij.1‖ * ‖shiftVec ij.2‖ := by
        nlinarith only [hdiff_sq, hnum_nn, mul_pos (mul_pos hu0 hni) hnj]
      rw [← mul_assoc]
      calc ‖shiftVec ij.1‖⁻¹ * ‖shiftVec ij.2‖⁻¹ * inner ℝ (shiftVec ij.1) (shiftVec ij.2)
          = inner ℝ (shiftVec ij.1) (shiftVec ij.2) / (‖shiftVec ij.1‖ * ‖shiftVec ij.2‖) := by
              ring
        _ < (uOpt17 * ‖shiftVec ij.1‖ * ‖shiftVec ij.2‖) / (‖shiftVec ij.1‖ * ‖shiftVec ij.2‖) :=
              div_lt_div_of_pos_right hprod_lt (mul_pos hni hnj)
        _ = uOpt17 := by field_simp [hni.ne', hnj.ne']
    have hcross_lt : ∀ ij ∈ crossPairs, inner ℝ (q ij.1).1 (q ij.2).1 < uOpt17 := by
      intro ij hij
      have ht_c : t < (uOpt17 - inner ℝ (p ij.1).1 (p ij.2).1) / 6 :=
        (min_le_right _ _).trans_lt (ht2_cross ij hij)
      have ht_6 : 6 * t < uOpt17 - inner ℝ (p ij.1).1 (p ij.2).1 := by linarith
      have hdenom_lb : ∀ k : Fin 17, (1 - t : ℝ) ≤ (if k ∈ C then ‖shiftVec k‖ else 1) := fun k => by
        split_ifs
        · exact hN_ge k
        · linarith
      have hnum_ub : inner ℝ (if ij.1 ∈ C then shiftVec ij.1 else (p ij.1).1)
          (if ij.2 ∈ C then shiftVec ij.2 else (p ij.2).1) ≤ inner ℝ (p ij.1).1 (p ij.2).1 + 2 * t + t ^ 2 := by
        split_ifs
        · simp only [shiftVec, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right]
          rw [real_inner_self_eq_norm_sq, hw0_norm]
          have h1' : -1 ≤ inner ℝ (p ij.1).1 w0 := (abs_le.mp (ha_le1 ij.1)).1
          have h2' : -1 ≤ inner ℝ (p ij.2).1 w0 := (abs_le.mp (ha_le1 ij.2)).1
          rw [real_inner_comm (p ij.2).1 w0]
          nlinarith only [ht_pos, h1', h2']
        · simp only [shiftVec, inner_sub_left, real_inner_smul_left]
          have hb : inner ℝ w0 (p ij.2).1 ≥ -1 := by
            have h := (abs_le.mp (abs_real_inner_le_norm w0 (p ij.2).1)).1
            rwa [hw0_norm, (p ij.2).2, mul_one] at h
          nlinarith [sq_nonneg t]
        · simp only [shiftVec, inner_sub_right, real_inner_smul_right]
          have ha' : inner ℝ (p ij.1).1 w0 ≥ -1 := by
            have h := (abs_le.mp (abs_real_inner_le_norm (p ij.1).1 w0)).1
            rwa [(p ij.1).2, hw0_norm, mul_one] at h
          nlinarith [sq_nonneg t]
        · nlinarith [sq_nonneg t]
      let d1 : ℝ := if ij.1 ∈ C then ‖shiftVec ij.1‖ else 1
      let d2 : ℝ := if ij.2 ∈ C then ‖shiftVec ij.2‖ else 1
      have hd1_pos : 0 < d1 := by dsimp [d1]; split_ifs <;> [exact hN_pos _; exact one_pos]
      have hd2_pos : 0 < d2 := by dsimp [d2]; split_ifs <;> [exact hN_pos _; exact one_pos]
      have hd_lb : 1 - 2 * t ≤ d1 * d2 := by
        have hd1 : 1 - t ≤ d1 := hdenom_lb ij.1
        have hd2 : 1 - t ≤ d2 := hdenom_lb ij.2
        nlinarith only [hd1, hd2, ht_half, sq_nonneg t]
      have hq_eq : inner ℝ (q ij.1).1 (q ij.2).1 =
          inner ℝ (if ij.1 ∈ C then shiftVec ij.1 else (p ij.1).1)
            (if ij.2 ∈ C then shiftVec ij.2 else (p ij.2).1) / (d1 * d2) := by
        dsimp [q, d1, d2]
        split_ifs <;> simp [normalizeUnitSphere, real_inner_smul_left, real_inner_smul_right] <;> ring
      rw [hq_eq, div_lt_iff₀ (mul_pos hd1_pos hd2_pos)]
      have ht_sq_le : t ^ 2 ≤ t := by nlinarith
      have h_rhs : uOpt17 * (1 - 2 * t) ≤ uOpt17 * (d1 * d2) :=
        mul_le_mul_of_nonneg_left hd_lb hu0.le
      nlinarith
    have hq_code : IsSphericalCode q uOpt17 := by
      intro i j hij
      by_cases hiC : i ∈ C
      · by_cases hj : j ∈ contactNeighbors p uOpt17 i
        · exact (hedge_lt (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiC, hj⟩)).le
        · exact (hcross_lt (i, j) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hij, Or.inl hiC, hj⟩)).le
      · by_cases hjC : j ∈ C
        · have hni : i ∉ contactNeighbors p uOpt17 j := fun h => hiC (hC.2.2.1 j hjC i h)
          rw [real_inner_comm]
          exact (hcross_lt (j, i) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hij.symm, Or.inl hjC, hni⟩)).le
        · simp [q, hiC, hjC]
          exact hcode i j hij
    -- Strictly fewer edges because at least `hedge_nonempty` broke and no new edges formed:
    have hdeg_le : ∀ i : Fin 17, contactDeg q uOpt17 i ≤ contactDeg p uOpt17 i := by
      intro i
      apply Finset.card_le_card
      intro j hj
      obtain ⟨hji, hdot⟩ := mem_contactNeighbors_iff.mp hj
      by_cases hiC : i ∈ C
      · by_cases hjnbr : j ∈ contactNeighbors p uOpt17 i
        · exact hjnbr
        · exfalso
          exact (hcross_lt (i, j) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hji.symm, Or.inl hiC, hjnbr⟩)).ne hdot
      · by_cases hjC : j ∈ C
        · have hni : i ∉ contactNeighbors p uOpt17 j := fun h => hiC (hC.2.2.1 j hjC i h)
          exfalso
          rw [real_inner_comm] at hdot
          exact (hcross_lt (j, i) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hji, Or.inl hjC, hni⟩)).ne hdot
        · exact mem_contactNeighbors_iff.mpr ⟨hji, by simpa [q, hiC, hjC] using hdot⟩
    obtain ⟨⟨i0, j0⟩, hmem0⟩ := hedge_nonempty
    have hlt_i0 : contactDeg q uOpt17 i0 < contactDeg p uOpt17 i0 := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j0, (Finset.mem_filter.mp hmem0).2.2, fun hj0 => ?_⟩
        exact (hedge_lt (i0, j0) hmem0).ne (mem_contactNeighbors_iff.mp hj0).2
      · intro j hj
        obtain ⟨hji, hdot⟩ := mem_contactNeighbors_iff.mp hj
        by_cases hjnbr : j ∈ contactNeighbors p uOpt17 i0
        · exact hjnbr
        · exfalso
          exact (hcross_lt (i0, j) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hji.symm, Or.inl (Finset.mem_filter.mp hmem0).2.1, hjnbr⟩)).ne hdot
    have hq_cnt : contactEdgeCount q uOpt17 < contactEdgeCount p uOpt17 :=
      Finset.sum_lt_sum (fun i _ => hdeg_le i) ⟨i0, Finset.mem_univ i0, hlt_i0⟩
    have hq_opt : IsOptimal17 q := (isOptimal17_iff_isSphericalCode q).mpr hq_code
    exact hq_cnt.not_ge (hp.2 q hq_opt)

private theorem continuous_finset_sup' {α : Type*} (S : Finset α)
    (f : α → Danzer17.E3 → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) (hS : S.Nonempty) :
    Continuous (fun w : Danzer17.E3 => S.sup' hS (fun a => f a w)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · have hfn : (fun w => (insert a s).sup' hS (fun x => f x w)) =
          fun w => max (f a w) (s.sup' hs (fun x => f x w)) := by
        ext w
        apply le_antisymm
        · apply Finset.sup'_le
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact le_max_left _ _
          · exact (Finset.le_sup' (fun x => f x w) hxs).trans (le_max_right _ _)
        · exact max_le (Finset.le_sup' (fun x => f x w) (Finset.mem_insert_self a s))
            (Finset.sup'_le _ _ fun x hxs => Finset.le_sup' (fun x => f x w) (Finset.mem_insert_of_mem hxs))
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) hs)
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs_empty
      have hfn : (fun w => (insert a (∅ : Finset α)).sup' hS (fun x => f x w)) = fun w => f a w := by
        ext w
        simp
      rw [hfn]
      exact hf a (Finset.mem_insert_self a ∅)

private theorem continuous_finset_inf' {α : Type*} (S : Finset α)
    (f : α → Danzer17.E3 → ℝ) (hf : ∀ a ∈ S, Continuous (f a)) (hS : S.Nonempty) :
    Continuous (fun w : Danzer17.E3 => S.inf' hS (fun a => f a w)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hs : s.Nonempty
    · have hfn : (fun w => (insert a s).inf' hS (fun x => f x w)) =
          fun w => min (f a w) (s.inf' hs (fun x => f x w)) := by
        ext w
        apply le_antisymm
        · exact le_min (Finset.inf'_le (fun x => f x w) (Finset.mem_insert_self a s))
            (Finset.le_inf' _ _ fun x hxs => Finset.inf'_le (fun x => f x w) (Finset.mem_insert_of_mem hxs))
        · apply Finset.le_inf'
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (Finset.inf'_le (fun x => f x w) hxs)
      rw [hfn]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) hs)
    · have hs_empty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs_empty
      have hfn : (fun w => (insert a (∅ : Finset α)).inf' hS (fun x => f x w)) = fun w => f a w := by
        ext w
        simp
      rw [hfn]
      exact hf a (Finset.mem_insert_self a ∅)

/-- Uniform quantitative hemisphere escape margin for an active contact component `C`. -/
theorem hemisphere_escape_uniform {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {C : Finset (Fin 17)} (hC : IsContactComponent p uOpt17 C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : UnitSphere, ∃ i ∈ C, inner ℝ w.1 (p i).1 ≤ -ε := by
  let f : Danzer17.E3 → ℝ := fun w => C.inf' hC.1 (fun i => inner ℝ (p i).1 w)
  have hf_cont : Continuous f :=
    continuous_finset_inf' C (fun i w => inner ℝ (p i).1 w)
      (fun i _ => continuous_const.inner continuous_id) hC.1
  obtain ⟨i₀, _⟩ := hC.1
  have hS_ne : (Metric.sphere (0 : Danzer17.E3) 1).Nonempty :=
    ⟨(p i₀).1, mem_sphere_zero_iff_norm.mpr (p i₀).2⟩
  obtain ⟨wMax, hwMax_mem, hwMax_max⟩ :=
    (isCompact_sphere (0 : Danzer17.E3) 1).exists_isMaxOn hS_ne hf_cont.continuousOn
  have hwMax_norm : ‖wMax‖ = 1 := mem_sphere_zero_iff_norm.mp hwMax_mem
  have hwMax_ne : wMax ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwMax_norm; norm_num at hwMax_norm
  obtain ⟨i₁, hi1, hi1_lt⟩ := hemisphere_escape_of_component hp hC wMax hwMax_ne
  have hfMax_lt : f wMax < 0 := (Finset.inf'_le (fun i => inner ℝ (p i).1 wMax) hi1).trans_lt hi1_lt
  refine ⟨-f wMax, neg_pos.mpr hfMax_lt, fun w => ?_⟩
  have hw_mem : w.1 ∈ Metric.sphere (0 : Danzer17.E3) 1 :=
    mem_sphere_zero_iff_norm.mpr w.2
  have hw_le : f w.1 ≤ f wMax := hwMax_max hw_mem
  obtain ⟨i, hiC, hi_eq⟩ := Finset.exists_mem_eq_inf' hC.1 (fun i => inner ℝ (p i).1 w.1)
  refine ⟨i, hiC, ?_⟩
  rw [real_inner_comm]
  rw [← hi_eq]
  linarith

/-- A sufficiently small open ball around `0` lies strictly inside `conv(p(C))`. -/
theorem ball_subset_convexHull_of_component {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {C : Finset (Fin 17)} (hC : IsContactComponent p uOpt17 C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Danzer17.E3, ‖y‖ < ε →
      y ∈ convexHull ℝ ((C.image fun i => (p i).1) : Set Danzer17.E3) := by
  classical
  obtain ⟨ε, hε, hesc⟩ := hemisphere_escape_uniform hp hC
  refine ⟨ε, hε, fun y hy => ?_⟩
  by_contra hy_not
  let S_fin : Finset Danzer17.E3 := C.image fun i => (p i).1
  let S : Set Danzer17.E3 := (S_fin : Set Danzer17.E3)
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have hclosed : IsClosed (convexHull ℝ S) :=
    S_fin.finite_toSet.isClosed_convexHull ℝ
  obtain ⟨f, u, hfy, hfu⟩ := geometric_hahn_banach_point_closed hconv hclosed hy_not
  let w : Danzer17.E3 := (InnerProductSpace.toDual ℝ Danzer17.E3).symm f
  have hfw : ∀ x : Danzer17.E3, inner ℝ w x = f x := fun x =>
    InnerProductSpace.toDual_symm_apply
  have hw_ne : w ≠ 0 := by
    intro h0
    obtain ⟨i0, hi0⟩ := hC.1
    have hmem : (p i0).1 ∈ convexHull ℝ S :=
      subset_convexHull ℝ S (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i0, hi0, rfl⟩))
    have hlt := hfy.trans (hfu _ hmem)
    rw [← hfw, ← hfw, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  obtain ⟨i, hiC, hi_le⟩ := hesc (normalizeUnitSphere w hw_ne)
  have hwi_le : inner ℝ w (p i).1 ≤ -ε * ‖w‖ := by
    have hnorm_inv : (normalizeUnitSphere w hw_ne).1 = ‖w‖⁻¹ • w := rfl
    rw [hnorm_inv, real_inner_smul_left, inv_mul_le_iff₀ hw_norm_pos] at hi_le
    linarith
  have hmem : (p i).1 ∈ convexHull ℝ S :=
    subset_convexHull ℝ S (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hiC, rfl⟩))
  have hlt_pi : f y < f (p i).1 := hfy.trans (hfu _ hmem)
  rw [← hfw y, ← hfw (p i).1] at hlt_pi
  have hcs : -‖w‖ * ‖y‖ ≤ inner ℝ w y := by
    have h := (abs_le.mp (abs_real_inner_le_norm w y)).1
    linarith
  have hcontra : ε * ‖w‖ < ‖y‖ * ‖w‖ := by linarith
  have hlt_norm : ε < ‖y‖ := by nlinarith
  linarith

/-- In particular, `0 ∈ conv(p(C))` for every active connected component `C`. -/
theorem zero_mem_convexHull_of_component {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {C : Finset (Fin 17)} (hC : IsContactComponent p uOpt17 C) :
    (0 : Danzer17.E3) ∈ convexHull ℝ ((C.image fun i => (p i).1) : Set Danzer17.E3) := by
  obtain ⟨ε, hε, hball⟩ := ball_subset_convexHull_of_component hp hC
  exact hball 0 (by simpa using hε)

/-- **Far pair from `0 ∈ conv(p(C))`**: by Carathéodory in `ℝ³`, every subset whose convex hull
contains `0` contains two distinct points with inner product `≤ -1 / 3`. -/
theorem exists_far_pair_of_zero_mem_convexHull {n : ℕ} (p : Fin n → UnitSphere)
    {C : Finset (Fin n)}
    (hzero : (0 : Danzer17.E3) ∈ convexHull ℝ ((C.image fun i => (p i).1) : Set Danzer17.E3)) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ inner ℝ (p a).1 (p b).1 ≤ -(1 / 3 : ℝ) := by
  classical
  obtain ⟨ι, hfin, z, w, hz_sub, hz_ind, hw_pos, hw_sum, hz_zero⟩ :=
    eq_pos_convex_span_of_mem_convexHull hzero
  let : Fintype ι := hfin
  have hcard_le : Fintype.card ι ≤ 4 := by
    have h1 := hz_ind.card_le_finrank_succ
    have hsub : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ Danzer17.E3 :=
      Submodule.finrank_le _
    have h2 : Module.finrank ℝ Danzer17.E3 = 3 := finrank_euclideanSpace_fin
    omega
  have hidx_exists : ∀ k : ι, ∃ i ∈ C, (p i).1 = z k := fun k => by
    have hmem : z k ∈ (C.image fun i => (p i).1 : Set Danzer17.E3) := hz_sub ⟨k, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    exact hmem
  choose idx hidx_mem hidx_eq using hidx_exists
  have hidx_inj : Function.Injective idx := fun k₁ k₂ heq => by
    apply hz_ind.injective
    rw [← hidx_eq k₁, ← hidx_eq k₂, heq]
  have hz_norm : ∀ k : ι, inner ℝ (z k) (z k) = (1 : ℝ) := fun k => by
    rw [real_inner_self_eq_norm_sq, ← hidx_eq k, (p (idx k)).2]
    norm_num
  have hcard_ge_two : 2 ≤ Fintype.card ι := by
    by_contra hlt
    push Not at hlt
    have h01 : Fintype.card ι = 0 ∨ Fintype.card ι = 1 := by omega
    rcases h01 with h0 | h1
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hw_sum
      norm_num at hw_sum
    · obtain ⟨k₀, hk₀⟩ := Fintype.card_eq_one_iff.mp h1
      have huniq : Finset.univ = ({k₀} : Finset ι) := by
        ext k; simp [hk₀ k]
      rw [huniq, Finset.sum_singleton] at hw_sum hz_zero
      rw [hw_sum, one_smul] at hz_zero
      have hnorm0 := hz_norm k₀
      rw [hz_zero, inner_zero_left] at hnorm0
      norm_num at hnorm0
  by_contra hno
  push Not at hno
  have hoff_gt : ∀ k l : ι, k ≠ l → -(1 / 3 : ℝ) < inner ℝ (z k) (z l) := fun k l hkl => by
    rw [← hidx_eq k, ← hidx_eq l]
    exact hno (idx k) (hidx_mem k) (idx l) (hidx_mem l) (fun heq => hkl (hidx_inj heq))
  have hsum_sq_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * ∑ k : ι, w k ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := w)
    rw [hw_sum, one_pow, Finset.card_univ] at hcs
    exact hcs
  have hsum_sq_ge4 : (1 / 4 : ℝ) ≤ ∑ k : ι, w k ^ 2 := by
    have hle : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hcard_le
    nlinarith [Finset.sum_nonneg (fun k (_ : k ∈ (Finset.univ : Finset ι)) => sq_nonneg (w k))]
  have hzero_sq : (0 : ℝ) = ∑ k : ι, ∑ l : ι, w k * w l * inner ℝ (z k) (z l) := by
    have h0 : inner ℝ (∑ k : ι, w k • z k) (∑ l : ι, w l • z l) = 0 := by
      rw [hz_zero, inner_zero_left]
    rw [sum_inner] at h0
    simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right] at h0
    calc (0 : ℝ) = ∑ k : ι, ∑ l : ι, w k * (w l * inner ℝ (z k) (z l)) := h0.symm
      _ = ∑ k : ι, ∑ l : ι, w k * w l * inner ℝ (z k) (z l) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  let off : Finset (ι × ι) := Finset.univ.filter fun kl => kl.1 ≠ kl.2
  let diag : Finset (ι × ι) := Finset.univ.filter fun kl => kl.1 = kl.2
  have hoff_ne : off.Nonempty := by
    obtain ⟨k₀, k₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    exact ⟨(k₀, k₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  have hsplit : (∑ k : ι, ∑ l : ι, w k * w l * inner ℝ (z k) (z l)) =
      (∑ kl ∈ diag, w kl.1 * w kl.2 * inner ℝ (z kl.1) (z kl.2)) +
      (∑ kl ∈ off, w kl.1 * w kl.2 * inner ℝ (z kl.1) (z kl.2)) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun kl : ι × ι => kl.1 = kl.2)]
  have hdiag_eq : (∑ kl ∈ diag, w kl.1 * w kl.2 * inner ℝ (z kl.1) (z kl.2)) = ∑ k : ι, w k ^ 2 := by
    have hbij : diag = Finset.univ.image (fun k : ι => (k, k)) := by
      ext ⟨k, l⟩
      simp [diag, eq_comm]
    rw [hbij, Finset.sum_image]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hz_norm k]
      ring
    · intro k₁ _ k₂ _ h
      exact (Prod.mk.inj h).1
  have hoff_sum_w : (∑ kl ∈ off, w kl.1 * w kl.2) = 1 - ∑ k : ι, w k ^ 2 := by
    have hall : (∑ kl : ι × ι, w kl.1 * w kl.2) =
        (∑ kl ∈ diag, w kl.1 * w kl.2) + (∑ kl ∈ off, w kl.1 * w kl.2) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun kl : ι × ι => kl.1 = kl.2)
        (fun kl : ι × ι => w kl.1 * w kl.2)).symm
    have hdiag_w : (∑ kl ∈ diag, w kl.1 * w kl.2) = ∑ k : ι, w k ^ 2 := by
      have hbij : diag = Finset.univ.image (fun k : ι => (k, k)) := by
        ext ⟨k, l⟩; simp [diag, eq_comm]
      rw [hbij, Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ => by ring
      · intro k₁ _ k₂ _ h; exact (Prod.mk.inj h).1
    have htot : (∑ kl : ι × ι, w kl.1 * w kl.2) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hw_sum, mul_one, hw_sum]
    linarith
  have hoff_strict : (∑ kl ∈ off, (-(1 / 3 : ℝ)) * (w kl.1 * w kl.2)) <
      ∑ kl ∈ off, w kl.1 * w kl.2 * inner ℝ (z kl.1) (z kl.2) := by
    obtain ⟨kl₀, hkl0⟩ := hoff_ne
    refine Finset.sum_lt_sum (fun kl hkl => ?_) ⟨kl₀, hkl0, ?_⟩
    · have hmul_pos : 0 < w kl.1 * w kl.2 := mul_pos (hw_pos kl.1) (hw_pos kl.2)
      have hgt := hoff_gt kl.1 kl.2 (Finset.mem_filter.mp hkl).2
      nlinarith
    · have hmul_pos : 0 < w kl₀.1 * w kl₀.2 := mul_pos (hw_pos kl₀.1) (hw_pos kl₀.2)
      have hgt := hoff_gt kl₀.1 kl₀.2 (Finset.mem_filter.mp hkl0).2
      nlinarith
  have hoff_lhs : (∑ kl ∈ off, (-(1 / 3 : ℝ)) * (w kl.1 * w kl.2)) =
      -(1 / 3 : ℝ) * (1 - ∑ k : ι, w k ^ 2) := by
    rw [← Finset.mul_sum, hoff_sum_w]
  linarith

/-- If two unit vectors `p a` and `p b` share a unit contact neighbor `p x` at cosine `u`,
then `2 u² - 1 ≤ ⟪p a, p b⟫`. -/
theorem common_contact_neighbor_inner_ge {a b x : UnitSphere} {u : ℝ}
    (hax : inner ℝ a.1 x.1 = u) (hbx : inner ℝ b.1 x.1 = u) :
    2 * u ^ 2 - 1 ≤ inner ℝ a.1 b.1 := by
  let ta : Danzer17.E3 := a.1 - u • x.1
  let tb : Danzer17.E3 := b.1 - u • x.1
  have hta_sq : ‖ta‖ ^ 2 = 1 - u ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [ta, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, a.2, real_inner_self_eq_norm_sq, x.2,
      real_inner_comm a.1 x.1, hax]
    ring
  have htb_sq : ‖tb‖ ^ 2 = 1 - u ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [tb, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, b.2, real_inner_self_eq_norm_sq, x.2,
      real_inner_comm b.1 x.1, hbx]
    ring
  have hdot : inner ℝ ta tb = inner ℝ a.1 b.1 - u ^ 2 := by
    simp only [ta, tb, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, x.2, real_inner_comm b.1 x.1, hax, hbx]
    ring
  have hcs := (abs_le.mp (abs_real_inner_le_norm ta tb)).1
  have hnorm_eq : ‖ta‖ * ‖tb‖ = 1 - u ^ 2 := by
    have hu1 : 0 ≤ 1 - u ^ 2 := by
      have := hta_sq
      nlinarith [sq_nonneg ‖ta‖]
    have hprod_sq : (‖ta‖ * ‖tb‖) ^ 2 = (1 - u ^ 2) ^ 2 := by
      calc (‖ta‖ * ‖tb‖) ^ 2 = ‖ta‖ ^ 2 * ‖tb‖ ^ 2 := by ring
        _ = (1 - u ^ 2) ^ 2 := by rw [hta_sq, htb_sq]; ring
    exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg ta) (norm_nonneg tb)) hu1).mp hprod_sq
  rw [hdot, hnorm_eq] at hcs
  linarith

/-- **Key stage-1 theorem**: every connected component `C` of the active contact graph on a
minimal-edge optimal `17`-point configuration has at least `9` vertices (`9 ≤ C.card`). -/
theorem active_component_card_ge_nine {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {C : Finset (Fin 17)} (hC : IsContactComponent p uOpt17 C) :
    9 ≤ C.card := by
  classical
  have hu35 : (3 / 5 : ℝ) < uOpt17 := three_fifths_lt_uOpt17
  have hu0 : 0 < uOpt17 := by linarith
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hzero := zero_mem_convexHull_of_component hp hC
  obtain ⟨a, haC, b, hbC, hab_ne, hab_dot⟩ := exists_far_pair_of_zero_mem_convexHull p hzero
  let Na := contactNeighbors p uOpt17 a
  let Nb := contactNeighbors p uOpt17 b
  have hNa_sub : Na ⊆ C := fun x hx => hC.2.2.1 a haC x hx
  have hNb_sub : Nb ⊆ C := fun x hx => hC.2.2.1 b hbC x hx
  have hNa_card : 3 ≤ Na.card :=
    (unshiftable_deg_ge_three hu0 hu1 hcode (mem_activeVertices_iff.mp (hC.2.1 a haC))
      (minEdge_optimal17_unshiftable hp a (hC.2.1 a haC))).1
  have hNb_card : 3 ≤ Nb.card :=
    (unshiftable_deg_ge_three hu0 hu1 hcode (mem_activeVertices_iff.mp (hC.2.1 b hbC))
      (minEdge_optimal17_unshiftable hp b (hC.2.1 b hbC))).1
  have ha_not_Na : a ∉ Na := fun h => (mem_contactNeighbors_iff.mp h).1 rfl
  have hb_not_Nb : b ∉ Nb := fun h => (mem_contactNeighbors_iff.mp h).1 rfl
  have hb_not_Na : b ∉ Na := by
    intro h
    have hdot := (mem_contactNeighbors_iff.mp h).2
    linarith
  have ha_not_Nb : a ∉ Nb := by
    intro h
    have hdot := (mem_contactNeighbors_iff.mp h).2
    rw [real_inner_comm] at hdot
    linarith
  have hdisj_Na_Nb : Disjoint Na Nb := by
    rw [Finset.disjoint_left]
    intro x hxNa hxNb
    have hax := (mem_contactNeighbors_iff.mp hxNa).2
    have hbx := (mem_contactNeighbors_iff.mp hxNb).2
    have hge := common_contact_neighbor_inner_ge hax hbx
    have hlow : -(1 / 3 : ℝ) < 2 * uOpt17 ^ 2 - 1 := by nlinarith
    linarith
  have hdisj_ab_union : Disjoint ({a, b} : Finset (Fin 17)) (Na ∪ Nb) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_insert.mp h1 with rfl | h1'
    · exact absurd h2 (by simp [ha_not_Na, ha_not_Nb])
    · rw [Finset.mem_singleton.mp h1'] at h2
      exact absurd h2 (by simp [hb_not_Na, hb_not_Nb])
  have hcard_union : ({a, b} ∪ (Na ∪ Nb)).card = 2 + Na.card + Nb.card := by
    rw [Finset.card_union_of_disjoint hdisj_ab_union, Finset.card_union_of_disjoint hdisj_Na_Nb,
      Finset.card_pair hab_ne]
    ring
  have hsub_union : {a, b} ∪ (Na ∪ Nb) ⊆ C := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · exact haC
      · rw [Finset.mem_singleton.mp hx1']; exact hbC
    · rcases Finset.mem_union.mp hx2 with hxNa | hxNb
      · exact hNa_sub hxNa
      · exact hNb_sub hxNb
  have hge8 : 8 ≤ C.card := by
    have h1 := Finset.card_le_card hsub_union
    omega
  by_contra hlt9
  push Not at hlt9
  have hC8 : C.card = 8 := by omega
  have hNa3 : Na.card = 3 := by
    have h1 := Finset.card_le_card hsub_union
    omega
  have hNb3 : Nb.card = 3 := by
    have h1 := Finset.card_le_card hsub_union
    omega
  have hC_eq : C = {a, b} ∪ (Na ∪ Nb) := by
    apply (Finset.eq_of_subset_of_card_le hsub_union ?_).symm
    omega
  have hNa_bridge : ∀ c ∈ Na, ∃ d ∈ Nb, d ∈ contactNeighbors p uOpt17 c := by
    intro c hcNa
    by_contra hno_bridge
    push Not at hno_bridge
    have hNc_sub : contactNeighbors p uOpt17 c ⊆ insert a (Na.erase c) := by
      intro x hxNc
      have hxC : x ∈ C := hC.2.2.1 c (hNa_sub hcNa) x hxNc
      rw [hC_eq] at hxC
      rcases Finset.mem_union.mp hxC with hxab | hxabN
      · rcases Finset.mem_insert.mp hxab with hxa | hxb
        · rw [hxa]; exact Finset.mem_insert_self a _
        · rw [Finset.mem_singleton.mp hxb] at hxNc
          exfalso
          exact Finset.disjoint_left.mp hdisj_Na_Nb hcNa (contactNeighbors_symm.mp hxNc)
      · rcases Finset.mem_union.mp hxabN with hxNa | hxNb
        · have hxc : x ≠ c := (mem_contactNeighbors_iff.mp hxNc).1
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxc, hxNa⟩)
        · exact absurd hxNc (hno_bridge x hxNb)
    have hNc_card : 3 ≤ contactDeg p uOpt17 c :=
      (unshiftable_deg_ge_three hu0 hu1 hcode (mem_activeVertices_iff.mp (hC.2.1 c (hNa_sub hcNa)))
        (minEdge_optimal17_unshiftable hp c (hC.2.1 c (hNa_sub hcNa)))).1
    have hNa_erase_card : (Na.erase c).card = 2 := by
      rw [Finset.card_erase_of_mem hcNa, hNa3]
    have ha_not_erase : a ∉ Na.erase c := fun h => ha_not_Na (Finset.mem_of_mem_erase h)
    have hNc_eq : contactNeighbors p uOpt17 c = insert a (Na.erase c) := by
      apply Finset.eq_of_subset_of_card_le hNc_sub
      rw [Finset.card_insert_of_notMem ha_not_erase, hNa_erase_card]
      exact hNc_card
    obtain ⟨y, z, hyz_ne, hyz_eq⟩ := Finset.card_eq_two.mp hNa_erase_card
    have hy_mem : y ∈ Na.erase c := by rw [hyz_eq]; exact Finset.mem_insert_self y _
    have hz_mem : z ∈ Na.erase c := by rw [hyz_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have hyNa : y ∈ Na := Finset.mem_of_mem_erase hy_mem
    have hzNa : z ∈ Na := Finset.mem_of_mem_erase hz_mem
    have hcy_ne : c ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
    have hcz_ne : c ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
    have hcy : inner ℝ (p c).1 (p y).1 = uOpt17 :=
      (mem_contactNeighbors_iff.mp (by rw [hNc_eq]; exact Finset.mem_insert_of_mem hy_mem)).2
    have hcz : inner ℝ (p c).1 (p z).1 = uOpt17 :=
      (mem_contactNeighbors_iff.mp (by rw [hNc_eq]; exact Finset.mem_insert_of_mem hz_mem)).2
    exact unshiftable_deg3_neighbor_at_most_one_edge hu0 hu1 hNa3
      (minEdge_optimal17_unshiftable hp a (hC.2.1 a haC))
      hcNa hyNa hzNa hcy_ne hcz_ne hyz_ne hcy hcz
  have hNb_bridge : ∀ d ∈ Nb, ∃ c ∈ Na, c ∈ contactNeighbors p uOpt17 d := by
    intro d hdNb
    by_contra hno_bridge
    push Not at hno_bridge
    have hNd_sub : contactNeighbors p uOpt17 d ⊆ insert b (Nb.erase d) := by
      intro x hxNd
      have hxC : x ∈ C := hC.2.2.1 d (hNb_sub hdNb) x hxNd
      rw [hC_eq] at hxC
      rcases Finset.mem_union.mp hxC with hxab | hxabN
      · rcases Finset.mem_insert.mp hxab with hxa | hxb
        · rw [hxa] at hxNd
          exfalso
          exact Finset.disjoint_left.mp hdisj_Na_Nb (contactNeighbors_symm.mp hxNd) hdNb
        · rw [Finset.mem_singleton.mp hxb]; exact Finset.mem_insert_self b _
      · rcases Finset.mem_union.mp hxabN with hxNa | hxNb
        · exact absurd hxNd (hno_bridge x hxNa)
        · have hxd : x ≠ d := (mem_contactNeighbors_iff.mp hxNd).1
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxd, hxNb⟩)
    have hNd_card : 3 ≤ contactDeg p uOpt17 d :=
      (unshiftable_deg_ge_three hu0 hu1 hcode (mem_activeVertices_iff.mp (hC.2.1 d (hNb_sub hdNb)))
        (minEdge_optimal17_unshiftable hp d (hC.2.1 d (hNb_sub hdNb)))).1
    have hNb_erase_card : (Nb.erase d).card = 2 := by
      rw [Finset.card_erase_of_mem hdNb, hNb3]
    have hb_not_erase : b ∉ Nb.erase d := fun h => hb_not_Nb (Finset.mem_of_mem_erase h)
    have hNd_eq : contactNeighbors p uOpt17 d = insert b (Nb.erase d) := by
      apply Finset.eq_of_subset_of_card_le hNd_sub
      rw [Finset.card_insert_of_notMem hb_not_erase, hNb_erase_card]
      exact hNd_card
    obtain ⟨y, z, hyz_ne, hyz_eq⟩ := Finset.card_eq_two.mp hNb_erase_card
    have hy_mem : y ∈ Nb.erase d := by rw [hyz_eq]; exact Finset.mem_insert_self y _
    have hz_mem : z ∈ Nb.erase d := by rw [hyz_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have hyNb : y ∈ Nb := Finset.mem_of_mem_erase hy_mem
    have hzNb : z ∈ Nb := Finset.mem_of_mem_erase hz_mem
    have hdy_ne : d ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
    have hdz_ne : d ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
    have hdy : inner ℝ (p d).1 (p y).1 = uOpt17 :=
      (mem_contactNeighbors_iff.mp (by rw [hNd_eq]; exact Finset.mem_insert_of_mem hy_mem)).2
    have hdz : inner ℝ (p d).1 (p z).1 = uOpt17 :=
      (mem_contactNeighbors_iff.mp (by rw [hNd_eq]; exact Finset.mem_insert_of_mem hz_mem)).2
    exact unshiftable_deg3_neighbor_at_most_one_edge hu0 hu1 hNb3
      (minEdge_optimal17_unshiftable hp b (hC.2.1 b hbC))
      hdNb hyNb hzNb hdy_ne hdz_ne hyz_ne hdy hdz
  let w : Danzer17.E3 := (p a).1 + (p b).1
  have hmargin : 0 < uOpt17 + (2 * uOpt17 ^ 2 - 1) := by nlinarith
  have hNa_pos : ∀ c ∈ Na, 0 < inner ℝ (p c).1 w := by
    intro c hcNa
    obtain ⟨d, hdNb, hdc⟩ := hNa_bridge c hcNa
    have hca : inner ℝ (p c).1 (p a).1 = uOpt17 := by
      rw [real_inner_comm]; exact (mem_contactNeighbors_iff.mp hcNa).2
    have hcd : inner ℝ (p c).1 (p d).1 = uOpt17 := (mem_contactNeighbors_iff.mp hdc).2
    have hbd : inner ℝ (p b).1 (p d).1 = uOpt17 := (mem_contactNeighbors_iff.mp hdNb).2
    have hcb : 2 * uOpt17 ^ 2 - 1 ≤ inner ℝ (p c).1 (p b).1 :=
      common_contact_neighbor_inner_ge hcd hbd
    dsimp [w]
    rw [inner_add_right]
    linarith
  have hNb_pos : ∀ d ∈ Nb, 0 < inner ℝ (p d).1 w := by
    intro d hdNb
    obtain ⟨c, hcNa, hcd⟩ := hNb_bridge d hdNb
    have hdb : inner ℝ (p d).1 (p b).1 = uOpt17 := by
      rw [real_inner_comm]; exact (mem_contactNeighbors_iff.mp hdNb).2
    have hdc : inner ℝ (p d).1 (p c).1 = uOpt17 := (mem_contactNeighbors_iff.mp hcd).2
    have hac : inner ℝ (p a).1 (p c).1 = uOpt17 := (mem_contactNeighbors_iff.mp hcNa).2
    have hda : 2 * uOpt17 ^ 2 - 1 ≤ inner ℝ (p d).1 (p a).1 :=
      common_contact_neighbor_inner_ge hdc hac
    dsimp [w]
    rw [inner_add_right]
    linarith
  have hw_ne : w ≠ 0 := by
    obtain ⟨c0, hc0⟩ := Finset.card_pos.mp (by omega : 0 < Na.card)
    have hc0_pos := hNa_pos c0 hc0
    intro h0
    rw [h0, inner_zero_right] at hc0_pos
    exact lt_irrefl 0 hc0_pos
  have hw_sq_pos : 0 < inner ℝ w w := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hw_ne) 2
  have ha_pos : 0 < inner ℝ (p a).1 w := by
    have h2 : inner ℝ w w = inner ℝ (p a).1 w + inner ℝ (p b).1 w := by
      dsimp [w]; rw [inner_add_left]
    have heq : inner ℝ (p a).1 w = inner ℝ (p b).1 w := by
      dsimp [w]
      rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, (p a).2,
        real_inner_self_eq_norm_sq, (p b).2, real_inner_comm (p b).1 (p a).1]
      ring
    linarith
  have hb_pos : 0 < inner ℝ (p b).1 w := by
    have heq : inner ℝ (p a).1 w = inner ℝ (p b).1 w := by
      dsimp [w]
      rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, (p a).2,
        real_inner_self_eq_norm_sq, (p b).2, real_inner_comm (p b).1 (p a).1]
      ring
    linarith
  obtain ⟨v, hvC, hv_neg⟩ := hemisphere_escape_of_component hp hC w hw_ne
  rw [hC_eq] at hvC
  rcases Finset.mem_union.mp hvC with hvab | hvabN
  · rcases Finset.mem_insert.mp hvab with rfl | hvb
    · linarith
    · rw [Finset.mem_singleton.mp hvb] at hv_neg; linarith
  · rcases Finset.mem_union.mp hvabN with hvNa | hvNb
    · linarith [hNa_pos v hvNa]
    · linarith [hNb_pos v hvNb]

/-- On a minimal-edge optimal `17`-point configuration, at least one vertex is active. -/
theorem minEdge_optimal17_active_nonempty {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    (activeVertices p uOpt17).Nonempty := by
  classical
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  -- If no vertex is active, every pairwise inner product is strictly `< uOpt17`, contradicting attainment.
  have hlt_all : ∀ i j : Fin 17, i ≠ j → inner ℝ (p i).1 (p j).1 < uOpt17 := by
    intro i j hij
    have hi_not : i ∉ activeVertices p uOpt17 := by simp [hempty]
    have hdeg0 : contactDeg p uOpt17 i = 0 := by
      have := hi_not
      rw [mem_activeVertices_iff] at this
      omega
    have hj_not : j ∉ contactNeighbors p uOpt17 i := by
      rw [contactDeg, Finset.card_eq_zero] at hdeg0
      simp [hdeg0]
    exact lt_of_le_of_ne (hcode i j hij) fun heq =>
      hj_not (mem_contactNeighbors_iff.mpr ⟨hij.symm, heq⟩)
  -- Check via minGeoDist attainment of `tammes17`:
  have hsep_strict : tammes17 < minGeoDist (by decide) p := by
    obtain ⟨ij, hij_mem, hij_eq⟩ :=
      Finset.exists_mem_eq_inf' (offDiagPairs_nonempty (by decide : 2 ≤ 17))
        fun ij => geoDist (p ij.1) (p ij.2)
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij_mem).2
    change minGeoDist (by decide) p = geoDist (p ij.1) (p ij.2) at hij_eq
    rw [hij_eq, geoDist_eq_arccos_inner, ← arccos_uOpt17]
    exact Real.arccos_lt_arccos (neg_one_le_inner (p ij.1) (p ij.2)) (hlt_all ij.1 ij.2 hne) hu1.le
  linarith [minGeoDist_le_tammes17 p]

/-- **Active contact graph is connected** (`9 + 9 = 18 > 17` makes two components impossible). -/
theorem minEdge_optimal17_active_connected {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    ∀ i ∈ activeVertices p uOpt17, ∀ j ∈ activeVertices p uOpt17,
      ContactReachable p uOpt17 i j := by
  intro i hi j hj
  by_contra hnot
  obtain ⟨Ci, hiCi, hCi⟩ := exists_contactComponent_of_active p uOpt17 hi
  obtain ⟨Cj, hjCj, hCj⟩ := exists_contactComponent_of_active p uOpt17 hj
  have hdisj : Disjoint Ci Cj := by
    rw [Finset.disjoint_left]
    intro x hxCi hxCj
    apply hnot
    exact contactReachable_trans (hCi.2.2.2 i hiCi x hxCi) (hCj.2.2.2 x hxCj j hjCj)
  have hi9 : 9 ≤ Ci.card := active_component_card_ge_nine hp hCi
  have hj9 : 9 ≤ Cj.card := active_component_card_ge_nine hp hCj
  have hle17 : (Ci ∪ Cj).card ≤ 17 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (Ci ∪ Cj)
  rw [Finset.card_union_of_disjoint hdisj] at hle17
  omega

/-- On a minimal-edge optimal `17`-point configuration, the active graph has `9 ≤ n ≤ 17` vertices. -/
theorem minEdge_optimal17_active_card_ge_nine {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    9 ≤ (activeVertices p uOpt17).card ∧ (activeVertices p uOpt17).card ≤ 17 := by
  obtain ⟨i₀, hi0⟩ := minEdge_optimal17_active_nonempty hp
  obtain ⟨C, hiC, hC⟩ := exists_contactComponent_of_active p uOpt17 hi0
  have hC_sub : C ⊆ activeVertices p uOpt17 := fun i hi => hC.2.1 i hi
  have h9 : 9 ≤ C.card := active_component_card_ge_nine hp hC
  have hcard : C.card ≤ (activeVertices p uOpt17).card := Finset.card_le_card hC_sub
  have hle17 : (activeVertices p uOpt17).card ≤ 17 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (activeVertices p uOpt17)
  exact ⟨h9.trans hcard, hle17⟩

/-- Consequently, a minimal-edge optimal `17`-point configuration has at most `8` rattlers. -/
theorem minEdge_optimal17_rattlers_le_eight {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    (rattlerVertices p uOpt17).card ≤ 8 := by
  have h9 := (minEdge_optimal17_active_card_ge_nine hp).1
  have hpart := active_card_add_rattlers_card p uOpt17
  omega

end
end TammesContactGraphs.GlobalOpt
