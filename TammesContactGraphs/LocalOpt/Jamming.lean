import TammesContactGraphs.LocalOpt.SO3Slice
import LeanGeometricRigidity.RankStress

/-!
# Residual-sound spherical jamming, conservative local isolation, and left-inverse spectral bound

Implements:
1. `sphRigidityRate` and spherical stress residual `sphStressResidual` with exact virtual-work adjoint
   identity (`inner_sphStressResidual`), connecting to `GeometricRigidity.innerRate` / `barRate`.
2. `residual_soundness_jamming` (explicitly handling both `E.card = 1` and `2 ≤ E.card`) and its
   exact specialization `exact_stress_jamming`.
3. `quantitative_SO3_local_isolation` at conservative explicit radius `r := min 1 (κ_lb / 2)`.
4. `left_inverse_spectral_bound` via Frobenius-norm Cauchy–Schwarz on `I - B A = (I - B A₀) - B (A - A₀)`.
-/

namespace TammesContactGraphs.LocalOpt

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open Matrix

/-- First-order spherical contact inner-product rate `(R_sph v)_e = ⟪p i, v j⟫ + ⟪v i, p j⟫`. -/
def sphRigidityRate {N : ℕ} (p v : Fin N → E3) (e : Fin N × Fin N) : ℝ :=
  ⟪p e.1, v e.2⟫ + ⟪v e.1, p e.2⟫

theorem sphRigidityRate_eq_innerRate {N : ℕ} (p v : Fin N → E3) (e : Fin N × Fin N) :
    sphRigidityRate p v e = GeometricRigidity.innerRate (toPlacement p) (toPlacement v) e.1 e.2 := by
  simp only [sphRigidityRate, GeometricRigidity.innerRate, GeometricRigidity.dot,
    GeometricRigidity.point, toPlacement, inner_E3_eq, Fin.sum_univ_three]

theorem sphRigidityRate_eq_neg_barRate_of_perp {N : ℕ} {p v : Fin N → E3}
    (hv : ∀ i, ⟪v i, p i⟫ = 0) (e : Fin N × Fin N) :
    sphRigidityRate p v e = -GeometricRigidity.barRate (toPlacement p) (toPlacement v) e.1 e.2 := by
  have hi : ⟪p e.1, v e.1⟫ = 0 := by rw [real_inner_comm]; exact hv e.1
  have hj : ⟪p e.2, v e.2⟫ = 0 := by rw [real_inner_comm]; exact hv e.2
  have hbar : GeometricRigidity.barRate (toPlacement p) (toPlacement v) e.1 e.2 =
      ⟪p e.1 - p e.2, v e.1 - v e.2⟫ := by
    simp only [GeometricRigidity.barRate, GeometricRigidity.dot, GeometricRigidity.point,
      toPlacement, inner_E3_eq, Pi.sub_apply, PiLp.sub_apply, Fin.sum_univ_three]
  rw [hbar, inner_sub_left, inner_sub_right, inner_sub_right, hi, hj,
    real_inner_comm (v e.1) (p e.2)]
  unfold sphRigidityRate
  ring

/-- Tangentially projected equilibrium stress residual `R_tan^T w` at vertex `i`. -/
def sphStressResidual {N : ℕ} (p : Fin N → E3) (u0 : ℝ) (E : Finset (Fin N × Fin N))
    (w : Fin N × Fin N → ℝ) (i : Fin N) : E3 :=
  ∑ e ∈ E, w e •
    ((if e.1 = i then p e.2 - u0 • p e.1 else 0) +
     (if e.2 = i then p e.1 - u0 • p e.2 else 0))

/-- Exact adjoint identity between `sphStressResidual` and `sphRigidityRate` for tangent velocities. -/
theorem inner_sphStressResidual {N : ℕ} (p : Fin N → E3) (u0 : ℝ) (E : Finset (Fin N × Fin N))
    (w : Fin N × Fin N → ℝ) {v : Fin N → E3} (hv : ∀ i, ⟪v i, p i⟫ = 0) :
    ∑ i : Fin N, ⟪sphStressResidual p u0 E w i, v i⟫ =
      ∑ e ∈ E, w e * sphRigidityRate p v e := by
  have hterm : ∀ i : Fin N,
      ⟪sphStressResidual p u0 E w i, v i⟫ =
        ∑ e ∈ E, w e *
          ((if e.1 = i then ⟪p e.2 - u0 • p e.1, v i⟫ else 0) +
           (if e.2 = i then ⟪p e.1 - u0 • p e.2, v i⟫ else 0)) := by
    intro i
    simp only [sphStressResidual, sum_inner, inner_smul_left, inner_add_left]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (∑ i : Fin N, w e *
      ((if e.1 = i then ⟪p e.2 - u0 • p e.1, v i⟫ else 0) +
       (if e.2 = i then ⟪p e.1 - u0 • p e.2, v i⟫ else 0))) =
      w e * ((∑ i : Fin N, if e.1 = i then ⟪p e.2 - u0 • p e.1, v i⟫ else 0) +
             (∑ i : Fin N, if e.2 = i then ⟪p e.1 - u0 • p e.2, v i⟫ else 0)) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  have ha : ⟪p e.2 - u0 • p e.1, v e.1⟫ = ⟪v e.1, p e.2⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (v e.1) (p e.1), hv e.1,
      mul_zero, sub_zero, real_inner_comm]
  have hb : ⟪p e.1 - u0 • p e.2, v e.2⟫ = ⟪p e.1, v e.2⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (v e.2) (p e.2), hv e.2,
      mul_zero, sub_zero]
  rw [ha, hb, sphRigidityRate]
  ring

theorem abs_sum_inner_le_l2Norm {N : ℕ} (a b : Fin N → E3) :
    |∑ i : Fin N, ⟪a i, b i⟫| ≤ l2Norm a * l2Norm b := by
  have habs : |∑ i : Fin N, ⟪a i, b i⟫| ≤ ∑ i : Fin N, ‖a i‖ * ‖b i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm (a i) (b i))
  have hcs : (∑ i : Fin N, ‖a i‖ * ‖b i‖) ^ 2 ≤ l2NormSq a * l2NormSq b :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  have hsqrt : ∑ i : Fin N, ‖a i‖ * ‖b i‖ ≤ l2Norm a * l2Norm b := by
    have hnonneg : 0 ≤ ∑ i : Fin N, ‖a i‖ * ‖b i‖ :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ∑ i : Fin N, ‖a i‖ * ‖b i‖
        = Real.sqrt ((∑ i : Fin N, ‖a i‖ * ‖b i‖) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (l2NormSq a * l2NormSq b) := Real.sqrt_le_sqrt hcs
      _ = l2Norm a * l2Norm b := Real.sqrt_mul (l2NormSq_nonneg a) (l2NormSq b)
  exact habs.trans hsqrt

/-- **Residual Soundness Theorem** (covers both `|E| = 1` and `2 ≤ |E|`). -/
theorem residual_soundness_jamming {N : ℕ} {p v : Fin N → E3} {u0 : ℝ}
    {E : Finset (Fin N × Fin N)} {w : Fin N × Fin N → ℝ} {w_min c η : ℝ}
    (hE : E.Nonempty)
    (hw_range : 0 < w_min ∧ w_min < 1)
    (hw_lb : ∀ e ∈ E, w_min ≤ w e)
    (hw_sum : ∑ e ∈ E, w e = 1)
    (hv_perp : ∀ i, ⟪v i, p i⟫ = 0)
    (hc : 0 < c)
    (hη0 : 0 ≤ η)
    (hη : η < w_min * c / Real.sqrt (E.card : ℝ))
    (hspec : c * l2Norm v ≤ Real.sqrt (∑ e ∈ E, sphRigidityRate p v e ^ 2))
    (hres : l2Norm (sphStressResidual p u0 E w) ≤ η) :
    ∃ e ∈ E, ((w_min * c / Real.sqrt (E.card : ℝ) - η) / (1 - w_min)) * l2Norm v ≤
      sphRigidityRate p v e := by
  let r := sphRigidityRate p v
  let κ := (w_min * c / Real.sqrt (E.card : ℝ) - η) / (1 - w_min)
  have hsqrtE_pos : (0 : ℝ) < Real.sqrt (E.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hE.card_pos)
  have hvw_bound : |∑ e ∈ E, w e * r e| ≤ η * l2Norm v := by
    rw [← inner_sphStressResidual p u0 E w hv_perp]
    exact (abs_sum_inner_le_l2Norm _ _).trans
      (mul_le_mul_of_nonneg_right hres (l2Norm_nonneg v))
  have h1mw_pos : 0 < 1 - w_min := by linarith [hw_range.2]
  have hκ_pos : 0 < κ := div_pos (by linarith) h1mw_pos
  -- Explicit separation of the single-edge `|E| = 1` case vs `2 ≤ |E|`
  by_cases hcard1 : E.card = 1
  · obtain ⟨e0, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hw0 : w e0 = 1 := by simpa using hw_sum
    have hv0 : l2Norm v = 0 := by
      have hspec1 : c * l2Norm v ≤ |r e0| := by
        simpa [r, Real.sqrt_sq_eq_abs] using hspec
      have hvw1 : |r e0| ≤ η * l2Norm v := by simpa [hw0] using hvw_bound
      have hη_lt_c : η < c := by
        have hs1 : Real.sqrt (({e0} : Finset (Fin N × Fin N)).card : ℝ) = 1 := by simp
        rw [hs1, div_one] at hη
        nlinarith [hw_range.1, hw_range.2, hc]
      by_contra hne
      have hv_pos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hne)
      have : c * l2Norm v ≤ η * l2Norm v := hspec1.trans hvw1
      nlinarith
    refine ⟨e0, Finset.mem_singleton_self e0, ?_⟩
    have hr0 : r e0 = 0 := by
      have hvw1 : |r e0| ≤ 0 := by simpa [hw0, hv0] using hvw_bound
      exact abs_nonpos_iff.mp hvw1
    simp [r, hv0, hr0]
  · have hcard2 : 2 ≤ E.card := by
      have hpos := hE.card_pos
      omega
    -- By Cauchy-Schwarz / max-abs-of-sum, some e* ∈ E satisfies |r e*| ≥ c * l2Norm v / √|E|
    have hex_abs : ∃ eStar ∈ E, c * l2Norm v / Real.sqrt (E.card : ℝ) ≤ |r eStar| := by
      by_contra hnone
      push Not at hnone
      have hsum_lt : ∑ e ∈ E, r e ^ 2 < (E.card : ℝ) * (c * l2Norm v / Real.sqrt (E.card : ℝ)) ^ 2 := by
        calc ∑ e ∈ E, r e ^ 2
            < ∑ _e ∈ E, (c * l2Norm v / Real.sqrt (E.card : ℝ)) ^ 2 := by
              refine Finset.sum_lt_sum_of_nonempty hE fun e he => ?_
              have habs : |r e| < c * l2Norm v / Real.sqrt (E.card : ℝ) := hnone e he
              simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (r e)]) habs
          _ = (E.card : ℝ) * (c * l2Norm v / Real.sqrt (E.card : ℝ)) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hsq_eq : (E.card : ℝ) * (c * l2Norm v / Real.sqrt (E.card : ℝ)) ^ 2 = (c * l2Norm v) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg E.card)]
        field_simp [hsqrtE_pos.ne']
      have hspec_sq : (c * l2Norm v) ^ 2 ≤ ∑ e ∈ E, r e ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg hc.le (l2Norm_nonneg v)) hspec 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun e _ => sq_nonneg (r e))] at this
      linarith
    obtain ⟨eStar, heStar, hAbsStar⟩ := hex_abs
    -- Since |E| ≥ 2 and ∑ w = 1 with w ≥ w_min, we have w_min ≤ 1/2 ≤ 1 - w_min
    have hw_half : w_min ≤ 1 - w_min := by
      have hsum_lb : (E.card : ℝ) * w_min ≤ ∑ e ∈ E, w e := by
        calc (E.card : ℝ) * w_min = ∑ _e ∈ E, w_min := by simp [nsmul_eq_mul]
          _ ≤ ∑ e ∈ E, w e := Finset.sum_le_sum fun e he => hw_lb e he
      have h2w : 2 * w_min ≤ (E.card : ℝ) * w_min :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) hw_range.1.le
      linarith
    rcases le_total 0 (r eStar) with hpos | hneg
    · -- Case 1: r eStar ≥ c ‖v‖ / √|E| ≥ κ ‖v‖
      have hκ_le : κ ≤ c / Real.sqrt (E.card : ℝ) := by
        have hnum : w_min * c / Real.sqrt (E.card : ℝ) - η ≤ w_min * (c / Real.sqrt (E.card : ℝ)) := by
          linarith [mul_div_assoc w_min c (Real.sqrt (E.card : ℝ))]
        calc κ = (w_min * c / Real.sqrt (E.card : ℝ) - η) / (1 - w_min) := rfl
          _ ≤ (w_min * (c / Real.sqrt (E.card : ℝ))) / w_min := by
              have ha := div_le_div_of_nonneg_right hnum h1mw_pos.le
              have hb := div_le_div_of_nonneg_left
                (mul_nonneg hw_range.1.le (div_nonneg hc.le hsqrtE_pos.le)) hw_range.1 hw_half
              exact ha.trans hb
          _ = c / Real.sqrt (E.card : ℝ) := by
              field_simp [hw_range.1.ne']
      refine ⟨eStar, heStar, ?_⟩
      have h1 : κ * l2Norm v ≤ (c / Real.sqrt (E.card : ℝ)) * l2Norm v :=
        mul_le_mul_of_nonneg_right hκ_le (l2Norm_nonneg v)
      have h2 : (c / Real.sqrt (E.card : ℝ)) * l2Norm v = c * l2Norm v / Real.sqrt (E.card : ℝ) := by ring
      have h3 : c * l2Norm v / Real.sqrt (E.card : ℝ) ≤ r eStar := by
        rwa [abs_of_nonneg hpos] at hAbsStar
      exact h1.trans (h2.trans_le h3)
    · -- Case 2: r eStar ≤ -c ‖v‖ / √|E|
      have hrStar_le : r eStar ≤ -(c * l2Norm v / Real.sqrt (E.card : ℝ)) := by
        rw [abs_of_nonpos hneg] at hAbsStar
        linarith
      obtain ⟨eMax, heMax, hMax⟩ := E.exists_max_image r hE
      have hsum_split :
          ∑ e ∈ E, w e * r e =
            w eStar * r eStar + ∑ e ∈ E.erase eStar, w e * r e := by
        rw [← Finset.add_sum_erase E (fun e => w e * r e) heStar]
      have hrem_sum : ∑ e ∈ E.erase eStar, w e = 1 - w eStar := by
        have h := Finset.add_sum_erase E w heStar
        linarith [hw_sum]
      have hrem_nonneg : 0 ≤ ∑ e ∈ E.erase eStar, w e :=
        Finset.sum_nonneg fun e he => le_trans hw_range.1.le (hw_lb e (Finset.mem_of_mem_erase he))
      have hstar_prod : w eStar * r eStar ≤ -(w_min * c / Real.sqrt (E.card : ℝ) * l2Norm v) := by
        have h1 : w eStar * r eStar ≤ w_min * r eStar :=
          mul_le_mul_of_nonpos_right (hw_lb eStar heStar) hneg
        have h2 : w_min * r eStar ≤ w_min * (-(c * l2Norm v / Real.sqrt (E.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hrStar_le hw_range.1.le
        have h3 : w_min * (-(c * l2Norm v / Real.sqrt (E.card : ℝ))) =
            -(w_min * c / Real.sqrt (E.card : ℝ) * l2Norm v) := by ring
        exact h1.trans (h2.trans_eq h3)
      have hvw_lb : -(η * l2Norm v) ≤ ∑ e ∈ E, w e * r e := (abs_le.mp hvw_bound).1
      have hrem_prod : ∑ e ∈ E.erase eStar, w e * r e ≤ (1 - w eStar) * r eMax := by
        calc ∑ e ∈ E.erase eStar, w e * r e
            ≤ ∑ e ∈ E.erase eStar, w e * r eMax := by
              refine Finset.sum_le_sum fun e he => ?_
              exact mul_le_mul_of_nonneg_left (hMax e (Finset.mem_of_mem_erase he))
                (le_trans hw_range.1.le (hw_lb e (Finset.mem_of_mem_erase he)))
          _ = (∑ e ∈ E.erase eStar, w e) * r eMax := (Finset.sum_mul _ _ _).symm
          _ = (1 - w eStar) * r eMax := by rw [hrem_sum]
      rcases le_total 0 (r eMax) with hM_pos | hM_neg
      · have h1w_le : 1 - w eStar ≤ 1 - w_min := sub_le_sub_left (hw_lb eStar heStar) 1
        have hM_le : (1 - w eStar) * r eMax ≤ (1 - w_min) * r eMax :=
          mul_le_mul_of_nonneg_right h1w_le hM_pos
        have hineq : (w_min * c / Real.sqrt (E.card : ℝ) - η) * l2Norm v ≤ (1 - w_min) * r eMax := by
          linarith
        have hdiv : ((w_min * c / Real.sqrt (E.card : ℝ) - η) * l2Norm v) / (1 - w_min) ≤ r eMax :=
          (div_le_iff₀ h1mw_pos).mpr (by linarith [hineq])
        refine ⟨eMax, heMax, ?_⟩
        calc κ * l2Norm v = ((w_min * c / Real.sqrt (E.card : ℝ) - η) * l2Norm v) / (1 - w_min) := by
              simp only [κ]; ring
          _ ≤ r eMax := hdiv
      · have hrem_nonpos : (1 - w eStar) * r eMax ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [hrem_sum, hrem_nonneg]) hM_neg
        have hv0 : l2Norm v = 0 := by
          have hprod : (w_min * c / Real.sqrt (E.card : ℝ) - η) * l2Norm v ≤ 0 := by linarith
          have hpos_coef : 0 < w_min * c / Real.sqrt (E.card : ℝ) - η := by linarith
          by_contra hne
          have hv_pos : 0 < l2Norm v := lt_of_le_of_ne (l2Norm_nonneg v) (Ne.symm hne)
          nlinarith
        refine ⟨eMax, heMax, ?_⟩
        have hv_eq0 : v = 0 := l2Norm_eq_zero_iff.mp hv0
        simp [sphRigidityRate, hv_eq0, l2Norm, l2NormSq]

/-- Exact equilibrium stress (`η = 0`) specialization of `residual_soundness_jamming`. -/
theorem exact_stress_jamming {N : ℕ} {p v : Fin N → E3} {u0 : ℝ}
    {E : Finset (Fin N × Fin N)} {w : Fin N × Fin N → ℝ} {w_min c : ℝ}
    (hE : E.Nonempty)
    (hw_range : 0 < w_min ∧ w_min < 1)
    (hw_lb : ∀ e ∈ E, w_min ≤ w e)
    (hw_sum : ∑ e ∈ E, w e = 1)
    (hv_perp : ∀ i, ⟪v i, p i⟫ = 0)
    (hc : 0 < c)
    (hspec : c * l2Norm v ≤ Real.sqrt (∑ e ∈ E, sphRigidityRate p v e ^ 2))
    (hres0 : sphStressResidual p u0 E w = 0) :
    ∃ e ∈ E, ((w_min * c / Real.sqrt (E.card : ℝ)) / (1 - w_min)) * l2Norm v ≤
      sphRigidityRate p v e := by
  have hη : (0 : ℝ) < w_min * c / Real.sqrt (E.card : ℝ) :=
    div_pos (mul_pos hw_range.1 hc) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hE.card_pos))
  have hres : l2Norm (sphStressResidual p u0 E w) ≤ 0 := by
    simp [hres0, l2Norm, l2NormSq]
  simpa using residual_soundness_jamming hE hw_range hw_lb hw_sum hv_perp hc le_rfl hη hspec hres

/-- Conservative explicit `SO(3)` local isolation theorem with radius `r := min 1 (κ_lb / 2)`. -/
theorem quantitative_SO3_local_isolation {N : ℕ} {p : Fin N → E3} {u0 : ℝ}
    {E : Finset (Fin N × Fin N)} {w : Fin N × Fin N → ℝ} {w_min c η κ_lb : ℝ}
    (hp : ∀ i, ‖p i‖ = 1)
    (hu0_0 : 0 ≤ u0) (hu0_1 : u0 ≤ 1)
    (hE : E.Nonempty)
    (hE_irrefl : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_contact : ∀ e ∈ E, ⟪p e.1, p e.2⟫ = u0)
    (hw_range : 0 < w_min ∧ w_min < 1)
    (hw_lb : ∀ e ∈ E, w_min ≤ w e)
    (hw_sum : ∑ e ∈ E, w e = 1)
    (hc : 0 < c)
    (hη0 : 0 ≤ η)
    (hη : η < w_min * c / Real.sqrt (E.card : ℝ))
    (hκ_pos : 0 < κ_lb)
    (hκ_le : κ_lb ≤ (w_min * c / Real.sqrt (E.card : ℝ) - η) / (1 - w_min))
    (hspec : ∀ v : Fin N → E3, (∀ i, ⟪v i, p i⟫ = 0) → v ∈ orthSlice p →
      c * l2Norm v ≤ Real.sqrt (∑ e ∈ E, sphRigidityRate p v e ^ 2))
    (hres : l2Norm (sphStressResidual p u0 E w) ≤ η)
    {q : Fin N → E3}
    (hq : ∀ i, ‖q i‖ = 1)
    (hq_code : ∀ e ∈ E, ⟪q e.1, q e.2⟫ ≤ u0)
    (hnear : ∃ R0 : Matrix (Fin 3) (Fin 3) ℝ, R0 ∈ SO3Mat ∧
      l2Norm (fun i => actMat R0 (q i) - p i) ≤ min 1 (κ_lb / 2)) :
    SameSO3 q p := by
  let r : ℝ := min 1 (κ_lb / 2)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrκ : r ≤ κ_lb / 2 := min_le_right _ _
  obtain ⟨Rstar, hRstar, hmin⟩ := exists_SO3_minimizer q p
  let u : Fin N → E3 := fun i => actMat Rstar (q i) - p i
  have hu_le : l2Norm u ≤ r := by
    obtain ⟨R0, hR0, hR0_le⟩ := hnear
    have hsq_min : l2NormSq u ≤ l2NormSq (fun i => actMat R0 (q i) - p i) := hmin hR0
    calc l2Norm u = Real.sqrt (l2NormSq u) := rfl
      _ ≤ Real.sqrt (l2NormSq (fun i => actMat R0 (q i) - p i)) := Real.sqrt_le_sqrt hsq_min
      _ ≤ r := hR0_le
  by_cases hu0 : l2Norm u = 0
  · have hRstarO : Rstar ∈ O3Mat := (Matrix.mem_specialOrthogonalGroup_iff.mp hRstar).1
    have hR' : Rstarᵀ * Rstar = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hRstarO
    have hRRt : Rstar * Rstarᵀ = 1 := by simpa [Matrix.mem_orthogonalGroup_iff] using hRstarO
    have hRstarT_O : Rstarᵀ ∈ O3Mat := by
      rw [Matrix.mem_orthogonalGroup_iff']
      simpa using hRRt
    have hRstarT : Rstarᵀ ∈ SO3Mat := Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨hRstarT_O, by rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp hRstar).2⟩
    refine ⟨Rstarᵀ, hRstarT, fun i => ?_⟩
    have hueq := l2Norm_eq_zero_iff.mp hu0
    have hui : actMat Rstar (q i) - p i = 0 := congrFun hueq i
    have hact : actMat Rstar (q i) = p i := sub_eq_zero.mp hui
    have hinv := congrArg (actMat Rstarᵀ) hact
    simpa [← actMat_mul, hR', actMat_one] using hinv
  · exfalso
    have hu_pos : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) (Ne.symm hu0)
    have hRstarO : Rstar ∈ O3Mat := (Matrix.mem_specialOrthogonalGroup_iff.mp hRstar).1
    have hRstar' : Rstarᵀ * Rstar = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hRstarO
    have hu_slice : u ∈ orthSlice p := SO3_minimizer_mem_slice hRstar hmin
    let v : Fin N → E3 := tanProj p u
    have hv_perp : ∀ i, ⟪v i, p i⟫ = 0 := fun i => tanProj_perp hp u i
    have hv_slice : v ∈ orthSlice p := tanProj_mem_slice hu_slice
    have hv_ge : (Real.sqrt 3 / 2) * l2Norm u ≤ l2Norm v :=
      tanProj_norm_ge hq hp hRstarO (hu_le.trans hr1)
    have hjam := residual_soundness_jamming hE hw_range hw_lb hw_sum hv_perp hc hη0 hη
      (hspec v hv_perp hv_slice) hres
    obtain ⟨e, he, he_ge⟩ := hjam
    have hquad := contact_inner_quadratic_lower_bound hq hp hRstarO (hE_irrefl e he)
      hu0_0 hu0_1 (hE_contact e he)
    have hRstar_code : ⟪actMat Rstar (q e.1), actMat Rstar (q e.2)⟫ ≤ u0 := by
      rw [inner_actMat_actMat hRstar']
      exact hq_code e he
    have hdiff_nonpos : ⟪actMat Rstar (q e.1), actMat Rstar (q e.2)⟫ - u0 ≤ 0 := by linarith
    have hrate_ge : κ_lb * l2Norm v ≤ sphRigidityRate p v e :=
      (mul_le_mul_of_nonneg_right hκ_le (l2Norm_nonneg v)).trans he_ge
    have hv_lb : κ_lb * (Real.sqrt 3 / 2 * l2Norm u) ≤ sphRigidityRate p v e :=
      (mul_le_mul_of_nonneg_left hv_ge hκ_pos.le).trans hrate_ge
    have htail_le : ((1 + u0) / 2) * l2Norm u ^ 2 ≤ ((1 + u0) / 2) * r * l2Norm u := by
      have h1 : l2Norm u ^ 2 = l2Norm u * l2Norm u := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hu_le (l2Norm_nonneg u)
      nlinarith
    have hcomb : (Real.sqrt 3 / 2 * κ_lb - (1 + u0) / 2 * r) * l2Norm u ≤ 0 := by
      unfold sphRigidityRate at hv_lb
      linarith
    have hcoef_pos : 0 < Real.sqrt 3 / 2 * κ_lb - (1 + u0) / 2 * r := by
      have hsq3 : (1 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      have hr_bound : (1 + u0) / 2 * r ≤ (1 / 2) * κ_lb := by
        calc (1 + u0) / 2 * r ≤ 1 * r :=
              mul_le_mul_of_nonneg_right (by linarith) (lt_min one_pos (half_pos hκ_pos)).le
          _ = r := one_mul r
          _ ≤ κ_lb / 2 := hrκ
          _ = (1 / 2) * κ_lb := by ring
      nlinarith
    have := mul_pos hcoef_pos hu_pos
    linarith

/-! ## Frobenius-norm left-inverse spectral lower bound -/

/-- Squared Frobenius norm of a real `m × n` matrix. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2

/-- Euclidean `L²` norm on `Fin n → ℝ`. -/
def vecL2 {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin n, x j ^ 2)

theorem vecL2_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vecL2 x :=
  Real.sqrt_nonneg _

theorem vecL2_sq {n : ℕ} (x : Fin n → ℝ) : vecL2 x ^ 2 = ∑ j : Fin n, x j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem vecL2_add_le {n : ℕ} (x y : Fin n → ℝ) : vecL2 (x + y) ≤ vecL2 x + vecL2 y := by
  let px : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let py : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hnx : ‖px‖ = vecL2 x := by
    rw [EuclideanSpace.norm_eq]
    simp [px, vecL2, Real.norm_eq_abs, sq_abs]
  have hny : ‖py‖ = vecL2 y := by
    rw [EuclideanSpace.norm_eq]
    simp [py, vecL2, Real.norm_eq_abs, sq_abs]
  have hnxy : ‖px + py‖ = vecL2 (x + y) := by
    rw [EuclideanSpace.norm_eq]
    simp [px, py, vecL2, Real.norm_eq_abs, sq_abs]
  rw [← hnx, ← hny, ← hnxy]
  exact norm_add_le px py

theorem vecL2_sub_le {n : ℕ} (x y : Fin n → ℝ) : vecL2 (x - y) ≤ vecL2 x + vecL2 y := by
  have heq : x - y = x + (-y) := sub_eq_add_neg x y
  have hneg : vecL2 (-y) = vecL2 y := by simp [vecL2]
  rw [heq, ← hneg]
  exact vecL2_add_le x (-y)

theorem vecL2_mulVec_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hfrob : frobSq M ≤ δ ^ 2) (x : Fin n → ℝ) :
    vecL2 (M.mulVec x) ≤ δ * vecL2 x := by
  have hcs_row : ∀ i : Fin m,
      (M.mulVec x i) ^ 2 ≤ (∑ j : Fin n, M i j ^ 2) * (∑ j : Fin n, x j ^ 2) := by
    intro i
    simpa [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) x
  have hsum : ∑ i : Fin m, (M.mulVec x i) ^ 2 ≤ frobSq M * vecL2 x ^ 2 := by
    rw [vecL2_sq, frobSq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hcs_row i
  have hle : ∑ i : Fin m, (M.mulVec x i) ^ 2 ≤ (δ * vecL2 x) ^ 2 := by
    calc ∑ i : Fin m, (M.mulVec x i) ^ 2 ≤ frobSq M * vecL2 x ^ 2 := hsum
      _ ≤ δ ^ 2 * vecL2 x ^ 2 := mul_le_mul_of_nonneg_right hfrob (sq_nonneg _)
      _ = (δ * vecL2 x) ^ 2 := by ring
  calc vecL2 (M.mulVec x) = Real.sqrt (∑ i : Fin m, (M.mulVec x i) ^ 2) := rfl
    _ ≤ Real.sqrt ((δ * vecL2 x) ^ 2) := Real.sqrt_le_sqrt hle
    _ = δ * vecL2 x := Real.sqrt_sq (mul_nonneg hδ (vecL2_nonneg x))

/-- Exact Frobenius-norm left-inverse singular-value lower bound (no SVD axioms). -/
theorem left_inverse_spectral_bound {m n : ℕ}
    {A A0 : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {δB δBA δA : ℝ}
    (hδB : 0 < δB) (hδBA : 0 ≤ δBA) (hδA : 0 ≤ δA)
    (hB : frobSq B ≤ δB ^ 2)
    (hBA : frobSq ((1 : Matrix (Fin n) (Fin n) ℝ) - B * A0) ≤ δBA ^ 2)
    (hA : frobSq (A - A0) ≤ δA ^ 2)
    (hsmall : δBA + δB * δA < 1)
    (v : Fin n → ℝ) :
    ((1 - (δBA + δB * δA)) / δB) * vecL2 v ≤ vecL2 (A.mulVec v) := by
  let _ := hsmall
  let x0 : Fin n → ℝ := B.mulVec (A.mulVec v)
  let x1 : Fin n → ℝ := ((1 : Matrix (Fin n) (Fin n) ℝ) - B * A0).mulVec v
  let x2 : Fin n → ℝ := B.mulVec ((A - A0).mulVec v)
  have hid : v = x0 + (x1 - x2) := by
    dsimp [x0, x1, x2]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  have htri : vecL2 v ≤ vecL2 x0 + (vecL2 x1 + vecL2 x2) := by
    calc vecL2 v = vecL2 (x0 + (x1 - x2)) := congrArg vecL2 hid
      _ ≤ vecL2 x0 + vecL2 (x1 - x2) := vecL2_add_le x0 (x1 - x2)
      _ ≤ vecL2 x0 + (vecL2 x1 + vecL2 x2) := add_le_add le_rfl (vecL2_sub_le x1 x2)
  have h1 : vecL2 x0 ≤ δB * vecL2 (A.mulVec v) := vecL2_mulVec_le hδB.le hB (A.mulVec v)
  have h2 : vecL2 x1 ≤ δBA * vecL2 v := vecL2_mulVec_le hδBA hBA v
  have h3 : vecL2 x2 ≤ δB * (δA * vecL2 v) :=
    (vecL2_mulVec_le hδB.le hB ((A - A0).mulVec v)).trans
      (mul_le_mul_of_nonneg_left (vecL2_mulVec_le hδA hA v) hδB.le)
  have hsum_num : vecL2 v ≤ δB * vecL2 (A.mulVec v) + (δBA * vecL2 v + δB * (δA * vecL2 v)) :=
    htri.trans (add_le_add h1 (add_le_add h2 h3))
  have hmain : (1 - (δBA + δB * δA)) * vecL2 v ≤ δB * vecL2 (A.mulVec v) := by
    linarith [hsum_num]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hδB).mpr (by linarith [hmain])

end

end TammesContactGraphs.LocalOpt
