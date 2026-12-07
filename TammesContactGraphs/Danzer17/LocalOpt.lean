import TammesContactGraphs.LocalOpt.SO3Slice
import TammesContactGraphs.LocalOpt.Jamming
import TammesContactGraphs.Danzer17.Coords
import TammesContactGraphs.Danzer17.Identities
import TammesContactGraphs.Danzer17.Separation
import TammesContactGraphs.Danzer17.LocalOptCert

/-!
# M4: Quantitative local optimality of Danzer's `N = 17` spherical code

Establishes for Danzer's exact algebraic configuration `X_D` (from M3):
1. Explicit `C_{2v}` mirror reflection symmetry `mirrorX` and vertex involution `tauX`.
2. Rigorous equivalence-relation separation:
   * `SameO3Perm q X_D ↔ SameSO3Perm q X_D` (`O(3) × S₁₇` vs `SO(3) × S₁₇` agree via `τ_x`),
   * `∃ q, SameO3 q X_D ∧ ¬ SameSO3 q X_D` (fixed-label `O(3)` and fixed-label `SO(3)` differ).
3. Quantitative `SO(3)` and `O(3)` local isolation around `X_D` with radius
   `rDanzer = min 1 (kappaDanzer / 2) = 1 / 16000`.
4. Mandatory 3-anchor (`{0, 5, 7}`) Gram-matrix bridge theorem from empirical inner-product
   tolerance `deltaGramDanzer = 1 / 2000000` to `distO3 q X_D ≤ rDanzer`, yielding
   `SameO3Perm q X_D ∧ SameSO3Perm q X_D`.

**Scope note**: M4 proves quantitative **local** optimality around `X_D` only; it does not claim
global optimality of `T(17)`.
-/

namespace TammesContactGraphs.Danzer17

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open TammesContactGraphs.LocalOpt

/-! ## Helpers and `C_{2v}` mirror reflection -/

private theorem actMat_sub (R : Matrix (Fin 3) (Fin 3) ℝ) (x y : E3) :
    actMat R x - actMat R y = actMat R (x - y) := by
  ext a
  simp [actMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Reflection across the `x = 0` plane (`diag(-1, 1, 1)`). -/
def mirrorX : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-1 : ℝ), 0, 0; 0, 1, 0; 0, 0, 1]

theorem mirrorX_mem_O3 : mirrorX ∈ O3Mat := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirrorX, Matrix.mul_apply, Fin.sum_univ_three]

theorem mirrorX_det : mirrorX.det = -1 := by
  simp [mirrorX, Matrix.det_fin_three]

theorem mirrorX_mul_self : mirrorX * mirrorX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mirrorX, Matrix.mul_apply, Fin.sum_univ_three]

private def tauXFun (i : Fin 17) : Fin 17 :=
  match i.1 with
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 5
  | 7 => 7
  | 8 => 8
  | 9 => 11
  | 10 => 12
  | 11 => 9
  | 12 => 10
  | 13 => 14
  | 14 => 13
  | 15 => 15
  | _ => 16

private theorem tauXFun_involutive (i : Fin 17) : tauXFun (tauXFun i) = i := by
  revert i
  decide

/-- Involution on `Fin 17` induced by reflection `mirrorX` across `x = 0`. -/
def tauX : Equiv.Perm (Fin 17) where
  toFun := tauXFun
  invFun := tauXFun
  left_inv := tauXFun_involutive
  right_inv := tauXFun_involutive

theorem tauX_involutive (i : Fin 17) : tauX (tauX i) = i :=
  tauXFun_involutive i

private theorem actMat_mirrorX_mkVec (x y z : ℝ) :
    actMat mirrorX (mkVec x y z) = mkVec (-x) y z := by
  ext k
  fin_cases k <;>
    simp [actMat, mirrorX, mkVec]

theorem actMat_mirrorX_XD (i : Fin 17) :
    actMat mirrorX (X_D i) = X_D (tauX i) := by
  fin_cases i <;>
    simp [X_D, tauX, tauXFun, actMat_mirrorX_mkVec]

/-! ## Symmetry classification: `O(3) × S₁₇` vs `SO(3) × S₁₇` and fixed-label distinction -/

theorem danzer17_sameO3Perm_iff_sameSO3Perm (q : Fin 17 → E3) :
    SameO3Perm q X_D ↔ SameSO3Perm q X_D := by
  constructor
  · rintro ⟨R, σ, hR, hq⟩
    rcases O3Mat_det_eq_one_or_neg_one hR with hdet | hdet
    · exact ⟨R, σ, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR, hdet⟩, hq⟩
    · have hRm_O3 : R * mirrorX ∈ O3Mat := Submonoid.mul_mem O3Mat hR mirrorX_mem_O3
      have hRm_det : (R * mirrorX).det = 1 := by
        rw [Matrix.det_mul, hdet, mirrorX_det]
        norm_num
      refine ⟨R * mirrorX, σ.trans tauX, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hRm_O3, hRm_det⟩,
        fun i => ?_⟩
      rw [Equiv.trans_apply, ← actMat_mirrorX_XD (σ i), ← actMat_mul, mul_assoc, mirrorX_mul_self,
        mul_one]
      exact hq i
  · exact SameSO3Perm.toO3Perm

theorem danzer17_fixed_label_O3_not_SO3 :
    ∃ q : Fin 17 → E3, SameO3 q X_D ∧ ¬ SameSO3 q X_D := by
  let q : Fin 17 → E3 := fun i => actMat mirrorX (X_D i)
  refine ⟨q, ⟨mirrorX, mirrorX_mem_O3, fun _ => rfl⟩, ?_⟩
  rintro ⟨R, hR, hqR⟩
  have hcol : ∀ i : Fin 17, actMat R (X_D i) = actMat mirrorX (X_D i) :=
    fun i => (hqR i).symm
  have h0_2 : R 0 2 = 0 ∧ R 1 2 = 0 ∧ R 2 2 = 1 := by
    have hk := fun k : Fin 3 => congrArg (fun x : E3 => x k) (hcol 0)
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp only [actMat, X_D_0, mkVec, mirrorX, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    norm_num at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hsx_pos : 0 < sx uD := by linarith [sx_uD_bounds.1]
  have hcol0 : R 0 0 = -1 ∧ R 1 0 = 0 ∧ R 2 0 = 0 := by
    have hk := fun k : Fin 3 => congrArg (fun x : E3 => x k) (hcol 5)
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp only [actMat, X_D_5, mkVec, rxC, mirrorX, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    rw [h0_2.1] at h0
    rw [h0_2.2.1] at h1
    rw [h0_2.2.2] at h2
    have hmul0 : (R 0 0 + 1) * sx uD = 0 := by linarith
    have hmul1 : R 1 0 * sx uD = 0 := by linarith
    have hmul2 : R 2 0 * sx uD = 0 := by linarith
    have r00 : R 0 0 = -1 := by
      rcases mul_eq_zero.mp hmul0 with h | h
      · linarith
      · linarith [hsx_pos]
    have r10 : R 1 0 = 0 := (mul_eq_zero.mp hmul1).resolve_right hsx_pos.ne'
    have r20 : R 2 0 = 0 := (mul_eq_zero.mp hmul2).resolve_right hsx_pos.ne'
    exact ⟨r00, r10, r20⟩
  have hsy_pos : 0 < sy uD := by linarith [sy_uD_bounds.1]
  have hcol1 : R 0 1 = 0 ∧ R 1 1 = 1 ∧ R 2 1 = 0 := by
    have hk := fun k : Fin 3 => congrArg (fun x : E3 => x k) (hcol 7)
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    simp only [actMat, X_D_7, mkVec, ryD, mirrorX, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    rw [h0_2.1] at h0
    rw [h0_2.2.1] at h1
    rw [h0_2.2.2] at h2
    have hmul0 : R 0 1 * sy uD = 0 := by linarith
    have hmul1 : (R 1 1 - 1) * sy uD = 0 := by linarith
    have hmul2 : R 2 1 * sy uD = 0 := by linarith
    have r01 : R 0 1 = 0 := (mul_eq_zero.mp hmul0).resolve_right hsy_pos.ne'
    have r11 : R 1 1 = 1 := by
      rcases mul_eq_zero.mp hmul1 with h | h
      · linarith
      · linarith [hsy_pos]
    have r21 : R 2 1 = 0 := (mul_eq_zero.mp hmul2).resolve_right hsy_pos.ne'
    exact ⟨r01, r11, r21⟩
  have hR_eq : R = mirrorX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mirrorX, hcol0, hcol1, h0_2]
  have hdet1 : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  rw [hR_eq, mirrorX_det] at hdet1
  norm_num at hdet1

/-! ## Quantitative `SO(3)` and `O(3)` local isolation around `X_D` -/

theorem danzer17_SO3_local_optimality {q : Fin 17 → E3}
    (hq : ∀ i, ‖q i‖ = 1)
    (hq_code : ∀ e ∈ danzerEdgesFinset, ⟪q e.1, q e.2⟫ ≤ uD)
    (hnear : distSO3 q X_D ≤ rDanzer) :
    SameSO3 q X_D := by
  obtain ⟨R0, hR0, hmin0⟩ := exists_SO3_minimizer q X_D
  have hdist0 : l2Norm (fun i => actMat R0 (q i) - X_D i) ≤ rDanzer := by
    rw [l2Norm_eq_distSO3_of_isMinOn hR0 hmin0]
    exact hnear
  have heta_lt : etaHat < wMinHat * cHat / Real.sqrt (danzerEdgesFinset.card : ℝ) := by
    have hsq6 : Real.sqrt (danzerEdgesFinset.card : ℝ) ≤ 6 := by
      rw [danzerEdgesFinset_card, Real.sqrt_le_iff]
      norm_num
    have hsqrt_pos : 0 < Real.sqrt (danzerEdgesFinset.card : ℝ) := by
      rw [danzerEdgesFinset_card]
      exact Real.sqrt_pos.mpr (by norm_num)
    have hdiv : wMinHat * cHat / 6 ≤ wMinHat * cHat / Real.sqrt (danzerEdgesFinset.card : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num [wMinHat, cHat]) hsqrt_pos hsq6
    have hnum : etaHat < wMinHat * cHat / 6 := by norm_num [etaHat, wMinHat, cHat]
    exact lt_of_lt_of_le hnum hdiv
  exact quantitative_SO3_local_isolation
    X_D_norm (by linarith [uD_bounds.1]) (by linarith [uD_bounds.2])
    danzerEdgesFinset_nonempty (fun e he => danzerEdgesFinset_irrefl he)
    (fun e he => X_D_contact_eq (danzerEdgesFinset_mem_edge he))
    wMinHat_range (fun e he => wOrbitHat_lb he) wOrbitHat_sum
    (by norm_num [cHat]) (by norm_num [etaHat]) heta_lt
    (by norm_num [kappaDanzer]) kappaDanzer_le
    danzer17_spectral_lower_bound res_uD_le_eta
    hq hq_code ⟨R0, hR0, hdist0⟩

theorem danzer17_O3_local_optimality {q : Fin 17 → E3}
    (hq : ∀ i, ‖q i‖ = 1)
    (hq_code : ∀ i j : Fin 17, i ≠ j → ⟪q i, q j⟫ ≤ uD)
    (hnear : distO3 q X_D ≤ rDanzer) :
    SameO3 q X_D := by
  have hq_edges : ∀ e ∈ danzerEdgesFinset, ⟪q e.1, q e.2⟫ ≤ uD :=
    fun e he => hq_code e.1 e.2 (danzerEdgesFinset_irrefl he)
  obtain ⟨R0, hR0, hmin0⟩ := exists_O3_minimizer q X_D
  have hdist0 : l2Norm (fun i => actMat R0 (q i) - X_D i) ≤ rDanzer := by
    rw [l2Norm_eq_distO3_of_isMinOn hR0 hmin0]
    exact hnear
  rcases O3Mat_det_eq_one_or_neg_one hR0 with hdet | hdet
  · have hR0S : R0 ∈ SO3Mat := Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR0, hdet⟩
    have hdSO3 : distSO3 q X_D ≤ rDanzer := by
      obtain ⟨Rs, hRs, hms⟩ := exists_SO3_minimizer q X_D
      rw [← l2Norm_eq_distSO3_of_isMinOn hRs hms]
      exact (Real.sqrt_le_sqrt (hms hR0S)).trans hdist0
    exact (danzer17_SO3_local_optimality hq hq_edges hdSO3).toO3
  · let q' : Fin 17 → E3 := fun i => q (tauX i)
    let R1 : Matrix (Fin 3) (Fin 3) ℝ := mirrorX * R0
    have hR1O : R1 ∈ O3Mat := Submonoid.mul_mem O3Mat mirrorX_mem_O3 hR0
    have hR1_det : R1.det = 1 := by
      simp [R1, Matrix.det_mul, mirrorX_det, hdet]
    have hR1S : R1 ∈ SO3Mat := Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hR1O, hR1_det⟩
    have hmirT : mirrorXᵀ * mirrorX = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff'] using mirrorX_mem_O3
    have hnorm_sq : l2NormSq (fun i => actMat R1 (q' i) - X_D i) =
        l2NormSq (fun i => actMat R0 (q i) - X_D i) := by
      have hterm : ∀ i : Fin 17,
          ‖actMat R1 (q' i) - X_D i‖ ^ 2 = ‖actMat R0 (q (tauX i)) - X_D (tauX i)‖ ^ 2 := by
        intro i
        have hstep : actMat R1 (q' i) - X_D i =
            actMat mirrorX (actMat R0 (q (tauX i)) - X_D (tauX i)) := by
          have hx : X_D i = actMat mirrorX (X_D (tauX i)) := by
            rw [actMat_mirrorX_XD, tauX_involutive]
          rw [hx]
          dsimp only [R1, q']
          rw [actMat_mul, actMat_sub]
        rw [hstep, norm_actMat hmirT]
      simp_rw [l2NormSq, hterm]
      exact Equiv.sum_comp tauX (fun j => ‖actMat R0 (q j) - X_D j‖ ^ 2)
    have hdist' : l2Norm (fun i => actMat R1 (q' i) - X_D i) ≤ rDanzer := by
      calc l2Norm (fun i => actMat R1 (q' i) - X_D i)
          = l2Norm (fun i => actMat R0 (q i) - X_D i) := by simp [l2Norm, hnorm_sq]
        _ ≤ rDanzer := hdist0
    have hdSO3' : distSO3 q' X_D ≤ rDanzer := by
      obtain ⟨Rs, hRs, hms⟩ := exists_SO3_minimizer q' X_D
      rw [← l2Norm_eq_distSO3_of_isMinOn hRs hms]
      exact (Real.sqrt_le_sqrt (hms hR1S)).trans hdist'
    have hq' : ∀ i, ‖q' i‖ = 1 := fun i => hq (tauX i)
    have hq'_edges : ∀ e ∈ danzerEdgesFinset, ⟪q' e.1, q' e.2⟫ ≤ uD :=
      fun e he => hq_code (tauX e.1) (tauX e.2) (fun h => danzerEdgesFinset_irrefl he (tauX.injective h))
    obtain ⟨R, hR, hq'eq⟩ := danzer17_SO3_local_optimality hq' hq'_edges hdSO3'
    have hRO : R ∈ O3Mat := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
    refine ⟨R * mirrorX, Submonoid.mul_mem O3Mat hRO mirrorX_mem_O3, fun i => ?_⟩
    have hji := hq'eq (tauX i)
    simp only [q', tauX_involutive] at hji
    rw [hji, actMat_mul, actMat_mirrorX_XD]

/-! ## Mandatory 3-anchor `{0, 5, 7}` Gram-matrix bridge theorem -/

private theorem coord_abs_le_one {x : E3} (hx : ‖x‖ = 1) (k : Fin 3) : |x k| ≤ 1 := by
  have hsq : x k ^ 2 ≤ 1 := by
    have hs : ∑ a : Fin 3, x a ^ 2 = 1 := by
      rw [Fin.sum_univ_three, ← norm_sq_E3_eq, hx, one_pow]
    calc x k ^ 2 ≤ ∑ a : Fin 3, x a ^ 2 :=
          Finset.single_le_sum (fun a _ => sq_nonneg (x a)) (Finset.mem_univ k)
      _ = 1 := hs
  exact (sq_le_one_iff_abs_le_one _).mp hsq

private theorem XD_inner_0 (i : Fin 17) : ⟪X_D 0, X_D i⟫ = X_D i 2 := by
  rw [inner_E3_eq, X_D_0]
  simp [mkVec]

private theorem XD_inner_5 (i : Fin 17) :
    ⟪X_D 5, X_D i⟫ = sx uD * X_D i 0 + zC uD * X_D i 2 := by
  rw [inner_E3_eq, X_D_5]
  simp [mkVec, rxC]

private theorem XD_inner_7 (i : Fin 17) :
    ⟪X_D 7, X_D i⟫ = sy uD * X_D i 1 + zD uD * X_D i 2 := by
  rw [inner_E3_eq, X_D_7]
  simp [mkVec, ryD]

theorem danzer17_gram_to_O3_ball {q : Fin 17 → E3}
    (hq : ∀ i, ‖q i‖ = 1)
    (hgram : ∀ i j : Fin 17, |⟪q i, q j⟫ - ⟪X_D i, X_D j⟫| ≤ deltaGramDanzer) :
    distO3 q X_D ≤ rDanzer := by
  let δ : ℝ := deltaGramDanzer
  have hδ_pos : 0 < δ := by norm_num [δ, deltaGramDanzer]
  have hXD1 : ∀ i : Fin 17, ∀ k : Fin 3, |X_D i k| ≤ 1 :=
    fun i k => coord_abs_le_one (X_D_norm i) k
  -- Anchor 2: e2 := q 0
  let e2 : E3 := q 0
  have he2_norm : ‖e2‖ = 1 := hq 0
  have he2_inner : ∀ i : Fin 17, |⟪e2, q i⟫ - X_D i 2| ≤ δ := fun i => by
    have hg := hgram 0 i
    rwa [XD_inner_0 i] at hg
  -- Anchor 0: e0 := normalize (q 5 - ⟪q 5, e2⟫ • e2)
  let a : ℝ := ⟪q 5, e2⟫
  let w0 : E3 := q 5 - a • e2
  have hw0_perp : ⟪w0, e2⟫ = 0 := by
    simp only [w0, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he2_norm]
    ring
  have hw0_sq : ‖w0‖ ^ 2 = 1 - a ^ 2 := by
    rw [show w0 = q 5 - a • e2 from rfl, norm_sub_sq_real, hq 5, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, he2_norm]
    change 1 ^ 2 - 2 * (a * a) + a ^ 2 * 1 ^ 2 = 1 - a ^ 2
    ring
  have ha_diff : |a - zC uD| ≤ δ := by
    have hg : |⟪q 5, q 0⟫ - ⟪X_D 5, X_D 0⟫| ≤ δ := hgram 5 0
    have h50 : ⟪X_D 5, X_D 0⟫ = zC uD := by
      rw [XD_inner_5 0]
      simp [X_D_0, mkVec]
    simpa [a, e2, h50] using hg
  have ha_abs : |a| ≤ 1 := by
    simpa [a] using (abs_real_inner_le_norm (q 5) e2).trans (by rw [hq 5, he2_norm]; norm_num)
  have hw0_lb : (9 / 10 : ℝ) ≤ ‖w0‖ := by
    have ha_bounds : |a| ≤ 38 / 1000 := by
      have hz := zC_uD_bounds
      have hd : δ ≤ 1 / 1000 := by norm_num [δ, deltaGramDanzer]
      rcases abs_le.mp ha_diff with ⟨h1, h2⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ha_sq : a ^ 2 ≤ (38 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha_bounds 2
    have hsq_lb : (9 / 10 : ℝ) ^ 2 ≤ ‖w0‖ ^ 2 := by linarith [hw0_sq, ha_sq]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg w0)).mp hsq_lb
  have hw0_pos : 0 < ‖w0‖ := lt_of_lt_of_le (by norm_num) hw0_lb
  have hw0_sx_diff : |sx uD - ‖w0‖| ≤ δ := by
    have hsx_sq : sx uD ^ 2 + zC uD ^ 2 = 1 := by
      have h := sx_sq_uD
      unfold sx2 at h
      linarith
    have hprod_eq : (sx uD - ‖w0‖) * (sx uD + ‖w0‖) = (a - zC uD) * (a + zC uD) := by
      linarith [hw0_sq, hsx_sq]
    have hsum_abs : |a + zC uD| ≤ 1 / 10 := by
      have hz := zC_uD_bounds
      rcases abs_le.mp ha_diff with ⟨h1, h2⟩
      have hd : δ ≤ 1 / 1000 := by norm_num [δ, deltaGramDanzer]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod_le : |(a - zC uD) * (a + zC uD)| ≤ δ * (1 / 10) := by
      rw [abs_mul]
      exact mul_le_mul ha_diff hsum_abs (abs_nonneg _) hδ_pos.le
    have hden_ge : (1 : ℝ) ≤ sx uD + ‖w0‖ := by linarith [sx_uD_bounds.1, hw0_lb]
    have hprod_abs : |sx uD - ‖w0‖| * (sx uD + ‖w0‖) ≤ δ := by
      have hnonneg : 0 ≤ sx uD + ‖w0‖ := by linarith
      calc |sx uD - ‖w0‖| * (sx uD + ‖w0‖)
          = |sx uD - ‖w0‖| * |sx uD + ‖w0‖| := by rw [abs_of_nonneg hnonneg]
        _ = |(sx uD - ‖w0‖) * (sx uD + ‖w0‖)| := (abs_mul _ _).symm
        _ = |(a - zC uD) * (a + zC uD)| := by rw [hprod_eq]
        _ ≤ δ * (1 / 10) := hprod_le
        _ ≤ δ := by linarith [hδ_pos]
    calc |sx uD - ‖w0‖| = |sx uD - ‖w0‖| * 1 := (mul_one _).symm
      _ ≤ |sx uD - ‖w0‖| * (sx uD + ‖w0‖) := mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
      _ ≤ δ := hprod_abs
  let e0 : E3 := (‖w0‖)⁻¹ • w0
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw0_pos, inv_mul_cancel₀ hw0_pos.ne']
  have he0_e2 : ⟪e0, e2⟫ = 0 := by
    rw [real_inner_smul_left, hw0_perp, mul_zero]
  have he0_inner : ∀ i : Fin 17, |⟪e0, q i⟫ - X_D i 0| ≤ 5 * δ := fun i => by
    have hid : ‖w0‖ * (⟪e0, q i⟫ - X_D i 0) =
        (⟪q 5, q i⟫ - ⟪X_D 5, X_D i⟫) - a * (⟪e2, q i⟫ - X_D i 2) -
          (a - zC uD) * X_D i 2 + (sx uD - ‖w0‖) * X_D i 0 := by
      have hscale : ‖w0‖ * ⟪e0, q i⟫ = ⟪w0, q i⟫ := by
        simp only [e0, real_inner_smul_left]
        field_simp [hw0_pos.ne']
      have hw0q : ⟪w0, q i⟫ = ⟪q 5, q i⟫ - a * ⟪e2, q i⟫ := by
        simp only [w0, inner_sub_left, real_inner_smul_left]
      rw [mul_sub, hscale, hw0q, XD_inner_5 i]
      ring
    have hrhs_le : |‖w0‖ * (⟪e0, q i⟫ - X_D i 0)| ≤ 4 * δ := by
      rw [hid]
      have h1 : |⟪q 5, q i⟫ - ⟪X_D 5, X_D i⟫| ≤ δ := hgram 5 i
      have h2 : |a * (⟪e2, q i⟫ - X_D i 2)| ≤ δ := by
        rw [abs_mul]
        simpa using mul_le_mul ha_abs (he2_inner i) (abs_nonneg _) zero_le_one
      have h3 : |(a - zC uD) * X_D i 2| ≤ δ := by
        rw [abs_mul]
        simpa using mul_le_mul ha_diff (hXD1 i 2) (abs_nonneg _) hδ_pos.le
      have h4 : |(sx uD - ‖w0‖) * X_D i 0| ≤ δ := by
        rw [abs_mul]
        simpa using mul_le_mul hw0_sx_diff (hXD1 i 0) (abs_nonneg _) hδ_pos.le
      calc |(⟪q 5, q i⟫ - ⟪X_D 5, X_D i⟫) - a * (⟪e2, q i⟫ - X_D i 2) -
              (a - zC uD) * X_D i 2 + (sx uD - ‖w0‖) * X_D i 0|
          ≤ |(⟪q 5, q i⟫ - ⟪X_D 5, X_D i⟫) - a * (⟪e2, q i⟫ - X_D i 2) -
              (a - zC uD) * X_D i 2| + |(sx uD - ‖w0‖) * X_D i 0| := abs_add_le _ _
        _ ≤ (|(⟪q 5, q i⟫ - ⟪X_D 5, X_D i⟫) - a * (⟪e2, q i⟫ - X_D i 2)| +
              |(a - zC uD) * X_D i 2|) + |(sx uD - ‖w0‖) * X_D i 0| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ ((|⟪q 5, q i⟫ - ⟪X_D 5, X_D i⟫| + |a * (⟪e2, q i⟫ - X_D i 2)|) +
              |(a - zC uD) * X_D i 2|) + |(sx uD - ‖w0‖) * X_D i 0| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ ≤ 4 * δ := by linarith
    have hmul_lb : (9 / 10 : ℝ) * |⟪e0, q i⟫ - X_D i 0| ≤ 4 * δ := by
      have h1 : (9 / 10 : ℝ) * |⟪e0, q i⟫ - X_D i 0| ≤ ‖w0‖ * |⟪e0, q i⟫ - X_D i 0| :=
        mul_le_mul_of_nonneg_right hw0_lb (abs_nonneg _)
      have h2 : ‖w0‖ * |⟪e0, q i⟫ - X_D i 0| = |‖w0‖ * (⟪e0, q i⟫ - X_D i 0)| := by
        rw [abs_mul, abs_of_pos hw0_pos]
      exact h1.trans (h2.trans_le hrhs_le)
    linarith
  -- Anchor 1: e1 := normalize (q 7 - ⟪q 7, e2⟫ • e2 - ⟪q 7, e0⟫ • e0)
  let b : ℝ := ⟪q 7, e2⟫
  let c : ℝ := ⟪q 7, e0⟫
  let w1 : E3 := q 7 - b • e2 - c • e0
  have hc_abs : |c| ≤ 5 * δ := by
    have h70 : X_D 7 0 = 0 := by simp [X_D_7, mkVec]
    have h7 := he0_inner 7
    rw [h70, sub_zero, real_inner_comm] at h7
    exact h7
  have hb_diff : |b - zD uD| ≤ δ := by
    have hg : |⟪q 7, q 0⟫ - ⟪X_D 7, X_D 0⟫| ≤ δ := hgram 7 0
    have h70 : ⟪X_D 7, X_D 0⟫ = zD uD := by
      rw [XD_inner_7 0]
      simp [X_D_0, mkVec]
    simpa [b, e2, h70] using hg
  have hb_abs : |b| ≤ 1 := by
    simpa [b] using (abs_real_inner_le_norm (q 7) e2).trans (by rw [hq 7, he2_norm]; norm_num)
  have hw1_e2 : ⟪w1, e2⟫ = 0 := by
    simp only [w1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he2_norm, he0_e2]
    ring
  have he2_e0 : ⟪e2, e0⟫ = 0 := by rw [real_inner_comm]; exact he0_e2
  have hw1_e0 : ⟪w1, e0⟫ = 0 := by
    simp only [w1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he0_norm, he2_e0]
    ring
  have hw1_sq : ‖w1‖ ^ 2 = 1 - b ^ 2 - c ^ 2 := by
    have hq7b : ‖q 7 - b • e2‖ ^ 2 = 1 - b ^ 2 := by
      rw [norm_sub_sq_real, hq 7, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, he2_norm]
      change 1 ^ 2 - 2 * (b * b) + b ^ 2 * 1 ^ 2 = 1 - b ^ 2
      ring
    have hperp7c : ⟪q 7 - b • e2, c • e0⟫ = c ^ 2 := by
      rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, he2_e0]
      change c * (c - b * 0) = c ^ 2
      ring
    rw [show w1 = (q 7 - b • e2) - c • e0 from rfl, norm_sub_sq_real, hq7b, hperp7c, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, he0_norm]
    ring
  have hw1_lb : (9 / 10 : ℝ) ≤ ‖w1‖ := by
    have hb_bounds : |b| ≤ 25 / 100 := by
      have hz := zD_uD_bounds
      have hd : δ ≤ 1 / 1000 := by norm_num [δ, deltaGramDanzer]
      rcases abs_le.mp hb_diff with ⟨h1, h2⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc_small : |c| ≤ 1 / 1000 := by
      have : 5 * δ ≤ 1 / 1000 := by norm_num [δ, deltaGramDanzer]
      linarith
    have hb_sq : b ^ 2 ≤ (25 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb_bounds 2
    have hc_sq : c ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc_small 2
    have hsq_lb : (9 / 10 : ℝ) ^ 2 ≤ ‖w1‖ ^ 2 := by linarith [hw1_sq, hb_sq, hc_sq]
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg w1)).mp hsq_lb
  have hw1_pos : 0 < ‖w1‖ := lt_of_lt_of_le (by norm_num) hw1_lb
  have hw1_sy_diff : |sy uD - ‖w1‖| ≤ δ := by
    have hsy_sq : sy uD ^ 2 + zD uD ^ 2 = 1 := by
      have h := sy_sq_uD
      unfold sy2 at h
      linarith
    have hprod_eq : (sy uD - ‖w1‖) * (sy uD + ‖w1‖) = (b - zD uD) * (b + zD uD) + c ^ 2 := by
      linarith [hw1_sq, hsy_sq]
    have hsum_abs : |b + zD uD| ≤ 6 / 10 := by
      have hz := zD_uD_bounds
      rcases abs_le.mp hb_diff with ⟨h1, h2⟩
      have hd : δ ≤ 1 / 1000 := by norm_num [δ, deltaGramDanzer]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc2_le : c ^ 2 ≤ 1 / 10 * δ := by
      have hc2' : c ^ 2 ≤ (5 * δ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
      have h5d : 25 * δ ≤ 1 / 10 := by norm_num [δ, deltaGramDanzer]
      nlinarith
    have hprod_le : |(b - zD uD) * (b + zD uD) + c ^ 2| ≤ δ := by
      have h1 : |(b - zD uD) * (b + zD uD)| ≤ δ * (6 / 10) := by
        rw [abs_mul]
        exact mul_le_mul hb_diff hsum_abs (abs_nonneg _) hδ_pos.le
      have h2 : |c ^ 2| ≤ 1 / 10 * δ := by simpa [abs_of_nonneg (sq_nonneg c)] using hc2_le
      exact (abs_add_le _ _).trans (by linarith)
    have hden_ge : (1 : ℝ) ≤ sy uD + ‖w1‖ := by linarith [sy_uD_bounds.1, hw1_lb]
    have hprod_abs : |sy uD - ‖w1‖| * (sy uD + ‖w1‖) ≤ δ := by
      have hnonneg : 0 ≤ sy uD + ‖w1‖ := by linarith
      calc |sy uD - ‖w1‖| * (sy uD + ‖w1‖)
          = |sy uD - ‖w1‖| * |sy uD + ‖w1‖| := by rw [abs_of_nonneg hnonneg]
        _ = |(sy uD - ‖w1‖) * (sy uD + ‖w1‖)| := (abs_mul _ _).symm
        _ = |(b - zD uD) * (b + zD uD) + c ^ 2| := by rw [hprod_eq]
        _ ≤ δ := hprod_le
    calc |sy uD - ‖w1‖| = |sy uD - ‖w1‖| * 1 := (mul_one _).symm
      _ ≤ |sy uD - ‖w1‖| * (sy uD + ‖w1‖) := mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
      _ ≤ δ := hprod_abs
  let e1 : E3 := (‖w1‖)⁻¹ • w1
  have he1_norm : ‖e1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw1_pos, inv_mul_cancel₀ hw1_pos.ne']
  have he1_e2 : ⟪e1, e2⟫ = 0 := by rw [real_inner_smul_left, hw1_e2, mul_zero]
  have he1_e0 : ⟪e1, e0⟫ = 0 := by rw [real_inner_smul_left, hw1_e0, mul_zero]
  have he1_inner : ∀ i : Fin 17, |⟪e1, q i⟫ - X_D i 1| ≤ 10 * δ := fun i => by
    have hid : ‖w1‖ * (⟪e1, q i⟫ - X_D i 1) =
        (⟪q 7, q i⟫ - ⟪X_D 7, X_D i⟫) - b * (⟪e2, q i⟫ - X_D i 2) -
          (b - zD uD) * X_D i 2 - c * ⟪e0, q i⟫ + (sy uD - ‖w1‖) * X_D i 1 := by
      have hscale : ‖w1‖ * ⟪e1, q i⟫ = ⟪w1, q i⟫ := by
        simp only [e1, real_inner_smul_left]
        field_simp [hw1_pos.ne']
      have hw1q : ⟪w1, q i⟫ = ⟪q 7, q i⟫ - b * ⟪e2, q i⟫ - c * ⟪e0, q i⟫ := by
        simp only [w1, inner_sub_left, real_inner_smul_left]
      rw [mul_sub, hscale, hw1q, XD_inner_7 i]
      ring
    have he0q : |⟪e0, q i⟫| ≤ 1 := by
      simpa using (abs_real_inner_le_norm e0 (q i)).trans (by rw [he0_norm, hq i]; norm_num)
    have hrhs_le : |‖w1‖ * (⟪e1, q i⟫ - X_D i 1)| ≤ 9 * δ := by
      rw [hid]
      have h1 : |⟪q 7, q i⟫ - ⟪X_D 7, X_D i⟫| ≤ δ := hgram 7 i
      have h2 : |b * (⟪e2, q i⟫ - X_D i 2)| ≤ δ := by
        rw [abs_mul]
        simpa using mul_le_mul hb_abs (he2_inner i) (abs_nonneg _) zero_le_one
      have h3 : |(b - zD uD) * X_D i 2| ≤ δ := by
        rw [abs_mul]
        simpa using mul_le_mul hb_diff (hXD1 i 2) (abs_nonneg _) hδ_pos.le
      have h4 : |c * ⟪e0, q i⟫| ≤ 5 * δ := by
        rw [abs_mul]
        simpa using mul_le_mul hc_abs he0q (abs_nonneg _) (by positivity)
      have h5 : |(sy uD - ‖w1‖) * X_D i 1| ≤ δ := by
        rw [abs_mul]
        simpa using mul_le_mul hw1_sy_diff (hXD1 i 1) (abs_nonneg _) hδ_pos.le
      calc |(⟪q 7, q i⟫ - ⟪X_D 7, X_D i⟫) - b * (⟪e2, q i⟫ - X_D i 2) -
              (b - zD uD) * X_D i 2 - c * ⟪e0, q i⟫ + (sy uD - ‖w1‖) * X_D i 1|
          ≤ |(⟪q 7, q i⟫ - ⟪X_D 7, X_D i⟫) - b * (⟪e2, q i⟫ - X_D i 2) -
              (b - zD uD) * X_D i 2 - c * ⟪e0, q i⟫| + |(sy uD - ‖w1‖) * X_D i 1| :=
            abs_add_le _ _
        _ ≤ (|(⟪q 7, q i⟫ - ⟪X_D 7, X_D i⟫) - b * (⟪e2, q i⟫ - X_D i 2) -
              (b - zD uD) * X_D i 2| + |c * ⟪e0, q i⟫|) + |(sy uD - ‖w1‖) * X_D i 1| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ ((|(⟪q 7, q i⟫ - ⟪X_D 7, X_D i⟫) - b * (⟪e2, q i⟫ - X_D i 2)| +
              |(b - zD uD) * X_D i 2|) + |c * ⟪e0, q i⟫|) + |(sy uD - ‖w1‖) * X_D i 1| :=
            add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
        _ ≤ (((|⟪q 7, q i⟫ - ⟪X_D 7, X_D i⟫| + |b * (⟪e2, q i⟫ - X_D i 2)|) +
              |(b - zD uD) * X_D i 2|) + |c * ⟪e0, q i⟫|) + |(sy uD - ‖w1‖) * X_D i 1| :=
            add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
        _ ≤ 9 * δ := by linarith
    have hmul_lb : (9 / 10 : ℝ) * |⟪e1, q i⟫ - X_D i 1| ≤ 9 * δ := by
      have h1 : (9 / 10 : ℝ) * |⟪e1, q i⟫ - X_D i 1| ≤ ‖w1‖ * |⟪e1, q i⟫ - X_D i 1| :=
        mul_le_mul_of_nonneg_right hw1_lb (abs_nonneg _)
      have h2 : ‖w1‖ * |⟪e1, q i⟫ - X_D i 1| = |‖w1‖ * (⟪e1, q i⟫ - X_D i 1)| := by
        rw [abs_mul, abs_of_pos hw1_pos]
      exact h1.trans (h2.trans_le hrhs_le)
    linarith
  -- Assemble orthogonal frame matrix R with rows e0, e1, e2
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e0.ofLp, e1.ofLp, e2.ofLp]
  have hRO : R ∈ O3Mat := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext a b
    have hi0 : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm, one_pow]
    have hi1 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
    have hi2 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he2_norm, one_pow]
    have h10 : ⟪e1, e0⟫ = 0 := he1_e0
    have h01 : ⟪e0, e1⟫ = 0 := by rw [real_inner_comm]; exact he1_e0
    have h20 : ⟪e2, e0⟫ = 0 := by rw [real_inner_comm]; exact he0_e2
    have h21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact he1_e2
    fin_cases a <;> fin_cases b <;>
      simp [R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    · rw [← inner_E3_eq]; exact hi0
    · rw [← inner_E3_eq]; exact h01
    · rw [← inner_E3_eq]; exact he0_e2
    · rw [← inner_E3_eq]; exact h10
    · rw [← inner_E3_eq]; exact hi1
    · rw [← inner_E3_eq]; exact he1_e2
    · rw [← inner_E3_eq]; exact h20
    · rw [← inner_E3_eq]; exact h21
    · rw [← inner_E3_eq]; exact hi2
  have hRq_0 : ∀ i : Fin 17, (actMat R (q i)) 0 = ⟪e0, q i⟫ := fun i => by
    simp [actMat, R, dotProduct, Fin.sum_univ_three, inner_E3_eq]
  have hRq_1 : ∀ i : Fin 17, (actMat R (q i)) 1 = ⟪e1, q i⟫ := fun i => by
    simp [actMat, R, dotProduct, Fin.sum_univ_three, inner_E3_eq]
  have hRq_2 : ∀ i : Fin 17, (actMat R (q i)) 2 = ⟪e2, q i⟫ := fun i => by
    simp [actMat, R, dotProduct, Fin.sum_univ_three, inner_E3_eq]
  have hpt : ∀ i : Fin 17, ‖actMat R (q i) - X_D i‖ ^ 2 ≤ 126 * δ ^ 2 := fun i => by
    rw [norm_sq_E3_eq]
    simp only [PiLp.sub_apply, hRq_0 i, hRq_1 i, hRq_2 i]
    have d0 : (⟪e0, q i⟫ - X_D i 0) ^ 2 ≤ (5 * δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he0_inner i) 2
    have d1 : (⟪e1, q i⟫ - X_D i 1) ^ 2 ≤ (10 * δ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he1_inner i) 2
    have d2 : (⟪e2, q i⟫ - X_D i 2) ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (he2_inner i) 2
    linarith
  have hsq_le : l2NormSq (fun i => actMat R (q i) - X_D i) ≤ rDanzer ^ 2 := by
    have hsum17 : l2NormSq (fun i => actMat R (q i) - X_D i) ≤ ∑ _i : Fin 17, (126 * δ ^ 2) :=
      Finset.sum_le_sum fun i _ => hpt i
    have hcard17 : (∑ _i : Fin 17, (126 * δ ^ 2)) = 2142 * δ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    have hr_num : (2142 : ℝ) * δ ^ 2 ≤ rDanzer ^ 2 := by
      norm_num [δ, deltaGramDanzer, rDanzer, kappaDanzer]
    exact hsum17.trans (hcard17.trans_le hr_num)
  have hnorm_le : l2Norm (fun i => actMat R (q i) - X_D i) ≤ rDanzer :=
    l2Norm_le_of_sq_le (by norm_num [rDanzer, kappaDanzer]) hsq_le
  obtain ⟨Rstar, hRstar, hmin⟩ := exists_O3_minimizer q X_D
  rw [← l2Norm_eq_distO3_of_isMinOn hRstar hmin]
  exact (Real.sqrt_le_sqrt (hmin hRO)).trans hnorm_le

theorem danzer17_gram_bridge_local_optimality {q : Fin 17 → E3}
    (hq : ∀ i, ‖q i‖ = 1)
    (hq_code : ∀ i j : Fin 17, i ≠ j → ⟪q i, q j⟫ ≤ uD)
    (hgram : ∃ σ : Equiv.Perm (Fin 17),
      ∀ i j : Fin 17, |⟪q i, q j⟫ - ⟪X_D (σ i), X_D (σ j)⟫| ≤ deltaGramDanzer) :
    SameO3Perm q X_D ∧ SameSO3Perm q X_D := by
  obtain ⟨σ, hσ⟩ := hgram
  let q' : Fin 17 → E3 := fun i => q (σ.symm i)
  have hq' : ∀ i, ‖q' i‖ = 1 := fun i => hq (σ.symm i)
  have hq'_code : ∀ i j : Fin 17, i ≠ j → ⟪q' i, q' j⟫ ≤ uD :=
    fun i j hij => hq_code (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
  have hgram' : ∀ i j : Fin 17, |⟪q' i, q' j⟫ - ⟪X_D i, X_D j⟫| ≤ deltaGramDanzer := fun i j => by
    simpa [q', σ.apply_symm_apply] using hσ (σ.symm i) (σ.symm j)
  have hO3' : SameO3 q' X_D :=
    danzer17_O3_local_optimality hq' hq'_code (danzer17_gram_to_O3_ball hq' hgram')
  obtain ⟨R, hRO, hq'eq⟩ := hO3'
  have hO3Perm : SameO3Perm q X_D := ⟨R, σ, hRO, fun i => by
    have hi := hq'eq (σ i)
    simpa [q', σ.symm_apply_apply] using hi⟩
  exact ⟨hO3Perm, (danzer17_sameO3Perm_iff_sameSO3Perm q).mp hO3Perm⟩

/-- Bundled M4 theorem summarizing symmetry classification, `SO(3)`/`O(3)` quantitative local
isolation (`rDanzer = 1 / 16000`), and the 3-anchor `{0, 5, 7}` Gram-matrix bridge theorem
(`deltaGramDanzer = 1 / 2000000`) for Danzer's `N = 17` configuration `X_D`. -/
theorem danzer17_m4_complete :
    (∀ q : Fin 17 → E3, SameO3Perm q X_D ↔ SameSO3Perm q X_D) ∧
    (∃ q : Fin 17 → E3, SameO3 q X_D ∧ ¬ SameSO3 q X_D) ∧
    (∀ q : Fin 17 → E3, (∀ i, ‖q i‖ = 1) →
      (∀ e ∈ danzerEdgesFinset, ⟪q e.1, q e.2⟫ ≤ uD) →
      distSO3 q X_D ≤ rDanzer → SameSO3 q X_D) ∧
    (∀ q : Fin 17 → E3, (∀ i, ‖q i‖ = 1) →
      (∀ i j : Fin 17, i ≠ j → ⟪q i, q j⟫ ≤ uD) →
      distO3 q X_D ≤ rDanzer → SameO3 q X_D) ∧
    (∀ q : Fin 17 → E3, (∀ i, ‖q i‖ = 1) →
      (∀ i j : Fin 17, i ≠ j → ⟪q i, q j⟫ ≤ uD) →
      (∃ σ : Equiv.Perm (Fin 17),
        ∀ i j : Fin 17, |⟪q i, q j⟫ - ⟪X_D (σ i), X_D (σ j)⟫| ≤ deltaGramDanzer) →
      SameO3Perm q X_D ∧ SameSO3Perm q X_D) :=
  ⟨danzer17_sameO3Perm_iff_sameSO3Perm,
   danzer17_fixed_label_O3_not_SO3,
   fun _ hq hcode hnear => danzer17_SO3_local_optimality hq hcode hnear,
   fun _ hq hcode hnear => danzer17_O3_local_optimality hq hcode hnear,
   fun _ hq hcode hgram => danzer17_gram_bridge_local_optimality hq hcode hgram⟩

end

end TammesContactGraphs.Danzer17
