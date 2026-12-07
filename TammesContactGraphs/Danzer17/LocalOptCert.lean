import TammesContactGraphs.LocalOpt.Jamming
import TammesContactGraphs.Danzer17.Separation
import Mathlib.Data.Fin.VecNotation

/-!
# Exact rational stress and left-inverse spectral certificates for Danzer's `N = 17` configuration

Generated deterministically by `scripts/verify_m4_certificates.py --emit-lean`.
All integer Frobenius norm checks use row-split pure kernel `decide` (`zero` `native_decide`,
`zero` `sorry`), and the stress residual and spectral perturbation bounds derive directly from
`Coords.lean` outward rational intervals.
-/

namespace TammesContactGraphs.Danzer17

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open TammesContactGraphs.LocalOpt

/-- Verified 9-orbit rational equilibrium stress weights (denominator `10^7`, summing to `1`). -/
def wOrbitHat (e : Fin 17 × Fin 17) : ℝ :=
  if (e.1 = 0 ∧ (e.2 = 1 ∨ e.2 = 2 ∨ e.2 = 3 ∨ e.2 = 4)) then (303832 / 10000000 : ℝ)
  else if ((e.1 = 1 ∨ e.1 = 2) ∧ e.2 = 5) ∨ ((e.1 = 3 ∨ e.1 = 4) ∧ e.2 = 6) then (381807 / 10000000 : ℝ)
  else if ((e.1 = 1 ∨ e.1 = 3) ∧ e.2 = 7) ∨ ((e.1 = 2 ∨ e.1 = 4) ∧ e.2 = 8) then (317939 / 10000000 : ℝ)
  else if (e.1 = 5 ∧ (e.2 = 9 ∨ e.2 = 10)) ∨ (e.1 = 6 ∧ (e.2 = 11 ∨ e.2 = 12)) then (366758 / 10000000 : ℝ)
  else if (e.1 = 7 ∧ (e.2 = 9 ∨ e.2 = 11)) ∨ (e.1 = 8 ∧ (e.2 = 10 ∨ e.2 = 12)) then (349843 / 10000000 : ℝ)
  else if (e.1 = 5 ∧ e.2 = 13) ∨ (e.1 = 6 ∧ e.2 = 14) then (311024 / 10000000 : ℝ)
  else if ((e.1 = 9 ∨ e.1 = 10) ∧ e.2 = 13) ∨ ((e.1 = 11 ∨ e.1 = 12) ∧ e.2 = 14) then (94243 / 10000000 : ℝ)
  else if ((e.1 = 9 ∨ e.1 = 11) ∧ e.2 = 15) ∨ ((e.1 = 10 ∨ e.1 = 12) ∧ e.2 = 16) then (256880 / 10000000 : ℝ)
  else if ((e.1 = 13 ∨ e.1 = 14) ∧ (e.2 = 15 ∨ e.2 = 16)) then (273186 / 10000000 : ℝ)
  else 0

/-- Canonical `34`-edge `Finset` matching `danzerContactPairs`. -/
def danzerEdgesFinset : Finset (Fin 17 × Fin 17) :=
  danzerContactPairs.toFinset

def wMinHat : ℝ := 94243 / 10000000
def etaHat : ℝ := 1 / 500000
def cHat : ℝ := 1 / 12
def kappaDanzer : ℝ := 1 / 8000
def rDanzer : ℝ := min 1 (kappaDanzer / 2)
def deltaGramDanzer : ℝ := 1 / 2000000

theorem danzerEdgesFinset_card : danzerEdgesFinset.card = 34 := by
  decide

theorem danzerEdgesFinset_nonempty : danzerEdgesFinset.Nonempty := by
  rw [← Finset.card_pos, danzerEdgesFinset_card]
  norm_num

private theorem danzerContactPairs_mem_edge :
    danzerContactPairs.all (fun e => danzerContactEdge e.1 e.2) = true := by
  decide

private theorem danzerContactPairs_irrefl :
    danzerContactPairs.all (fun e => decide (e.1 ≠ e.2)) = true := by
  decide

theorem danzerEdgesFinset_mem_edge {e : Fin 17 × Fin 17} (he : e ∈ danzerEdgesFinset) :
    danzerContactEdge e.1 e.2 = true := by
  simp only [danzerEdgesFinset, List.mem_toFinset] at he
  exact List.all_eq_true.mp danzerContactPairs_mem_edge e he

theorem danzerEdgesFinset_irrefl {e : Fin 17 × Fin 17} (he : e ∈ danzerEdgesFinset) :
    e.1 ≠ e.2 := by
  simp only [danzerEdgesFinset, List.mem_toFinset] at he
  exact of_decide_eq_true (List.all_eq_true.mp danzerContactPairs_irrefl e he)

theorem wMinHat_range : 0 < wMinHat ∧ wMinHat < 1 := by
  norm_num [wMinHat]

theorem wOrbitHat_lb {e : Fin 17 × Fin 17} (he : e ∈ danzerEdgesFinset) :
    wMinHat ≤ wOrbitHat e := by
  simp only [danzerEdgesFinset, List.mem_toFinset, danzerContactPairs, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;>
    norm_num [wOrbitHat, wMinHat]

theorem wOrbitHat_sum : ∑ e ∈ danzerEdgesFinset, wOrbitHat e = 1 := by
  have hnd : danzerContactPairs.Nodup := by decide
  rw [danzerEdgesFinset, List.sum_toFinset _ hnd]
  simp only [danzerContactPairs]
  norm_num [wOrbitHat]

/-! ## Coordinate and product enclosures at `uD` -/

private theorem mkVec_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkVec x₁ y₁ z₁ + mkVec x₂ y₂ z₂ = mkVec (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext k; fin_cases k <;> simp [mkVec]

private theorem mkVec_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkVec x₁ y₁ z₁ - mkVec x₂ y₂ z₂ = mkVec (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext k; fin_cases k <;> simp [mkVec]

private theorem mkVec_smul (c x y z : ℝ) :
    c • mkVec x y z = mkVec (c * x) (c * y) (c * z) := by
  ext k; fin_cases k <;> simp [mkVec, smul_eq_mul]

private theorem norm_sq_mkVec (x y z : ℝ) :
    ‖mkVec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_E3_eq]; simp [mkVec]

private theorem mul_pos_pos_Icc {a b a0 a1 b0 b1 L U : ℝ}
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1)
    (hL : L = a0 * b0) (hU : U = a1 * b1) :
    L ≤ a * b ∧ a * b ≤ U := by
  subst hL hU
  constructor <;> nlinarith

private theorem mul_pos_neg_Icc {a b a0 a1 b0 b1 L U : ℝ}
    (ha0 : 0 ≤ a0) (hb1 : b1 ≤ 0) (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1)
    (hL : L = a1 * b0) (hU : U = a0 * b1) :
    L ≤ a * b ∧ a * b ≤ U := by
  subst hL hU
  constructor <;> nlinarith

theorem sx_uD_bounds : (999316 / 1000000 : ℝ) ≤ sx uD ∧ sx uD ≤ (999318 / 1000000 : ℝ) := by
  have hlo_sq : (999316 / 1000000 : ℝ) ^ 2 ≤ sx2 uD := by
    linarith [sx2_uD_bounds.1, show (999316 / 1000000 : ℝ) ^ 2 ≤ 998634 / 1000000 by norm_num]
  have hhi_sq : sx2 uD ≤ (999318 / 1000000 : ℝ) ^ 2 := by
    linarith [sx2_uD_bounds.2, show (998635 / 1000000 : ℝ) ≤ (999318 / 1000000 : ℝ) ^ 2 by norm_num]
  constructor
  · calc (999316 / 1000000 : ℝ) = Real.sqrt ((999316 / 1000000 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (sx2 uD) := Real.sqrt_le_sqrt hlo_sq
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hhi_sq⟩

theorem sy_uD_bounds : (969458 / 1000000 : ℝ) ≤ sy uD ∧ sy uD ≤ (969461 / 1000000 : ℝ) := by
  have hlo_sq : (969458 / 1000000 : ℝ) ^ 2 ≤ sy2 uD := by
    linarith [sy2_uD_bounds.1, show (969458 / 1000000 : ℝ) ^ 2 ≤ 939850 / 1000000 by norm_num]
  have hhi_sq : sy2 uD ≤ (969461 / 1000000 : ℝ) ^ 2 := by
    linarith [sy2_uD_bounds.2, show (939853 / 1000000 : ℝ) ≤ (969461 / 1000000 : ℝ) ^ 2 by norm_num]
  constructor
  · calc (969458 / 1000000 : ℝ) = Real.sqrt ((969458 / 1000000 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (sy2 uD) := Real.sqrt_le_sqrt hlo_sq
  · exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hhi_sq⟩

private theorem one_uD_bounds : (1 : ℝ) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ) := ⟨le_rfl, le_rfl⟩
private theorem xB_bounds :
    (151324673077 / 250000000000 : ℝ) ≤ rxB uD * sx uD ∧ rxB uD * sx uD ≤ (60530190237 / 100000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) rxB_uD_bounds sx_uD_bounds (by norm_num) (by norm_num)

private theorem yB_bounds :
    (24449246031 / 50000000000 : ℝ) ≤ ryB uD * sy uD ∧ ryB uD * sy uD ≤ (488989342173 / 1000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) ryB_uD_bounds sy_uD_bounds (by norm_num) (by norm_num)

private theorem xE_bounds :
    (159688947997 / 250000000000 : ℝ) ≤ rxE uD * sx uD ∧ rxE uD * sx uD ≤ (63875906901 / 100000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) rxE_uD_bounds sx_uD_bounds (by norm_num) (by norm_num)

private theorem yE_bounds :
    (179474305353 / 250000000000 : ℝ) ≤ ryE uD * sy uD ∧ ryE uD * sy uD ≤ (717904290259 / 1000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) ryE_uD_bounds sy_uD_bounds (by norm_num) (by norm_num)

private theorem xF_bounds :
    (5128239883 / 7812500000 : ℝ) ≤ rxF uD * sx uD ∧ rxF uD * sx uD ≤ (328209508353 / 500000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) rxF_uD_bounds sx_uD_bounds (by norm_num) (by norm_num)

private theorem yG_bounds :
    (138476895991 / 250000000000 : ℝ) ≤ ryG uD * sy uD ∧ ryG uD * sy uD ≤ (276956587941 / 500000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) ryG_uD_bounds sy_uD_bounds (by norm_num) (by norm_num)

private theorem uD_one_bounds :
    (392559 / 625000 : ℝ) ≤ uD * (1) ∧ uD * (1) ≤ (1256189 / 2000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds one_uD_bounds (by norm_num) (by norm_num)

private theorem uD_uD_bounds :
    (154102568481 / 390625000000 : ℝ) ≤ uD * (uD) ∧ uD * (uD) ≤ (1578010803721 / 4000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds uD_bounds (by norm_num) (by norm_num)

private theorem uD_zC_bounds :
    (3626067483 / 156250000000 : ℝ) ≤ uD * (zC uD) ∧ uD * (zC uD) ≤ (46414927361 / 2000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds zC_uD_bounds (by norm_num) (by norm_num)

private theorem uD_zD_bounds :
    (385100379 / 2500000000 : ℝ) ≤ uD * (zD uD) ∧ uD * (zD uD) ≤ (308084120817 / 2000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds zD_uD_bounds (by norm_num) (by norm_num)

private theorem uD_zE_bounds :
    (-173845251899 / 1000000000000 : ℝ) ≤ uD * (zE uD) ∧ uD * (zE uD) ≤ (-108652872579 / 625000000000 : ℝ) :=
  mul_pos_neg_Icc (by norm_num) (by norm_num) uD_bounds zE_uD_bounds (by norm_num) (by norm_num)

private theorem uD_zF_bounds :
    (-947667725411 / 2000000000000 : ℝ) ≤ uD * (zF uD) ∧ uD * (zF uD) ≤ (-148072862241 / 312500000000 : ℝ) :=
  mul_pos_neg_Icc (by norm_num) (by norm_num) uD_bounds zF_uD_bounds (by norm_num) (by norm_num)

private theorem uD_zG_bounds :
    (-1045874069053 / 2000000000000 : ℝ) ≤ uD * (zG uD) ∧ uD * (zG uD) ≤ (-5106800031 / 9765625000 : ℝ) :=
  mul_pos_neg_Icc (by norm_num) (by norm_num) uD_bounds zG_uD_bounds (by norm_num) (by norm_num)

private theorem uD_sx_bounds :
    (98072622411 / 156250000000 : ℝ) ≤ uD * (sx uD) ∧ uD * (sx uD) ≤ (627666139551 / 1000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds sx_uD_bounds (by norm_num) (by norm_num)

private theorem uD_sy_bounds :
    (190284731511 / 312500000000 : ℝ) ≤ uD * (sy uD) ∧ uD * (sy uD) ≤ (1217826244129 / 2000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds sy_uD_bounds (by norm_num) (by norm_num)

private theorem uD_xB_bounds :
    (59403862338434043 / 156250000000000000 : ℝ) ≤ uD * (rxB uD * sx uD) ∧ uD * (rxB uD * sx uD) ≤ (76037359143626793 / 200000000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds xB_bounds (by norm_num) (by norm_num)

private theorem uD_yB_bounds :
    (9597771572683329 / 31250000000000000 : ℝ) ≤ uD * (ryB uD * sy uD) ∧ uD * (ryB uD * sy uD) ≤ (614263032754958697 / 2000000000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds yB_bounds (by norm_num) (by norm_num)

private theorem uD_xE_bounds :
    (62687333736754323 / 156250000000000000 : ℝ) ≤ uD * (rxE uD * sx uD) ∧ uD * (rxE uD * sx uD) ≤ (80240211614060289 / 200000000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds xE_bounds (by norm_num) (by norm_num)

private theorem uD_yE_bounds :
    (70454253835068327 / 156250000000000000 : ℝ) ≤ uD * (ryE uD * sy uD) ∧ uD * (ryE uD * sy uD) ≤ (901823472476162951 / 2000000000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds yE_bounds (by norm_num) (by norm_num)

private theorem uD_xF_bounds :
    (2013136720230597 / 4882812500000000 : ℝ) ≤ uD * (rxF uD * sx uD) ∧ uD * (rxF uD * sx uD) ≤ (412293174088446717 / 1000000000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds xF_bounds (by norm_num) (by norm_num)

private theorem uD_yG_bounds :
    (54360351813330969 / 156250000000000000 : ℝ) ≤ uD * (ryG uD * sy uD) ∧ uD * (ryG uD * sy uD) ≤ (347909819249016849 / 1000000000000000000 : ℝ) :=
  mul_pos_pos_Icc (by norm_num) (by norm_num) uD_bounds yG_bounds (by norm_num) (by norm_num)

/-! ## Edge-weight evaluation and stress residual certificate (`η = 1 / 500000`) -/

private theorem wEdge_0_1 : wOrbitHat (0, 1) = (303832 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_0_2 : wOrbitHat (0, 2) = (303832 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_0_3 : wOrbitHat (0, 3) = (303832 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_0_4 : wOrbitHat (0, 4) = (303832 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_1_5 : wOrbitHat (1, 5) = (381807 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_2_5 : wOrbitHat (2, 5) = (381807 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_3_6 : wOrbitHat (3, 6) = (381807 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_4_6 : wOrbitHat (4, 6) = (381807 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_1_7 : wOrbitHat (1, 7) = (317939 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_3_7 : wOrbitHat (3, 7) = (317939 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_2_8 : wOrbitHat (2, 8) = (317939 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_4_8 : wOrbitHat (4, 8) = (317939 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_5_9 : wOrbitHat (5, 9) = (366758 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_5_10 : wOrbitHat (5, 10) = (366758 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_6_11 : wOrbitHat (6, 11) = (366758 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_6_12 : wOrbitHat (6, 12) = (366758 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_7_9 : wOrbitHat (7, 9) = (349843 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_7_11 : wOrbitHat (7, 11) = (349843 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_8_10 : wOrbitHat (8, 10) = (349843 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_8_12 : wOrbitHat (8, 12) = (349843 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_5_13 : wOrbitHat (5, 13) = (311024 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_6_14 : wOrbitHat (6, 14) = (311024 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_9_13 : wOrbitHat (9, 13) = (94243 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_10_13 : wOrbitHat (10, 13) = (94243 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_11_14 : wOrbitHat (11, 14) = (94243 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_12_14 : wOrbitHat (12, 14) = (94243 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_9_15 : wOrbitHat (9, 15) = (256880 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_11_15 : wOrbitHat (11, 15) = (256880 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_10_16 : wOrbitHat (10, 16) = (256880 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_12_16 : wOrbitHat (12, 16) = (256880 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_13_15 : wOrbitHat (13, 15) = (273186 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_14_15 : wOrbitHat (14, 15) = (273186 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_13_16 : wOrbitHat (13, 16) = (273186 / 10000000 : ℝ) := by norm_num [wOrbitHat]
private theorem wEdge_14_16 : wOrbitHat (14, 16) = (273186 / 10000000 : ℝ) := by norm_num [wOrbitHat]

private theorem filter_sphStressResidual (i : Fin 17) (S : Finset (Fin 17 × Fin 17))
    (hS : S = danzerEdgesFinset.filter (fun e => decide (e.1 = i ∨ e.2 = i))) :
    sphStressResidual X_D uD danzerEdgesFinset wOrbitHat i =
      ∑ e ∈ S, wOrbitHat e •
        ((if e.1 = i then X_D e.2 - uD • X_D e.1 else 0) +
         (if e.2 = i then X_D e.1 - uD • X_D e.2 else 0)) := by
  rw [sphStressResidual, hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e.1 = i ∨ e.2 = i
  · simp [h]
  · push Not at h
    simp [h.1, h.2]

private def res_B_x : ℝ := (37979 / 1250000 : ℝ) * ((0) - uD * (rxB uD * sx uD)) + (381807 / 10000000 : ℝ) * ((rxC uD * sx uD) - uD * (rxB uD * sx uD)) + (317939 / 10000000 : ℝ) * ((0) - uD * (rxB uD * sx uD))
private theorem res_B_x_abs_le : |res_B_x| ≤ (124041840769997073 / 781250000000000000000000 : ℝ) := by
  unfold res_B_x
  simp only [rxC]
  rw [abs_le]
  constructor <;> linarith [one_uD_bounds, sx_uD_bounds, sy_uD_bounds, uD_bounds, uD_uD_bounds, uD_xB_bounds, uD_yB_bounds, xB_bounds, yB_bounds, zC_uD_bounds, zD_uD_bounds]

private def res_B_y : ℝ := (37979 / 1250000 : ℝ) * ((0) - uD * (ryB uD * sy uD)) + (381807 / 10000000 : ℝ) * ((0) - uD * (ryB uD * sy uD)) + (317939 / 10000000 : ℝ) * ((ryD uD * sy uD) - uD * (ryB uD * sy uD))
private theorem res_B_y_abs_le : |res_B_y| ≤ (1925881077969608933 / 10000000000000000000000000 : ℝ) := by
  unfold res_B_y
  simp only [ryD]
  rw [abs_le]
  constructor <;> linarith [one_uD_bounds, sx_uD_bounds, sy_uD_bounds, uD_bounds, uD_uD_bounds, uD_xB_bounds, uD_yB_bounds, xB_bounds, yB_bounds, zC_uD_bounds, zD_uD_bounds]

private def res_B_z : ℝ := (37979 / 1250000 : ℝ) * ((1) - uD * (uD)) + (381807 / 10000000 : ℝ) * ((zC uD) - uD * (uD)) + (317939 / 10000000 : ℝ) * ((zD uD) - uD * (uD))
private theorem res_B_z_abs_le : |res_B_z| ≤ (9459035351 / 122070312500000000 : ℝ) := by
  unfold res_B_z
  rw [abs_le]
  constructor <;> linarith [one_uD_bounds, sx_uD_bounds, sy_uD_bounds, uD_bounds, uD_uD_bounds, uD_xB_bounds, uD_yB_bounds, xB_bounds, yB_bounds, zC_uD_bounds, zD_uD_bounds]

private def res_C_x : ℝ := (381807 / 10000000 : ℝ) * ((rxB uD * sx uD) - uD * (rxC uD * sx uD)) + (381807 / 10000000 : ℝ) * ((rxB uD * sx uD) - uD * (rxC uD * sx uD)) + (183379 / 5000000 : ℝ) * ((rxE uD * sx uD) - uD * (rxC uD * sx uD)) + (183379 / 5000000 : ℝ) * ((rxE uD * sx uD) - uD * (rxC uD * sx uD)) + (19439 / 625000 : ℝ) * ((rxF uD * sx uD) - uD * (rxC uD * sx uD))
private theorem res_C_x_abs_le : |res_C_x| ≤ (5604466824753 / 12500000000000000000 : ℝ) := by
  unfold res_C_x
  simp only [rxC]
  rw [abs_le]
  constructor <;> linarith [sx_uD_bounds, uD_bounds, uD_sx_bounds, uD_zC_bounds, xB_bounds, xE_bounds, xF_bounds, yB_bounds, yE_bounds, zC_uD_bounds, zE_uD_bounds, zF_uD_bounds]

private def res_C_z : ℝ := (381807 / 10000000 : ℝ) * ((uD) - uD * (zC uD)) + (381807 / 10000000 : ℝ) * ((uD) - uD * (zC uD)) + (183379 / 5000000 : ℝ) * ((zE uD) - uD * (zC uD)) + (183379 / 5000000 : ℝ) * ((zE uD) - uD * (zC uD)) + (19439 / 625000 : ℝ) * ((zF uD) - uD * (zC uD))
private theorem res_C_z_abs_le : |res_C_z| ≤ (1211210150797 / 10000000000000000000 : ℝ) := by
  unfold res_C_z
  rw [abs_le]
  constructor <;> linarith [sx_uD_bounds, uD_bounds, uD_sx_bounds, uD_zC_bounds, xB_bounds, xE_bounds, xF_bounds, yB_bounds, yE_bounds, zC_uD_bounds, zE_uD_bounds, zF_uD_bounds]

private def res_D_y : ℝ := (317939 / 10000000 : ℝ) * ((ryB uD * sy uD) - uD * (ryD uD * sy uD)) + (317939 / 10000000 : ℝ) * ((ryB uD * sy uD) - uD * (ryD uD * sy uD)) + (349843 / 10000000 : ℝ) * ((ryE uD * sy uD) - uD * (ryD uD * sy uD)) + (349843 / 10000000 : ℝ) * ((ryE uD * sy uD) - uD * (ryD uD * sy uD))
private theorem res_D_y_abs_le : |res_D_y| ≤ (835509065393 / 1562500000000000000 : ℝ) := by
  unfold res_D_y
  simp only [ryD]
  rw [abs_le]
  constructor <;> linarith [sy_uD_bounds, uD_bounds, uD_sy_bounds, uD_zD_bounds, xB_bounds, xE_bounds, yB_bounds, yE_bounds, zD_uD_bounds, zE_uD_bounds]

private def res_D_z : ℝ := (317939 / 10000000 : ℝ) * ((uD) - uD * (zD uD)) + (317939 / 10000000 : ℝ) * ((uD) - uD * (zD uD)) + (349843 / 10000000 : ℝ) * ((zE uD) - uD * (zD uD)) + (349843 / 10000000 : ℝ) * ((zE uD) - uD * (zD uD))
private theorem res_D_z_abs_le : |res_D_z| ≤ (1054968108947 / 5000000000000000000 : ℝ) := by
  unfold res_D_z
  rw [abs_le]
  constructor <;> linarith [sy_uD_bounds, uD_bounds, uD_sy_bounds, uD_zD_bounds, xB_bounds, xE_bounds, yB_bounds, yE_bounds, zD_uD_bounds, zE_uD_bounds]

private def res_E_x : ℝ := (183379 / 5000000 : ℝ) * ((rxC uD * sx uD) - uD * (rxE uD * sx uD)) + (349843 / 10000000 : ℝ) * ((0) - uD * (rxE uD * sx uD)) + (94243 / 10000000 : ℝ) * ((rxF uD * sx uD) - uD * (rxE uD * sx uD)) + (3211 / 125000 : ℝ) * ((0) - uD * (rxE uD * sx uD))
private theorem res_E_x_abs_le : |res_E_x| ≤ (118497673885403059 / 500000000000000000000000 : ℝ) := by
  unfold res_E_x
  simp only [rxC]
  rw [abs_le]
  constructor <;> linarith [sx_uD_bounds, sy_uD_bounds, uD_xE_bounds, uD_yE_bounds, uD_zE_bounds, xE_bounds, xF_bounds, yE_bounds, yG_bounds, zC_uD_bounds, zD_uD_bounds, zE_uD_bounds, zF_uD_bounds, zG_uD_bounds]

private def res_E_y : ℝ := (183379 / 5000000 : ℝ) * ((0) - uD * (ryE uD * sy uD)) + (349843 / 10000000 : ℝ) * ((ryD uD * sy uD) - uD * (ryE uD * sy uD)) + (94243 / 10000000 : ℝ) * ((0) - uD * (ryE uD * sy uD)) + (3211 / 125000 : ℝ) * ((ryG uD * sy uD) - uD * (ryE uD * sy uD))
private theorem res_E_y_abs_le : |res_E_y| ≤ (152180628257655563 / 390625000000000000000000 : ℝ) := by
  unfold res_E_y
  simp only [ryD]
  rw [abs_le]
  constructor <;> linarith [sx_uD_bounds, sy_uD_bounds, uD_xE_bounds, uD_yE_bounds, uD_zE_bounds, xE_bounds, xF_bounds, yE_bounds, yG_bounds, zC_uD_bounds, zD_uD_bounds, zE_uD_bounds, zF_uD_bounds, zG_uD_bounds]

private def res_E_z : ℝ := (183379 / 5000000 : ℝ) * ((zC uD) - uD * (zE uD)) + (349843 / 10000000 : ℝ) * ((zD uD) - uD * (zE uD)) + (94243 / 10000000 : ℝ) * ((zF uD) - uD * (zE uD)) + (3211 / 125000 : ℝ) * ((zG uD) - uD * (zE uD))
private theorem res_E_z_abs_le : |res_E_z| ≤ (320191401969 / 2500000000000000000 : ℝ) := by
  unfold res_E_z
  rw [abs_le]
  constructor <;> linarith [sx_uD_bounds, sy_uD_bounds, uD_xE_bounds, uD_yE_bounds, uD_zE_bounds, xE_bounds, xF_bounds, yE_bounds, yG_bounds, zC_uD_bounds, zD_uD_bounds, zE_uD_bounds, zF_uD_bounds, zG_uD_bounds]

private def res_F_x : ℝ := (19439 / 625000 : ℝ) * ((rxC uD * sx uD) - uD * (rxF uD * sx uD)) + (94243 / 10000000 : ℝ) * ((rxE uD * sx uD) - uD * (rxF uD * sx uD)) + (94243 / 10000000 : ℝ) * ((rxE uD * sx uD) - uD * (rxF uD * sx uD)) + (136593 / 5000000 : ℝ) * ((0) - uD * (rxF uD * sx uD)) + (136593 / 5000000 : ℝ) * ((0) - uD * (rxF uD * sx uD))
private theorem res_F_x_abs_le : |res_F_x| ≤ (1112854661330634697 / 5000000000000000000000000 : ℝ) := by
  unfold res_F_x
  simp only [rxC]
  rw [abs_le]
  constructor <;> linarith [sx_uD_bounds, uD_xF_bounds, uD_zF_bounds, xE_bounds, xF_bounds, yE_bounds, yG_bounds, zC_uD_bounds, zE_uD_bounds, zF_uD_bounds, zG_uD_bounds]

private def res_F_z : ℝ := (19439 / 625000 : ℝ) * ((zC uD) - uD * (zF uD)) + (94243 / 10000000 : ℝ) * ((zE uD) - uD * (zF uD)) + (94243 / 10000000 : ℝ) * ((zE uD) - uD * (zF uD)) + (136593 / 5000000 : ℝ) * ((zG uD) - uD * (zF uD)) + (136593 / 5000000 : ℝ) * ((zG uD) - uD * (zF uD))
private theorem res_F_z_abs_le : |res_F_z| ≤ (157150579219 / 1562500000000000000 : ℝ) := by
  unfold res_F_z
  rw [abs_le]
  constructor <;> linarith [sx_uD_bounds, uD_xF_bounds, uD_zF_bounds, xE_bounds, xF_bounds, yE_bounds, yG_bounds, zC_uD_bounds, zE_uD_bounds, zF_uD_bounds, zG_uD_bounds]

private def res_G_y : ℝ := (3211 / 125000 : ℝ) * ((ryE uD * sy uD) - uD * (ryG uD * sy uD)) + (3211 / 125000 : ℝ) * ((ryE uD * sy uD) - uD * (ryG uD * sy uD)) + (136593 / 5000000 : ℝ) * ((0) - uD * (ryG uD * sy uD)) + (136593 / 5000000 : ℝ) * ((0) - uD * (ryG uD * sy uD))
private theorem res_G_y_abs_le : |res_G_y| ≤ (154602992759543023 / 390625000000000000000000 : ℝ) := by
  unfold res_G_y
  rw [abs_le]
  constructor <;> linarith [uD_yG_bounds, uD_zG_bounds, xE_bounds, xF_bounds, yE_bounds, yG_bounds, zE_uD_bounds, zF_uD_bounds, zG_uD_bounds]

private def res_G_z : ℝ := (3211 / 125000 : ℝ) * ((zE uD) - uD * (zG uD)) + (3211 / 125000 : ℝ) * ((zE uD) - uD * (zG uD)) + (136593 / 5000000 : ℝ) * ((zF uD) - uD * (zG uD)) + (136593 / 5000000 : ℝ) * ((zF uD) - uD * (zG uD))
private theorem res_G_z_abs_le : |res_G_z| ≤ (666835323749 / 5000000000000000000 : ℝ) := by
  unfold res_G_z
  rw [abs_le]
  constructor <;> linarith [uD_yG_bounds, uD_zG_bounds, xE_bounds, xF_bounds, yE_bounds, yG_bounds, zE_uD_bounds, zF_uD_bounds, zG_uD_bounds]

private theorem filter_sphStressResidual_list (i : Fin 17) (L : List (Fin 17 × Fin 17))
    (hnd : L.Nodup)
    (hS : L.toFinset = danzerEdgesFinset.filter (fun e => decide (e.1 = i ∨ e.2 = i))) :
    sphStressResidual X_D uD danzerEdgesFinset wOrbitHat i =
      (L.map fun e => wOrbitHat e •
        ((if e.1 = i then X_D e.2 - uD • X_D e.1 else 0) +
         (if e.2 = i then X_D e.1 - uD • X_D e.2 else 0))).sum := by
  rw [filter_sphStressResidual i L.toFinset hS, List.sum_toFinset _ hnd]

private theorem res_0_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 0‖ ^ 2 = 0 := by
  have hnd : ([(0, 1), (0, 2), (0, 3), (0, 4)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(0, 1), (0, 2), (0, 3), (0, 4)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 0 ∨ e.2 = 0)) := by decide
  rw [filter_sphStressResidual_list 0 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((1 : Fin 17) = 0 ↔ False) from by decide,
    show ((2 : Fin 17) = 0 ↔ False) from by decide, show ((3 : Fin 17) = 0 ↔ False) from by decide,
    show ((4 : Fin 17) = 0 ↔ False) from by decide, ite_true, ite_false, add_zero]
  rw [wEdge_0_1, wEdge_0_2, wEdge_0_3, wEdge_0_4]
  simp only [X_D_0, X_D_1, X_D_2, X_D_3, X_D_4, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  ring

private theorem res_1_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 1‖ ^ 2 = res_B_x ^ 2 + res_B_y ^ 2 + res_B_z ^ 2 := by
  have hnd : ([(0, 1), (1, 5), (1, 7)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(0, 1), (1, 5), (1, 7)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 1 ∨ e.2 = 1)) := by decide
  rw [filter_sphStressResidual_list 1 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((0 : Fin 17) = 1 ↔ False) from by decide, show ((5 : Fin 17) = 1 ↔ False) from by decide, show ((7 : Fin 17) = 1 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_0_1, wEdge_1_5, wEdge_1_7]
  simp only [X_D_0, X_D_1, X_D_5, X_D_7, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_B_x res_B_y res_B_z
  simp only [rxC, ryD]
  ring

private theorem res_2_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 2‖ ^ 2 = res_B_x ^ 2 + res_B_y ^ 2 + res_B_z ^ 2 := by
  have hnd : ([(0, 2), (2, 5), (2, 8)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(0, 2), (2, 5), (2, 8)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 2 ∨ e.2 = 2)) := by decide
  rw [filter_sphStressResidual_list 2 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((0 : Fin 17) = 2 ↔ False) from by decide, show ((5 : Fin 17) = 2 ↔ False) from by decide, show ((8 : Fin 17) = 2 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_0_2, wEdge_2_5, wEdge_2_8]
  simp only [X_D_0, X_D_2, X_D_5, X_D_8, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_B_x res_B_y res_B_z
  simp only [rxC, ryD]
  ring

private theorem res_3_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 3‖ ^ 2 = res_B_x ^ 2 + res_B_y ^ 2 + res_B_z ^ 2 := by
  have hnd : ([(0, 3), (3, 6), (3, 7)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(0, 3), (3, 6), (3, 7)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 3 ∨ e.2 = 3)) := by decide
  rw [filter_sphStressResidual_list 3 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((0 : Fin 17) = 3 ↔ False) from by decide, show ((6 : Fin 17) = 3 ↔ False) from by decide, show ((7 : Fin 17) = 3 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_0_3, wEdge_3_6, wEdge_3_7]
  simp only [X_D_0, X_D_3, X_D_6, X_D_7, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_B_x res_B_y res_B_z
  simp only [rxC, ryD]
  ring

private theorem res_4_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 4‖ ^ 2 = res_B_x ^ 2 + res_B_y ^ 2 + res_B_z ^ 2 := by
  have hnd : ([(0, 4), (4, 6), (4, 8)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(0, 4), (4, 6), (4, 8)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 4 ∨ e.2 = 4)) := by decide
  rw [filter_sphStressResidual_list 4 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((0 : Fin 17) = 4 ↔ False) from by decide, show ((6 : Fin 17) = 4 ↔ False) from by decide, show ((8 : Fin 17) = 4 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_0_4, wEdge_4_6, wEdge_4_8]
  simp only [X_D_0, X_D_4, X_D_6, X_D_8, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_B_x res_B_y res_B_z
  simp only [rxC, ryD]
  ring

private theorem res_5_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 5‖ ^ 2 = res_C_x ^ 2 + res_C_z ^ 2 := by
  have hnd : ([(1, 5), (2, 5), (5, 9), (5, 10), (5, 13)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(1, 5), (2, 5), (5, 9), (5, 10), (5, 13)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 5 ∨ e.2 = 5)) := by decide
  rw [filter_sphStressResidual_list 5 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((1 : Fin 17) = 5 ↔ False) from by decide, show ((2 : Fin 17) = 5 ↔ False) from by decide, show ((9 : Fin 17) = 5 ↔ False) from by decide, show ((10 : Fin 17) = 5 ↔ False) from by decide, show ((13 : Fin 17) = 5 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_1_5, wEdge_2_5, wEdge_5_9, wEdge_5_10, wEdge_5_13]
  simp only [X_D_1, X_D_2, X_D_5, X_D_9, X_D_10, X_D_13, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_C_x res_C_z
  simp only [rxC]
  ring

private theorem res_6_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 6‖ ^ 2 = res_C_x ^ 2 + res_C_z ^ 2 := by
  have hnd : ([(3, 6), (4, 6), (6, 11), (6, 12), (6, 14)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(3, 6), (4, 6), (6, 11), (6, 12), (6, 14)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 6 ∨ e.2 = 6)) := by decide
  rw [filter_sphStressResidual_list 6 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((3 : Fin 17) = 6 ↔ False) from by decide, show ((4 : Fin 17) = 6 ↔ False) from by decide, show ((11 : Fin 17) = 6 ↔ False) from by decide, show ((12 : Fin 17) = 6 ↔ False) from by decide, show ((14 : Fin 17) = 6 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_3_6, wEdge_4_6, wEdge_6_11, wEdge_6_12, wEdge_6_14]
  simp only [X_D_3, X_D_4, X_D_6, X_D_11, X_D_12, X_D_14, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_C_x res_C_z
  simp only [rxC]
  ring

private theorem res_7_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 7‖ ^ 2 = res_D_y ^ 2 + res_D_z ^ 2 := by
  have hnd : ([(1, 7), (3, 7), (7, 9), (7, 11)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(1, 7), (3, 7), (7, 9), (7, 11)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 7 ∨ e.2 = 7)) := by decide
  rw [filter_sphStressResidual_list 7 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((1 : Fin 17) = 7 ↔ False) from by decide, show ((3 : Fin 17) = 7 ↔ False) from by decide, show ((9 : Fin 17) = 7 ↔ False) from by decide, show ((11 : Fin 17) = 7 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_1_7, wEdge_3_7, wEdge_7_9, wEdge_7_11]
  simp only [X_D_1, X_D_3, X_D_7, X_D_9, X_D_11, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_D_y res_D_z
  simp only [ryD]
  ring

private theorem res_8_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 8‖ ^ 2 = res_D_y ^ 2 + res_D_z ^ 2 := by
  have hnd : ([(2, 8), (4, 8), (8, 10), (8, 12)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(2, 8), (4, 8), (8, 10), (8, 12)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 8 ∨ e.2 = 8)) := by decide
  rw [filter_sphStressResidual_list 8 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((2 : Fin 17) = 8 ↔ False) from by decide, show ((4 : Fin 17) = 8 ↔ False) from by decide, show ((10 : Fin 17) = 8 ↔ False) from by decide, show ((12 : Fin 17) = 8 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_2_8, wEdge_4_8, wEdge_8_10, wEdge_8_12]
  simp only [X_D_2, X_D_4, X_D_8, X_D_10, X_D_12, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_D_y res_D_z
  simp only [ryD]
  ring

private theorem res_9_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 9‖ ^ 2 = res_E_x ^ 2 + res_E_y ^ 2 + res_E_z ^ 2 := by
  have hnd : ([(5, 9), (7, 9), (9, 13), (9, 15)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(5, 9), (7, 9), (9, 13), (9, 15)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 9 ∨ e.2 = 9)) := by decide
  rw [filter_sphStressResidual_list 9 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((5 : Fin 17) = 9 ↔ False) from by decide, show ((7 : Fin 17) = 9 ↔ False) from by decide, show ((13 : Fin 17) = 9 ↔ False) from by decide, show ((15 : Fin 17) = 9 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_5_9, wEdge_7_9, wEdge_9_13, wEdge_9_15]
  simp only [X_D_5, X_D_7, X_D_9, X_D_13, X_D_15, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_E_x res_E_y res_E_z
  simp only [rxC, ryD]
  ring

private theorem res_10_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 10‖ ^ 2 = res_E_x ^ 2 + res_E_y ^ 2 + res_E_z ^ 2 := by
  have hnd : ([(5, 10), (8, 10), (10, 13), (10, 16)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(5, 10), (8, 10), (10, 13), (10, 16)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 10 ∨ e.2 = 10)) := by decide
  rw [filter_sphStressResidual_list 10 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((5 : Fin 17) = 10 ↔ False) from by decide, show ((8 : Fin 17) = 10 ↔ False) from by decide, show ((13 : Fin 17) = 10 ↔ False) from by decide, show ((16 : Fin 17) = 10 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_5_10, wEdge_8_10, wEdge_10_13, wEdge_10_16]
  simp only [X_D_5, X_D_8, X_D_10, X_D_13, X_D_16, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_E_x res_E_y res_E_z
  simp only [rxC, ryD]
  ring

private theorem res_11_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 11‖ ^ 2 = res_E_x ^ 2 + res_E_y ^ 2 + res_E_z ^ 2 := by
  have hnd : ([(6, 11), (7, 11), (11, 14), (11, 15)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(6, 11), (7, 11), (11, 14), (11, 15)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 11 ∨ e.2 = 11)) := by decide
  rw [filter_sphStressResidual_list 11 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((6 : Fin 17) = 11 ↔ False) from by decide, show ((7 : Fin 17) = 11 ↔ False) from by decide, show ((14 : Fin 17) = 11 ↔ False) from by decide, show ((15 : Fin 17) = 11 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_6_11, wEdge_7_11, wEdge_11_14, wEdge_11_15]
  simp only [X_D_6, X_D_7, X_D_11, X_D_14, X_D_15, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_E_x res_E_y res_E_z
  simp only [rxC, ryD]
  ring

private theorem res_12_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 12‖ ^ 2 = res_E_x ^ 2 + res_E_y ^ 2 + res_E_z ^ 2 := by
  have hnd : ([(6, 12), (8, 12), (12, 14), (12, 16)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(6, 12), (8, 12), (12, 14), (12, 16)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 12 ∨ e.2 = 12)) := by decide
  rw [filter_sphStressResidual_list 12 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((6 : Fin 17) = 12 ↔ False) from by decide, show ((8 : Fin 17) = 12 ↔ False) from by decide, show ((14 : Fin 17) = 12 ↔ False) from by decide, show ((16 : Fin 17) = 12 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_6_12, wEdge_8_12, wEdge_12_14, wEdge_12_16]
  simp only [X_D_6, X_D_8, X_D_12, X_D_14, X_D_16, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_E_x res_E_y res_E_z
  simp only [rxC, ryD]
  ring

private theorem res_13_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 13‖ ^ 2 = res_F_x ^ 2 + res_F_z ^ 2 := by
  have hnd : ([(5, 13), (9, 13), (10, 13), (13, 15), (13, 16)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(5, 13), (9, 13), (10, 13), (13, 15), (13, 16)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 13 ∨ e.2 = 13)) := by decide
  rw [filter_sphStressResidual_list 13 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((5 : Fin 17) = 13 ↔ False) from by decide, show ((9 : Fin 17) = 13 ↔ False) from by decide, show ((10 : Fin 17) = 13 ↔ False) from by decide, show ((15 : Fin 17) = 13 ↔ False) from by decide, show ((16 : Fin 17) = 13 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_5_13, wEdge_9_13, wEdge_10_13, wEdge_13_15, wEdge_13_16]
  simp only [X_D_5, X_D_9, X_D_10, X_D_13, X_D_15, X_D_16, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_F_x res_F_z
  simp only [rxC]
  ring

private theorem res_14_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 14‖ ^ 2 = res_F_x ^ 2 + res_F_z ^ 2 := by
  have hnd : ([(6, 14), (11, 14), (12, 14), (14, 15), (14, 16)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(6, 14), (11, 14), (12, 14), (14, 15), (14, 16)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 14 ∨ e.2 = 14)) := by decide
  rw [filter_sphStressResidual_list 14 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((6 : Fin 17) = 14 ↔ False) from by decide, show ((11 : Fin 17) = 14 ↔ False) from by decide, show ((12 : Fin 17) = 14 ↔ False) from by decide, show ((15 : Fin 17) = 14 ↔ False) from by decide, show ((16 : Fin 17) = 14 ↔ False) from by decide, ite_true, ite_false, zero_add, add_zero]
  rw [wEdge_6_14, wEdge_11_14, wEdge_12_14, wEdge_14_15, wEdge_14_16]
  simp only [X_D_6, X_D_11, X_D_12, X_D_14, X_D_15, X_D_16, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_F_x res_F_z
  simp only [rxC]
  ring

private theorem res_15_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 15‖ ^ 2 = res_G_y ^ 2 + res_G_z ^ 2 := by
  have hnd : ([(9, 15), (11, 15), (13, 15), (14, 15)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(9, 15), (11, 15), (13, 15), (14, 15)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 15 ∨ e.2 = 15)) := by decide
  rw [filter_sphStressResidual_list 15 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((9 : Fin 17) = 15 ↔ False) from by decide, show ((11 : Fin 17) = 15 ↔ False) from by decide, show ((13 : Fin 17) = 15 ↔ False) from by decide, show ((14 : Fin 17) = 15 ↔ False) from by decide, ite_true, ite_false, zero_add]
  rw [wEdge_9_15, wEdge_11_15, wEdge_13_15, wEdge_14_15]
  simp only [X_D_9, X_D_11, X_D_13, X_D_14, X_D_15, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_G_y res_G_z
  ring

private theorem res_16_norm_sq :
    ‖sphStressResidual X_D uD danzerEdgesFinset wOrbitHat 16‖ ^ 2 = res_G_y ^ 2 + res_G_z ^ 2 := by
  have hnd : ([(10, 16), (12, 16), (13, 16), (14, 16)] : List (Fin 17 × Fin 17)).Nodup := by decide
  have hS : ([(10, 16), (12, 16), (13, 16), (14, 16)] : List (Fin 17 × Fin 17)).toFinset =
      danzerEdgesFinset.filter (fun e => decide (e.1 = 16 ∨ e.2 = 16)) := by decide
  rw [filter_sphStressResidual_list 16 _ hnd hS]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  simp only [show ((10 : Fin 17) = 16 ↔ False) from by decide, show ((12 : Fin 17) = 16 ↔ False) from by decide, show ((13 : Fin 17) = 16 ↔ False) from by decide, show ((14 : Fin 17) = 16 ↔ False) from by decide, ite_true, ite_false, zero_add]
  rw [wEdge_10_16, wEdge_12_16, wEdge_13_16, wEdge_14_16]
  simp only [X_D_10, X_D_12, X_D_13, X_D_14, X_D_16, mkVec_smul, mkVec_sub, mkVec_add, norm_sq_mkVec]
  unfold res_G_y res_G_z
  ring

private theorem sum_fin17_eq (g : Fin 17 → ℝ) :
    ∑ i : Fin 17, g i =
      g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 +
        (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + (g 14 + (g 15 + g 16))))))))))))))) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem res_uD_le_eta :
    l2Norm (sphStressResidual X_D uD danzerEdgesFinset wOrbitHat) ≤ etaHat := by
  refine l2Norm_le_of_sq_le (by norm_num [etaHat]) ?_
  rw [l2NormSq, sum_fin17_eq, res_0_norm_sq, res_1_norm_sq, res_2_norm_sq, res_3_norm_sq, res_4_norm_sq, res_5_norm_sq, res_6_norm_sq, res_7_norm_sq, res_8_norm_sq, res_9_norm_sq, res_10_norm_sq, res_11_norm_sq, res_12_norm_sq, res_13_norm_sq, res_14_norm_sq, res_15_norm_sq, res_16_norm_sq]
  have hsq_res_B_x : res_B_x ^ 2 ≤ ((124041840769997073 / 781250000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_B_x]
    exact pow_le_pow_left₀ (abs_nonneg _) res_B_x_abs_le 2
  have hsq_res_B_y : res_B_y ^ 2 ≤ ((1925881077969608933 / 10000000000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_B_y]
    exact pow_le_pow_left₀ (abs_nonneg _) res_B_y_abs_le 2
  have hsq_res_B_z : res_B_z ^ 2 ≤ ((9459035351 / 122070312500000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_B_z]
    exact pow_le_pow_left₀ (abs_nonneg _) res_B_z_abs_le 2
  have hsq_res_C_x : res_C_x ^ 2 ≤ ((5604466824753 / 12500000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_C_x]
    exact pow_le_pow_left₀ (abs_nonneg _) res_C_x_abs_le 2
  have hsq_res_C_z : res_C_z ^ 2 ≤ ((1211210150797 / 10000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_C_z]
    exact pow_le_pow_left₀ (abs_nonneg _) res_C_z_abs_le 2
  have hsq_res_D_y : res_D_y ^ 2 ≤ ((835509065393 / 1562500000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_D_y]
    exact pow_le_pow_left₀ (abs_nonneg _) res_D_y_abs_le 2
  have hsq_res_D_z : res_D_z ^ 2 ≤ ((1054968108947 / 5000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_D_z]
    exact pow_le_pow_left₀ (abs_nonneg _) res_D_z_abs_le 2
  have hsq_res_E_x : res_E_x ^ 2 ≤ ((118497673885403059 / 500000000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_E_x]
    exact pow_le_pow_left₀ (abs_nonneg _) res_E_x_abs_le 2
  have hsq_res_E_y : res_E_y ^ 2 ≤ ((152180628257655563 / 390625000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_E_y]
    exact pow_le_pow_left₀ (abs_nonneg _) res_E_y_abs_le 2
  have hsq_res_E_z : res_E_z ^ 2 ≤ ((320191401969 / 2500000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_E_z]
    exact pow_le_pow_left₀ (abs_nonneg _) res_E_z_abs_le 2
  have hsq_res_F_x : res_F_x ^ 2 ≤ ((1112854661330634697 / 5000000000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_F_x]
    exact pow_le_pow_left₀ (abs_nonneg _) res_F_x_abs_le 2
  have hsq_res_F_z : res_F_z ^ 2 ≤ ((157150579219 / 1562500000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_F_z]
    exact pow_le_pow_left₀ (abs_nonneg _) res_F_z_abs_le 2
  have hsq_res_G_y : res_G_y ^ 2 ≤ ((154602992759543023 / 390625000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_G_y]
    exact pow_le_pow_left₀ (abs_nonneg _) res_G_y_abs_le 2
  have hsq_res_G_z : res_G_z ^ 2 ≤ ((666835323749 / 5000000000000000000 : ℝ)) ^ 2 := by
    rw [← sq_abs res_G_z]
    exact pow_le_pow_left₀ (abs_nonneg _) res_G_z_abs_le 2
  have hnum : 4 * (((124041840769997073 / 781250000000000000000000 : ℝ)) ^ 2 + ((1925881077969608933 / 10000000000000000000000000 : ℝ)) ^ 2 + ((9459035351 / 122070312500000000 : ℝ)) ^ 2) + 2 * (((5604466824753 / 12500000000000000000 : ℝ)) ^ 2 + ((1211210150797 / 10000000000000000000 : ℝ)) ^ 2) + 2 * (((835509065393 / 1562500000000000000 : ℝ)) ^ 2 + ((1054968108947 / 5000000000000000000 : ℝ)) ^ 2) + 4 * (((118497673885403059 / 500000000000000000000000 : ℝ)) ^ 2 + ((152180628257655563 / 390625000000000000000000 : ℝ)) ^ 2 + ((320191401969 / 2500000000000000000 : ℝ)) ^ 2) + 2 * (((1112854661330634697 / 5000000000000000000000000 : ℝ)) ^ 2 + ((157150579219 / 1562500000000000000 : ℝ)) ^ 2) + 2 * (((154602992759543023 / 390625000000000000000000 : ℝ)) ^ 2 + ((666835323749 / 5000000000000000000 : ℝ)) ^ 2) ≤ etaHat ^ 2 := by norm_num [etaHat]
  linarith [hsq_res_B_x, hsq_res_B_y, hsq_res_B_z, hsq_res_C_x, hsq_res_C_z, hsq_res_D_y, hsq_res_D_z, hsq_res_E_x, hsq_res_E_y, hsq_res_E_z, hsq_res_F_x, hsq_res_F_z, hsq_res_G_y, hsq_res_G_z, hnum]

/-! ## Sparse quantized `A0` (`SA = 10000`) and left-inverse `B0` (`SB = 1000`) -/

def lookupRow : Nat → List Int → Int
  | _, [] => 0
  | 0, x :: _ => x
  | n + 1, _ :: xs => lookupRow n xs

def getRowList : Nat → List (List Int) → List Int
  | _, [] => []
  | 0, x :: _ => x
  | n + 1, _ :: xs => getRowList n xs

def getColList : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | _, [] => []
  | 0, x :: _ => x
  | n + 1, _ :: xs => getColList n xs

def lookupCol : Nat → List (Nat × Int) → Int
  | _, [] => 0
  | r, (k, v) :: rest => if r == k then v else lookupCol r rest

def sparseDot (row : List Int) : List (Nat × Int) → Int
  | [] => 0
  | (r, v) :: rest => lookupRow r row * v + sparseDot row rest

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

def rowResSqAux (i : Nat) (row : List Int) : Nat → List (List (Nat × Int)) → Int
  | _, [] => 0
  | j, c :: cs =>
    let d := (if i == j then (10000000 : Int) else 0) - sparseDot row c
    d * d + rowResSqAux i row (j + 1) cs

def rowResSq (i : Nat) (row : List Int) (cols : List (List (Nat × Int))) : Int :=
  rowResSqAux i row 0 cols

private theorem lookupCol_eq_zero (k : Nat) :
    ∀ (col : List (Nat × Int)), k ∉ col.map Prod.fst → lookupCol k col = 0
  | [], _ => rfl
  | (k1, _) :: xs, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : k ≠ k1 := h.1
      have hb : (k == k1) = false := beq_false_of_ne hne
      simp [lookupCol, hb, lookupCol_eq_zero k xs h.2]

private theorem sumLookupCol (row : List Int) (col : List (Nat × Int))
    (hlt : ∀ p ∈ col, p.1 < 54)
    (hnd : (col.map Prod.fst).Nodup) :
    (∑ r : Fin 54, ((lookupRow r.1 row : ℝ) * (lookupCol r.1 col : ℝ))) =
      (sparseDot row col : ℝ) := by
  induction col with
  | nil => simp [lookupCol, sparseDot]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    have hk54 : k < 54 := hlt (k, v) List.mem_cons_self
    have htl_lt : ∀ p ∈ tl, p.1 < 54 := fun p hm => hlt p (List.mem_cons_of_mem _ hm)
    have hnd_cons : k ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := by
      simpa [List.map_cons, List.nodup_cons] using hnd
    have htl_nd : (tl.map Prod.fst).Nodup := hnd_cons.2
    have hnot_mem : k ∉ tl.map Prod.fst := hnd_cons.1
    have ih' := ih htl_lt htl_nd
    have hlookup_k_tl : lookupCol k tl = 0 := lookupCol_eq_zero k tl hnot_mem
    let kf : Fin 54 := ⟨k, hk54⟩
    have hk_term : (∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 ((k, v) :: tl) : ℝ)) =
        (lookupRow k row : ℝ) * (v : ℝ) +
          ∑ r ∈ Finset.univ.erase kf, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kf)]
      congr 1
      · simp [kf, lookupCol]
      · refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r.1 ≠ k := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        have hb : (r.1 == k) = false := beq_false_of_ne hne
        simp [lookupCol, hb]
    have htl_term : (∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ)) =
        ∑ r ∈ Finset.univ.erase kf, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kf)]
      simp [kf, hlookup_k_tl]
    have hcol_split : (∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 ((k, v) :: tl) : ℝ)) =
        (lookupRow k row : ℝ) * (v : ℝ) +
          ∑ r : Fin 54, (lookupRow r.1 row : ℝ) * (lookupCol r.1 tl : ℝ) := by
      linarith
    rw [hcol_split, ih']
    simp [sparseDot]

private theorem getColList_mem : ∀ (j : ℕ) (cs : List (List (Nat × Int))),
    j < cs.length → getColList j cs ∈ cs
  | _, [], hj => absurd hj (Nat.not_lt_zero _)
  | 0, _ :: _, _ => List.mem_cons_self
  | n + 1, _ :: xs, hj => List.mem_cons_of_mem _ (getColList_mem n xs (Nat.lt_of_succ_lt_succ hj))

private theorem getRowList_len : ∀ (i : ℕ) (rs : List (List Int)),
    (∀ r ∈ rs, r.length = 54) → i < rs.length → (getRowList i rs).length = 54
  | _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | 0, x :: _, hall, _ => hall x List.mem_cons_self
  | n + 1, _ :: xs, hall, hi =>
      getRowList_len n xs (fun r hr => hall r (List.mem_cons_of_mem _ hr))
        (Nat.lt_of_succ_lt_succ hi)

private theorem listSumSq_eq_sum_fin :
    ∀ (n : ℕ) (l : List Int), l.length = n →
      (listSumSq l : ℝ) = ∑ r : Fin n, (lookupRow r.1 l : ℝ) ^ 2
  | 0, [], _ => by simp [listSumSq]
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], h => by simp at h
  | n + 1, x :: xs, hl => by
      have hl' : xs.length = n := by simpa using hl
      have ih := listSumSq_eq_sum_fin n xs hl'
      rw [listSumSq, Fin.sum_univ_succ]
      simp only [Int.cast_add, Int.cast_mul, Fin.val_zero, Fin.val_succ, lookupRow]
      rw [ih]
      simp [sq]

private theorem rowResSqAux_eq_sum (i : Fin 51) (row : List Int) :
    ∀ (n k : ℕ) (cs : List (List (Nat × Int))), cs.length = n →
      (rowResSqAux i.1 row k cs : ℝ) =
        ∑ j : Fin n, (((if i.1 = k + j.1 then (10000000 : Int) else 0) -
          sparseDot row (getColList j.1 cs) : Int) : ℝ) ^ 2
  | 0, _, [], _ => by simp [rowResSqAux]
  | 0, _, _ :: _, h => by simp at h
  | _ + 1, _, [], h => by simp at h
  | n + 1, k, c :: cs, hlen => by
      have hlen' : cs.length = n := by simpa using hlen
      have ih := rowResSqAux_eq_sum i row n (k + 1) cs hlen'
      have hite : (if (i.1 == k) = true then (10000000 : Int) else 0) =
          if i.1 = k then (10000000 : Int) else 0 := by simp [beq_iff_eq]
      have hd0 :
          ((((if i.1 == k then (10000000 : Int) else 0) - sparseDot row c) *
            ((if i.1 == k then (10000000 : Int) else 0) - sparseDot row c) : Int) : ℝ) =
            (((if i.1 = k + (0 : Fin (n + 1)).1 then (10000000 : Int) else 0) -
              sparseDot row (getColList (0 : Fin (n + 1)).1 (c :: cs)) : Int) : ℝ) ^ 2 := by
        simp only [Fin.val_zero, add_zero, getColList, hite, Int.cast_mul, sq]
      have htail : (∑ j : Fin n,
          (((if i.1 = (k + 1) + j.1 then (10000000 : Int) else 0) -
            sparseDot row (getColList j.1 cs) : Int) : ℝ) ^ 2) =
          ∑ j : Fin n,
            (((if i.1 = k + j.succ.1 then (10000000 : Int) else 0) -
              sparseDot row (getColList j.succ.1 (c :: cs)) : Int) : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hk : (k + 1) + j.1 = k + j.succ.1 := by simp [Fin.val_succ]; omega
        rw [hk]
        rfl
      rw [rowResSqAux, Int.cast_add, ih, Fin.sum_univ_succ, hd0, htail]

private def b0Row0 : List Int := [377, 377, -377, -377, 350, 350, -350, -350, 337, -337, 337, -337, -38, -38, 38, 38, -336, 336, -336, 336, 462, -462, -350, -350, 350, 350, -2, 2, -2, 2, 57, -57, 57, -57, 0, -334, -334, 334, 334, -342, 342, 0, 0, 228, 228, -228, -228, 39, -39, 0, 0, 0, 87, 0]
private def b0Row1 : List Int := [465, -465, 465, -465, 511, -511, 511, -511, 366, 366, -366, -366, -350, 350, -350, 350, 301, 301, -301, -301, 0, 0, 530, -530, 530, -530, -486, -486, 486, 486, -625, -625, 625, 625, 0, -421, 421, -421, 421, 0, 0, -419, 419, 1, -1, 1, -1, 0, 0, 698, -698, -91, 0, 0]
private def b0Row2 : List Int := [10, 10, 10, 10, 13, 13, 13, 13, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 11, 11, 3, 3, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 487, -11, -11, -11, -11, -19, -19, -14, -14, -11, -11, -11, -11, -11, -11, -11, -11, 0, 0, 0]
private def b0Row3 : List Int := [-211, -30, 15, -166, 690, -102, 110, -145, -186, 19, -100, -105, -154, 327, -146, 87, -38, -146, -94, -133, 321, 66, 18, -313, 15, -250, -142, -100, 268, 217, -92, -165, 286, 230, 123, 211, 73, -45, 131, -340, 9, 110, 136, 99, -59, 118, 25, -69, 33, 157, -314, 0, 55, -43]
private def b0Row4 : List Int := [-317, 12, -46, -259, -110, 45, -121, -262, 849, -83, 128, -236, -65, -94, 109, 135, -44, 758, -208, 218, 10, -392, 24, -173, 630, 234, -132, -100, 52, 38, -154, -229, 86, 145, 192, 112, -58, 79, 238, 67, 167, -465, 31, 68, 133, -439, -196, 65, -122, 193, -101, -57, 0, 53]
private def b0Row5 : List Int := [490, 7, 9, 401, -530, 48, -27, 394, -440, 34, -16, 327, 193, -203, 94, -195, 61, -408, 293, -52, -303, 256, -42, 451, -491, 53, 237, 200, -273, -241, 234, 336, -345, -308, -285, 465, -12, -5, -352, 250, -164, 237, -173, -141, -84, 190, 137, 1, 48, -316, 367, 44, -53, 0]
private def b0Row6 : List Int := [-30, -211, -166, 15, -102, 690, -145, 110, -100, -105, -186, 19, 327, -154, 87, -146, -94, -133, -38, -146, 321, 66, -313, 18, -250, 15, 268, 217, -142, -100, 286, 230, -92, -165, 123, 73, 211, 131, -45, -340, 9, 136, 110, -59, 99, 25, 118, -69, 33, -314, 157, 0, 55, 43]
private def b0Row7 : List Int := [-12, 317, 259, 46, -45, 110, 262, 121, -128, 236, -849, 83, 94, 65, -135, -109, 208, -218, 44, -758, -10, 392, 173, -24, -234, -630, -52, -38, 132, 100, -86, -145, 154, 229, -192, 58, -112, -238, -79, -67, -167, -31, 465, -133, -68, 196, 439, -65, 122, 101, -193, -57, 0, 53]
private def b0Row8 : List Int := [7, 490, 401, 9, 48, -530, 394, -27, -16, 327, -440, 34, -203, 193, -195, 94, 293, -52, 61, -408, -303, 256, 451, -42, 53, -491, -273, -241, 237, 200, -345, -308, 234, 336, -285, -12, 465, -352, -5, 250, -164, -173, 237, -84, -141, 137, 190, 1, 48, 367, -316, -44, -53, 0]
private def b0Row9 : List Int := [-15, 166, 211, 30, -110, 145, -690, 102, -19, 186, 105, 100, 146, -87, 154, -327, 146, 38, 133, 94, -66, -321, -15, 250, -18, 313, 100, 142, -217, -268, 165, 92, -230, -286, -123, 45, -131, -211, -73, -9, 340, -110, -136, -118, -25, -99, 59, -33, 69, -157, 314, 0, 55, -43]
private def b0Row10 : List Int := [-46, -259, -317, 12, -121, -262, -110, 45, -83, 849, -236, 128, 109, 135, -65, -94, 758, -44, 218, -208, -392, 10, 630, 234, 24, -173, -100, -132, 38, 52, -229, -154, 145, 86, 192, 79, 238, 112, -58, 167, 67, -465, 31, -439, -196, 68, 133, -122, 65, 193, -101, -57, 0, -53]
private def b0Row11 : List Int := [9, 401, 490, 7, -27, 394, -530, 48, 34, -440, 327, -16, 94, -195, 193, -203, -408, 61, -52, 293, 256, -303, -491, 53, -42, 451, 200, 237, -241, -273, 336, 234, -308, -345, -285, -5, -352, 465, -12, -164, 250, 237, -173, 190, 137, -141, -84, 48, 1, -316, 367, 44, 53, 0]
private def b0Row12 : List Int := [166, -15, 30, 211, 145, -110, 102, -690, 105, 100, -19, 186, -87, 146, -327, 154, 133, 94, 146, 38, -66, -321, 250, -15, 313, -18, -217, -268, 100, 142, -230, -286, 165, 92, -123, -131, 45, -73, -211, -9, 340, -136, -110, -25, -118, 59, -99, -33, 69, 314, -157, 0, 55, 43]
private def b0Row13 : List Int := [259, 46, -12, 317, 262, 121, -45, 110, 236, -128, 83, -849, -135, -109, 94, 65, -218, 208, -758, 44, 392, -10, -234, -630, 173, -24, -38, -52, 100, 132, -145, -86, 229, 154, -192, -238, -79, 58, -112, -167, -67, -31, 465, 196, 439, -133, -68, 122, -65, 101, -193, -57, 0, -53]
private def b0Row14 : List Int := [401, 9, 7, 490, 394, -27, 48, -530, 327, -16, 34, -440, -195, 94, -203, 193, -52, 293, -408, 61, 256, -303, 53, -491, 451, -42, -241, -273, 200, 237, -308, -345, 336, 234, -285, -352, -5, -12, 465, -164, 250, -173, 237, 137, 190, -84, -141, 48, 1, 367, -316, -44, 53, 0]
private def b0Row15 : List Int := [10, 10, 13, 13, 9, 9, 21, 21, 9, 16, 9, 16, 36, 36, 9, 9, 16, 11, 16, 11, 29, 30, -11, -11, 5, 5, 28, 8, 28, 8, 11, 27, 11, 27, -15, -9, -9, -16, -16, 463, -28, -16, -16, -22, -22, -10, -10, -9, -30, -24, -24, 0, 3, 0]
private def b0Row16 : List Int := [86, -86, -90, 90, 134, -134, -143, 143, 19, -32, -19, 32, 545, -545, 158, -158, 31, -53, -31, 53, 0, 0, -286, 286, -284, 284, 443, 264, -443, -264, 321, 422, -321, -422, 0, -75, 75, 83, -83, 0, 0, 11, -11, -230, 230, -27, 27, 0, 0, -455, 455, -3, 0, 87]
private def b0Row17 : List Int := [135, 135, 63, 63, 292, 292, -45, -45, 198, 8, 198, 8, -212, -212, 1, 1, 40, 187, 40, 187, -554, -182, 223, 223, 184, 184, -154, -128, -154, -128, -192, -108, -192, -108, -124, -196, -196, -8, -8, 142, 84, -136, -136, 32, 32, -77, -77, 155, 9, 183, 183, 0, -87, 0]
private def b0Row18 : List Int := [-13, -13, -10, -10, -21, -21, -9, -9, -16, -9, -16, -9, -9, -9, -36, -36, -11, -16, -11, -16, -30, -29, -5, -5, 11, 11, -8, -28, -8, -28, -27, -11, -27, -11, 15, 16, 16, 9, 9, 28, -463, 16, 16, 10, 10, 22, 22, 30, 9, 24, 24, 0, 3, 0]
private def b0Row19 : List Int := [-90, 90, 86, -86, -143, 143, 134, -134, -32, 19, 32, -19, 158, -158, 545, -545, -53, 31, 53, -31, 0, 0, -284, 284, -286, 286, 264, 443, -264, -443, 422, 321, -422, -321, 0, 83, -83, -75, 75, 0, 0, 11, -11, -27, 27, -230, 230, 0, 0, -455, 455, -3, 0, -87]
private def b0Row20 : List Int := [63, 63, 135, 135, -45, -45, 292, 292, 8, 198, 8, 198, 1, 1, -212, -212, 187, 40, 187, 40, -182, -554, 184, 184, 223, 223, -128, -154, -128, -154, -108, -192, -108, -192, -124, -8, -8, -196, -196, 84, 142, -136, -136, -77, -77, 32, 32, 9, 155, 183, 183, 0, 87, 0]
private def b0Row21 : List Int := [66, -83, -66, 83, 25, -108, -25, 108, 119, -119, -166, 166, 166, 139, -166, -139, 601, -601, 217, -217, -209, 209, 417, 223, -417, -223, 47, -47, -35, 35, -68, 68, 83, -83, 0, -66, 112, 66, -112, -4, 4, 0, 0, -387, -171, 387, 171, -140, 140, 0, 0, 0, 21, -85]
private def b0Row22 : List Int := [-34, -12, -34, -12, -61, 3, -61, 3, -65, -65, 17, 17, 56, 14, 56, 14, 179, 179, 44, 44, -72, -72, 134, 53, 134, 53, -10, -10, 10, 10, -37, -37, 37, 37, 29, 51, -3, 51, -3, 19, 19, 413, -38, -113, -38, -113, -38, -36, -36, 30, -29, -22, 0, 0]
private def b0Row23 : List Int := [182, 92, 182, 92, 300, 45, 300, 45, 307, 307, -20, -20, -167, 2, -167, 2, -654, -654, -120, -120, 332, 332, -513, -195, -513, -195, 78, 78, 0, 0, 188, 188, -105, -105, -172, -248, -37, -248, -37, -161, -161, 341, 88, 395, 98, 395, 98, 92, 92, -168, 66, 88, 0, 0]
private def b0Row24 : List Int := [-83, 66, 83, -66, -108, 25, 108, -25, -166, 166, 119, -119, 139, 166, -139, -166, 217, -217, 601, -601, -209, 209, 223, 417, -223, -417, -35, 35, 47, -47, 83, -83, -68, 68, 0, 112, -66, -112, 66, -4, 4, 0, 0, -171, -387, 171, 387, -140, 140, 0, 0, 0, 21, 85]
private def b0Row25 : List Int := [12, 34, 12, 34, -3, 61, -3, 61, -17, -17, 65, 65, -14, -56, -14, -56, -44, -44, -179, -179, 72, 72, -53, -134, -53, -134, -10, -10, 10, 10, -37, -37, 37, 37, -29, 3, -51, 3, -51, -19, -19, 38, -413, 38, 113, 38, 113, 36, 36, 29, -30, -22, 0, 0]
private def b0Row26 : List Int := [92, 182, 92, 182, 45, 300, 45, 300, -20, -20, 307, 307, 2, -167, 2, -167, -120, -120, -654, -654, 332, 332, -195, -513, -195, -513, 0, 0, 78, 78, -105, -105, 188, 188, -172, -37, -248, -37, -248, -161, -161, 88, 341, 98, 395, 98, 395, 92, 92, 66, -168, -88, 0, 0]
private def b0Row27 : List Int := [-26, 43, 23, -46, -19, 109, 15, -112, 36, -39, 13, -16, 425, 251, -68, 106, -80, 77, 36, -40, -160, -121, 311, -76, 205, -203, -434, -177, 194, 164, -242, -409, 187, 194, 2, 3, -52, 0, 55, -190, 57, 2, 2, 250, -127, -12, -8, -6, 105, 396, -232, 0, -24, -63]
private def b0Row28 : List Int := [35, 20, 46, 9, 82, -13, 60, 9, 27, 124, 31, -66, -283, -142, 32, -11, 200, 23, -136, 41, 218, 46, -435, -121, -48, 100, 145, 95, -53, -93, 156, 159, -151, -65, -35, -45, -12, -72, 15, 43, -43, -117, 41, 476, 142, -32, -11, 104, -60, -174, 114, 25, 0, 56]
private def b0Row29 : List Int := [47, 70, 91, -66, 190, 114, 88, -214, 172, 145, 24, -192, 131, 179, -36, 167, 245, 249, -257, -74, 189, -220, -413, -451, 333, -266, -715, -129, 275, 116, -121, -621, 17, 243, -45, -128, -66, -102, 148, -252, 67, -255, 156, 98, 80, -131, 18, 245, 167, 498, -204, 65, -56, 0]
private def b0Row30 : List Int := [43, -26, -46, 23, 109, -19, -112, 15, 13, -16, 36, -39, 251, 425, 106, -68, 36, -40, -80, 77, -160, -121, -76, 311, -203, 205, 194, 164, -434, -177, 187, 194, -242, -409, 2, -52, 3, 55, 0, -190, 57, 2, 2, -127, 250, -8, -12, -6, 105, -232, 396, 0, -24, 63]
private def b0Row31 : List Int := [-20, -35, -9, -46, 13, -82, -9, -60, -31, 66, -27, -124, 142, 283, 11, -32, 136, -41, -200, -23, -218, -46, 121, 435, -100, 48, 53, 93, -145, -95, 151, 65, -156, -159, 35, 12, 45, -15, 72, -43, 43, -41, 117, -142, -476, 11, 32, -104, 60, -114, 174, 25, 0, 56]
private def b0Row32 : List Int := [70, 47, -66, 91, 114, 190, -214, 88, 24, -192, 172, 145, 179, 131, 167, -36, -257, -74, 245, 249, 189, -220, -451, -413, -266, 333, 275, 116, -715, -129, 17, 243, -121, -621, -45, -66, -128, 148, -102, -252, 67, 156, -255, 80, 98, 18, -131, 245, 167, -204, 498, -65, -56, 0]
private def b0Row33 : List Int := [-23, 46, 26, -43, -15, 112, 19, -109, 39, -36, 16, -13, 68, -106, -425, -251, -77, 80, 40, -36, 121, 160, -205, 203, -311, 76, 177, 434, -164, -194, 409, 242, -194, -187, -2, 0, -55, -3, 52, -57, 190, -2, -2, 12, 8, -250, 127, -105, 6, -396, 232, 0, -24, -63]
private def b0Row34 : List Int := [46, 9, 35, 20, 60, 9, 82, -13, 124, 27, -66, 31, 32, -11, -283, -142, 23, 200, 41, -136, 46, 218, -48, 100, -435, -121, 95, 145, -93, -53, 159, 156, -65, -151, -35, -72, 15, -45, -12, -43, 43, -117, 41, -32, -11, 476, 142, -60, 104, -174, 114, 25, 0, -56]
private def b0Row35 : List Int := [91, -66, 47, 70, 88, -214, 190, 114, 145, 172, -192, 24, -36, 167, 131, 179, 249, 245, -74, -257, -220, 189, 333, -266, -413, -451, -129, -715, 116, 275, -621, -121, 243, 17, -45, -102, 148, -128, -66, 67, -252, -255, 156, -131, 18, 98, 80, 167, 245, 498, -204, 65, 56, 0]
private def b0Row36 : List Int := [46, -23, -43, 26, 112, -15, -109, 19, 16, -13, 39, -36, -106, 68, -251, -425, 40, -36, -77, 80, 121, 160, 203, -205, 76, -311, -164, -194, 177, 434, -194, -187, 409, 242, -2, -55, 0, 52, -3, -57, 190, -2, -2, 8, 12, 127, -250, -105, 6, 232, -396, 0, -24, 63]
private def b0Row37 : List Int := [-9, -46, -20, -35, -9, -60, 13, -82, 66, -31, -124, -27, 11, -32, 142, 283, -41, 136, -23, -200, -46, -218, -100, 48, 121, 435, 93, 53, -95, -145, 65, 151, -159, -156, 35, -15, 72, 12, 45, 43, -43, -41, 117, 11, 32, -142, -476, 60, -104, -114, 174, 25, 0, -56]
private def b0Row38 : List Int := [-66, 91, 70, 47, -214, 88, 114, 190, -192, 24, 145, 172, 167, -36, 179, 131, -74, -257, 249, 245, -220, 189, -266, 333, -451, -413, 116, 275, -129, -715, 243, 17, -621, -121, -45, 148, -102, -66, -128, 67, -252, 156, -255, 18, -131, 80, 98, 167, 245, -204, 498, -65, 56, 0]
private def b0Row39 : List Int := [76, 76, 22, 22, 188, 188, -66, -66, 123, -21, 123, -21, -161, -161, -60, -60, 1, 111, 1, 111, 502, -141, 137, 137, 154, 154, -108, -148, -108, -148, -197, -75, -197, -75, -61, -121, -121, 20, 20, -175, 123, -67, -67, 41, 41, -18, -18, 208, -5, 166, 166, 0, -66, 0]
private def b0Row40 : List Int := [37, -37, 33, -33, 121, -121, 78, -78, 86, 169, -86, -169, -120, 120, -12, 12, 299, 134, -299, -134, 0, 0, 532, -532, 135, -135, -243, 37, 243, -37, 132, -188, -132, 188, 0, -77, 77, -88, 88, 0, 0, -216, 216, -147, 147, -92, 92, 0, 0, 82, -82, 68, 0, 57]
private def b0Row41 : List Int := [54, 54, 7, 7, 149, 149, -72, -72, 94, -30, 94, -30, -110, -110, -111, -111, -13, 83, -13, 83, 390, -100, 81, 81, 165, 165, -60, -184, -60, -184, -226, -33, -226, -33, -38, -93, -93, 30, 30, -147, 147, -42, -42, 32, 32, 15, 15, -409, -52, 158, 158, 0, -57, 0]
private def b0Row42 : List Int := [-22, -22, -76, -76, 66, 66, -188, -188, 21, -123, 21, -123, 60, 60, 161, 161, -111, -1, -111, -1, 141, -502, -154, -154, -137, -137, 148, 108, 148, 108, 75, 197, 75, 197, 61, -20, -20, 121, 121, -123, 175, 67, 67, 18, 18, -41, -41, 5, -208, -166, -166, 0, -66, 0]
private def b0Row43 : List Int := [33, -33, 37, -37, 78, -78, 121, -121, 169, 86, -169, -86, -12, 12, -120, 120, 134, 299, -134, -299, 0, 0, 135, -135, 532, -532, 37, -243, -37, 243, -188, 132, 188, -132, 0, -88, 88, -77, 77, 0, 0, -216, 216, -92, 92, -147, 147, 0, 0, 82, -82, 68, 0, -57]
private def b0Row44 : List Int := [7, 7, 54, 54, -72, -72, 149, 149, -30, 94, -30, 94, -111, -111, -110, -110, 83, -13, 83, -13, -100, 390, 165, 165, 81, 81, -184, -60, -184, -60, -33, -226, -33, -226, -38, 30, 30, -93, -93, 147, -147, -42, -42, 15, 15, 32, 32, -52, -409, 158, 158, 0, 57, 0]
private def b0Row45 : List Int := [3, 57, -3, -57, 91, 190, -91, -190, 87, -87, 70, -70, 143, 8, -143, -8, -106, 106, -16, 16, 253, -253, -268, 46, 268, -46, 285, -285, 22, -22, 418, -418, -47, 47, 0, -57, -100, 57, 100, -215, 215, 0, 0, -17, -19, 17, 19, -127, 127, 0, 0, 0, -72, -48]
private def b0Row46 : List Int := [34, -43, 34, -43, 104, -116, 104, -116, 135, 135, -145, -145, 166, 311, 166, 311, 234, 234, -245, -245, -194, -194, 178, -559, 178, -559, 127, 127, 354, 354, -771, -771, 286, 286, 6, -86, 96, -86, 96, -85, -85, -232, 245, -221, 43, -221, 43, 333, 333, 682, -402, 75, 0, 0]
private def b0Row47 : List Int := [12, -40, 12, -40, 55, -91, 55, -91, 79, 79, -108, -108, 97, 194, 97, 194, 143, 143, -175, -175, -140, -140, 115, -375, 115, -375, 75, 75, 226, 226, -523, -523, 181, 181, 18, -46, 75, -46, 75, -36, -36, -139, 178, -135, 41, -135, 41, 233, 233, -135, -256, 50, 0, 0]
private def b0Row48 : List Int := [57, 3, -57, -3, 190, 91, -190, -91, 70, -70, 87, -87, 8, 143, -8, -143, -16, 16, -106, 106, 253, -253, 46, -268, -46, 268, 22, -22, 285, -285, -47, 47, 418, -418, 0, -100, -57, 100, 57, -215, 215, 0, 0, -19, -17, 19, 17, -127, 127, 0, 0, 0, -72, 48]
private def b0Row49 : List Int := [43, -34, 43, -34, 116, -104, 116, -104, 145, 145, -135, -135, -311, -166, -311, -166, 245, 245, -234, -234, 194, 194, 559, -178, 559, -178, -354, -354, -127, -127, -286, -286, 771, 771, -6, -96, 86, -96, 86, 85, 85, -245, 232, -43, 221, -43, 221, -333, -333, 402, -682, 75, 0, 0]
private def b0Row50 : List Int := [-40, 12, -40, 12, -91, 55, -91, 55, -108, -108, 79, 79, 194, 97, 194, 97, -175, -175, 143, 143, -140, -140, -375, 115, -375, 115, 226, 226, 75, 75, 181, 181, -523, -523, 18, 75, -46, 75, -46, -36, -36, 178, -139, 41, -135, 41, -135, 233, 233, -256, -135, -50, 0, 0]
def B0Rows : List (List Int) := [
  b0Row0, b0Row1, b0Row2, b0Row3, b0Row4, b0Row5, b0Row6, b0Row7, b0Row8, b0Row9, b0Row10, b0Row11, b0Row12, b0Row13, b0Row14, b0Row15, b0Row16, b0Row17, b0Row18, b0Row19, b0Row20, b0Row21, b0Row22, b0Row23, b0Row24, b0Row25, b0Row26, b0Row27, b0Row28, b0Row29, b0Row30, b0Row31, b0Row32, b0Row33, b0Row34, b0Row35, b0Row36, b0Row37, b0Row38, b0Row39, b0Row40, b0Row41, b0Row42, b0Row43, b0Row44, b0Row45, b0Row46, b0Row47, b0Row48, b0Row49, b0Row50
]

def A0Cols : List (List (Nat × Int)) := [
  [(0, 6053), (1, 6053), (2, -6053), (3, -6053), (52, 10000)],
  [(0, 4890), (1, -4890), (2, 4890), (3, -4890), (51, -10000)],
  [(0, 6281), (1, 6281), (2, 6281), (3, 6281), (34, 20000)],
  [(4, 9993), (35, 12106), (52, 6281), (53, -4890)],
  [(8, 9695), (35, 9780), (51, -6281), (53, 6053)],
  [(0, 10000), (4, 369), (8, 2453), (35, 12562), (51, 4890), (52, -6053)],
  [(5, 9993), (36, 12106), (52, 6281), (53, 4890)],
  [(10, -9695), (36, -9780), (51, -6281), (53, 6053)],
  [(1, 10000), (5, 369), (10, 2453), (36, 12562), (51, -4890), (52, -6053)],
  [(6, -9993), (37, -12106), (52, 6281), (53, -4890)],
  [(9, 9695), (37, 9780), (51, -6281), (53, -6053)],
  [(2, 10000), (6, 369), (9, 2453), (37, 12562), (51, 4890), (52, 6053)],
  [(7, -9993), (38, -12106), (52, 6281), (53, 4890)],
  [(11, -9695), (38, -9780), (51, -6281), (53, -6053)],
  [(3, 10000), (7, 369), (11, 2453), (38, 12562), (51, -4890), (52, 6053)],
  [(4, 6053), (5, 6053), (12, 6388), (13, 6388), (20, 6564), (39, 19986), (52, 369)],
  [(4, 4890), (5, -4890), (12, 7179), (13, -7179), (51, -369), (53, 9993)],
  [(4, 6281), (5, 6281), (12, -2768), (13, -2768), (20, -7544), (39, 739), (52, -9993)],
  [(6, -6053), (7, -6053), (14, -6388), (15, -6388), (21, -6564), (40, -19986), (52, 369)],
  [(6, 4890), (7, -4890), (14, 7179), (15, -7179), (51, -369), (53, -9993)],
  [(6, 6281), (7, 6281), (14, -2768), (15, -2768), (21, -7544), (40, 739), (52, 9993)],
  [(8, 6053), (9, -6053), (16, 6388), (17, -6388), (52, 2453), (53, -9695)],
  [(8, 4890), (9, 4890), (16, 7179), (17, 7179), (41, 19389), (51, -2453)],
  [(8, 6281), (9, 6281), (16, -2768), (17, -2768), (41, 4905), (51, 9695)],
  [(10, 6053), (11, -6053), (18, 6388), (19, -6388), (52, 2453), (53, 9695)],
  [(10, -4890), (11, -4890), (18, -7179), (19, -7179), (42, -19389), (51, -2453)],
  [(10, 6281), (11, 6281), (18, -2768), (19, -2768), (42, 4905), (51, -9695)],
  [(12, 9993), (22, 6564), (43, 12775), (52, -2768), (53, -7179)],
  [(16, 9695), (26, 5539), (43, 14358), (51, 2768), (53, 6388)],
  [(12, 369), (16, 2453), (22, -7544), (26, -8326), (43, -5536), (51, 7179), (52, -6388)],
  [(13, 9993), (23, 6564), (44, 12775), (52, -2768), (53, 7179)],
  [(18, -9695), (28, -5539), (44, -14358), (51, 2768), (53, 6388)],
  [(13, 369), (18, 2453), (23, -7544), (28, -8326), (44, -5536), (51, -7179), (52, -6388)],
  [(14, -9993), (24, -6564), (45, -12775), (52, -2768), (53, -7179)],
  [(17, 9695), (27, 5539), (45, 14358), (51, 2768), (53, -6388)],
  [(14, 369), (17, 2453), (24, -7544), (27, -8326), (45, -5536), (51, 7179), (52, 6388)],
  [(15, -9993), (25, -6564), (46, -12775), (52, -2768), (53, 7179)],
  [(19, -9695), (29, -5539), (46, -14358), (51, 2768), (53, -6388)],
  [(15, 369), (19, 2453), (25, -7544), (29, -8326), (46, -5536), (51, -7179), (52, 6388)],
  [(20, 9993), (22, 6388), (23, 6388), (47, 13128), (52, -7544)],
  [(22, 7179), (23, -7179), (30, 5539), (32, -5539), (51, 7544), (53, 6564)],
  [(20, 369), (22, -2768), (23, -2768), (30, -8326), (32, -8326), (47, -15088), (52, -6564)],
  [(21, -9993), (24, -6388), (25, -6388), (48, -13128), (52, -7544)],
  [(24, 7179), (25, -7179), (31, 5539), (33, -5539), (51, 7544), (53, -6564)],
  [(21, 369), (24, -2768), (25, -2768), (31, -8326), (33, -8326), (48, -15088), (52, 6564)],
  [(26, 6388), (27, -6388), (30, 6564), (31, -6564), (52, -8326), (53, -5539)],
  [(26, 7179), (27, 7179), (49, 11078), (51, 8326)],
  [(26, -2768), (27, -2768), (30, -7544), (31, -7544), (49, -16652), (51, 5539)],
  [(28, 6388), (29, -6388), (32, 6564), (33, -6564), (52, -8326), (53, 5539)],
  [(28, -7179), (29, -7179), (50, -11078), (51, 8326)],
  [(28, -2768), (29, -2768), (32, -7544), (33, -7544), (50, -16652), (51, -5539)]
]

def B0Int (i : Fin 51) (r : Fin 54) : Int :=
  lookupRow r.1 (getRowList i.1 B0Rows)

def A0Int (r : Fin 54) (j : Fin 51) : Int :=
  lookupCol r.1 (getColList j.1 A0Cols)

def B0Mat : Matrix (Fin 51) (Fin 54) ℝ :=
  Matrix.of fun i r => (B0Int i r : ℝ) / 1000

def A0Mat : Matrix (Fin 54) (Fin 51) ℝ :=
  Matrix.of fun r j => (A0Int r j : ℝ) / 10000

private theorem A0Cols_len : A0Cols.length = 51 := by decide
private theorem B0Rows_len : B0Rows.length = 51 := by decide
private theorem A0Cols_keys_lt : ∀ col ∈ A0Cols, ∀ p ∈ col, p.1 < 54 := by decide
private theorem A0Cols_nodup : ∀ col ∈ A0Cols, (col.map Prod.fst).Nodup := by decide

private theorem b0_len_0 : b0Row0.length = 54 := by decide
private theorem b0_len_1 : b0Row1.length = 54 := by decide
private theorem b0_len_2 : b0Row2.length = 54 := by decide
private theorem b0_len_3 : b0Row3.length = 54 := by decide
private theorem b0_len_4 : b0Row4.length = 54 := by decide
private theorem b0_len_5 : b0Row5.length = 54 := by decide
private theorem b0_len_6 : b0Row6.length = 54 := by decide
private theorem b0_len_7 : b0Row7.length = 54 := by decide
private theorem b0_len_8 : b0Row8.length = 54 := by decide
private theorem b0_len_9 : b0Row9.length = 54 := by decide
private theorem b0_len_10 : b0Row10.length = 54 := by decide
private theorem b0_len_11 : b0Row11.length = 54 := by decide
private theorem b0_len_12 : b0Row12.length = 54 := by decide
private theorem b0_len_13 : b0Row13.length = 54 := by decide
private theorem b0_len_14 : b0Row14.length = 54 := by decide
private theorem b0_len_15 : b0Row15.length = 54 := by decide
private theorem b0_len_16 : b0Row16.length = 54 := by decide
private theorem b0_len_17 : b0Row17.length = 54 := by decide
private theorem b0_len_18 : b0Row18.length = 54 := by decide
private theorem b0_len_19 : b0Row19.length = 54 := by decide
private theorem b0_len_20 : b0Row20.length = 54 := by decide
private theorem b0_len_21 : b0Row21.length = 54 := by decide
private theorem b0_len_22 : b0Row22.length = 54 := by decide
private theorem b0_len_23 : b0Row23.length = 54 := by decide
private theorem b0_len_24 : b0Row24.length = 54 := by decide
private theorem b0_len_25 : b0Row25.length = 54 := by decide
private theorem b0_len_26 : b0Row26.length = 54 := by decide
private theorem b0_len_27 : b0Row27.length = 54 := by decide
private theorem b0_len_28 : b0Row28.length = 54 := by decide
private theorem b0_len_29 : b0Row29.length = 54 := by decide
private theorem b0_len_30 : b0Row30.length = 54 := by decide
private theorem b0_len_31 : b0Row31.length = 54 := by decide
private theorem b0_len_32 : b0Row32.length = 54 := by decide
private theorem b0_len_33 : b0Row33.length = 54 := by decide
private theorem b0_len_34 : b0Row34.length = 54 := by decide
private theorem b0_len_35 : b0Row35.length = 54 := by decide
private theorem b0_len_36 : b0Row36.length = 54 := by decide
private theorem b0_len_37 : b0Row37.length = 54 := by decide
private theorem b0_len_38 : b0Row38.length = 54 := by decide
private theorem b0_len_39 : b0Row39.length = 54 := by decide
private theorem b0_len_40 : b0Row40.length = 54 := by decide
private theorem b0_len_41 : b0Row41.length = 54 := by decide
private theorem b0_len_42 : b0Row42.length = 54 := by decide
private theorem b0_len_43 : b0Row43.length = 54 := by decide
private theorem b0_len_44 : b0Row44.length = 54 := by decide
private theorem b0_len_45 : b0Row45.length = 54 := by decide
private theorem b0_len_46 : b0Row46.length = 54 := by decide
private theorem b0_len_47 : b0Row47.length = 54 := by decide
private theorem b0_len_48 : b0Row48.length = 54 := by decide
private theorem b0_len_49 : b0Row49.length = 54 := by decide
private theorem b0_len_50 : b0Row50.length = 54 := by decide
private theorem B0Rows_row_len (r : List Int) (hr : r ∈ B0Rows) : r.length = 54 := by
  simp only [B0Rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b0_len_0
  · exact b0_len_1
  · exact b0_len_2
  · exact b0_len_3
  · exact b0_len_4
  · exact b0_len_5
  · exact b0_len_6
  · exact b0_len_7
  · exact b0_len_8
  · exact b0_len_9
  · exact b0_len_10
  · exact b0_len_11
  · exact b0_len_12
  · exact b0_len_13
  · exact b0_len_14
  · exact b0_len_15
  · exact b0_len_16
  · exact b0_len_17
  · exact b0_len_18
  · exact b0_len_19
  · exact b0_len_20
  · exact b0_len_21
  · exact b0_len_22
  · exact b0_len_23
  · exact b0_len_24
  · exact b0_len_25
  · exact b0_len_26
  · exact b0_len_27
  · exact b0_len_28
  · exact b0_len_29
  · exact b0_len_30
  · exact b0_len_31
  · exact b0_len_32
  · exact b0_len_33
  · exact b0_len_34
  · exact b0_len_35
  · exact b0_len_36
  · exact b0_len_37
  · exact b0_len_38
  · exact b0_len_39
  · exact b0_len_40
  · exact b0_len_41
  · exact b0_len_42
  · exact b0_len_43
  · exact b0_len_44
  · exact b0_len_45
  · exact b0_len_46
  · exact b0_len_47
  · exact b0_len_48
  · exact b0_len_49
  · exact b0_len_50
private theorem B0Rows_getD_len (i : Fin 51) : (getRowList i.1 B0Rows).length = 54 :=
  getRowList_len i.1 B0Rows B0Rows_row_len (by rw [B0Rows_len]; exact i.2)

private def b0RowBounds : List Int := [3798751, 8971275, 243373, 1837747, 3240828, 3663336, 1837747, 3240828, 3663336, 1837747, 3240828, 3663336, 1837747, 3240828, 3663336, 231067, 2735290, 1414103, 231067, 2735290, 1414103, 2044046, 363519, 3043991, 2044046, 363519, 3043991, 1466955, 919088, 2829483, 1466955, 919088, 2829483, 1466955, 919088, 2829483, 1466955, 919088, 2829483, 914907, 1393077, 844992, 914907, 1393077, 844992, 1137402, 4127206, 1635084, 1137402, 4127206, 1635084]
private theorem b0_row_0 : listSumSq (getRowList 0 B0Rows) ≤ 3798751 := by decide
private theorem b0_row_1 : listSumSq (getRowList 1 B0Rows) ≤ 8971275 := by decide
private theorem b0_row_2 : listSumSq (getRowList 2 B0Rows) ≤ 243373 := by decide
private theorem b0_row_3 : listSumSq (getRowList 3 B0Rows) ≤ 1837747 := by decide
private theorem b0_row_4 : listSumSq (getRowList 4 B0Rows) ≤ 3240828 := by decide
private theorem b0_row_5 : listSumSq (getRowList 5 B0Rows) ≤ 3663336 := by decide
private theorem b0_row_6 : listSumSq (getRowList 6 B0Rows) ≤ 1837747 := by decide
private theorem b0_row_7 : listSumSq (getRowList 7 B0Rows) ≤ 3240828 := by decide
private theorem b0_row_8 : listSumSq (getRowList 8 B0Rows) ≤ 3663336 := by decide
private theorem b0_row_9 : listSumSq (getRowList 9 B0Rows) ≤ 1837747 := by decide
private theorem b0_row_10 : listSumSq (getRowList 10 B0Rows) ≤ 3240828 := by decide
private theorem b0_row_11 : listSumSq (getRowList 11 B0Rows) ≤ 3663336 := by decide
private theorem b0_row_12 : listSumSq (getRowList 12 B0Rows) ≤ 1837747 := by decide
private theorem b0_row_13 : listSumSq (getRowList 13 B0Rows) ≤ 3240828 := by decide
private theorem b0_row_14 : listSumSq (getRowList 14 B0Rows) ≤ 3663336 := by decide
private theorem b0_row_15 : listSumSq (getRowList 15 B0Rows) ≤ 231067 := by decide
private theorem b0_row_16 : listSumSq (getRowList 16 B0Rows) ≤ 2735290 := by decide
private theorem b0_row_17 : listSumSq (getRowList 17 B0Rows) ≤ 1414103 := by decide
private theorem b0_row_18 : listSumSq (getRowList 18 B0Rows) ≤ 231067 := by decide
private theorem b0_row_19 : listSumSq (getRowList 19 B0Rows) ≤ 2735290 := by decide
private theorem b0_row_20 : listSumSq (getRowList 20 B0Rows) ≤ 1414103 := by decide
private theorem b0_row_21 : listSumSq (getRowList 21 B0Rows) ≤ 2044046 := by decide
private theorem b0_row_22 : listSumSq (getRowList 22 B0Rows) ≤ 363519 := by decide
private theorem b0_row_23 : listSumSq (getRowList 23 B0Rows) ≤ 3043991 := by decide
private theorem b0_row_24 : listSumSq (getRowList 24 B0Rows) ≤ 2044046 := by decide
private theorem b0_row_25 : listSumSq (getRowList 25 B0Rows) ≤ 363519 := by decide
private theorem b0_row_26 : listSumSq (getRowList 26 B0Rows) ≤ 3043991 := by decide
private theorem b0_row_27 : listSumSq (getRowList 27 B0Rows) ≤ 1466955 := by decide
private theorem b0_row_28 : listSumSq (getRowList 28 B0Rows) ≤ 919088 := by decide
private theorem b0_row_29 : listSumSq (getRowList 29 B0Rows) ≤ 2829483 := by decide
private theorem b0_row_30 : listSumSq (getRowList 30 B0Rows) ≤ 1466955 := by decide
private theorem b0_row_31 : listSumSq (getRowList 31 B0Rows) ≤ 919088 := by decide
private theorem b0_row_32 : listSumSq (getRowList 32 B0Rows) ≤ 2829483 := by decide
private theorem b0_row_33 : listSumSq (getRowList 33 B0Rows) ≤ 1466955 := by decide
private theorem b0_row_34 : listSumSq (getRowList 34 B0Rows) ≤ 919088 := by decide
private theorem b0_row_35 : listSumSq (getRowList 35 B0Rows) ≤ 2829483 := by decide
private theorem b0_row_36 : listSumSq (getRowList 36 B0Rows) ≤ 1466955 := by decide
private theorem b0_row_37 : listSumSq (getRowList 37 B0Rows) ≤ 919088 := by decide
private theorem b0_row_38 : listSumSq (getRowList 38 B0Rows) ≤ 2829483 := by decide
private theorem b0_row_39 : listSumSq (getRowList 39 B0Rows) ≤ 914907 := by decide
private theorem b0_row_40 : listSumSq (getRowList 40 B0Rows) ≤ 1393077 := by decide
private theorem b0_row_41 : listSumSq (getRowList 41 B0Rows) ≤ 844992 := by decide
private theorem b0_row_42 : listSumSq (getRowList 42 B0Rows) ≤ 914907 := by decide
private theorem b0_row_43 : listSumSq (getRowList 43 B0Rows) ≤ 1393077 := by decide
private theorem b0_row_44 : listSumSq (getRowList 44 B0Rows) ≤ 844992 := by decide
private theorem b0_row_45 : listSumSq (getRowList 45 B0Rows) ≤ 1137402 := by decide
private theorem b0_row_46 : listSumSq (getRowList 46 B0Rows) ≤ 4127206 := by decide
private theorem b0_row_47 : listSumSq (getRowList 47 B0Rows) ≤ 1635084 := by decide
private theorem b0_row_48 : listSumSq (getRowList 48 B0Rows) ≤ 1137402 := by decide
private theorem b0_row_49 : listSumSq (getRowList 49 B0Rows) ≤ 4127206 := by decide
private theorem b0_row_50 : listSumSq (getRowList 50 B0Rows) ≤ 1635084 := by decide
private theorem b0_row_bound (i : Fin 51) : listSumSq (getRowList i.1 B0Rows) ≤ lookupRow i.1 b0RowBounds := by
  fin_cases i
  · exact b0_row_0
  · exact b0_row_1
  · exact b0_row_2
  · exact b0_row_3
  · exact b0_row_4
  · exact b0_row_5
  · exact b0_row_6
  · exact b0_row_7
  · exact b0_row_8
  · exact b0_row_9
  · exact b0_row_10
  · exact b0_row_11
  · exact b0_row_12
  · exact b0_row_13
  · exact b0_row_14
  · exact b0_row_15
  · exact b0_row_16
  · exact b0_row_17
  · exact b0_row_18
  · exact b0_row_19
  · exact b0_row_20
  · exact b0_row_21
  · exact b0_row_22
  · exact b0_row_23
  · exact b0_row_24
  · exact b0_row_25
  · exact b0_row_26
  · exact b0_row_27
  · exact b0_row_28
  · exact b0_row_29
  · exact b0_row_30
  · exact b0_row_31
  · exact b0_row_32
  · exact b0_row_33
  · exact b0_row_34
  · exact b0_row_35
  · exact b0_row_36
  · exact b0_row_37
  · exact b0_row_38
  · exact b0_row_39
  · exact b0_row_40
  · exact b0_row_41
  · exact b0_row_42
  · exact b0_row_43
  · exact b0_row_44
  · exact b0_row_45
  · exact b0_row_46
  · exact b0_row_47
  · exact b0_row_48
  · exact b0_row_49
  · exact b0_row_50

theorem frobSq_B0_le : frobSq B0Mat ≤ (21 / 2 : ℝ) ^ 2 := by
  have hrow : ∀ i : Fin 51, ∑ r : Fin 54, B0Mat i r ^ 2 ≤ ((lookupRow i.1 b0RowBounds : ℝ) / 1000 ^ 2) := by
    intro i
    have hsum := listSumSq_eq_sum_fin 54 (getRowList i.1 B0Rows) (B0Rows_getD_len i)
    have hle : (listSumSq (getRowList i.1 B0Rows) : ℝ) ≤ (lookupRow i.1 b0RowBounds : ℝ) := by
      exact_mod_cast b0_row_bound i
    calc ∑ r : Fin 54, B0Mat i r ^ 2
        = (∑ r : Fin 54, (B0Int i r : ℝ) ^ 2) / 1000 ^ 2 := by
            simp only [B0Mat, Matrix.of_apply, div_pow, ← Finset.sum_div]
      _ = (listSumSq (getRowList i.1 B0Rows) : ℝ) / 1000 ^ 2 := by
            simp only [B0Int, hsum]
      _ ≤ (lookupRow i.1 b0RowBounds : ℝ) / 1000 ^ 2 :=
            div_le_div_of_nonneg_right hle (by norm_num)
  have htotal : (∑ i : Fin 51, ((lookupRow i.1 b0RowBounds : Int) : ℝ)) / 1000 ^ 2 ≤ (21 / 2 : ℝ) ^ 2 := by
    have hs : (∑ i : Fin 51, lookupRow i.1 b0RowBounds) = 108612515 := by decide
    have hsR : (∑ i : Fin 51, (lookupRow i.1 b0RowBounds : ℝ)) = (108612515 : ℝ) := by exact_mod_cast hs
    rw [hsR]
    norm_num
  calc frobSq B0Mat = ∑ i : Fin 51, ∑ r : Fin 54, B0Mat i r ^ 2 := rfl
    _ ≤ ∑ i : Fin 51, (lookupRow i.1 b0RowBounds : ℝ) / 1000 ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin 51, (lookupRow i.1 b0RowBounds : ℝ)) / 1000 ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (21 / 2 : ℝ) ^ 2 := htotal

private def baRowBounds : List Int := [995194470, 1378545616, 950194414, 1115429594, 792900670, 1276735775, 1115429594, 792900670, 1276735775, 1115429594, 792900670, 1276735775, 1115429594, 792900670, 1276735775, 1631240577, 764140760, 1230881814, 1631240577, 764140760, 1230881814, 1013617400, 1210789628, 1240728658, 1013617400, 1210789628, 1240728658, 1084460944, 1164742178, 1465751873, 1084460944, 1164742178, 1465751873, 1084460944, 1164742178, 1465751873, 1084460944, 1164742178, 1465751873, 1374568958, 977967170, 676931690, 1374568958, 977967170, 676931690, 1412314936, 1549850828, 606366606, 1412314936, 1549850828, 606366606]
private theorem ba_row_0 : rowResSq 0 (getRowList 0 B0Rows) A0Cols ≤ 995194470 := by decide
private theorem ba_row_1 : rowResSq 1 (getRowList 1 B0Rows) A0Cols ≤ 1378545616 := by decide
private theorem ba_row_2 : rowResSq 2 (getRowList 2 B0Rows) A0Cols ≤ 950194414 := by decide
private theorem ba_row_3 : rowResSq 3 (getRowList 3 B0Rows) A0Cols ≤ 1115429594 := by decide
private theorem ba_row_4 : rowResSq 4 (getRowList 4 B0Rows) A0Cols ≤ 792900670 := by decide
private theorem ba_row_5 : rowResSq 5 (getRowList 5 B0Rows) A0Cols ≤ 1276735775 := by decide
private theorem ba_row_6 : rowResSq 6 (getRowList 6 B0Rows) A0Cols ≤ 1115429594 := by decide
private theorem ba_row_7 : rowResSq 7 (getRowList 7 B0Rows) A0Cols ≤ 792900670 := by decide
private theorem ba_row_8 : rowResSq 8 (getRowList 8 B0Rows) A0Cols ≤ 1276735775 := by decide
private theorem ba_row_9 : rowResSq 9 (getRowList 9 B0Rows) A0Cols ≤ 1115429594 := by decide
private theorem ba_row_10 : rowResSq 10 (getRowList 10 B0Rows) A0Cols ≤ 792900670 := by decide
private theorem ba_row_11 : rowResSq 11 (getRowList 11 B0Rows) A0Cols ≤ 1276735775 := by decide
private theorem ba_row_12 : rowResSq 12 (getRowList 12 B0Rows) A0Cols ≤ 1115429594 := by decide
private theorem ba_row_13 : rowResSq 13 (getRowList 13 B0Rows) A0Cols ≤ 792900670 := by decide
private theorem ba_row_14 : rowResSq 14 (getRowList 14 B0Rows) A0Cols ≤ 1276735775 := by decide
private theorem ba_row_15 : rowResSq 15 (getRowList 15 B0Rows) A0Cols ≤ 1631240577 := by decide
private theorem ba_row_16 : rowResSq 16 (getRowList 16 B0Rows) A0Cols ≤ 764140760 := by decide
private theorem ba_row_17 : rowResSq 17 (getRowList 17 B0Rows) A0Cols ≤ 1230881814 := by decide
private theorem ba_row_18 : rowResSq 18 (getRowList 18 B0Rows) A0Cols ≤ 1631240577 := by decide
private theorem ba_row_19 : rowResSq 19 (getRowList 19 B0Rows) A0Cols ≤ 764140760 := by decide
private theorem ba_row_20 : rowResSq 20 (getRowList 20 B0Rows) A0Cols ≤ 1230881814 := by decide
private theorem ba_row_21 : rowResSq 21 (getRowList 21 B0Rows) A0Cols ≤ 1013617400 := by decide
private theorem ba_row_22 : rowResSq 22 (getRowList 22 B0Rows) A0Cols ≤ 1210789628 := by decide
private theorem ba_row_23 : rowResSq 23 (getRowList 23 B0Rows) A0Cols ≤ 1240728658 := by decide
private theorem ba_row_24 : rowResSq 24 (getRowList 24 B0Rows) A0Cols ≤ 1013617400 := by decide
private theorem ba_row_25 : rowResSq 25 (getRowList 25 B0Rows) A0Cols ≤ 1210789628 := by decide
private theorem ba_row_26 : rowResSq 26 (getRowList 26 B0Rows) A0Cols ≤ 1240728658 := by decide
private theorem ba_row_27 : rowResSq 27 (getRowList 27 B0Rows) A0Cols ≤ 1084460944 := by decide
private theorem ba_row_28 : rowResSq 28 (getRowList 28 B0Rows) A0Cols ≤ 1164742178 := by decide
private theorem ba_row_29 : rowResSq 29 (getRowList 29 B0Rows) A0Cols ≤ 1465751873 := by decide
private theorem ba_row_30 : rowResSq 30 (getRowList 30 B0Rows) A0Cols ≤ 1084460944 := by decide
private theorem ba_row_31 : rowResSq 31 (getRowList 31 B0Rows) A0Cols ≤ 1164742178 := by decide
private theorem ba_row_32 : rowResSq 32 (getRowList 32 B0Rows) A0Cols ≤ 1465751873 := by decide
private theorem ba_row_33 : rowResSq 33 (getRowList 33 B0Rows) A0Cols ≤ 1084460944 := by decide
private theorem ba_row_34 : rowResSq 34 (getRowList 34 B0Rows) A0Cols ≤ 1164742178 := by decide
private theorem ba_row_35 : rowResSq 35 (getRowList 35 B0Rows) A0Cols ≤ 1465751873 := by decide
private theorem ba_row_36 : rowResSq 36 (getRowList 36 B0Rows) A0Cols ≤ 1084460944 := by decide
private theorem ba_row_37 : rowResSq 37 (getRowList 37 B0Rows) A0Cols ≤ 1164742178 := by decide
private theorem ba_row_38 : rowResSq 38 (getRowList 38 B0Rows) A0Cols ≤ 1465751873 := by decide
private theorem ba_row_39 : rowResSq 39 (getRowList 39 B0Rows) A0Cols ≤ 1374568958 := by decide
private theorem ba_row_40 : rowResSq 40 (getRowList 40 B0Rows) A0Cols ≤ 977967170 := by decide
private theorem ba_row_41 : rowResSq 41 (getRowList 41 B0Rows) A0Cols ≤ 676931690 := by decide
private theorem ba_row_42 : rowResSq 42 (getRowList 42 B0Rows) A0Cols ≤ 1374568958 := by decide
private theorem ba_row_43 : rowResSq 43 (getRowList 43 B0Rows) A0Cols ≤ 977967170 := by decide
private theorem ba_row_44 : rowResSq 44 (getRowList 44 B0Rows) A0Cols ≤ 676931690 := by decide
private theorem ba_row_45 : rowResSq 45 (getRowList 45 B0Rows) A0Cols ≤ 1412314936 := by decide
private theorem ba_row_46 : rowResSq 46 (getRowList 46 B0Rows) A0Cols ≤ 1549850828 := by decide
private theorem ba_row_47 : rowResSq 47 (getRowList 47 B0Rows) A0Cols ≤ 606366606 := by decide
private theorem ba_row_48 : rowResSq 48 (getRowList 48 B0Rows) A0Cols ≤ 1412314936 := by decide
private theorem ba_row_49 : rowResSq 49 (getRowList 49 B0Rows) A0Cols ≤ 1549850828 := by decide
private theorem ba_row_50 : rowResSq 50 (getRowList 50 B0Rows) A0Cols ≤ 606366606 := by decide
private theorem ba_row_bound (i : Fin 51) :
    rowResSq i.1 (getRowList i.1 B0Rows) A0Cols ≤ lookupRow i.1 baRowBounds := by
  fin_cases i
  · exact ba_row_0
  · exact ba_row_1
  · exact ba_row_2
  · exact ba_row_3
  · exact ba_row_4
  · exact ba_row_5
  · exact ba_row_6
  · exact ba_row_7
  · exact ba_row_8
  · exact ba_row_9
  · exact ba_row_10
  · exact ba_row_11
  · exact ba_row_12
  · exact ba_row_13
  · exact ba_row_14
  · exact ba_row_15
  · exact ba_row_16
  · exact ba_row_17
  · exact ba_row_18
  · exact ba_row_19
  · exact ba_row_20
  · exact ba_row_21
  · exact ba_row_22
  · exact ba_row_23
  · exact ba_row_24
  · exact ba_row_25
  · exact ba_row_26
  · exact ba_row_27
  · exact ba_row_28
  · exact ba_row_29
  · exact ba_row_30
  · exact ba_row_31
  · exact ba_row_32
  · exact ba_row_33
  · exact ba_row_34
  · exact ba_row_35
  · exact ba_row_36
  · exact ba_row_37
  · exact ba_row_38
  · exact ba_row_39
  · exact ba_row_40
  · exact ba_row_41
  · exact ba_row_42
  · exact ba_row_43
  · exact ba_row_44
  · exact ba_row_45
  · exact ba_row_46
  · exact ba_row_47
  · exact ba_row_48
  · exact ba_row_49
  · exact ba_row_50

theorem frobSq_I_sub_B0A0_le :
    frobSq ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) ≤ (1 / 20 : ℝ) ^ 2 := by
  have hcol_mem : ∀ j : Fin 51, getColList j.1 A0Cols ∈ A0Cols := fun j =>
    getColList_mem j.1 A0Cols (by rw [A0Cols_len]; exact j.2)
  have hrow : ∀ i : Fin 51,
      ∑ j : Fin 51, ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2 ≤
        ((lookupRow i.1 baRowBounds : Int) : ℝ) / 10000000 ^ 2 := by
    intro i
    have hres := rowResSqAux_eq_sum i (getRowList i.1 B0Rows) 51 0 A0Cols A0Cols_len
    have hle : (rowResSq i.1 (getRowList i.1 B0Rows) A0Cols : ℝ) ≤ (lookupRow i.1 baRowBounds : ℝ) := by
      exact_mod_cast ba_row_bound i
    have hterm : ∀ j : Fin 51,
        ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2 =
          (((if i.1 = 0 + j.1 then (10000000 : Int) else 0) -
            sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : Int) : ℝ) ^ 2 / 10000000 ^ 2 := by
      intro j
      have hdot := sumLookupCol (getRowList i.1 B0Rows) (getColList j.1 A0Cols)
        (A0Cols_keys_lt _ (hcol_mem j)) (A0Cols_nodup _ (hcol_mem j))
      have hmul : (B0Mat * A0Mat) i j = (sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : ℝ) / 10000000 := by
        simp only [Matrix.mul_apply, B0Mat, A0Mat]
        calc ∑ r : Fin 54, ((B0Int i r : ℝ) / 1000) * ((A0Int r j : ℝ) / 10000)
            = (∑ r : Fin 54, (B0Int i r : ℝ) * (A0Int r j : ℝ)) / 10000000 := by
                simp only [div_mul_div_comm, ← Finset.sum_div]; norm_num
          _ = (sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : ℝ) / 10000000 := by
                simp only [B0Int, A0Int, hdot]
      have h1 : ((1 : Matrix (Fin 51) (Fin 51) ℝ) i j) =
          ((if i.1 = 0 + j.1 then (10000000 : Int) else 0 : Int) : ℝ) / 10000000 := by
        simp only [Matrix.one_apply, zero_add]
        by_cases hij : i = j
        · subst hij; simp
        · have hv : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp [hij, hv]
      rw [Matrix.sub_apply, h1, hmul, ← sub_div, div_pow]
      simp [Int.cast_sub, Int.cast_ite]
    calc ∑ j : Fin 51, ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2
        = (∑ j : Fin 51, (((if i.1 = 0 + j.1 then (10000000 : Int) else 0) -
            sparseDot (getRowList i.1 B0Rows) (getColList j.1 A0Cols) : Int) : ℝ) ^ 2) / 10000000 ^ 2 := by
            simp_rw [hterm, ← Finset.sum_div]
      _ = (rowResSq i.1 (getRowList i.1 B0Rows) A0Cols : ℝ) / 10000000 ^ 2 := by
            rw [← hres]; rfl
      _ ≤ (lookupRow i.1 baRowBounds : ℝ) / 10000000 ^ 2 :=
            div_le_div_of_nonneg_right hle (by norm_num)
  have htotal : (∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ)) / 10000000 ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    have hs : (∑ i : Fin 51, lookupRow i.1 baRowBounds) = 58302816686 := by decide
    have hsR : (∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ)) = (58302816686 : ℝ) := by exact_mod_cast hs
    rw [hsR]
    norm_num
  calc frobSq ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat)
      = ∑ i : Fin 51, ∑ j : Fin 51, ((1 : Matrix (Fin 51) (Fin 51) ℝ) - B0Mat * A0Mat) i j ^ 2 := rfl
    _ ≤ ∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ) / 10000000 ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i : Fin 51, (lookupRow i.1 baRowBounds : ℝ)) / 10000000 ^ 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (1 / 20 : ℝ) ^ 2 := htotal

/-! ## Stacked operator `A_danzer`, 61-atom quantization perturbation, and spectral bound -/

def idx51Equiv : Fin 17 × Fin 3 ≃ Fin 51 where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun c := (⟨c.1 / 3, by omega⟩, ⟨c.1 % 3, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv c := by ext; dsimp; omega

def packVec (v : Fin 17 → E3) (c : Fin 51) : ℝ :=
  v (idx51Equiv.symm c).1 (idx51Equiv.symm c).2

theorem vecL2_packVec (v : Fin 17 → E3) : vecL2 (packVec v) = l2Norm v := by
  have hsq : ∑ c : Fin 51, packVec v c ^ 2 = l2NormSq v := by
    rw [← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sq_E3_eq, Fin.sum_univ_three]
    simp [packVec]
  simp [vecL2, l2Norm, hsq]

def danzerEdgesVec (r : Fin 34) : Fin 17 × Fin 17 :=
  danzerContactPairs.get ⟨r.1, by simp [danzerContactPairs]⟩

private theorem danzerEdgesVec_map :
    (List.finRange 34).map danzerEdgesVec = danzerContactPairs := by
  decide

theorem danzerEdgesVec_equiv (f : Fin 17 × Fin 17 → ℝ) :
    (∑ r : Fin 34, f (danzerEdgesVec r)) = ∑ e ∈ danzerEdgesFinset, f e := by
  have hnd : danzerContactPairs.Nodup := by decide
  have hsum : (∑ r : Fin 34, f (danzerEdgesVec r)) =
      ((List.finRange 34).map fun r => f (danzerEdgesVec r)).sum := by
    change (Finset.univ.val.map fun r : Fin 34 => f (danzerEdgesVec r)).sum = _
    rw [Fin.univ_def]
    rfl
  rw [hsum, show (fun r : Fin 34 => f (danzerEdgesVec r)) = f ∘ danzerEdgesVec from rfl,
    ← List.map_map, danzerEdgesVec_map, danzerEdgesFinset, List.sum_toFinset _ hnd]

def A_danzer : Matrix (Fin 54) (Fin 51) ℝ := Matrix.of fun r c =>
  let i : Fin 17 := ⟨c.1 / 3, by omega⟩
  let a : Fin 3 := ⟨c.1 % 3, by omega⟩
  if hr34 : r.1 < 34 then
    let e := danzerEdgesVec ⟨r.1, hr34⟩
    (if i = e.1 then X_D e.2 a else 0) + (if i = e.2 then X_D e.1 a else 0)
  else if hr51 : r.1 < 51 then
    if i = ⟨r.1 - 34, by omega⟩ then 2 * X_D i a else 0
  else if r.1 = 51 then
    match c.1 % 3 with
    | 0 => 0
    | 1 => -(X_D i 2)
    | _ => X_D i 1
  else if r.1 = 52 then
    match c.1 % 3 with
    | 0 => X_D i 2
    | 1 => 0
    | _ => -(X_D i 0)
  else
    match c.1 % 3 with
    | 0 => -(X_D i 1)
    | 1 => X_D i 0
    | _ => 0

private def atomBase (k : Fin 15) : ℝ :=
  match k.1 with
  | 0 => 1
  | 1 => uD
  | 2 => zC uD
  | 3 => zD uD
  | 4 => zE uD
  | 5 => zF uD
  | 6 => zG uD
  | 7 => sx uD
  | 8 => sy uD
  | 9 => rxB uD * sx uD
  | 10 => ryB uD * sy uD
  | 11 => rxE uD * sx uD
  | 12 => ryE uD * sy uD
  | 13 => rxF uD * sx uD
  | _ => ryG uD * sy uD

private def atomVal (t : Fin 61) : ℝ :=
  if h0 : t.1 = 0 then 0
  else
    let k : Fin 15 := ⟨(t.1 - 1) / 4, by omega⟩
    let m : Nat := (t.1 - 1) % 4
    match m with
    | 0 => atomBase k
    | 1 => -(atomBase k)
    | 2 => 2 * atomBase k
    | _ => -(2 * atomBase k)

private def atomIntList : List Int := [
  
  0, 10000, -10000, 20000, -20000, 6281, -6281, 12562, -12562, 369, -369, 739, -739, 2453, -2453, 4905, -4905, -2768, 2768, -5536, 5536, -7544, 7544, -15088, 15088, -8326, 8326, -16652, 16652, 9993, -9993, 19986, -19986, 9695, -9695, 19389, -19389, 6053, -6053, 12106, -12106, 4890, -4890, 9780, -9780, 6388, -6388, 12775, -12775, 7179, -7179, 14358, -14358, 6564, -6564, 13128, -13128, 5539, -5539, 11078, -11078
]

private def atomInt (t : Fin 61) : Int :=
  lookupRow t.1 atomIntList

private def negAtom (t : Fin 61) : Fin 61 :=
  if h0 : t.1 = 0 then 0
  else
    let q := (t.1 - 1) / 4
    let m := (t.1 - 1) % 4
    match m with
    | 0 => ⟨4 * q + 2, by omega⟩
    | 1 => ⟨4 * q + 1, by omega⟩
    | 2 => ⟨4 * q + 4, by omega⟩
    | _ => ⟨4 * q + 3, by omega⟩

private def twoAtom (t : Fin 61) : Fin 61 :=
  if h0 : t.1 = 0 then 0
  else
    let q := (t.1 - 1) / 4
    let m := (t.1 - 1) % 4
    match m with
    | 0 => ⟨4 * q + 3, by omega⟩
    | 1 => ⟨4 * q + 4, by omega⟩
    | 2 => ⟨4 * q + 3, by omega⟩
    | _ => ⟨4 * q + 4, by omega⟩

private theorem atomVal_zero : atomVal 0 = 0 := by simp [atomVal]
private theorem atomInt_zero : atomInt 0 = 0 := by decide

private theorem atomVal_neg (t : Fin 61) : atomVal (negAtom t) = -atomVal t := by
  fin_cases t <;> simp [atomVal, negAtom]

private def is1xAtom (t : Fin 61) : Bool :=
  t.1 == 0 || ((t.1 - 1) % 4 < 2)

private theorem atomVal_two (t : Fin 61) (ht : is1xAtom t = true) :
    atomVal (twoAtom t) = 2 * atomVal t := by
  fin_cases t <;> simp [is1xAtom, atomVal, twoAtom] at ht ⊢

private def xdAtom (i : Fin 17) (a : Fin 3) : Fin 61 :=
  match i.1, a.1 with
  | 0, 2 => 1
  | 1, 0 => 37 | 1, 1 => 41 | 1, 2 => 5
  | 2, 0 => 37 | 2, 1 => 42 | 2, 2 => 5
  | 3, 0 => 38 | 3, 1 => 41 | 3, 2 => 5
  | 4, 0 => 38 | 4, 1 => 42 | 4, 2 => 5
  | 5, 0 => 29 | 5, 2 => 9
  | 6, 0 => 30 | 6, 2 => 9
  | 7, 1 => 33 | 7, 2 => 13
  | 8, 1 => 34 | 8, 2 => 13
  | 9, 0 => 45 | 9, 1 => 49 | 9, 2 => 17
  | 10, 0 => 45 | 10, 1 => 50 | 10, 2 => 17
  | 11, 0 => 46 | 11, 1 => 49 | 11, 2 => 17
  | 12, 0 => 46 | 12, 1 => 50 | 12, 2 => 17
  | 13, 0 => 53 | 13, 2 => 21
  | 14, 0 => 54 | 14, 2 => 21
  | 15, 1 => 57 | 15, 2 => 25
  | 16, 1 => 58 | 16, 2 => 25
  | _, _ => 0

private theorem xdAtom_is1x (i : Fin 17) (a : Fin 3) : is1xAtom (xdAtom i a) = true := by
  revert i a
  decide

private theorem X_D_eq_atomVal (i : Fin 17) (a : Fin 3) :
    X_D i a = atomVal (xdAtom i a) := by
  fin_cases i <;> fin_cases a <;>
    simp [X_D, mkVec, xdAtom, atomVal, atomBase, rxC, ryD]

private def aDanzerAtom (r : Fin 54) (c : Fin 51) : Fin 61 :=
  let i : Fin 17 := ⟨c.1 / 3, by omega⟩
  let a : Fin 3 := ⟨c.1 % 3, by omega⟩
  if hr34 : r.1 < 34 then
    let e := danzerEdgesVec ⟨r.1, hr34⟩
    if i == e.1 then xdAtom e.2 a
    else if i == e.2 then xdAtom e.1 a
    else 0
  else if hr51 : r.1 < 51 then
    if i == ⟨r.1 - 34, by omega⟩ then twoAtom (xdAtom i a) else 0
  else if r.1 = 51 then
    match c.1 % 3 with
    | 0 => 0
    | 1 => negAtom (xdAtom i 2)
    | _ => xdAtom i 1
  else if r.1 = 52 then
    match c.1 % 3 with
    | 0 => xdAtom i 2
    | 1 => 0
    | _ => negAtom (xdAtom i 0)
  else
    match c.1 % 3 with
    | 0 => negAtom (xdAtom i 1)
    | 1 => xdAtom i 0
    | _ => 0

private theorem A_danzer_eq_atomVal (r : Fin 54) (c : Fin 51) :
    A_danzer r c = atomVal (aDanzerAtom r c) := by
  let i : Fin 17 := ⟨c.1 / 3, by omega⟩
  let a : Fin 3 := ⟨c.1 % 3, by omega⟩
  by_cases hr34 : r.1 < 34
  · simp only [A_danzer, aDanzerAtom, Matrix.of_apply, hr34, dite_true]
    let e := danzerEdgesVec ⟨r.1, hr34⟩
    change (if i = e.1 then X_D e.2 a else 0) + (if i = e.2 then X_D e.1 a else 0) =
      atomVal (if i == e.1 then xdAtom e.2 a else if i == e.2 then xdAtom e.1 a else 0)
    have hir : e.1 ≠ e.2 := by
      apply danzerEdgesFinset_irrefl
      have hm : e ∈ danzerContactPairs := List.get_mem _ _
      simpa [danzerEdgesFinset, List.mem_toFinset] using hm
    by_cases h1 : i = e.1
    · simp [h1, hir, X_D_eq_atomVal]
    · by_cases h2 : i = e.2
      · simp [h2, hir.symm, X_D_eq_atomVal]
      · have hb1 : (i == e.1) = false := beq_false_of_ne h1
        have hb2 : (i == e.2) = false := beq_false_of_ne h2
        simp [h1, h2, hb1, hb2, atomVal_zero]
  · by_cases hr51 : r.1 < 51
    · simp only [A_danzer, aDanzerAtom, Matrix.of_apply, hr34, dite_false, hr51, dite_true]
      let i : Fin 17 := ⟨c.1 / 3, by omega⟩
      let a : Fin 3 := ⟨c.1 % 3, by omega⟩
      change (if i = ⟨r.1 - 34, by omega⟩ then 2 * X_D i a else 0) =
        atomVal (if i == ⟨r.1 - 34, by omega⟩ then twoAtom (xdAtom i a) else 0)
      by_cases hi : i = ⟨r.1 - 34, by omega⟩
      · simp [hi, X_D_eq_atomVal, atomVal_two _ (xdAtom_is1x _ _)]
      · have hbi : (i == ⟨r.1 - 34, by omega⟩) = false := beq_false_of_ne hi
        simp [hi, hbi, atomVal_zero]
    · by_cases h51 : r.1 = 51
      · rw [show r = (51 : Fin 54) from Fin.ext (by simp [h51])]
        rcases (by omega : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2) with h | h | h <;>
          simp [A_danzer, aDanzerAtom, Matrix.of_apply, h, atomVal_zero, atomVal_neg, X_D_eq_atomVal]
      · by_cases h52 : r.1 = 52
        · rw [show r = (52 : Fin 54) from Fin.ext (by simp [h52])]
          rcases (by omega : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2) with h | h | h <;>
            simp [A_danzer, aDanzerAtom, Matrix.of_apply, h, atomVal_zero, atomVal_neg, X_D_eq_atomVal]
        · have hr53 : r.1 = 53 := by omega
          rw [show r = (53 : Fin 54) from Fin.ext (by simp [hr53])]
          rcases (by omega : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2) with h | h | h <;>
            simp [A_danzer, aDanzerAtom, Matrix.of_apply, h, atomVal_zero, atomVal_neg, X_D_eq_atomVal]

-- Per-column pure-kernel decide verification that A0Int matches atomInt (aDanzerAtom)
private theorem a0_col_0 : ∀ r : Fin 54, A0Int r 0 = atomInt (aDanzerAtom r 0) := by decide
private theorem a0_col_1 : ∀ r : Fin 54, A0Int r 1 = atomInt (aDanzerAtom r 1) := by decide
private theorem a0_col_2 : ∀ r : Fin 54, A0Int r 2 = atomInt (aDanzerAtom r 2) := by decide
private theorem a0_col_3 : ∀ r : Fin 54, A0Int r 3 = atomInt (aDanzerAtom r 3) := by decide
private theorem a0_col_4 : ∀ r : Fin 54, A0Int r 4 = atomInt (aDanzerAtom r 4) := by decide
private theorem a0_col_5 : ∀ r : Fin 54, A0Int r 5 = atomInt (aDanzerAtom r 5) := by decide
private theorem a0_col_6 : ∀ r : Fin 54, A0Int r 6 = atomInt (aDanzerAtom r 6) := by decide
private theorem a0_col_7 : ∀ r : Fin 54, A0Int r 7 = atomInt (aDanzerAtom r 7) := by decide
private theorem a0_col_8 : ∀ r : Fin 54, A0Int r 8 = atomInt (aDanzerAtom r 8) := by decide
private theorem a0_col_9 : ∀ r : Fin 54, A0Int r 9 = atomInt (aDanzerAtom r 9) := by decide
private theorem a0_col_10 : ∀ r : Fin 54, A0Int r 10 = atomInt (aDanzerAtom r 10) := by decide
private theorem a0_col_11 : ∀ r : Fin 54, A0Int r 11 = atomInt (aDanzerAtom r 11) := by decide
private theorem a0_col_12 : ∀ r : Fin 54, A0Int r 12 = atomInt (aDanzerAtom r 12) := by decide
private theorem a0_col_13 : ∀ r : Fin 54, A0Int r 13 = atomInt (aDanzerAtom r 13) := by decide
private theorem a0_col_14 : ∀ r : Fin 54, A0Int r 14 = atomInt (aDanzerAtom r 14) := by decide
private theorem a0_col_15 : ∀ r : Fin 54, A0Int r 15 = atomInt (aDanzerAtom r 15) := by decide
private theorem a0_col_16 : ∀ r : Fin 54, A0Int r 16 = atomInt (aDanzerAtom r 16) := by decide
private theorem a0_col_17 : ∀ r : Fin 54, A0Int r 17 = atomInt (aDanzerAtom r 17) := by decide
private theorem a0_col_18 : ∀ r : Fin 54, A0Int r 18 = atomInt (aDanzerAtom r 18) := by decide
private theorem a0_col_19 : ∀ r : Fin 54, A0Int r 19 = atomInt (aDanzerAtom r 19) := by decide
private theorem a0_col_20 : ∀ r : Fin 54, A0Int r 20 = atomInt (aDanzerAtom r 20) := by decide
private theorem a0_col_21 : ∀ r : Fin 54, A0Int r 21 = atomInt (aDanzerAtom r 21) := by decide
private theorem a0_col_22 : ∀ r : Fin 54, A0Int r 22 = atomInt (aDanzerAtom r 22) := by decide
private theorem a0_col_23 : ∀ r : Fin 54, A0Int r 23 = atomInt (aDanzerAtom r 23) := by decide
private theorem a0_col_24 : ∀ r : Fin 54, A0Int r 24 = atomInt (aDanzerAtom r 24) := by decide
private theorem a0_col_25 : ∀ r : Fin 54, A0Int r 25 = atomInt (aDanzerAtom r 25) := by decide
private theorem a0_col_26 : ∀ r : Fin 54, A0Int r 26 = atomInt (aDanzerAtom r 26) := by decide
private theorem a0_col_27 : ∀ r : Fin 54, A0Int r 27 = atomInt (aDanzerAtom r 27) := by decide
private theorem a0_col_28 : ∀ r : Fin 54, A0Int r 28 = atomInt (aDanzerAtom r 28) := by decide
private theorem a0_col_29 : ∀ r : Fin 54, A0Int r 29 = atomInt (aDanzerAtom r 29) := by decide
private theorem a0_col_30 : ∀ r : Fin 54, A0Int r 30 = atomInt (aDanzerAtom r 30) := by decide
private theorem a0_col_31 : ∀ r : Fin 54, A0Int r 31 = atomInt (aDanzerAtom r 31) := by decide
private theorem a0_col_32 : ∀ r : Fin 54, A0Int r 32 = atomInt (aDanzerAtom r 32) := by decide
private theorem a0_col_33 : ∀ r : Fin 54, A0Int r 33 = atomInt (aDanzerAtom r 33) := by decide
private theorem a0_col_34 : ∀ r : Fin 54, A0Int r 34 = atomInt (aDanzerAtom r 34) := by decide
private theorem a0_col_35 : ∀ r : Fin 54, A0Int r 35 = atomInt (aDanzerAtom r 35) := by decide
private theorem a0_col_36 : ∀ r : Fin 54, A0Int r 36 = atomInt (aDanzerAtom r 36) := by decide
private theorem a0_col_37 : ∀ r : Fin 54, A0Int r 37 = atomInt (aDanzerAtom r 37) := by decide
private theorem a0_col_38 : ∀ r : Fin 54, A0Int r 38 = atomInt (aDanzerAtom r 38) := by decide
private theorem a0_col_39 : ∀ r : Fin 54, A0Int r 39 = atomInt (aDanzerAtom r 39) := by decide
private theorem a0_col_40 : ∀ r : Fin 54, A0Int r 40 = atomInt (aDanzerAtom r 40) := by decide
private theorem a0_col_41 : ∀ r : Fin 54, A0Int r 41 = atomInt (aDanzerAtom r 41) := by decide
private theorem a0_col_42 : ∀ r : Fin 54, A0Int r 42 = atomInt (aDanzerAtom r 42) := by decide
private theorem a0_col_43 : ∀ r : Fin 54, A0Int r 43 = atomInt (aDanzerAtom r 43) := by decide
private theorem a0_col_44 : ∀ r : Fin 54, A0Int r 44 = atomInt (aDanzerAtom r 44) := by decide
private theorem a0_col_45 : ∀ r : Fin 54, A0Int r 45 = atomInt (aDanzerAtom r 45) := by decide
private theorem a0_col_46 : ∀ r : Fin 54, A0Int r 46 = atomInt (aDanzerAtom r 46) := by decide
private theorem a0_col_47 : ∀ r : Fin 54, A0Int r 47 = atomInt (aDanzerAtom r 47) := by decide
private theorem a0_col_48 : ∀ r : Fin 54, A0Int r 48 = atomInt (aDanzerAtom r 48) := by decide
private theorem a0_col_49 : ∀ r : Fin 54, A0Int r 49 = atomInt (aDanzerAtom r 49) := by decide
private theorem a0_col_50 : ∀ r : Fin 54, A0Int r 50 = atomInt (aDanzerAtom r 50) := by decide
private theorem A0Int_eq_atomInt (r : Fin 54) (c : Fin 51) :
    A0Int r c = atomInt (aDanzerAtom r c) := by
  fin_cases c
  · exact a0_col_0 r
  · exact a0_col_1 r
  · exact a0_col_2 r
  · exact a0_col_3 r
  · exact a0_col_4 r
  · exact a0_col_5 r
  · exact a0_col_6 r
  · exact a0_col_7 r
  · exact a0_col_8 r
  · exact a0_col_9 r
  · exact a0_col_10 r
  · exact a0_col_11 r
  · exact a0_col_12 r
  · exact a0_col_13 r
  · exact a0_col_14 r
  · exact a0_col_15 r
  · exact a0_col_16 r
  · exact a0_col_17 r
  · exact a0_col_18 r
  · exact a0_col_19 r
  · exact a0_col_20 r
  · exact a0_col_21 r
  · exact a0_col_22 r
  · exact a0_col_23 r
  · exact a0_col_24 r
  · exact a0_col_25 r
  · exact a0_col_26 r
  · exact a0_col_27 r
  · exact a0_col_28 r
  · exact a0_col_29 r
  · exact a0_col_30 r
  · exact a0_col_31 r
  · exact a0_col_32 r
  · exact a0_col_33 r
  · exact a0_col_34 r
  · exact a0_col_35 r
  · exact a0_col_36 r
  · exact a0_col_37 r
  · exact a0_col_38 r
  · exact a0_col_39 r
  · exact a0_col_40 r
  · exact a0_col_41 r
  · exact a0_col_42 r
  · exact a0_col_43 r
  · exact a0_col_44 r
  · exact a0_col_45 r
  · exact a0_col_46 r
  · exact a0_col_47 r
  · exact a0_col_48 r
  · exact a0_col_49 r
  · exact a0_col_50 r

private theorem atomVal_err_base (k : Fin 15) :
    |atomBase k - (atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ) / 10000| ≤ 1 / 10000 ∧
    |2 * atomBase k - (atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ) / 10000| ≤ 1 / 10000 := by
  fin_cases k
  · constructor
    · have hi : (atomInt ⟨4 * 0 + 1, by omega⟩ : ℝ) = (10000 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 0 + 1, by omega⟩ = 10000)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [one_uD_bounds]
    · have hi : (atomInt ⟨4 * 0 + 3, by omega⟩ : ℝ) = (20000 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 0 + 3, by omega⟩ = 20000)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [one_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 1 + 1, by omega⟩ : ℝ) = (6281 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 1 + 1, by omega⟩ = 6281)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [uD_bounds]
    · have hi : (atomInt ⟨4 * 1 + 3, by omega⟩ : ℝ) = (12562 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 1 + 3, by omega⟩ = 12562)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 2 + 1, by omega⟩ : ℝ) = (369 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 2 + 1, by omega⟩ = 369)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zC_uD_bounds]
    · have hi : (atomInt ⟨4 * 2 + 3, by omega⟩ : ℝ) = (739 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 2 + 3, by omega⟩ = 739)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zC_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 3 + 1, by omega⟩ : ℝ) = (2453 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 3 + 1, by omega⟩ = 2453)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zD_uD_bounds]
    · have hi : (atomInt ⟨4 * 3 + 3, by omega⟩ : ℝ) = (4905 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 3 + 3, by omega⟩ = 4905)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zD_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 4 + 1, by omega⟩ : ℝ) = (-2768 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 4 + 1, by omega⟩ = -2768)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zE_uD_bounds]
    · have hi : (atomInt ⟨4 * 4 + 3, by omega⟩ : ℝ) = (-5536 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 4 + 3, by omega⟩ = -5536)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zE_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 5 + 1, by omega⟩ : ℝ) = (-7544 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 5 + 1, by omega⟩ = -7544)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zF_uD_bounds]
    · have hi : (atomInt ⟨4 * 5 + 3, by omega⟩ : ℝ) = (-15088 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 5 + 3, by omega⟩ = -15088)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zF_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 6 + 1, by omega⟩ : ℝ) = (-8326 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 6 + 1, by omega⟩ = -8326)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zG_uD_bounds]
    · have hi : (atomInt ⟨4 * 6 + 3, by omega⟩ : ℝ) = (-16652 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 6 + 3, by omega⟩ = -16652)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [zG_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 7 + 1, by omega⟩ : ℝ) = (9993 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 7 + 1, by omega⟩ = 9993)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [sx_uD_bounds]
    · have hi : (atomInt ⟨4 * 7 + 3, by omega⟩ : ℝ) = (19986 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 7 + 3, by omega⟩ = 19986)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [sx_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 8 + 1, by omega⟩ : ℝ) = (9695 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 8 + 1, by omega⟩ = 9695)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [sy_uD_bounds]
    · have hi : (atomInt ⟨4 * 8 + 3, by omega⟩ : ℝ) = (19389 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 8 + 3, by omega⟩ = 19389)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [sy_uD_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 9 + 1, by omega⟩ : ℝ) = (6053 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 9 + 1, by omega⟩ = 6053)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [xB_bounds]
    · have hi : (atomInt ⟨4 * 9 + 3, by omega⟩ : ℝ) = (12106 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 9 + 3, by omega⟩ = 12106)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [xB_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 10 + 1, by omega⟩ : ℝ) = (4890 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 10 + 1, by omega⟩ = 4890)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [yB_bounds]
    · have hi : (atomInt ⟨4 * 10 + 3, by omega⟩ : ℝ) = (9780 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 10 + 3, by omega⟩ = 9780)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [yB_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 11 + 1, by omega⟩ : ℝ) = (6388 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 11 + 1, by omega⟩ = 6388)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [xE_bounds]
    · have hi : (atomInt ⟨4 * 11 + 3, by omega⟩ : ℝ) = (12775 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 11 + 3, by omega⟩ = 12775)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [xE_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 12 + 1, by omega⟩ : ℝ) = (7179 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 12 + 1, by omega⟩ = 7179)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [yE_bounds]
    · have hi : (atomInt ⟨4 * 12 + 3, by omega⟩ : ℝ) = (14358 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 12 + 3, by omega⟩ = 14358)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [yE_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 13 + 1, by omega⟩ : ℝ) = (6564 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 13 + 1, by omega⟩ = 6564)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [xF_bounds]
    · have hi : (atomInt ⟨4 * 13 + 3, by omega⟩ : ℝ) = (13128 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 13 + 3, by omega⟩ = 13128)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [xF_bounds]
  · constructor
    · have hi : (atomInt ⟨4 * 14 + 1, by omega⟩ : ℝ) = (5539 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 14 + 1, by omega⟩ = 5539)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [yG_bounds]
    · have hi : (atomInt ⟨4 * 14 + 3, by omega⟩ : ℝ) = (11078 : ℝ) := by
        exact_mod_cast (by decide : atomInt ⟨4 * 14 + 3, by omega⟩ = 11078)
      rw [hi, abs_le]; simp only [atomBase]; constructor <;> linarith [yG_bounds]

private theorem atomInt_neg_symm (k : Fin 15) :
    atomInt ⟨4 * k.1 + 2, by omega⟩ = -atomInt ⟨4 * k.1 + 1, by omega⟩ ∧
    atomInt ⟨4 * k.1 + 4, by omega⟩ = -atomInt ⟨4 * k.1 + 3, by omega⟩ := by
  revert k
  decide

private theorem atomVal_err (t : Fin 61) :
    |atomVal t - (atomInt t : ℝ) / 10000| ≤ 1 / 10000 := by
  by_cases h0 : t.1 = 0
  · have ht0 : t = 0 := Fin.ext h0
    subst ht0
    simp [atomVal_zero, atomInt_zero]
  · let k : Fin 15 := ⟨(t.1 - 1) / 4, by omega⟩
    have hbase := atomVal_err_base k
    have hsym := atomInt_neg_symm k
    have hsym1 : (atomInt ⟨4 * k.1 + 2, by omega⟩ : ℝ) = -(atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ) := by
      exact_mod_cast hsym.1
    have hsym2 : (atomInt ⟨4 * k.1 + 4, by omega⟩ : ℝ) = -(atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ) := by
      exact_mod_cast hsym.2
    have hm : (t.1 - 1) % 4 = 0 ∨ (t.1 - 1) % 4 = 1 ∨ (t.1 - 1) % 4 = 2 ∨ (t.1 - 1) % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · have ht : t.1 = 4 * k.1 + 1 := by simp [k]; omega
      have h1 : t = ⟨4 * k.1 + 1, by omega⟩ := Fin.ext ht
      have hval : atomVal t = atomBase k := by simp [atomVal, h0, k, h]
      rw [hval, h1]
      exact hbase.1
    · have ht : t.1 = 4 * k.1 + 2 := by simp [k]; omega
      have h2 : t = ⟨4 * k.1 + 2, by omega⟩ := Fin.ext ht
      have hval : atomVal t = -atomBase k := by simp [atomVal, h0, k, h]
      rw [hval, h2, hsym1]
      have heq : -atomBase k - (-(atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ)) / 10000 =
          -(atomBase k - (atomInt ⟨4 * k.1 + 1, by omega⟩ : ℝ) / 10000) := by ring
      rw [heq, abs_neg]
      exact hbase.1
    · have ht : t.1 = 4 * k.1 + 3 := by simp [k]; omega
      have h3 : t = ⟨4 * k.1 + 3, by omega⟩ := Fin.ext ht
      have hval : atomVal t = 2 * atomBase k := by simp [atomVal, h0, k, h]
      rw [hval, h3]
      exact hbase.2
    · have ht : t.1 = 4 * k.1 + 4 := by simp [k]; omega
      have h4 : t = ⟨4 * k.1 + 4, by omega⟩ := Fin.ext ht
      have hval : atomVal t = -(2 * atomBase k) := by simp [atomVal, h0, k, h]
      rw [hval, h4, hsym2]
      have heq : -(2 * atomBase k) - (-(atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ)) / 10000 =
          -(2 * atomBase k - (atomInt ⟨4 * k.1 + 3, by omega⟩ : ℝ) / 10000) := by ring
      rw [heq, abs_neg]
      exact hbase.2

private theorem nz_col_0 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 0 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_1 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 1 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_2 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 2 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_3 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 3 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_4 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 4 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_5 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 5 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_6 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 6 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_7 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 7 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_8 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 8 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_9 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 9 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_10 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 10 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_11 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 11 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_12 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 12 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_13 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 13 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_14 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 14 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_15 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 15 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_16 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 16 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_17 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 17 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_18 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 18 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_19 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 19 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_20 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 20 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_21 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 21 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_22 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 22 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_23 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 23 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_24 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 24 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_25 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 25 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_26 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 26 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_27 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 27 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_28 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 28 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_29 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 29 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_30 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 30 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_31 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 31 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_32 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 32 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_33 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 33 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_34 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 34 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_35 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 35 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_36 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 36 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_37 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 37 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_38 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 38 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_39 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 39 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_40 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 40 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_41 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 41 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_42 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 42 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_43 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 43 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_44 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 44 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_45 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 45 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_46 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 46 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_47 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 47 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_48 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 48 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_49 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 49 ≠ 0).card ≤ 8 := by decide
private theorem nz_col_50 : (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r 50 ≠ 0).card ≤ 8 := by decide
private theorem aDanzerAtom_nonzero_col (c : Fin 51) :
    (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r c ≠ 0).card ≤ 8 := by
  fin_cases c
  · exact nz_col_0
  · exact nz_col_1
  · exact nz_col_2
  · exact nz_col_3
  · exact nz_col_4
  · exact nz_col_5
  · exact nz_col_6
  · exact nz_col_7
  · exact nz_col_8
  · exact nz_col_9
  · exact nz_col_10
  · exact nz_col_11
  · exact nz_col_12
  · exact nz_col_13
  · exact nz_col_14
  · exact nz_col_15
  · exact nz_col_16
  · exact nz_col_17
  · exact nz_col_18
  · exact nz_col_19
  · exact nz_col_20
  · exact nz_col_21
  · exact nz_col_22
  · exact nz_col_23
  · exact nz_col_24
  · exact nz_col_25
  · exact nz_col_26
  · exact nz_col_27
  · exact nz_col_28
  · exact nz_col_29
  · exact nz_col_30
  · exact nz_col_31
  · exact nz_col_32
  · exact nz_col_33
  · exact nz_col_34
  · exact nz_col_35
  · exact nz_col_36
  · exact nz_col_37
  · exact nz_col_38
  · exact nz_col_39
  · exact nz_col_40
  · exact nz_col_41
  · exact nz_col_42
  · exact nz_col_43
  · exact nz_col_44
  · exact nz_col_45
  · exact nz_col_46
  · exact nz_col_47
  · exact nz_col_48
  · exact nz_col_49
  · exact nz_col_50

private theorem aDanzerAtom_nonzero_card :
    (Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card ≤ 408 := by
  have hpart :
      (Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card =
        ∑ c : Fin 51, (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r c ≠ 0).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hpart]
  calc ∑ c : Fin 51, (Finset.univ.filter fun r : Fin 54 => aDanzerAtom r c ≠ 0).card
      ≤ ∑ _c : Fin 51, 8 := Finset.sum_le_sum fun c _ => aDanzerAtom_nonzero_col c
    _ = 408 := by norm_num

theorem frobSq_A_sub_A0_le : frobSq (A_danzer - A0Mat) ≤ (1 / 200 : ℝ) ^ 2 := by
  have hterm : ∀ r : Fin 54, ∀ c : Fin 51,
      (A_danzer r c - A0Mat r c) ^ 2 ≤ if aDanzerAtom r c = 0 then 0 else (1 / 10000 : ℝ) ^ 2 := by
    intro r c
    simp only [A_danzer_eq_atomVal, A0Mat, Matrix.of_apply, A0Int_eq_atomInt]
    split_ifs with h0
    · simp [h0, atomVal_zero, atomInt_zero]
    · have herr := atomVal_err (aDanzerAtom r c)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) herr 2
  have hsum : frobSq (A_danzer - A0Mat) ≤
      ∑ p : Fin 54 × Fin 51, if aDanzerAtom p.1 p.2 = 0 then (0 : ℝ) else (1 / 10000 : ℝ) ^ 2 := by
    have hf : (∑ i : Fin 54, ∑ j : Fin 51, (A_danzer - A0Mat) i j ^ 2) =
        ∑ p : Fin 54 × Fin 51, (A_danzer - A0Mat) p.1 p.2 ^ 2 :=
      (Fintype.sum_prod_type (fun p : Fin 54 × Fin 51 => (A_danzer - A0Mat) p.1 p.2 ^ 2)).symm
    rw [frobSq, hf]
    exact Finset.sum_le_sum fun p _ => hterm p.1 p.2
  have hnz : (∑ p : Fin 54 × Fin 51, if aDanzerAtom p.1 p.2 = 0 then (0 : ℝ) else (1 / 10000 : ℝ) ^ 2) =
      ((Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card : ℝ) * (1 / 10000 : ℝ) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h0 : aDanzerAtom p.1 p.2 = 0 <;> simp [h0]
  have hcard : ((Finset.univ.filter fun p : Fin 54 × Fin 51 => aDanzerAtom p.1 p.2 ≠ 0).card : ℝ) ≤ 408 := by
    exact_mod_cast aDanzerAtom_nonzero_card
  have h408 : (408 : ℝ) * (1 / 10000 : ℝ) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by norm_num
  exact hsum.trans (le_trans (le_of_eq hnz) (le_trans (mul_le_mul_of_nonneg_right hcard (by norm_num)) h408))

private theorem E3_sum_apply {α : Type*} (s : Finset α) (f : α → E3) (k : Fin 3) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem A_danzer_mulVec_packVec (v : Fin 17 → E3)
    (hv_perp : ∀ i, ⟪v i, X_D i⟫ = 0) (hv_slice : v ∈ orthSlice X_D) :
    vecL2 (A_danzer.mulVec (packVec v)) =
      Real.sqrt (∑ e ∈ danzerEdgesFinset, sphRigidityRate X_D v e ^ 2) := by
  have hrow34 : ∀ r : Fin 34,
      (A_danzer.mulVec (packVec v) ⟨r.1, by omega⟩) =
        sphRigidityRate X_D v (danzerEdgesVec r) := by
    intro r
    let e := danzerEdgesVec r
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨r.1, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, ∑ a : Fin 3,
          ((if p = e.1 then X_D e.2 a else 0) + (if p = e.2 then X_D e.1 a else 0)) * v p a := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
      have hp : (⟨(idx51Equiv (p, a)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have ha : (⟨(idx51Equiv (p, a)).1 % 3, by omega⟩ : Fin 3) = a := by
        ext; dsimp [idx51Equiv]; omega
      simp [A_danzer, r.2, hp, ha, packVec, e]
    rw [hsimp]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hsum1 : (∑ p : Fin 17, ∑ a : Fin 3, (if p = e.1 then X_D e.2 a else 0) * v p a) =
        ⟪X_D e.2, v e.1⟫ := by
      have hi : ∀ p : Fin 17, (∑ a : Fin 3, (if p = e.1 then X_D e.2 a else 0) * v p a) =
          if p = e.1 then ⟪X_D e.2, v e.1⟫ else 0 := fun p => by
        by_cases hp : p = e.1
        · subst hp; simp [inner_E3_eq, Fin.sum_univ_three]
        · simp [hp]
      simp_rw [hi]
      simp
    have hsum2 : (∑ p : Fin 17, ∑ a : Fin 3, (if p = e.2 then X_D e.1 a else 0) * v p a) =
        ⟪X_D e.1, v e.2⟫ := by
      have hj : ∀ p : Fin 17, (∑ a : Fin 3, (if p = e.2 then X_D e.1 a else 0) * v p a) =
          if p = e.2 then ⟪X_D e.1, v e.2⟫ else 0 := fun p => by
        by_cases hp : p = e.2
        · subst hp; simp [inner_E3_eq, Fin.sum_univ_three]
        · simp [hp]
      simp_rw [hj]
      simp
    rw [hsum1, hsum2, real_inner_comm (v e.1) (X_D e.2), sphRigidityRate]
    ring
  have hrow51 : ∀ i : Fin 17,
      A_danzer.mulVec (packVec v) ⟨34 + i.1, by omega⟩ = 0 := by
    intro i
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨34 + i.1, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, ∑ a : Fin 3,
          (if p = i then 2 * X_D p a else 0) * v p a := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => ?_
      have hpNat : (idx51Equiv (p, a)).1 / 3 = p.1 := by dsimp [idx51Equiv]; omega
      have ha : (⟨(idx51Equiv (p, a)).1 % 3, by omega⟩ : Fin 3) = a := by
        ext; dsimp [idx51Equiv]; omega
      have hrnot34 : ¬ (34 + i.1 < 34) := by omega
      have hr51 : 34 + i.1 < 51 := by omega
      simp [A_danzer, Matrix.of_apply, hrnot34, hr51, hpNat, ha, packVec, Fin.val_inj]
    rw [hsimp]
    have hp0 : ∀ p : Fin 17, (∑ a : Fin 3, (if p = i then 2 * X_D p a else 0) * v p a) =
        if p = i then 2 * ⟪v i, X_D i⟫ else 0 := fun p => by
      by_cases hp : p = i
      · subst hp; simp [inner_E3_eq, Fin.sum_univ_three]; ring
      · simp [hp]
    simp_rw [hp0, hv_perp i, mul_zero, ite_self, Finset.sum_const_zero]
  have hslice_eq : (∑ i : Fin 17, cross3 (X_D i) (v i)) = 0 := hv_slice
  have hk_zero : ∀ k : Fin 3, (∑ i : Fin 17, cross3 (X_D i) (v i) k) = 0 := fun k => by
    have hk := congrArg (fun x : E3 => x k) hslice_eq
    rw [E3_sum_apply] at hk
    simpa using hk
  have hrow_51 : A_danzer.mulVec (packVec v) ⟨51, by omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨51, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, cross3 (X_D p) (v p) 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      have hmod0 : (idx51Equiv (p, 0)).1 % 3 = 0 := by dsimp [idx51Equiv]; omega
      have hmod1 : (idx51Equiv (p, 1)).1 % 3 = 1 := by dsimp [idx51Equiv]; omega
      have hmod2 : (idx51Equiv (p, 2)).1 % 3 = 2 := by dsimp [idx51Equiv]; omega
      have hdiv1 : (⟨(idx51Equiv (p, 1)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hdiv2 : (⟨(idx51Equiv (p, 2)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hpa0 : (idx51Equiv.symm (idx51Equiv (p, 0))) = (p, 0) := idx51Equiv.left_inv _
      have hpa1 : (idx51Equiv.symm (idx51Equiv (p, 1))) = (p, 1) := idx51Equiv.left_inv _
      have hpa2 : (idx51Equiv.symm (idx51Equiv (p, 2))) = (p, 2) := idx51Equiv.left_inv _
      simp [A_danzer, Matrix.of_apply, packVec, hmod0, hmod1, hmod2, hdiv1, hdiv2,
        hpa0, hpa1, hpa2, cross3]
      ring
    rw [hsimp]
    exact hk_zero 0
  have hrow_52 : A_danzer.mulVec (packVec v) ⟨52, by omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨52, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, cross3 (X_D p) (v p) 1 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      have hmod0 : (idx51Equiv (p, 0)).1 % 3 = 0 := by dsimp [idx51Equiv]; omega
      have hmod1 : (idx51Equiv (p, 1)).1 % 3 = 1 := by dsimp [idx51Equiv]; omega
      have hmod2 : (idx51Equiv (p, 2)).1 % 3 = 2 := by dsimp [idx51Equiv]; omega
      have hdiv0 : (⟨(idx51Equiv (p, 0)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hdiv2 : (⟨(idx51Equiv (p, 2)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hpa0 : (idx51Equiv.symm (idx51Equiv (p, 0))) = (p, 0) := idx51Equiv.left_inv _
      have hpa1 : (idx51Equiv.symm (idx51Equiv (p, 1))) = (p, 1) := idx51Equiv.left_inv _
      have hpa2 : (idx51Equiv.symm (idx51Equiv (p, 2))) = (p, 2) := idx51Equiv.left_inv _
      simp [A_danzer, Matrix.of_apply, packVec, hmod0, hmod1, hmod2, hdiv0, hdiv2,
        hpa0, hpa1, hpa2, cross3]
      ring
    rw [hsimp]
    exact hk_zero 1
  have hrow_53 : A_danzer.mulVec (packVec v) ⟨53, by omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp idx51Equiv, Fintype.sum_prod_type]
    have hsimp : (∑ p : Fin 17, ∑ a : Fin 3,
        A_danzer ⟨53, by omega⟩ (idx51Equiv (p, a)) * packVec v (idx51Equiv (p, a))) =
        ∑ p : Fin 17, cross3 (X_D p) (v p) 2 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      have hmod0 : (idx51Equiv (p, 0)).1 % 3 = 0 := by dsimp [idx51Equiv]; omega
      have hmod1 : (idx51Equiv (p, 1)).1 % 3 = 1 := by dsimp [idx51Equiv]; omega
      have hmod2 : (idx51Equiv (p, 2)).1 % 3 = 2 := by dsimp [idx51Equiv]; omega
      have hdiv0 : (⟨(idx51Equiv (p, 0)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hdiv1 : (⟨(idx51Equiv (p, 1)).1 / 3, by omega⟩ : Fin 17) = p := by
        ext; dsimp [idx51Equiv]; omega
      have hpa0 : (idx51Equiv.symm (idx51Equiv (p, 0))) = (p, 0) := idx51Equiv.left_inv _
      have hpa1 : (idx51Equiv.symm (idx51Equiv (p, 1))) = (p, 1) := idx51Equiv.left_inv _
      have hpa2 : (idx51Equiv.symm (idx51Equiv (p, 2))) = (p, 2) := idx51Equiv.left_inv _
      simp [A_danzer, Matrix.of_apply, packVec, hmod0, hmod1, hmod2, hdiv0, hdiv1,
        hpa0, hpa1, hpa2, cross3]
      ring
    rw [hsimp]
    exact hk_zero 2
  have hsum54 : (∑ r : Fin 54, A_danzer.mulVec (packVec v) r ^ 2) =
      ∑ e ∈ danzerEdgesFinset, sphRigidityRate X_D v e ^ 2 := by
    have hsplit54 : ∀ f : Fin 54 → ℝ, (∑ r : Fin 54, f r) =
        (∑ r : Fin 34, f ⟨r.1, by omega⟩) + (∑ i : Fin 17, f ⟨34 + i.1, by omega⟩) +
          (f ⟨51, by omega⟩ + f ⟨52, by omega⟩ + f ⟨53, by omega⟩) := by
      intro f
      let e54 : (Fin 34 ⊕ Fin 17) ⊕ Fin 3 ≃ Fin 54 :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl r) => ⟨r.1, by omega⟩
            | Sum.inl (Sum.inr i) => ⟨34 + i.1, by omega⟩
            | Sum.inr k => ⟨51 + k.1, by omega⟩
          invFun := fun r =>
            if hr34 : r.1 < 34 then Sum.inl (Sum.inl ⟨r.1, hr34⟩)
            else if hr51 : r.1 < 51 then Sum.inl (Sum.inr ⟨r.1 - 34, by omega⟩)
            else Sum.inr ⟨r.1 - 51, by omega⟩
          left_inv := fun x => by
            rcases x with (r | i) | k
            · simp
            · simp [show ¬(34 + i.1 < 34) by omega, show 34 + i.1 < 51 by omega]
            · simp [show ¬(51 + k.1 < 34) by omega, show ¬(51 + k.1 < 51) by omega]
          right_inv := fun r => by
            ext
            by_cases h1 : r.1 < 34
            · simp [h1]
            · by_cases h2 : r.1 < 51
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega }
      rw [← Equiv.sum_comp e54, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]
      simp [e54]
    rw [hsplit54]
    simp only [hrow34, hrow51, hrow_51, hrow_52, hrow_53, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
    exact danzerEdgesVec_equiv (fun e => sphRigidityRate X_D v e ^ 2)
  rw [vecL2, hsum54]

theorem danzer17_spectral_lower_bound (v : Fin 17 → E3)
    (hv_perp : ∀ i, ⟪v i, X_D i⟫ = 0) (hv_slice : v ∈ orthSlice X_D) :
    cHat * l2Norm v ≤ Real.sqrt (∑ e ∈ danzerEdgesFinset, sphRigidityRate X_D v e ^ 2) := by
  have hspec := left_inverse_spectral_bound (δB := (21 / 2 : ℝ)) (δBA := (1 / 20 : ℝ))
    (δA := (1 / 200 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    frobSq_B0_le frobSq_I_sub_B0A0_le frobSq_A_sub_A0_le (by norm_num) (packVec v)
  have hc_le : cHat ≤ (1 - ((1 / 20 : ℝ) + (21 / 2 : ℝ) * (1 / 200 : ℝ))) / (21 / 2 : ℝ) := by
    norm_num [cHat]
  have h1 : cHat * l2Norm v ≤
      ((1 - ((1 / 20 : ℝ) + (21 / 2 : ℝ) * (1 / 200 : ℝ))) / (21 / 2 : ℝ)) * vecL2 (packVec v) := by
    rw [vecL2_packVec v]
    exact mul_le_mul_of_nonneg_right hc_le (l2Norm_nonneg v)
  have h2 := h1.trans hspec
  rwa [A_danzer_mulVec_packVec v hv_perp hv_slice] at h2

theorem kappaDanzer_le :
    kappaDanzer ≤ (wMinHat * cHat / Real.sqrt (danzerEdgesFinset.card : ℝ) - etaHat) / (1 - wMinHat) := by
  have hsq : Real.sqrt (danzerEdgesFinset.card : ℝ) ≤ 6 := by
    rw [danzerEdgesFinset_card, Real.sqrt_le_iff]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt (danzerEdgesFinset.card : ℝ) := by
    rw [danzerEdgesFinset_card]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hfrac : wMinHat * cHat / 6 ≤ wMinHat * cHat / Real.sqrt (danzerEdgesFinset.card : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num [wMinHat, cHat]) hsqrt_pos hsq
  have hlin : kappaDanzer ≤ (wMinHat * cHat / 6 - etaHat) / (1 - wMinHat) := by
    norm_num [kappaDanzer, wMinHat, cHat, etaHat]
  have hden : 0 < 1 - wMinHat := by norm_num [wMinHat]
  exact hlin.trans (div_le_div_of_nonneg_right (by linarith) hden.le)

end

end TammesContactGraphs.Danzer17

