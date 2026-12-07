import TammesContactGraphs.Danzer17.Identities
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Non-contact strict separation, angle lower bound, and Danzer `N = 17` attainment

Proves:
- All 102 non-contact pairs satisfy `⟪X_D i, X_D j⟫ ≤ uD - 1/16` (via the 35 `C_{2v}` orbits).
- Every distinct pair `(i ≠ j)` satisfies `⟪X_D i, X_D j⟫ ≤ uD` and `Real.arccos uD ≤ angle (X_D i) (X_D j)`.
- 14th-order alternating cosine lower bound giving `(51.09032855° : ℝ) * π / 180 < Real.arccos uD`.
- Bundled M3 completeness theorem `danzer17_m3_complete`.
-/

namespace TammesContactGraphs.Danzer17

noncomputable section

open scoped RealInnerProductSpace

/-- Explicit rational contact/non-contact separation margin required by M4 (`1 / 16 < 0.06425`). -/
def deltaNoncontact : ℝ := 1 / 16

/-! ## Elementary monotone product bounds -/

private theorem mul2_pos_le {a b A B : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ A) (hb : b ≤ B) : a * b ≤ A * B :=
  mul_le_mul ha hb hb0 (ha0.trans ha)

private theorem mul2_pos_ge {a b A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (ha : A ≤ a) (hb : B ≤ b) : A * B ≤ a * b :=
  mul_le_mul ha hb hB0 (hA0.trans ha)

private theorem mul3_pos_le {a b c A B C : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul2_pos_le ha0 hb0 ha hb) hc hc0 (mul_nonneg (ha0.trans ha) (hb0.trans hb))

private theorem mul3_pos_ge {a b c A B C : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C)
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) : A * B * C ≤ a * b * c :=
  mul_le_mul (mul2_pos_ge hA0 hB0 ha hb) hc hC0 (mul_nonneg (hA0.trans ha) (hB0.trans hb))

private theorem mul2_neg_neg_le {a b A B : ℝ} (ha0 : a ≤ 0) (hb0 : b ≤ 0)
    (ha : A ≤ a) (hb : B ≤ b) : a * b ≤ A * B := by
  have h := mul_le_mul (neg_le_neg ha) (neg_le_neg hb) (neg_nonneg.mpr hb0)
    (neg_nonneg.mpr (ha.trans ha0))
  linarith

private theorem mul2_pos_neg_le {a b A B : ℝ} (hA0 : 0 ≤ A) (hb0 : b ≤ 0)
    (ha : A ≤ a) (hb : b ≤ B) : a * b ≤ A * B :=
  (mul_le_mul_of_nonpos_right ha hb0).trans (mul_le_mul_of_nonneg_left hb hA0)

private theorem mul2_neg_pos_le {a b A B : ℝ} (ha0 : a ≤ 0) (hB0 : 0 ≤ B)
    (ha : a ≤ A) (hb : B ≤ b) : a * b ≤ A * B := by
  calc a * b = b * a := mul_comm a b
    _ ≤ B * A := mul2_pos_neg_le hB0 ha0 hb ha
    _ = A * B := mul_comm B A

/-! ## Non-contact upper bounds across all 35 `C_{2v}` orbits -/

private theorem nc_orbit_0 :
    zC uD ≤ uD - deltaNoncontact := by
  have hz : zC uD ≤ (36949 / 1000000 : ℝ) := zC_uD_bounds.2
  have hnum : (36949 / 1000000 : ℝ) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_1 :
    zD uD ≤ uD - deltaNoncontact := by
  have hz : zD uD ≤ (245253 / 1000000 : ℝ) := zD_uD_bounds.2
  have hnum : (245253 / 1000000 : ℝ) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_2 :
    zE uD ≤ uD - deltaNoncontact := by
  have hz : zE uD ≤ (-276781 / 1000000 : ℝ) := zE_uD_bounds.2
  have hnum : (-276781 / 1000000 : ℝ) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_3 :
    zF uD ≤ uD - deltaNoncontact := by
  have hz : zF uD ≤ (-754398 / 1000000 : ℝ) := zF_uD_bounds.2
  have hnum : (-754398 / 1000000 : ℝ) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_4 :
    zG uD ≤ uD - deltaNoncontact := by
  have hz : zG uD ≤ (-832576 / 1000000 : ℝ) := zG_uD_bounds.2
  have hnum : (-832576 / 1000000 : ℝ) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_5 :
    rxB uD * rxB uD * sx2 uD - ryB uD * ryB uD * sy2 uD + uD * uD ≤ uD - deltaNoncontact := by
  have hx : rxB uD * rxB uD * sx2 uD ≤ (605715 / 1000000 : ℝ) * (605715 / 1000000 : ℝ) * (998635 / 1000000 : ℝ) := mul3_pos_le (by linarith [rxB_uD_bounds.1]) (by linarith [rxB_uD_bounds.1]) (by linarith [sx2_uD_bounds.1]) rxB_uD_bounds.2 rxB_uD_bounds.2 sx2_uD_bounds.2
  have hy_pos : (504390 / 1000000 : ℝ) * (504390 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryB uD * ryB uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryB_uD_bounds.1 ryB_uD_bounds.1 sy2_uD_bounds.1
  have hz : uD * uD ≤ (6280945 / 10000000 : ℝ) * (6280945 / 10000000 : ℝ) := mul2_pos_le (by linarith [uD_bounds.1]) (by linarith [uD_bounds.1]) uD_bounds.2 uD_bounds.2
  have hnum : ((605715 / 1000000 : ℝ) * (605715 / 1000000 : ℝ) * (998635 / 1000000 : ℝ)) + (-((504390 / 1000000 : ℝ) * (504390 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((6280945 / 10000000 : ℝ) * (6280945 / 10000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_6 :
    -(rxB uD * rxB uD * sx2 uD) + ryB uD * ryB uD * sy2 uD + uD * uD ≤ uD - deltaNoncontact := by
  have hx_pos : (605713 / 1000000 : ℝ) * (605713 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxB uD * rxB uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxB_uD_bounds.1 rxB_uD_bounds.1 sx2_uD_bounds.1
  have hy : ryB uD * ryB uD * sy2 uD ≤ (504393 / 1000000 : ℝ) * (504393 / 1000000 : ℝ) * (939853 / 1000000 : ℝ) := mul3_pos_le (by linarith [ryB_uD_bounds.1]) (by linarith [ryB_uD_bounds.1]) (by linarith [sy2_uD_bounds.1]) ryB_uD_bounds.2 ryB_uD_bounds.2 sy2_uD_bounds.2
  have hz : uD * uD ≤ (6280945 / 10000000 : ℝ) * (6280945 / 10000000 : ℝ) := mul2_pos_le (by linarith [uD_bounds.1]) (by linarith [uD_bounds.1]) uD_bounds.2 uD_bounds.2
  have hnum : (-((605713 / 1000000 : ℝ) * (605713 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((504393 / 1000000 : ℝ) * (504393 / 1000000 : ℝ) * (939853 / 1000000 : ℝ)) + ((6280945 / 10000000 : ℝ) * (6280945 / 10000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_7 :
    -(rxB uD * rxB uD * sx2 uD) - ryB uD * ryB uD * sy2 uD + uD * uD ≤ uD - deltaNoncontact := by
  have hx_pos : (605713 / 1000000 : ℝ) * (605713 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxB uD * rxB uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxB_uD_bounds.1 rxB_uD_bounds.1 sx2_uD_bounds.1
  have hy_pos : (504390 / 1000000 : ℝ) * (504390 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryB uD * ryB uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryB_uD_bounds.1 ryB_uD_bounds.1 sy2_uD_bounds.1
  have hz : uD * uD ≤ (6280945 / 10000000 : ℝ) * (6280945 / 10000000 : ℝ) := mul2_pos_le (by linarith [uD_bounds.1]) (by linarith [uD_bounds.1]) uD_bounds.2 uD_bounds.2
  have hnum : (-((605713 / 1000000 : ℝ) * (605713 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + (-((504390 / 1000000 : ℝ) * (504390 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((6280945 / 10000000 : ℝ) * (6280945 / 10000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_8 :
    -(rxB uD * sx2 uD) + uD * zC uD ≤ uD - deltaNoncontact := by
  have hx_pos : (605713 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxB uD * sx2 uD := mul2_pos_ge (by norm_num) (by norm_num) rxB_uD_bounds.1 sx2_uD_bounds.1
  have hz : uD * zC uD ≤ (6280945 / 10000000 : ℝ) * (36949 / 1000000 : ℝ) := mul2_pos_le (by linarith [uD_bounds.1]) (by linarith [zC_uD_bounds.1]) uD_bounds.2 zC_uD_bounds.2
  have hnum : (-((605713 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((6280945 / 10000000 : ℝ) * (36949 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_9 :
    -(ryB uD * sy2 uD) + uD * zD uD ≤ uD - deltaNoncontact := by
  have hy_pos : (504390 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryB uD * sy2 uD := mul2_pos_ge (by norm_num) (by norm_num) ryB_uD_bounds.1 sy2_uD_bounds.1
  have hz : uD * zD uD ≤ (6280945 / 10000000 : ℝ) * (245253 / 1000000 : ℝ) := mul2_pos_le (by linarith [uD_bounds.1]) (by linarith [zD_uD_bounds.1]) uD_bounds.2 zD_uD_bounds.2
  have hnum : (-((504390 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((6280945 / 10000000 : ℝ) * (245253 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_10 :
    rxB uD * rxE uD * sx2 uD + ryB uD * ryE uD * sy2 uD + uD * zE uD ≤ uD - deltaNoncontact := by
  have hx : rxB uD * rxE uD * sx2 uD ≤ (605715 / 1000000 : ℝ) * (639195 / 1000000 : ℝ) * (998635 / 1000000 : ℝ) := mul3_pos_le (by linarith [rxB_uD_bounds.1]) (by linarith [rxE_uD_bounds.1]) (by linarith [sx2_uD_bounds.1]) rxB_uD_bounds.2 rxE_uD_bounds.2 sx2_uD_bounds.2
  have hy : ryB uD * ryE uD * sy2 uD ≤ (504393 / 1000000 : ℝ) * (740519 / 1000000 : ℝ) * (939853 / 1000000 : ℝ) := mul3_pos_le (by linarith [ryB_uD_bounds.1]) (by linarith [ryE_uD_bounds.1]) (by linarith [sy2_uD_bounds.1]) ryB_uD_bounds.2 ryE_uD_bounds.2 sy2_uD_bounds.2
  have hz : uD * zE uD ≤ (6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zE_uD_bounds.2]) uD_bounds.1 zE_uD_bounds.2
  have hnum : ((605715 / 1000000 : ℝ) * (639195 / 1000000 : ℝ) * (998635 / 1000000 : ℝ)) + ((504393 / 1000000 : ℝ) * (740519 / 1000000 : ℝ) * (939853 / 1000000 : ℝ)) + ((6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_11 :
    rxB uD * rxE uD * sx2 uD - ryB uD * ryE uD * sy2 uD + uD * zE uD ≤ uD - deltaNoncontact := by
  have hx : rxB uD * rxE uD * sx2 uD ≤ (605715 / 1000000 : ℝ) * (639195 / 1000000 : ℝ) * (998635 / 1000000 : ℝ) := mul3_pos_le (by linarith [rxB_uD_bounds.1]) (by linarith [rxE_uD_bounds.1]) (by linarith [sx2_uD_bounds.1]) rxB_uD_bounds.2 rxE_uD_bounds.2 sx2_uD_bounds.2
  have hy_pos : (504390 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryB uD * ryE uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryB_uD_bounds.1 ryE_uD_bounds.1 sy2_uD_bounds.1
  have hz : uD * zE uD ≤ (6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zE_uD_bounds.2]) uD_bounds.1 zE_uD_bounds.2
  have hnum : ((605715 / 1000000 : ℝ) * (639195 / 1000000 : ℝ) * (998635 / 1000000 : ℝ)) + (-((504390 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_12 :
    -(rxB uD * rxE uD * sx2 uD) + ryB uD * ryE uD * sy2 uD + uD * zE uD ≤ uD - deltaNoncontact := by
  have hx_pos : (605713 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxB uD * rxE uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxB_uD_bounds.1 rxE_uD_bounds.1 sx2_uD_bounds.1
  have hy : ryB uD * ryE uD * sy2 uD ≤ (504393 / 1000000 : ℝ) * (740519 / 1000000 : ℝ) * (939853 / 1000000 : ℝ) := mul3_pos_le (by linarith [ryB_uD_bounds.1]) (by linarith [ryE_uD_bounds.1]) (by linarith [sy2_uD_bounds.1]) ryB_uD_bounds.2 ryE_uD_bounds.2 sy2_uD_bounds.2
  have hz : uD * zE uD ≤ (6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zE_uD_bounds.2]) uD_bounds.1 zE_uD_bounds.2
  have hnum : (-((605713 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((504393 / 1000000 : ℝ) * (740519 / 1000000 : ℝ) * (939853 / 1000000 : ℝ)) + ((6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_13 :
    -(rxB uD * rxE uD * sx2 uD) - ryB uD * ryE uD * sy2 uD + uD * zE uD ≤ uD - deltaNoncontact := by
  have hx_pos : (605713 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxB uD * rxE uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxB_uD_bounds.1 rxE_uD_bounds.1 sx2_uD_bounds.1
  have hy_pos : (504390 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryB uD * ryE uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryB_uD_bounds.1 ryE_uD_bounds.1 sy2_uD_bounds.1
  have hz : uD * zE uD ≤ (6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zE_uD_bounds.2]) uD_bounds.1 zE_uD_bounds.2
  have hnum : (-((605713 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + (-((504390 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((6280944 / 10000000 : ℝ) * (-276781 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_14 :
    rxB uD * rxF uD * sx2 uD + uD * zF uD ≤ uD - deltaNoncontact := by
  have hx : rxB uD * rxF uD * sx2 uD ≤ (605715 / 1000000 : ℝ) * (656867 / 1000000 : ℝ) * (998635 / 1000000 : ℝ) := mul3_pos_le (by linarith [rxB_uD_bounds.1]) (by linarith [rxF_uD_bounds.1]) (by linarith [sx2_uD_bounds.1]) rxB_uD_bounds.2 rxF_uD_bounds.2 sx2_uD_bounds.2
  have hz : uD * zF uD ≤ (6280944 / 10000000 : ℝ) * (-754398 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zF_uD_bounds.2]) uD_bounds.1 zF_uD_bounds.2
  have hnum : ((605715 / 1000000 : ℝ) * (656867 / 1000000 : ℝ) * (998635 / 1000000 : ℝ)) + ((6280944 / 10000000 : ℝ) * (-754398 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_15 :
    -(rxB uD * rxF uD * sx2 uD) + uD * zF uD ≤ uD - deltaNoncontact := by
  have hx_pos : (605713 / 1000000 : ℝ) * (656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxB uD * rxF uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxB_uD_bounds.1 rxF_uD_bounds.1 sx2_uD_bounds.1
  have hz : uD * zF uD ≤ (6280944 / 10000000 : ℝ) * (-754398 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zF_uD_bounds.2]) uD_bounds.1 zF_uD_bounds.2
  have hnum : (-((605713 / 1000000 : ℝ) * (656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((6280944 / 10000000 : ℝ) * (-754398 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_16 :
    ryB uD * ryG uD * sy2 uD + uD * zG uD ≤ uD - deltaNoncontact := by
  have hy : ryB uD * ryG uD * sy2 uD ≤ (504393 / 1000000 : ℝ) * (571362 / 1000000 : ℝ) * (939853 / 1000000 : ℝ) := mul3_pos_le (by linarith [ryB_uD_bounds.1]) (by linarith [ryG_uD_bounds.1]) (by linarith [sy2_uD_bounds.1]) ryB_uD_bounds.2 ryG_uD_bounds.2 sy2_uD_bounds.2
  have hz : uD * zG uD ≤ (6280944 / 10000000 : ℝ) * (-832576 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zG_uD_bounds.2]) uD_bounds.1 zG_uD_bounds.2
  have hnum : ((504393 / 1000000 : ℝ) * (571362 / 1000000 : ℝ) * (939853 / 1000000 : ℝ)) + ((6280944 / 10000000 : ℝ) * (-832576 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_17 :
    -(ryB uD * ryG uD * sy2 uD) + uD * zG uD ≤ uD - deltaNoncontact := by
  have hy_pos : (504390 / 1000000 : ℝ) * (571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryB uD * ryG uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryB_uD_bounds.1 ryG_uD_bounds.1 sy2_uD_bounds.1
  have hz : uD * zG uD ≤ (6280944 / 10000000 : ℝ) * (-832576 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zG_uD_bounds.2]) uD_bounds.1 zG_uD_bounds.2
  have hnum : (-((504390 / 1000000 : ℝ) * (571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((6280944 / 10000000 : ℝ) * (-832576 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_18 :
    -(sx2 uD) + zC uD * zC uD ≤ uD - deltaNoncontact := by
  have hx_pos : (998634 / 1000000 : ℝ) ≤ sx2 uD := sx2_uD_bounds.1
  have hz : zC uD * zC uD ≤ (36949 / 1000000 : ℝ) * (36949 / 1000000 : ℝ) := mul2_pos_le (by linarith [zC_uD_bounds.1]) (by linarith [zC_uD_bounds.1]) zC_uD_bounds.2 zC_uD_bounds.2
  have hnum : (-(998634 / 1000000 : ℝ)) + ((36949 / 1000000 : ℝ) * (36949 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_19 :
    zC uD * zD uD ≤ uD - deltaNoncontact := by
  have hz : zC uD * zD uD ≤ (36949 / 1000000 : ℝ) * (245253 / 1000000 : ℝ) := mul2_pos_le (by linarith [zC_uD_bounds.1]) (by linarith [zD_uD_bounds.1]) zC_uD_bounds.2 zD_uD_bounds.2
  have hnum : ((36949 / 1000000 : ℝ) * (245253 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_20 :
    -(rxE uD * sx2 uD) + zC uD * zE uD ≤ uD - deltaNoncontact := by
  have hx_pos : (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxE uD * sx2 uD := mul2_pos_ge (by norm_num) (by norm_num) rxE_uD_bounds.1 sx2_uD_bounds.1
  have hz : zC uD * zE uD ≤ (36948 / 1000000 : ℝ) * (-276781 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zE_uD_bounds.2]) zC_uD_bounds.1 zE_uD_bounds.2
  have hnum : (-((639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((36948 / 1000000 : ℝ) * (-276781 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_21 :
    -(rxF uD * sx2 uD) + zC uD * zF uD ≤ uD - deltaNoncontact := by
  have hx_pos : (656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxF uD * sx2 uD := mul2_pos_ge (by norm_num) (by norm_num) rxF_uD_bounds.1 sx2_uD_bounds.1
  have hz : zC uD * zF uD ≤ (36948 / 1000000 : ℝ) * (-754398 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zF_uD_bounds.2]) zC_uD_bounds.1 zF_uD_bounds.2
  have hnum : (-((656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((36948 / 1000000 : ℝ) * (-754398 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_22 :
    zC uD * zG uD ≤ uD - deltaNoncontact := by
  have hz : zC uD * zG uD ≤ (36948 / 1000000 : ℝ) * (-832576 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zG_uD_bounds.2]) zC_uD_bounds.1 zG_uD_bounds.2
  have hnum : ((36948 / 1000000 : ℝ) * (-832576 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_23 :
    -(sy2 uD) + zD uD * zD uD ≤ uD - deltaNoncontact := by
  have hy_pos : (939850 / 1000000 : ℝ) ≤ sy2 uD := sy2_uD_bounds.1
  have hz : zD uD * zD uD ≤ (245253 / 1000000 : ℝ) * (245253 / 1000000 : ℝ) := mul2_pos_le (by linarith [zD_uD_bounds.1]) (by linarith [zD_uD_bounds.1]) zD_uD_bounds.2 zD_uD_bounds.2
  have hnum : (-(939850 / 1000000 : ℝ)) + ((245253 / 1000000 : ℝ) * (245253 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_24 :
    -(ryE uD * sy2 uD) + zD uD * zE uD ≤ uD - deltaNoncontact := by
  have hy_pos : (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryE uD * sy2 uD := mul2_pos_ge (by norm_num) (by norm_num) ryE_uD_bounds.1 sy2_uD_bounds.1
  have hz : zD uD * zE uD ≤ (245250 / 1000000 : ℝ) * (-276781 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zE_uD_bounds.2]) zD_uD_bounds.1 zE_uD_bounds.2
  have hnum : (-((740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((245250 / 1000000 : ℝ) * (-276781 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_25 :
    zD uD * zF uD ≤ uD - deltaNoncontact := by
  have hz : zD uD * zF uD ≤ (245250 / 1000000 : ℝ) * (-754398 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zF_uD_bounds.2]) zD_uD_bounds.1 zF_uD_bounds.2
  have hnum : ((245250 / 1000000 : ℝ) * (-754398 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_26 :
    ryG uD * sy2 uD + zD uD * zG uD ≤ uD - deltaNoncontact := by
  have hy : ryG uD * sy2 uD ≤ (571362 / 1000000 : ℝ) * (939853 / 1000000 : ℝ) := mul2_pos_le (by linarith [ryG_uD_bounds.1]) (by linarith [sy2_uD_bounds.1]) ryG_uD_bounds.2 sy2_uD_bounds.2
  have hz : zD uD * zG uD ≤ (245250 / 1000000 : ℝ) * (-832576 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zG_uD_bounds.2]) zD_uD_bounds.1 zG_uD_bounds.2
  have hnum : ((571362 / 1000000 : ℝ) * (939853 / 1000000 : ℝ)) + ((245250 / 1000000 : ℝ) * (-832576 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_27 :
    -(ryG uD * sy2 uD) + zD uD * zG uD ≤ uD - deltaNoncontact := by
  have hy_pos : (571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryG uD * sy2 uD := mul2_pos_ge (by norm_num) (by norm_num) ryG_uD_bounds.1 sy2_uD_bounds.1
  have hz : zD uD * zG uD ≤ (245250 / 1000000 : ℝ) * (-832576 / 1000000 : ℝ) := mul2_pos_neg_le (by norm_num) (by linarith [zG_uD_bounds.2]) zD_uD_bounds.1 zG_uD_bounds.2
  have hnum : (-((571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((245250 / 1000000 : ℝ) * (-832576 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_28 :
    rxE uD * rxE uD * sx2 uD - ryE uD * ryE uD * sy2 uD + zE uD * zE uD ≤ uD - deltaNoncontact := by
  have hx : rxE uD * rxE uD * sx2 uD ≤ (639195 / 1000000 : ℝ) * (639195 / 1000000 : ℝ) * (998635 / 1000000 : ℝ) := mul3_pos_le (by linarith [rxE_uD_bounds.1]) (by linarith [rxE_uD_bounds.1]) (by linarith [sx2_uD_bounds.1]) rxE_uD_bounds.2 rxE_uD_bounds.2 sx2_uD_bounds.2
  have hy_pos : (740514 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryE uD * ryE uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryE_uD_bounds.1 ryE_uD_bounds.1 sy2_uD_bounds.1
  have hz : zE uD * zE uD ≤ (-276782 / 1000000 : ℝ) * (-276782 / 1000000 : ℝ) := mul2_neg_neg_le (by linarith [zE_uD_bounds.2]) (by linarith [zE_uD_bounds.2]) zE_uD_bounds.1 zE_uD_bounds.1
  have hnum : ((639195 / 1000000 : ℝ) * (639195 / 1000000 : ℝ) * (998635 / 1000000 : ℝ)) + (-((740514 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((-276782 / 1000000 : ℝ) * (-276782 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_29 :
    -(rxE uD * rxE uD * sx2 uD) + ryE uD * ryE uD * sy2 uD + zE uD * zE uD ≤ uD - deltaNoncontact := by
  have hx_pos : (639193 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxE uD * rxE uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxE_uD_bounds.1 rxE_uD_bounds.1 sx2_uD_bounds.1
  have hy : ryE uD * ryE uD * sy2 uD ≤ (740519 / 1000000 : ℝ) * (740519 / 1000000 : ℝ) * (939853 / 1000000 : ℝ) := mul3_pos_le (by linarith [ryE_uD_bounds.1]) (by linarith [ryE_uD_bounds.1]) (by linarith [sy2_uD_bounds.1]) ryE_uD_bounds.2 ryE_uD_bounds.2 sy2_uD_bounds.2
  have hz : zE uD * zE uD ≤ (-276782 / 1000000 : ℝ) * (-276782 / 1000000 : ℝ) := mul2_neg_neg_le (by linarith [zE_uD_bounds.2]) (by linarith [zE_uD_bounds.2]) zE_uD_bounds.1 zE_uD_bounds.1
  have hnum : (-((639193 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((740519 / 1000000 : ℝ) * (740519 / 1000000 : ℝ) * (939853 / 1000000 : ℝ)) + ((-276782 / 1000000 : ℝ) * (-276782 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_30 :
    -(rxE uD * rxE uD * sx2 uD) - ryE uD * ryE uD * sy2 uD + zE uD * zE uD ≤ uD - deltaNoncontact := by
  have hx_pos : (639193 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxE uD * rxE uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxE_uD_bounds.1 rxE_uD_bounds.1 sx2_uD_bounds.1
  have hy_pos : (740514 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryE uD * ryE uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryE_uD_bounds.1 ryE_uD_bounds.1 sy2_uD_bounds.1
  have hz : zE uD * zE uD ≤ (-276782 / 1000000 : ℝ) * (-276782 / 1000000 : ℝ) := mul2_neg_neg_le (by linarith [zE_uD_bounds.2]) (by linarith [zE_uD_bounds.2]) zE_uD_bounds.1 zE_uD_bounds.1
  have hnum : (-((639193 / 1000000 : ℝ) * (639193 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + (-((740514 / 1000000 : ℝ) * (740514 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((-276782 / 1000000 : ℝ) * (-276782 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_31 :
    -(rxE uD * rxF uD * sx2 uD) + zE uD * zF uD ≤ uD - deltaNoncontact := by
  have hx_pos : (639193 / 1000000 : ℝ) * (656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxE uD * rxF uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxE_uD_bounds.1 rxF_uD_bounds.1 sx2_uD_bounds.1
  have hz : zE uD * zF uD ≤ (-276782 / 1000000 : ℝ) * (-754399 / 1000000 : ℝ) := mul2_neg_neg_le (by linarith [zE_uD_bounds.2]) (by linarith [zF_uD_bounds.2]) zE_uD_bounds.1 zF_uD_bounds.1
  have hnum : (-((639193 / 1000000 : ℝ) * (656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((-276782 / 1000000 : ℝ) * (-754399 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_32 :
    -(ryE uD * ryG uD * sy2 uD) + zE uD * zG uD ≤ uD - deltaNoncontact := by
  have hy_pos : (740514 / 1000000 : ℝ) * (571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryE uD * ryG uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryE_uD_bounds.1 ryG_uD_bounds.1 sy2_uD_bounds.1
  have hz : zE uD * zG uD ≤ (-276782 / 1000000 : ℝ) * (-832577 / 1000000 : ℝ) := mul2_neg_neg_le (by linarith [zE_uD_bounds.2]) (by linarith [zG_uD_bounds.2]) zE_uD_bounds.1 zG_uD_bounds.1
  have hnum : (-((740514 / 1000000 : ℝ) * (571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((-276782 / 1000000 : ℝ) * (-832577 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_33 :
    -(rxF uD * rxF uD * sx2 uD) + zF uD * zF uD ≤ uD - deltaNoncontact := by
  have hx_pos : (656864 / 1000000 : ℝ) * (656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ) ≤ rxF uD * rxF uD * sx2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) rxF_uD_bounds.1 rxF_uD_bounds.1 sx2_uD_bounds.1
  have hz : zF uD * zF uD ≤ (-754399 / 1000000 : ℝ) * (-754399 / 1000000 : ℝ) := mul2_neg_neg_le (by linarith [zF_uD_bounds.2]) (by linarith [zF_uD_bounds.2]) zF_uD_bounds.1 zF_uD_bounds.1
  have hnum : (-((656864 / 1000000 : ℝ) * (656864 / 1000000 : ℝ) * (998634 / 1000000 : ℝ))) + ((-754399 / 1000000 : ℝ) * (-754399 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

private theorem nc_orbit_34 :
    -(ryG uD * ryG uD * sy2 uD) + zG uD * zG uD ≤ uD - deltaNoncontact := by
  have hy_pos : (571358 / 1000000 : ℝ) * (571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ) ≤ ryG uD * ryG uD * sy2 uD := mul3_pos_ge (by norm_num) (by norm_num) (by norm_num) ryG_uD_bounds.1 ryG_uD_bounds.1 sy2_uD_bounds.1
  have hz : zG uD * zG uD ≤ (-832577 / 1000000 : ℝ) * (-832577 / 1000000 : ℝ) := mul2_neg_neg_le (by linarith [zG_uD_bounds.2]) (by linarith [zG_uD_bounds.2]) zG_uD_bounds.1 zG_uD_bounds.1
  have hnum : (-((571358 / 1000000 : ℝ) * (571358 / 1000000 : ℝ) * (939850 / 1000000 : ℝ))) + ((-832577 / 1000000 : ℝ) * (-832577 / 1000000 : ℝ)) ≤ (6280944 / 10000000 : ℝ) - deltaNoncontact := by norm_num [deltaNoncontact]
  have hu := uD_bounds.1
  linarith

/-- Canonical list of all 102 unordered non-contact pairs `(i < j)`. -/
def danzerNoncontactPairs : List (Fin 17 × Fin 17) :=
  [ (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12),
    (0, 13), (0, 14), (0, 15), (0, 16), (1, 2), (1, 3), (1, 4), (1, 6),
    (1, 8), (1, 9), (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15),
    (1, 16), (2, 3), (2, 4), (2, 6), (2, 7), (2, 9), (2, 10), (2, 11),
    (2, 12), (2, 13), (2, 14), (2, 15), (2, 16), (3, 4), (3, 5), (3, 8),
    (3, 9), (3, 10), (3, 11), (3, 12), (3, 13), (3, 14), (3, 15), (3, 16),
    (4, 5), (4, 7), (4, 9), (4, 10), (4, 11), (4, 12), (4, 13), (4, 14),
    (4, 15), (4, 16), (5, 6), (5, 7), (5, 8), (5, 11), (5, 12), (5, 14),
    (5, 15), (5, 16), (6, 7), (6, 8), (6, 9), (6, 10), (6, 13), (6, 15),
    (6, 16), (7, 8), (7, 10), (7, 12), (7, 13), (7, 14), (7, 15), (7, 16),
    (8, 9), (8, 11), (8, 13), (8, 14), (8, 15), (8, 16), (9, 10), (9, 11),
    (9, 12), (9, 14), (9, 16), (10, 11), (10, 12), (10, 14), (10, 15), (11, 12),
    (11, 13), (11, 16), (12, 13), (12, 15), (13, 14), (15, 16) ]

theorem danzerNoncontactEdge_card :
    (Finset.univ.filter fun p : Fin 17 × Fin 17 => p.1 < p.2 ∧ danzerContactEdge p.1 p.2 = false).card = 102 := by
  decide

private theorem mem_danzerNoncontactPairs_of_lt {i j : Fin 17} (hij : i < j)
    (hnc : danzerContactEdge i j = false) : (i, j) ∈ danzerNoncontactPairs := by
  decide +revert

private theorem inner_mem_danzerNoncontactPairs :
    ∀ p ∈ danzerNoncontactPairs, ⟪X_D p.1, X_D p.2⟫ ≤ uD - deltaNoncontact := by
  rintro p hp
  simp only [danzerNoncontactPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [X_D_0, X_D_5, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_0; ring
  · rw [X_D_0, X_D_6, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_0; ring
  · rw [X_D_0, X_D_7, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_1; ring
  · rw [X_D_0, X_D_8, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_1; ring
  · rw [X_D_0, X_D_9, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_2; ring
  · rw [X_D_0, X_D_10, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_2; ring
  · rw [X_D_0, X_D_11, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_2; ring
  · rw [X_D_0, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_2; ring
  · rw [X_D_0, X_D_13, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_3; ring
  · rw [X_D_0, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_3; ring
  · rw [X_D_0, X_D_15, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_4; ring
  · rw [X_D_0, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_4; ring
  · rw [X_D_1, X_D_2, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_5; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_1, X_D_3, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_6; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_1, X_D_4, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_7; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_1, X_D_6, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_8; rw [← sx_sq_uD]; ring
  · rw [X_D_1, X_D_8, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_9; rw [← sy_sq_uD]; ring
  · rw [X_D_1, X_D_9, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_10; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_1, X_D_10, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_11; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_1, X_D_11, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_12; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_1, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_13; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_1, X_D_13, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_14; rw [← sx_sq_uD]; ring
  · rw [X_D_1, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_15; rw [← sx_sq_uD]; ring
  · rw [X_D_1, X_D_15, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_16; rw [← sy_sq_uD]; ring
  · rw [X_D_1, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_17; rw [← sy_sq_uD]; ring
  · rw [X_D_2, X_D_3, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_7; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_2, X_D_4, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_6; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_2, X_D_6, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_8; rw [← sx_sq_uD]; ring
  · rw [X_D_2, X_D_7, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_9; rw [← sy_sq_uD]; ring
  · rw [X_D_2, X_D_9, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_11; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_2, X_D_10, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_10; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_2, X_D_11, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_13; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_2, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_12; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_2, X_D_13, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_14; rw [← sx_sq_uD]; ring
  · rw [X_D_2, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_15; rw [← sx_sq_uD]; ring
  · rw [X_D_2, X_D_15, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_17; rw [← sy_sq_uD]; ring
  · rw [X_D_2, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_16; rw [← sy_sq_uD]; ring
  · rw [X_D_3, X_D_4, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_5; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_3, X_D_5, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_8; rw [← sx_sq_uD]; ring
  · rw [X_D_3, X_D_8, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_9; rw [← sy_sq_uD]; ring
  · rw [X_D_3, X_D_9, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_12; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_3, X_D_10, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_13; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_3, X_D_11, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_10; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_3, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_11; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_3, X_D_13, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_15; rw [← sx_sq_uD]; ring
  · rw [X_D_3, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_14; rw [← sx_sq_uD]; ring
  · rw [X_D_3, X_D_15, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_16; rw [← sy_sq_uD]; ring
  · rw [X_D_3, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_17; rw [← sy_sq_uD]; ring
  · rw [X_D_4, X_D_5, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_8; rw [← sx_sq_uD]; ring
  · rw [X_D_4, X_D_7, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_9; rw [← sy_sq_uD]; ring
  · rw [X_D_4, X_D_9, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_13; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_4, X_D_10, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_12; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_4, X_D_11, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_11; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_4, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_10; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_4, X_D_13, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_15; rw [← sx_sq_uD]; ring
  · rw [X_D_4, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_14; rw [← sx_sq_uD]; ring
  · rw [X_D_4, X_D_15, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_17; rw [← sy_sq_uD]; ring
  · rw [X_D_4, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_16; rw [← sy_sq_uD]; ring
  · rw [X_D_5, X_D_6, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_18; rw [← sx_sq_uD]; ring
  · rw [X_D_5, X_D_7, inner_mkVec]; simp only [rxC, ryD]; refine le_trans (le_of_eq ?_) nc_orbit_19; ring
  · rw [X_D_5, X_D_8, inner_mkVec]; simp only [rxC, ryD]; refine le_trans (le_of_eq ?_) nc_orbit_19; ring
  · rw [X_D_5, X_D_11, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_20; rw [← sx_sq_uD]; ring
  · rw [X_D_5, X_D_12, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_20; rw [← sx_sq_uD]; ring
  · rw [X_D_5, X_D_14, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_21; rw [← sx_sq_uD]; ring
  · rw [X_D_5, X_D_15, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_22; ring
  · rw [X_D_5, X_D_16, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_22; ring
  · rw [X_D_6, X_D_7, inner_mkVec]; simp only [rxC, ryD]; refine le_trans (le_of_eq ?_) nc_orbit_19; ring
  · rw [X_D_6, X_D_8, inner_mkVec]; simp only [rxC, ryD]; refine le_trans (le_of_eq ?_) nc_orbit_19; ring
  · rw [X_D_6, X_D_9, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_20; rw [← sx_sq_uD]; ring
  · rw [X_D_6, X_D_10, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_20; rw [← sx_sq_uD]; ring
  · rw [X_D_6, X_D_13, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_21; rw [← sx_sq_uD]; ring
  · rw [X_D_6, X_D_15, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_22; ring
  · rw [X_D_6, X_D_16, inner_mkVec]; simp only [rxC]; refine le_trans (le_of_eq ?_) nc_orbit_22; ring
  · rw [X_D_7, X_D_8, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_23; rw [← sy_sq_uD]; ring
  · rw [X_D_7, X_D_10, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_24; rw [← sy_sq_uD]; ring
  · rw [X_D_7, X_D_12, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_24; rw [← sy_sq_uD]; ring
  · rw [X_D_7, X_D_13, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_25; ring
  · rw [X_D_7, X_D_14, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_25; ring
  · rw [X_D_7, X_D_15, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_26; rw [← sy_sq_uD]; ring
  · rw [X_D_7, X_D_16, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_27; rw [← sy_sq_uD]; ring
  · rw [X_D_8, X_D_9, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_24; rw [← sy_sq_uD]; ring
  · rw [X_D_8, X_D_11, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_24; rw [← sy_sq_uD]; ring
  · rw [X_D_8, X_D_13, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_25; ring
  · rw [X_D_8, X_D_14, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_25; ring
  · rw [X_D_8, X_D_15, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_27; rw [← sy_sq_uD]; ring
  · rw [X_D_8, X_D_16, inner_mkVec]; simp only [ryD]; refine le_trans (le_of_eq ?_) nc_orbit_26; rw [← sy_sq_uD]; ring
  · rw [X_D_9, X_D_10, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_28; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_9, X_D_11, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_29; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_9, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_30; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_9, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_31; rw [← sx_sq_uD]; ring
  · rw [X_D_9, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_32; rw [← sy_sq_uD]; ring
  · rw [X_D_10, X_D_11, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_30; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_10, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_29; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_10, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_31; rw [← sx_sq_uD]; ring
  · rw [X_D_10, X_D_15, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_32; rw [← sy_sq_uD]; ring
  · rw [X_D_11, X_D_12, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_28; rw [← sx_sq_uD, ← sy_sq_uD]; ring
  · rw [X_D_11, X_D_13, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_31; rw [← sx_sq_uD]; ring
  · rw [X_D_11, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_32; rw [← sy_sq_uD]; ring
  · rw [X_D_12, X_D_13, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_31; rw [← sx_sq_uD]; ring
  · rw [X_D_12, X_D_15, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_32; rw [← sy_sq_uD]; ring
  · rw [X_D_13, X_D_14, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_33; rw [← sx_sq_uD]; ring
  · rw [X_D_15, X_D_16, inner_mkVec]; refine le_trans (le_of_eq ?_) nc_orbit_34; rw [← sy_sq_uD]; ring

/-- Strict non-contact separation `⟪X_D i, X_D j⟫ ≤ uD - 1/16` outside the 34 contact edges. -/
theorem X_D_noncontact_le {i j : Fin 17} (hne : i ≠ j) (hnc : danzerContactEdge i j = false) :
    ⟪X_D i, X_D j⟫ ≤ uD - deltaNoncontact := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact inner_mem_danzerNoncontactPairs (i, j) (mem_danzerNoncontactPairs_of_lt hij hnc)
  · rw [real_inner_comm]
    rw [danzerContactEdge_symm] at hnc
    exact inner_mem_danzerNoncontactPairs (j, i) (mem_danzerNoncontactPairs_of_lt hji hnc)

/-- All `17 * 16 / 2 = 136` distinct pairs satisfy `⟪X_D i, X_D j⟫ ≤ uD`. -/
theorem X_D_inner_le {i j : Fin 17} (hne : i ≠ j) : ⟪X_D i, X_D j⟫ ≤ uD := by
  cases h : danzerContactEdge i j
  · have hnc := X_D_noncontact_le hne h
    have hd : (0 : ℝ) ≤ deltaNoncontact := by norm_num [deltaNoncontact]
    linarith
  · exact (X_D_contact_eq h).le

/-- All distinct pairs have spherical separation at least `Real.arccos uD`. -/
theorem X_D_angle_ge_arccos {i j : Fin 17} (hne : i ≠ j) :
    Real.arccos uD ≤ InnerProductGeometry.angle (X_D i) (X_D j) := by
  rw [InnerProductGeometry.angle, X_D_norm i, X_D_norm j, mul_one, div_one]
  exact Real.arccos_le_arccos (X_D_inner_le hne)

/-! ## 14th-order alternating cosine lower bound and `51.09032855°` check -/

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : 0 ≤ f 0)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x _ => (hf x).continuousAt.continuousWithinAt
    · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf x).deriv]
      exact hf' x (interior_subset hx)
  intro x hx
  exact hf0.trans (hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx)

private theorem taylor_sin_1 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.sin x := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => t - Real.sin t)
    (f' := fun t => 1 - Real.cos t)
  · intro t; exact (hasDerivAt_id' t).fun_sub (Real.hasDerivAt_sin t)
  · simp
  · intro t _; linarith [Real.cos_le_one t]
  · exact hx

private theorem taylor_cos_2 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => t - Real.sin t)
  · intro t
    exact ((Real.hasDerivAt_cos t).fun_sub ((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_sin_1 ht
  · exact hx

private theorem taylor_sin_3 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x ^ 3 / 6) := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
  · intro t
    exact ((Real.hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_sub
      ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_cos_2 ht
  · exact hx

private theorem taylor_cos_4 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
  · intro t
    exact ((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_sin_3 ht
  · exact hx

private theorem taylor_sin_5 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
  · intro t
    exact ((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 5 t).div_const 120)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_cos_4 ht
  · exact hx

private theorem taylor_cos_6 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
  · intro t
    exact ((Real.hasDerivAt_cos t).fun_sub ((((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_pow 2 t).div_const 2)).fun_add ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
      ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_sin_5 ht
  · exact hx

private theorem taylor_sin_7 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
  · intro t
    exact ((Real.hasDerivAt_sin t).fun_sub ((((hasDerivAt_id' t).fun_sub
      ((hasDerivAt_pow 3 t).div_const 6)).fun_add ((hasDerivAt_pow 5 t).div_const 120)).fun_sub
      ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_cos_6 ht
  · exact hx

private theorem taylor_cos_8 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
  · intro t
    exact ((((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720)).fun_add
      ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv
      (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_sin_7 ht
  · exact hx

private theorem taylor_sin_9 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880) - Real.sin x := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - Real.cos t)
  · intro t
    exact ((((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 5 t).div_const 120)).fun_sub ((hasDerivAt_pow 7 t).div_const 5040)).fun_add
      ((hasDerivAt_pow 9 t).div_const 362880)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv
      (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_cos_8 ht
  · exact hx

private theorem taylor_cos_10 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
    (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - Real.sin t)
  · intro t
    exact ((Real.hasDerivAt_cos t).fun_sub ((((((hasDerivAt_const t (1 : ℝ)).fun_sub
      ((hasDerivAt_pow 2 t).div_const 2)).fun_add ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
      ((hasDerivAt_pow 6 t).div_const 720)).fun_add ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub
      ((hasDerivAt_pow 10 t).div_const 3628800))).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_sin_9 ht
  · exact hx

private theorem taylor_sin_11 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800) := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
  · intro t
    exact ((Real.hasDerivAt_sin t).fun_sub ((((((hasDerivAt_id' t).fun_sub
      ((hasDerivAt_pow 3 t).div_const 6)).fun_add ((hasDerivAt_pow 5 t).div_const 120)).fun_sub
      ((hasDerivAt_pow 7 t).div_const 5040)).fun_add ((hasDerivAt_pow 9 t).div_const 362880)).fun_sub
      ((hasDerivAt_pow 11 t).div_const 39916800))).congr_deriv (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_cos_10 ht
  · exact hx

private theorem taylor_cos_12 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600) - Real.cos x := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
      t ^ 12 / 479001600 - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800))
  · intro t
    exact ((((((((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
      ((hasDerivAt_pow 4 t).div_const 24)).fun_sub ((hasDerivAt_pow 6 t).div_const 720)).fun_add
      ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub ((hasDerivAt_pow 10 t).div_const 3628800)).fun_add
      ((hasDerivAt_pow 12 t).div_const 479001600)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv
      (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_sin_11 ht
  · exact hx

private theorem taylor_sin_13 {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 +
      x ^ 13 / 6227020800) - Real.sin x := by
  apply nonneg_of_deriv_nonneg
    (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
      t ^ 13 / 6227020800 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 +
      t ^ 12 / 479001600 - Real.cos t)
  · intro t
    exact ((((((((hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 3 t).div_const 6)).fun_add
      ((hasDerivAt_pow 5 t).div_const 120)).fun_sub ((hasDerivAt_pow 7 t).div_const 5040)).fun_add
      ((hasDerivAt_pow 9 t).div_const 362880)).fun_sub ((hasDerivAt_pow 11 t).div_const 39916800)).fun_add
      ((hasDerivAt_pow 13 t).div_const 6227020800)).fun_sub (Real.hasDerivAt_sin t)).congr_deriv
      (by norm_num; ring)
  · simp
  · intro t ht; exact taylor_cos_12 ht
  · exact hx

theorem cos_ge_taylor14 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 - x ^ 14 / 87178291200 ≤ Real.cos x := by
  have h :
      0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
        x ^ 12 / 479001600 - x ^ 14 / 87178291200) := by
    apply nonneg_of_deriv_nonneg
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200))
      (f' := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 +
        t ^ 13 / 6227020800 - Real.sin t)
    · intro t
      exact ((Real.hasDerivAt_cos t).fun_sub ((((((((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)).fun_add ((hasDerivAt_pow 4 t).div_const 24)).fun_sub
        ((hasDerivAt_pow 6 t).div_const 720)).fun_add ((hasDerivAt_pow 8 t).div_const 40320)).fun_sub
        ((hasDerivAt_pow 10 t).div_const 3628800)).fun_add ((hasDerivAt_pow 12 t).div_const 479001600)).fun_sub
        ((hasDerivAt_pow 14 t).div_const 87178291200))).congr_deriv (by norm_num; ring)
    · simp
    · intro t ht; exact taylor_sin_13 ht
    · exact hx
  linarith

/-- Numeric consistency check matching the Leaps in Bounds `51.09032855°` threshold. -/
theorem arccos_uD_gt_51_09032855_deg :
    (5109032855 / 100000000 : ℝ) * Real.pi / 180 < Real.arccos uD := by
  let θ : ℝ := (5109032855 / 100000000 : ℝ) * Real.pi / 180
  let θhi : ℝ := (5109032855 / 100000000 : ℝ) * (314159265358979323847 / 100000000000000000000 : ℝ) / 180
  have hθ0 : 0 ≤ θ := by positivity
  have hpi_hi : Real.pi < (314159265358979323847 / 100000000000000000000 : ℝ) := by
    linarith [Real.pi_lt_d20]
  have hθ_lt : θ < θhi := by
    dsimp [θ, θhi]
    nlinarith
  have hθhi_le_pi : θhi ≤ Real.pi := by
    have hpi_gt : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
    have hnum : θhi ≤ (3141592 / 1000000 : ℝ) := by dsimp only [θhi]; norm_num
    exact hnum.trans hpi_gt.le
  have hcos_lt : Real.cos θhi < Real.cos θ :=
    Real.strictAntiOn_cos ⟨hθ0, hθ_lt.le.trans hθhi_le_pi⟩ ⟨hθ0.trans hθ_lt.le, hθhi_le_pi⟩ hθ_lt
  have hcos_lb :
      1 - θhi ^ 2 / 2 + θhi ^ 4 / 24 - θhi ^ 6 / 720 + θhi ^ 8 / 40320 - θhi ^ 10 / 3628800 +
        θhi ^ 12 / 479001600 - θhi ^ 14 / 87178291200 ≤ Real.cos θhi :=
    cos_ge_taylor14 (by dsimp only [θhi]; positivity)
  have hu_lt_t14 :
      uD < 1 - θhi ^ 2 / 2 + θhi ^ 4 / 24 - θhi ^ 6 / 720 + θhi ^ 8 / 40320 - θhi ^ 10 / 3628800 +
        θhi ^ 12 / 479001600 - θhi ^ 14 / 87178291200 := by
    have hnum :
        JD_hi < 1 - θhi ^ 2 / 2 + θhi ^ 4 / 24 - θhi ^ 6 / 720 + θhi ^ 8 / 40320 - θhi ^ 10 / 3628800 +
          θhi ^ 12 / 479001600 - θhi ^ 14 / 87178291200 := by
      dsimp only [θhi]
      norm_num [JD_hi]
    exact uD_mem_JD.2.trans_lt hnum
  have hu_lt_cos : uD < Real.cos θ := hu_lt_t14.trans_le (hcos_lb.trans hcos_lt.le)
  have h_arc := Real.arccos_lt_arccos (by linarith [uD_bounds.1]) hu_lt_cos (Real.cos_le_one θ)
  rwa [Real.arccos_cos hθ0 (hθ_lt.le.trans hθhi_le_pi)] at h_arc

/-! ## Headline attainment and bundled M3 completeness theorem -/

/-- `n`-point spherical separation at least `theta` radians on `S² ⊆ E3`. -/
def Achievable (n : ℕ) (theta : ℝ) : Prop :=
  ∃ x : Fin n → E3, (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → theta ≤ InnerProductGeometry.angle (x i) (x j)

/-- Degree-based separation predicate matching `LeapsInBounds.Tammes.IsSeparated`. -/
def IsSeparatedDeg {n : ℕ} (a : ℝ) (x : Fin n → E3) : Prop :=
  (∀ i, ‖x i‖ = 1) ∧ ∀ i j, i ≠ j → a * Real.pi / 180 ≤ InnerProductGeometry.angle (x i) (x j)

theorem danzer17_achievable : Achievable 17 (Real.arccos uD) :=
  ⟨X_D, X_D_norm, fun _ _ hne => X_D_angle_ge_arccos hne⟩

theorem danzer17_isSeparated_deg : IsSeparatedDeg (5109032855 / 100000000 : ℝ) X_D :=
  ⟨X_D_norm, fun _ _ hne => arccos_uD_gt_51_09032855_deg.le.trans (X_D_angle_ge_arccos hne)⟩

/-- Full kernel-verified M3 specification for Danzer's `N = 17` configuration. -/
theorem danzer17_m3_complete :
    (∃! u : ℝ, (157 / 250 : ℝ) ≤ u ∧ u ≤ (629 / 1000 : ℝ) ∧ P17 u = 0) ∧
      ((157 / 250 : ℝ) ≤ uD ∧ uD ≤ (629 / 1000 : ℝ) ∧ P17 uD = 0) ∧
      (∀ i : Fin 17, ‖X_D i‖ = 1) ∧
      (∀ i j : Fin 17, i ≠ j → ⟪X_D i, X_D j⟫ ≤ uD) ∧
      (∀ i j : Fin 17, danzerContactEdge i j = true → ⟪X_D i, X_D j⟫ = uD) ∧
      (∀ i j : Fin 17, i ≠ j → danzerContactEdge i j = false → ⟪X_D i, X_D j⟫ ≤ uD - deltaNoncontact) ∧
      ((Finset.univ.filter fun p : Fin 17 × Fin 17 => p.1 < p.2 ∧ danzerContactEdge p.1 p.2 = true).card = 34) ∧
      ((Finset.univ.filter fun p : Fin 17 × Fin 17 => p.1 < p.2 ∧ danzerContactEdge p.1 p.2 = false).card = 102) ∧
      Achievable 17 (Real.arccos uD) ∧
      IsSeparatedDeg (5109032855 / 100000000 : ℝ) X_D :=
  ⟨existsUnique_root_P17_in_ID,
    ⟨uD_mem_ID.1, uD_mem_ID.2, P17_uD⟩,
    X_D_norm,
    fun _ _ hne => X_D_inner_le hne,
    fun _ _ h => X_D_contact_eq h,
    fun _ _ hne hnc => X_D_noncontact_le hne hnc,
    danzerContactEdge_card,
    danzerNoncontactEdge_card,
    danzer17_achievable,
    danzer17_isSeparated_deg⟩

end

end TammesContactGraphs.Danzer17
