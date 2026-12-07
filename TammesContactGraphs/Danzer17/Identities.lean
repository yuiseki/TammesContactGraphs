import TammesContactGraphs.Danzer17.Coords
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Algebraic identities, unit norms, and the 34 contact edges of Danzer's `N = 17` configuration

Proves from `P17_uD` (via degree `≤ 18` polynomial reduction steps):
- all 6 orbit equations (`eq1_normB` .. `eq6_normG`),
- unit norm `‖X_D i‖ = 1` for every `i : Fin 17`, and
- exact contact inner product `⟪X_D i, X_D j⟫ = uD` for all 34 pairs in `danzerContactEdge`.
-/

namespace TammesContactGraphs.Danzer17

noncomputable section

open scoped RealInnerProductSpace

theorem inner_mkVec (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪mkVec x₁ y₁ z₁, mkVec x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  unfold mkVec
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem norm_eq_one_of_inner_eq_one {v : E3} (h : ⟪v, v⟫ = 1) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

theorem sx_sq_uD : sx uD ^ 2 = sx2 uD :=
  Real.sq_sqrt radicand_sx_uD_pos.le

theorem sy_sq_uD : sy uD ^ 2 = sy2 uD :=
  Real.sq_sqrt radicand_sy_uD_pos.le

/-! ## Degree-reduced polynomial identities modulo `P_17(u_D) = 0` -/

private def r_u2zC (u : ℝ) : ℝ := (283/2) * u ^ 9 + (-3317) * u ^ 8 + (2314) * u ^ 7 + (3508) * u ^ 6 + (-14375/4) * u ^ 5 + (-1177) * u ^ 4 + (14001/8) * u ^ 3 + (2905/8) * u ^ 2 + (-2391/8) * u + (-649/8)

private def r_zDn (u : ℝ) : ℝ := (-610) * u ^ 9 + (14292) * u ^ 8 + (-9800) * u ^ 7 + (-15276) * u ^ 6 + (15373) * u ^ 5 + (5264) * u ^ 4 + (-15119/2) * u ^ 3 + (-3259/2) * u ^ 2 + (2597/2) * u + (715/2)

private def r_zDd (u : ℝ) : ℝ := (893) * u ^ 9 + (-20926) * u ^ 8 + (14428) * u ^ 7 + (22292) * u ^ 6 + (-45121/2) * u ^ 5 + (-7618) * u ^ 4 + (44239/4) * u ^ 3 + (9431/4) * u ^ 2 + (-7585/4) * u + (-2079/4)

private def r_zC2 (u : ℝ) : ℝ := (-91/2) * u ^ 9 + (1025) * u ^ 8 + (248) * u ^ 7 + (-2212) * u ^ 6 + (2175/4) * u ^ 5 + (1695) * u ^ 4 + (-5849/8) * u ^ 3 + (-4569/8) * u ^ 2 + (1363/8) * u + (677/8)

private def r_zCzE (u : ℝ) : ℝ := (-493) * u ^ 9 + (11558) * u ^ 8 + (-8090) * u ^ 7 + (-12236) * u ^ 6 + (25253/2) * u ^ 5 + (4042) * u ^ 4 + (-24643/4) * u ^ 3 + (-4807/4) * u ^ 2 + (4183/4) * u + (1085/4)

private def r_zE2 (u : ℝ) : ℝ := (615/2) * u ^ 9 + (-7185) * u ^ 8 + (4472) * u ^ 7 + (8244) * u ^ 6 + (-30123/4) * u ^ 5 + (-3257) * u ^ 4 + (31549/8) * u ^ 3 + (8061/8) * u ^ 2 + (-5575/8) * u + (-1625/8)

private def r_zG2 (u : ℝ) : ℝ := (-168) * u ^ 9 + (4010) * u ^ 8 + (-4492) * u ^ 7 + (-1494) * u ^ 6 + (3776) * u ^ 5 + (-31) * u ^ 4 + (-1446) * u ^ 3 + (-155/2) * u ^ 2 + (467/2) * u + (49)

private def r_zEzG (u : ℝ) : ℝ := (12) * u ^ 9 + (-287) * u ^ 8 + (335) * u ^ 7 + (79) * u ^ 6 + (-251) * u ^ 5 + (1/2) * u ^ 4 + (203/2) * u ^ 3 + (25/4) * u ^ 2 + (-17) * u + (-13/4)

private def r_uzDd (u : ℝ) : ℝ := (-387) * u ^ 9 + (9070) * u ^ 8 + (-6284) * u ^ 7 + (-9612) * u ^ 6 + (19591/2) * u ^ 5 + (3246) * u ^ 4 + (-19145/4) * u ^ 3 + (-4013/4) * u ^ 2 + (3279/4) * u + (893/4)

private def r_zDnzE (u : ℝ) : ℝ := (139) * u ^ 9 + (-3270) * u ^ 8 + (2548) * u ^ 7 + (3188) * u ^ 6 + (-7487/2) * u ^ 5 + (-798) * u ^ 4 + (6817/4) * u ^ 3 + (845/4) * u ^ 2 + (-1103/4) * u + (-237/4)

private def r_Anorm (u : ℝ) : ℝ := (2349/2) * u ^ 9 + (-27559) * u ^ 8 + (19848) * u ^ 7 + (28340) * u ^ 6 + (-120809/4) * u ^ 5 + (-8833) * u ^ 4 + (115103/8) * u ^ 3 + (21535/8) * u ^ 2 + (-19413/8) * u + (-5051/8)

private def r_omzD2 (u : ℝ) : ℝ := (1018) * u ^ 9 + (-23884) * u ^ 8 + (17136) * u ^ 7 + (24640) * u ^ 6 + (-26105) * u ^ 5 + (-7724) * u ^ 4 + (24895/2) * u ^ 3 + (4679/2) * u ^ 2 + (-4197/2) * u + (-1091/2)

private def r_S1 (u : ℝ) : ℝ := (-758) * u ^ 9 + (17703) * u ^ 8 + (-10827) * u ^ 7 + (-20499) * u ^ 6 + (18416) * u ^ 5 + (16659/2) * u ^ 4 + (-9763) * u ^ 3 + (-10475/4) * u ^ 2 + (3481/2) * u + (2087/4)

private def r_T1 (u : ℝ) : ℝ := (1194) * u ^ 9 + (-27824) * u ^ 8 + (15724) * u ^ 7 + (30516) * u ^ 6 + (-27573) * u ^ 5 + (-11198) * u ^ 4 + (30107/2) * u ^ 3 + (7173/2) * u ^ 2 + (-5529/2) * u + (-1589/2)

private def r_S2 (u : ℝ) : ℝ := (208) * u ^ 9 + (-4880) * u ^ 8 + (3504) * u ^ 7 + (4960) * u ^ 6 + (-5304) * u ^ 5 + (-1480) * u ^ 4 + (2500) * u ^ 3 + (448) * u ^ 2 + (-420) * u + (-108)

private def r_T2 (u : ℝ) : ℝ := (-314) * u ^ 9 + (7340) * u ^ 8 + (-4624) * u ^ 7 + (-8960) * u ^ 6 + (7721) * u ^ 5 + (3948) * u ^ 4 + (-8031/2) * u ^ 3 + (-2407/2) * u ^ 2 + (1397/2) * u + (435/2)

private def r_S3 (u : ℝ) : ℝ := (582) * u ^ 9 + (-13599) * u ^ 8 + (8467) * u ^ 7 + (15575) * u ^ 6 + (-14260) * u ^ 5 + (-12395/2) * u ^ 4 + (7491) * u ^ 3 + (7803/4) * u ^ 2 + (-2661/2) * u + (-1579/4)

private def r_T3 (u : ℝ) : ℝ := (-880) * u ^ 9 + (20484) * u ^ 8 + (-11100) * u ^ 7 + (-21556) * u ^ 6 + (19852) * u ^ 5 + (7250) * u ^ 4 + (-11038) * u ^ 3 + (-2383) * u ^ 2 + (2066) * u + (577)

private def r_U1 (u : ℝ) : ℝ := (-1480) * u ^ 9 + (35290) * u ^ 8 + (-38684) * u ^ 7 + (-14730) * u ^ 6 + (33964) * u ^ 5 + (169) * u ^ 4 + (-13134) * u ^ 3 + (-1463/2) * u ^ 2 + (4215/2) * u + (437)

private def r_V1 (u : ℝ) : ℝ := (1928) * u ^ 9 + (-45928) * u ^ 8 + (49280) * u ^ 7 + (20840) * u ^ 6 + (-44564) * u ^ 5 + (-1020) * u ^ 4 + (17486) * u ^ 3 + (1136) * u ^ 2 + (-2816) * u + (-594)

private def r_V2 (u : ℝ) : ℝ := (-1928) * u ^ 9 + (45928) * u ^ 8 + (-49280) * u ^ 7 + (-20840) * u ^ 6 + (44564) * u ^ 5 + (1020) * u ^ 4 + (-17486) * u ^ 3 + (-1136) * u ^ 2 + (2816) * u + (594)

private theorem h_u2zC : uD ^ 2 * zC uD = r_u2zC uD := by
  have hP := P17_uD
  unfold P17 zC r_u2zC at *
  linear_combination ((1503/8) * uD + (-649/8)) * hP

private theorem h_zC2 : zC uD ^ 2 = r_zC2 uD := by
  have hP := P17_uD
  unfold P17 zC r_zC2 at *
  linear_combination ((2259009/16) * uD ^ 8 + (-53908101/16) * uD ^ 7 + (59696515/16) * uD ^ 6 + (30586163/16) * uD ^ 5 + (-140108487/32) * uD ^ 4 + (21771749/32) * uD ^ 3 + (92573973/64) * uD ^ 2 + (-490417/2) * uD + (-12363873/64)) * hP

private theorem h_zCzE : zC uD * zE uD = r_zCzE uD := by
  have hP := P17_uD
  unfold P17 zC zE r_zCzE at *
  linear_combination ((1477449/16) * uD ^ 8 + (-35209973/16) * uD ^ 7 + (37889763/16) * uD ^ 6 + (21857267/16) * uD ^ 5 + (-92229295/32) * uD ^ 4 + (11532901/32) * uD ^ 3 + (64290893/64) * uD ^ 2 + (-1268939/8) * uD + (-8553569/64)) * hP

private theorem h_zE2 : zE uD ^ 2 = r_zE2 uD := by
  have hP := P17_uD
  unfold P17 zE r_zE2 at *
  linear_combination ((966289/16) * uD ^ 8 + (-22997285/16) * uD ^ 7 + (24027587/16) * uD ^ 6 + (15482547/16) * uD ^ 5 + (-60605911/32) * uD ^ 4 + (5707557/32) * uD ^ 3 + (44447301/64) * uD ^ 2 + (-403673/4) * uD + (-5951969/64)) * hP

private theorem h_zG2 : zG uD ^ 2 = r_zG2 uD := by
  have hP := P17_uD
  unfold P17 zG r_zG2 at *
  linear_combination ((555025/4) * uD ^ 8 + (-13251315/4) * uD ^ 7 + (3705379) * uD ^ 6 + (3656403/2) * uD ^ 5 + (-34464743/8) * uD ^ 4 + (5651531/8) * uD ^ 3 + (22650943/16) * uD ^ 2 + (-515861/2) * uD + (-183135)) * hP

private theorem h_zEzG : zE uD * zG uD = r_zEzG uD := by
  have hP := P17_uD
  unfold P17 zE zG r_zEzG at *
  linear_combination ((732335/8) * uD ^ 8 + (-4364237/2) * uD ^ 7 + (18882761/8) * uD ^ 6 + (5352225/4) * uD ^ 5 + (-45755677/16) * uD ^ 4 + (2960719/8) * uD ^ 3 + (31813975/32) * uD ^ 2 + (-5216889/32) * uD + (-521531/4)) * hP

private theorem h_uzDd : uD * r_zDd uD = r_uzDd uD := by
  have hP := P17_uD
  unfold P17 r_zDd r_uzDd at *
  linear_combination ((893/4)) * hP

private theorem h_zDnzE : r_zDn uD * zE uD = r_zDnzE uD := by
  have hP := P17_uD
  unfold P17 zE r_zDn r_zDnzE at *
  linear_combination ((-299815/4) * uD ^ 8 + (7144383/4) * uD ^ 7 + (-7672353/4) * uD ^ 6 + (-4456219/4) * uD ^ 5 + (18710285/8) * uD ^ 4 + (-2302851/8) * uD ^ 3 + (-13081895/16) * uD ^ 2 + (513795/4) * uD + (1741507/16)) * hP

private theorem h_Anorm : (1 + zC uD) * (1 + zC uD - 2 * uD ^ 2) = r_Anorm uD := by
  have hP := P17_uD
  unfold P17 zC r_Anorm at *
  linear_combination ((2259009/16) * uD ^ 8 + (-53908101/16) * uD ^ 7 + (59696515/16) * uD ^ 6 + (30586163/16) * uD ^ 5 + (-140108487/32) * uD ^ 4 + (21771749/32) * uD ^ 3 + (92573973/64) * uD ^ 2 + (-982337/4) * uD + (-12353489/64)) * hP

private theorem h_omzD2 : 4 * uD ^ 2 * r_Anorm uD = r_omzD2 uD := by
  have hP := P17_uD
  unfold P17 r_Anorm r_omzD2 at *
  linear_combination ((2349/2) * uD + (-1091/2)) * hP

private theorem h_S1 : (uD - r_zCzE uD) ^ 2 = r_S1 uD := by
  have hP := P17_uD
  unfold P17 r_zCzE r_S1 at *
  linear_combination ((243049/4) * uD ^ 8 + (-5806061/4) * uD ^ 7 + (6566407/4) * uD ^ 6 + (3142415/4) * uD ^ 5 + (-15307479/8) * uD ^ 4 + (2806581/8) * uD ^ 3 + (9764677/16) * uD ^ 2 + (-253415/2) * uD + (-1168877/16)) * hP

private theorem h_T1 : r_S1 uD * r_omzD2 uD = r_T1 uD := by
  have hP := P17_uD
  unfold P17 r_S1 r_omzD2 r_T1 at *
  linear_combination ((-192911) * uD ^ 8 + (9188957/2) * uD ^ 7 + (-4876885) * uD ^ 6 + (-5921361/2) * uD ^ 5 + (12092095/2) * uD ^ 4 + (-2731803/4) * uD ^ 3 + (-8641265/4) * uD ^ 2 + (2709199/8) * uD + (2270561/8)) * hP

private theorem h_S2 : (r_uzDd uD - r_zDnzE uD) ^ 2 = r_S2 uD := by
  have hP := P17_uD
  unfold P17 r_uzDd r_zDnzE r_S2 at *
  linear_combination ((69169) * uD ^ 8 + (-1654533) * uD ^ 7 + (1922443) * uD ^ 6 + (802939) * uD ^ 5 + (-4309511/2) * uD ^ 4 + (919477/2) * uD ^ 3 + (2582117/4) * uD ^ 2 + (-139892) * uD + (-319657/4)) * hP

private theorem h_T2 : r_S2 uD * (1 - r_zC2 uD) = r_T2 uD := by
  have hP := P17_uD
  unfold P17 r_S2 r_zC2 r_T2 at *
  linear_combination ((2366) * uD ^ 8 + (-54392) * uD ^ 7 + (12250) * uD ^ 6 + (108494) * uD ^ 5 + (-78783) * uD ^ 4 + (-49778) * uD ^ 3 + (122567/2) * uD ^ 2 + (119/2) * uD + (-8814)) * hP

private theorem h_S3 : (r_zE2 uD - 1) * (1 - r_zC2 uD) = r_S3 uD := by
  have hP := P17_uD
  unfold P17 r_zC2 r_zE2 r_S3 at *
  linear_combination ((55965/16) * uD ^ 8 + (-1281225/16) * uD ^ 7 + (163399/16) * uD ^ 6 + (2668135/16) * uD ^ 5 + (-3303019/32) * uD ^ 4 + (-2985415/32) * uD ^ 3 + (5856033/64) * uD ^ 2 + (41615/4) * uD + (-1117741/64)) * hP

private theorem h_T3 : r_S3 uD * r_omzD2 uD = r_T3 uD := by
  have hP := P17_uD
  unfold P17 r_omzD2 r_S3 r_T3 at *
  linear_combination ((148119) * uD ^ 8 + (-7058661/2) * uD ^ 7 + (3784453) * uD ^ 6 + (4425957/2) * uD ^ 5 + (-9289791/2) * uD ^ 4 + (2303651/4) * uD ^ 3 + (6534201/4) * uD ^ 2 + (-2108399/8) * uD + (-1718073/8)) * hP

private theorem h_U1 : (uD - r_zEzG uD) ^ 2 = r_U1 uD := by
  have hP := P17_uD
  unfold P17 r_zEzG r_U1 at *
  linear_combination ((36) * uD ^ 8 + (-894) * uD ^ 7 + (7297/4) * uD ^ 6 + (-5715/4) * uD ^ 5 + (537) * uD ^ 4 + (-919/2) * uD ^ 3 + (5505/8) * uD ^ 2 + (-4545/8) * uD + (6823/16)) * hP

private theorem h_V1 : r_U1 uD * r_omzD2 uD = r_V1 uD := by
  have hP := P17_uD
  unfold P17 r_omzD2 r_U1 r_V1 at *
  linear_combination ((-376660) * uD ^ 8 + (9155205) * uD ^ 7 + (-14072313) * uD ^ 6 + (2757630) * uD ^ 5 + (7350900) * uD ^ 4 + (-6723475/2) * uD ^ 3 + (-3543249/2) * uD ^ 2 + (2548531/4) * uD + (475579/2)) * hP

private theorem h_V2 : (r_zG2 uD - 1) * r_S2 uD = r_V2 uD := by
  have hP := P17_uD
  unfold P17 r_S2 r_zG2 r_V2 at *
  linear_combination ((-8736) * uD ^ 8 + (212552) * uD ^ 7 + (-331840) * uD ^ 6 + (78912) * uD ^ 5 + (156888) * uD ^ 4 + (-76772) * uD ^ 3 + (-37208) * uD ^ 2 + (13526) * uD + (5778)) * hP

private theorem eq2_cleared : (uD - zC uD * zF uD) ^ 2 + (zF uD ^ 2 - 1) * (1 - zC uD ^ 2) = 0 := by
  have hP := P17_uD
  unfold P17 zC zF at *
  linear_combination ((4444371/8) * uD ^ 9 + (-50250207/4) * uD ^ 8 + (-3777919/2) * uD ^ 7 + (51261485/2) * uD ^ 6 + (-118818399/16) * uD ^ 5 + (-37886543/2) * uD ^ 4 + (280256665/32) * uD ^ 3 + (203519829/32) * uD ^ 2 + (-63044507/32) * uD + (-31099353/32)) * hP

private theorem eq4_cleared : (uD - zC uD * zE uD) * (uD - zC uD * zF uD) + (zE uD * zF uD - uD) * (1 - zC uD ^ 2) = 0 := by
  have hP := P17_uD
  unfold P17 zC zE zF at *
  linear_combination ((5225931/16) * uD ^ 9 + (-63803351/8) * uD ^ 8 + (51775491/4) * uD ^ 7 + (-629355/4) * uD ^ 6 + (-413205591/32) * uD ^ 5 + (28974055/4) * uD ^ 4 + (173905969/64) * uD ^ 3 + (-165900691/64) * uD ^ 2 + (-8733363/64) * uD + (17202783/64)) * hP

private theorem eq5_FG : zF uD * zG uD = uD := by
  have hP := P17_uD
  unfold P17 zF zG at *
  linear_combination ((-2202965/8) * uD ^ 8 + (6569404) * uD ^ 7 + (-57834551/8) * uD ^ 6 + (-15265151/4) * uD ^ 5 + (137143375/16) * uD ^ 4 + (-10138107/8) * uD ^ 3 + (-92375685/32) * uD ^ 2 + (15874575/32) * uD + (755313/2)) * hP

private theorem h_zDNum : zDNum uD = r_zDn uD := by
  unfold zDNum
  have h1 : 3 * uD ^ 2 - 1 + (uD ^ 2 - 1) * zC uD = (3 * uD ^ 2 - 1) + uD ^ 2 * zC uD - zC uD := by ring
  rw [h1, h_u2zC]
  unfold r_u2zC zC r_zDn
  ring

private theorem h_zDDen : zDDen uD = r_zDd uD := by
  unfold zDDen
  have h1 : 1 - uD ^ 2 + (1 + uD ^ 2) * zC uD = (1 - uD ^ 2) + zC uD + uD ^ 2 * zC uD := by ring
  rw [h1, h_u2zC]
  unfold r_u2zC zC r_zDd
  ring

private theorem h_omzD2_diff : zDDen uD ^ 2 - zDNum uD ^ 2 = r_omzD2 uD := by
  have halg : zDDen uD ^ 2 - zDNum uD ^ 2 =
      4 * uD ^ 2 * ((1 + zC uD) * (1 + zC uD - 2 * uD ^ 2)) := by
    unfold zDDen zDNum
    ring
  rw [halg, h_Anorm, h_omzD2]

private theorem eq3_cleared :
    (uD - zC uD * zE uD) ^ 2 * (zDDen uD ^ 2 - zDNum uD ^ 2) +
      (uD * zDDen uD - zDNum uD * zE uD) ^ 2 * (1 - zC uD ^ 2) +
      (zE uD ^ 2 - 1) * (1 - zC uD ^ 2) * (zDDen uD ^ 2 - zDNum uD ^ 2) = 0 := by
  have hc1 : (uD - zC uD * zE uD) ^ 2 = r_S1 uD := by
    rw [h_zCzE, h_S1]
  have hc2 : (uD * zDDen uD - zDNum uD * zE uD) ^ 2 = r_S2 uD := by
    rw [h_zDDen, h_zDNum, h_uzDd, h_zDnzE, h_S2]
  have hc3 : (zE uD ^ 2 - 1) * (1 - zC uD ^ 2) = r_S3 uD := by
    rw [h_zE2, h_zC2, h_S3]
  have hzC2 : 1 - zC uD ^ 2 = 1 - r_zC2 uD := by rw [h_zC2]
  rw [hc1, hc2, hc3, h_omzD2_diff, h_T1, hzC2, h_T2, h_T3]
  unfold r_T1 r_T2 r_T3
  ring

private theorem eq6_cleared :
    (uD - zE uD * zG uD) ^ 2 * (zDDen uD ^ 2 - zDNum uD ^ 2) +
      (zG uD ^ 2 - 1) * (uD * zDDen uD - zDNum uD * zE uD) ^ 2 = 0 := by
  have hu1 : (uD - zE uD * zG uD) ^ 2 = r_U1 uD := by
    rw [h_zEzG, h_U1]
  have hc2 : (uD * zDDen uD - zDNum uD * zE uD) ^ 2 = r_S2 uD := by
    rw [h_zDDen, h_zDNum, h_uzDd, h_zDnzE, h_S2]
  rw [hu1, h_omzD2_diff, h_V1, hc2, h_zG2, h_V2]
  unfold r_V1 r_V2
  ring

/-! ## Orbit unit-norm and contact-edge inner-product identities -/

theorem eq1_normB :
    uD ^ 2 * (1 - zC uD) * (1 + zD uD) + uD ^ 2 * (1 - zD uD) * (1 + zC uD) +
      (uD ^ 2 - 1) * (1 + zC uD) * (1 + zD uD) = 0 := by
  rw [zD]
  have hd : zDDen uD ≠ 0 := zDDen_uD_pos.ne'
  field_simp
  unfold zDNum zDDen
  ring

theorem eq2_normF :
    (uD - zC uD * zF uD) ^ 2 + (zF uD ^ 2 - 1) * sx2 uD = 0 := by
  unfold sx2
  exact eq2_cleared

theorem eq3_normE :
    (uD - zC uD * zE uD) ^ 2 * sy2 uD + (uD - zD uD * zE uD) ^ 2 * sx2 uD +
      (zE uD ^ 2 - 1) * sx2 uD * sy2 uD = 0 := by
  rw [sy2, sx2, zD, div_pow]
  have hd : zDDen uD ≠ 0 := zDDen_uD_pos.ne'
  field_simp
  linear_combination eq3_cleared

theorem eq4_EF_zero :
    (uD - zC uD * zE uD) * (uD - zC uD * zF uD) + (zE uD * zF uD - uD) * sx2 uD = 0 := by
  unfold sx2
  exact eq4_cleared

theorem eq6_normG :
    (uD - zE uD * zG uD) ^ 2 * sy2 uD + (zG uD ^ 2 - 1) * (uD - zD uD * zE uD) ^ 2 = 0 := by
  rw [sy2, zD, div_pow]
  have hd : zDDen uD ≠ 0 := zDDen_uD_pos.ne'
  field_simp
  linear_combination eq6_cleared

private theorem inner_orbit_B :
    (rxB uD * sx uD) * (rxB uD * sx uD) + (ryB uD * sy uD) * (ryB uD * sy uD) + uD * uD = 1 := by
  have hx_term : rxB uD ^ 2 * sx2 uD = uD ^ 2 * (1 - zC uD) / (1 + zC uD) := by
    rw [rxB, sx2, div_pow]
    have hc : 1 + zC uD ≠ 0 := one_add_zC_uD_pos.ne'
    field_simp
    ring
  have hy_term : ryB uD ^ 2 * sy2 uD = uD ^ 2 * (1 - zD uD) / (1 + zD uD) := by
    rw [ryB, sy2, div_pow]
    have hd : 1 + zD uD ≠ 0 := one_add_zD_uD_pos.ne'
    field_simp
    ring
  have h1 : rxB uD ^ 2 * sx2 uD + ryB uD ^ 2 * sy2 uD + uD ^ 2 = 1 := by
    rw [hx_term, hy_term]
    have hc : 1 + zC uD ≠ 0 := one_add_zC_uD_pos.ne'
    have hd : 1 + zD uD ≠ 0 := one_add_zD_uD_pos.ne'
    field_simp
    linear_combination eq1_normB
  calc (rxB uD * sx uD) * (rxB uD * sx uD) + (ryB uD * sy uD) * (ryB uD * sy uD) + uD * uD
      = rxB uD ^ 2 * sx uD ^ 2 + ryB uD ^ 2 * sy uD ^ 2 + uD ^ 2 := by ring
    _ = rxB uD ^ 2 * sx2 uD + ryB uD ^ 2 * sy2 uD + uD ^ 2 := by rw [sx_sq_uD, sy_sq_uD]
    _ = 1 := h1

private theorem inner_orbit_C :
    (rxC uD * sx uD) * (rxC uD * sx uD) + 0 * 0 + zC uD * zC uD = 1 := by
  calc (rxC uD * sx uD) * (rxC uD * sx uD) + 0 * 0 + zC uD * zC uD
      = sx uD ^ 2 + zC uD ^ 2 := by unfold rxC; ring
    _ = (1 - zC uD ^ 2) + zC uD ^ 2 := by rw [sx_sq_uD, sx2]
    _ = 1 := by ring

private theorem inner_orbit_D :
    0 * 0 + (ryD uD * sy uD) * (ryD uD * sy uD) + zD uD * zD uD = 1 := by
  calc 0 * 0 + (ryD uD * sy uD) * (ryD uD * sy uD) + zD uD * zD uD
      = sy uD ^ 2 + zD uD ^ 2 := by unfold ryD; ring
    _ = (1 - zD uD ^ 2) + zD uD ^ 2 := by rw [sy_sq_uD, sy2]
    _ = 1 := by ring

private theorem inner_orbit_E :
    (rxE uD * sx uD) * (rxE uD * sx uD) + (ryE uD * sy uD) * (ryE uD * sy uD) + zE uD * zE uD = 1 := by
  have h1 : rxE uD ^ 2 * sx2 uD + ryE uD ^ 2 * sy2 uD + zE uD ^ 2 = 1 := by
    rw [rxE, ryE, div_pow, div_pow]
    have hx : sx2 uD ≠ 0 := radicand_sx_uD_pos.ne'
    have hy : sy2 uD ≠ 0 := radicand_sy_uD_pos.ne'
    field_simp
    linear_combination eq3_normE
  calc (rxE uD * sx uD) * (rxE uD * sx uD) + (ryE uD * sy uD) * (ryE uD * sy uD) + zE uD * zE uD
      = rxE uD ^ 2 * sx uD ^ 2 + ryE uD ^ 2 * sy uD ^ 2 + zE uD ^ 2 := by ring
    _ = rxE uD ^ 2 * sx2 uD + ryE uD ^ 2 * sy2 uD + zE uD ^ 2 := by rw [sx_sq_uD, sy_sq_uD]
    _ = 1 := h1

private theorem inner_orbit_F :
    (rxF uD * sx uD) * (rxF uD * sx uD) + 0 * 0 + zF uD * zF uD = 1 := by
  have h1 : rxF uD ^ 2 * sx2 uD + zF uD ^ 2 = 1 := by
    rw [rxF, div_pow]
    have hx : sx2 uD ≠ 0 := radicand_sx_uD_pos.ne'
    field_simp
    linear_combination eq2_normF
  calc (rxF uD * sx uD) * (rxF uD * sx uD) + 0 * 0 + zF uD * zF uD
      = rxF uD ^ 2 * sx uD ^ 2 + zF uD ^ 2 := by ring
    _ = rxF uD ^ 2 * sx2 uD + zF uD ^ 2 := by rw [sx_sq_uD]
    _ = 1 := h1

private theorem inner_orbit_G :
    0 * 0 + (ryG uD * sy uD) * (ryG uD * sy uD) + zG uD * zG uD = 1 := by
  have h1 : ryG uD ^ 2 * sy2 uD + zG uD ^ 2 = 1 := by
    have hne : uD - zD uD * zE uD ≠ 0 := uD_sub_zD_zE_pos.ne'
    have hne2 : (uD - zD uD * zE uD) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [ryG, div_pow, div_mul_eq_mul_div, div_add' _ _ _ hne2, div_eq_one_iff_eq hne2]
    linear_combination eq6_normG
  calc 0 * 0 + (ryG uD * sy uD) * (ryG uD * sy uD) + zG uD * zG uD
      = ryG uD ^ 2 * sy uD ^ 2 + zG uD ^ 2 := by ring
    _ = ryG uD ^ 2 * sy2 uD + zG uD ^ 2 := by rw [sy_sq_uD]
    _ = 1 := h1

/-- Unit norm `‖X_D i‖ = 1` for all `i : Fin 17`. -/
theorem X_D_norm (i : Fin 17) : ‖X_D i‖ = 1 := by
  apply norm_eq_one_of_inner_eq_one
  fin_cases i
  · erw [X_D_0, inner_mkVec]; ring
  · erw [X_D_1, inner_mkVec]; exact inner_orbit_B
  · erw [X_D_2, inner_mkVec]; linear_combination inner_orbit_B
  · erw [X_D_3, inner_mkVec]; linear_combination inner_orbit_B
  · erw [X_D_4, inner_mkVec]; linear_combination inner_orbit_B
  · erw [X_D_5, inner_mkVec]; exact inner_orbit_C
  · erw [X_D_6, inner_mkVec]; linear_combination inner_orbit_C
  · erw [X_D_7, inner_mkVec]; exact inner_orbit_D
  · erw [X_D_8, inner_mkVec]; linear_combination inner_orbit_D
  · erw [X_D_9, inner_mkVec]; exact inner_orbit_E
  · erw [X_D_10, inner_mkVec]; linear_combination inner_orbit_E
  · erw [X_D_11, inner_mkVec]; linear_combination inner_orbit_E
  · erw [X_D_12, inner_mkVec]; linear_combination inner_orbit_E
  · erw [X_D_13, inner_mkVec]; exact inner_orbit_F
  · erw [X_D_14, inner_mkVec]; linear_combination inner_orbit_F
  · erw [X_D_15, inner_mkVec]; exact inner_orbit_G
  · erw [X_D_16, inner_mkVec]; linear_combination inner_orbit_G

private theorem contact_AB :
    0 * (rxB uD * sx uD) + 0 * (ryB uD * sy uD) + 1 * uD = uD := by ring

private theorem contact_BC :
    (rxB uD * sx uD) * (rxC uD * sx uD) + (ryB uD * sy uD) * 0 + uD * zC uD = uD := by
  have h : rxB uD * rxC uD * sx2 uD + uD * zC uD = uD := by
    rw [rxB, rxC, sx2]
    have hc : 1 + zC uD ≠ 0 := one_add_zC_uD_pos.ne'
    field_simp
    ring
  calc (rxB uD * sx uD) * (rxC uD * sx uD) + (ryB uD * sy uD) * 0 + uD * zC uD
      = rxB uD * rxC uD * sx uD ^ 2 + uD * zC uD := by ring
    _ = rxB uD * rxC uD * sx2 uD + uD * zC uD := by rw [sx_sq_uD]
    _ = uD := h

private theorem contact_BD :
    (rxB uD * sx uD) * 0 + (ryB uD * sy uD) * (ryD uD * sy uD) + uD * zD uD = uD := by
  have h : ryB uD * ryD uD * sy2 uD + uD * zD uD = uD := by
    rw [ryB, ryD, sy2]
    have hd : 1 + zD uD ≠ 0 := one_add_zD_uD_pos.ne'
    field_simp
    ring
  calc (rxB uD * sx uD) * 0 + (ryB uD * sy uD) * (ryD uD * sy uD) + uD * zD uD
      = ryB uD * ryD uD * sy uD ^ 2 + uD * zD uD := by ring
    _ = ryB uD * ryD uD * sy2 uD + uD * zD uD := by rw [sy_sq_uD]
    _ = uD := h

private theorem contact_CE :
    (rxC uD * sx uD) * (rxE uD * sx uD) + 0 * (ryE uD * sy uD) + zC uD * zE uD = uD := by
  have h : rxC uD * rxE uD * sx2 uD + zC uD * zE uD = uD := by
    rw [rxC, rxE]
    have hx : sx2 uD ≠ 0 := radicand_sx_uD_pos.ne'
    field_simp
    ring
  calc (rxC uD * sx uD) * (rxE uD * sx uD) + 0 * (ryE uD * sy uD) + zC uD * zE uD
      = rxC uD * rxE uD * sx uD ^ 2 + zC uD * zE uD := by ring
    _ = rxC uD * rxE uD * sx2 uD + zC uD * zE uD := by rw [sx_sq_uD]
    _ = uD := h

private theorem contact_DE :
    0 * (rxE uD * sx uD) + (ryD uD * sy uD) * (ryE uD * sy uD) + zD uD * zE uD = uD := by
  have h : ryD uD * ryE uD * sy2 uD + zD uD * zE uD = uD := by
    rw [ryD, ryE]
    have hy : sy2 uD ≠ 0 := radicand_sy_uD_pos.ne'
    field_simp
    ring
  calc 0 * (rxE uD * sx uD) + (ryD uD * sy uD) * (ryE uD * sy uD) + zD uD * zE uD
      = ryD uD * ryE uD * sy uD ^ 2 + zD uD * zE uD := by ring
    _ = ryD uD * ryE uD * sy2 uD + zD uD * zE uD := by rw [sy_sq_uD]
    _ = uD := h

private theorem contact_CF :
    (rxC uD * sx uD) * (rxF uD * sx uD) + 0 * 0 + zC uD * zF uD = uD := by
  have h : rxC uD * rxF uD * sx2 uD + zC uD * zF uD = uD := by
    rw [rxC, rxF]
    have hx : sx2 uD ≠ 0 := radicand_sx_uD_pos.ne'
    field_simp
    ring
  calc (rxC uD * sx uD) * (rxF uD * sx uD) + 0 * 0 + zC uD * zF uD
      = rxC uD * rxF uD * sx uD ^ 2 + zC uD * zF uD := by ring
    _ = rxC uD * rxF uD * sx2 uD + zC uD * zF uD := by rw [sx_sq_uD]
    _ = uD := h

private theorem contact_EF :
    (rxE uD * sx uD) * (rxF uD * sx uD) + (ryE uD * sy uD) * 0 + zE uD * zF uD = uD := by
  have h : rxE uD * rxF uD * sx2 uD + zE uD * zF uD = uD := by
    rw [rxE, rxF]
    have hx : sx2 uD ≠ 0 := radicand_sx_uD_pos.ne'
    field_simp
    linear_combination eq4_EF_zero
  calc (rxE uD * sx uD) * (rxF uD * sx uD) + (ryE uD * sy uD) * 0 + zE uD * zF uD
      = rxE uD * rxF uD * sx uD ^ 2 + zE uD * zF uD := by ring
    _ = rxE uD * rxF uD * sx2 uD + zE uD * zF uD := by rw [sx_sq_uD]
    _ = uD := h

private theorem contact_EG :
    (rxE uD * sx uD) * 0 + (ryE uD * sy uD) * (ryG uD * sy uD) + zE uD * zG uD = uD := by
  have h : ryE uD * ryG uD * sy2 uD + zE uD * zG uD = uD := by
    rw [ryE, ryG]
    have hy : sy2 uD ≠ 0 := radicand_sy_uD_pos.ne'
    have hde : uD - zD uD * zE uD ≠ 0 := uD_sub_zD_zE_pos.ne'
    field_simp
    ring
  calc (rxE uD * sx uD) * 0 + (ryE uD * sy uD) * (ryG uD * sy uD) + zE uD * zG uD
      = ryE uD * ryG uD * sy uD ^ 2 + zE uD * zG uD := by ring
    _ = ryE uD * ryG uD * sy2 uD + zE uD * zG uD := by rw [sy_sq_uD]
    _ = uD := h

private theorem contact_FG :
    (rxF uD * sx uD) * 0 + 0 * (ryG uD * sy uD) + zF uD * zG uD = uD := by
  simpa using eq5_FG

/-- Canonical list of the 34 unordered contact edges `(i < j)` of Danzer's `N = 17` graph. -/
def danzerContactPairs : List (Fin 17 × Fin 17) :=
  [ (0, 1), (0, 2), (0, 3), (0, 4),
    (1, 5), (2, 5), (3, 6), (4, 6),
    (1, 7), (3, 7), (2, 8), (4, 8),
    (5, 9), (5, 10), (6, 11), (6, 12),
    (7, 9), (7, 11), (8, 10), (8, 12),
    (5, 13), (6, 14),
    (9, 13), (10, 13), (11, 14), (12, 14),
    (9, 15), (11, 15), (10, 16), (12, 16),
    (13, 15), (14, 15), (13, 16), (14, 16) ]

/-- Symmetric contact adjacency predicate for Danzer's 34-edge graph. -/
def danzerContactEdge (i j : Fin 17) : Bool :=
  (i, j) ∈ danzerContactPairs || (j, i) ∈ danzerContactPairs

theorem danzerContactEdge_symm (i j : Fin 17) :
    danzerContactEdge i j = danzerContactEdge j i := by
  decide +revert

theorem danzerContactEdge_irrefl (i : Fin 17) :
    danzerContactEdge i i = false := by
  decide +revert

theorem danzerContactEdge_card :
    (Finset.univ.filter fun p : Fin 17 × Fin 17 => p.1 < p.2 ∧ danzerContactEdge p.1 p.2 = true).card = 34 := by
  decide

private theorem inner_mem_danzerContactPairs :
    ∀ p ∈ danzerContactPairs, ⟪X_D p.1, X_D p.2⟫ = uD := by
  rintro p hp
  simp only [danzerContactPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl |
    rfl | rfl |
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · rw [X_D_0, X_D_1, inner_mkVec]; linear_combination contact_AB
  · rw [X_D_0, X_D_2, inner_mkVec]; linear_combination contact_AB
  · rw [X_D_0, X_D_3, inner_mkVec]; linear_combination contact_AB
  · rw [X_D_0, X_D_4, inner_mkVec]; linear_combination contact_AB
  · rw [X_D_1, X_D_5, inner_mkVec]; linear_combination contact_BC
  · rw [X_D_2, X_D_5, inner_mkVec]; linear_combination contact_BC
  · rw [X_D_3, X_D_6, inner_mkVec]; linear_combination contact_BC
  · rw [X_D_4, X_D_6, inner_mkVec]; linear_combination contact_BC
  · rw [X_D_1, X_D_7, inner_mkVec]; linear_combination contact_BD
  · rw [X_D_3, X_D_7, inner_mkVec]; linear_combination contact_BD
  · rw [X_D_2, X_D_8, inner_mkVec]; linear_combination contact_BD
  · rw [X_D_4, X_D_8, inner_mkVec]; linear_combination contact_BD
  · rw [X_D_5, X_D_9, inner_mkVec]; linear_combination contact_CE
  · rw [X_D_5, X_D_10, inner_mkVec]; linear_combination contact_CE
  · rw [X_D_6, X_D_11, inner_mkVec]; linear_combination contact_CE
  · rw [X_D_6, X_D_12, inner_mkVec]; linear_combination contact_CE
  · rw [X_D_7, X_D_9, inner_mkVec]; linear_combination contact_DE
  · rw [X_D_7, X_D_11, inner_mkVec]; linear_combination contact_DE
  · rw [X_D_8, X_D_10, inner_mkVec]; linear_combination contact_DE
  · rw [X_D_8, X_D_12, inner_mkVec]; linear_combination contact_DE
  · rw [X_D_5, X_D_13, inner_mkVec]; linear_combination contact_CF
  · rw [X_D_6, X_D_14, inner_mkVec]; linear_combination contact_CF
  · rw [X_D_9, X_D_13, inner_mkVec]; linear_combination contact_EF
  · rw [X_D_10, X_D_13, inner_mkVec]; linear_combination contact_EF
  · rw [X_D_11, X_D_14, inner_mkVec]; linear_combination contact_EF
  · rw [X_D_12, X_D_14, inner_mkVec]; linear_combination contact_EF
  · rw [X_D_9, X_D_15, inner_mkVec]; linear_combination contact_EG
  · rw [X_D_11, X_D_15, inner_mkVec]; linear_combination contact_EG
  · rw [X_D_10, X_D_16, inner_mkVec]; linear_combination contact_EG
  · rw [X_D_12, X_D_16, inner_mkVec]; linear_combination contact_EG
  · rw [X_D_13, X_D_15, inner_mkVec]; linear_combination contact_FG
  · rw [X_D_14, X_D_15, inner_mkVec]; linear_combination contact_FG
  · rw [X_D_13, X_D_16, inner_mkVec]; linear_combination contact_FG
  · rw [X_D_14, X_D_16, inner_mkVec]; linear_combination contact_FG

/-- Exact contact equality `⟪X_D i, X_D j⟫ = u_D` on all 34 contact edges. -/
theorem X_D_contact_eq {i j : Fin 17} (h : danzerContactEdge i j = true) :
    ⟪X_D i, X_D j⟫ = uD := by
  unfold danzerContactEdge at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact inner_mem_danzerContactPairs (i, j) (decide_eq_true_eq.mp h1)
  · rw [real_inner_comm]
    exact inner_mem_danzerContactPairs (j, i) (decide_eq_true_eq.mp h2)

end

end TammesContactGraphs.Danzer17
