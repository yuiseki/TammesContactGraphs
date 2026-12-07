import TammesContactGraphs.Danzer17.Root
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact algebraic `C_{2v}` coordinates and rational enclosures for Danzer's `N = 17` configuration

Defines the 17 points `X_D : Fin 17 → EuclideanSpace ℝ (Fin 3)` explicitly over `ℚ(u_D)` and
`sx = √(1 - zC^2)`, `sy = √(1 - zD^2)`, proves positivity of every denominator and radicand at `uD`,
and derives verified 6-digit rational enclosures for all orbit coordinates from `uD_mem_JD`.
-/

namespace TammesContactGraphs.Danzer17

noncomputable section

/-- `z`-coordinate polynomial of the `x-z` mirror orbit `C±` (radius `|E|=2`). -/
def zC (u : ℝ) : ℝ :=
  (6012 * u ^ 9 - 140872 * u ^ 8 + 96912 * u ^ 7 + 150272 * u ^ 6 - 151734 * u ^ 5 -
    51528 * u ^ 4 + 74477 * u ^ 3 + 15965 * u ^ 2 - 12779 * u - 3517) / 8

/-- `z`-coordinate polynomial of the general size-4 orbit `E±±`. -/
def zE (u : ℝ) : ℝ :=
  (3932 * u ^ 9 - 92008 * u ^ 8 + 60368 * u ^ 7 + 101888 * u ^ 6 - 97894 * u ^ 5 -
    37656 * u ^ 4 + 49653 * u ^ 3 + 11597 * u ^ 2 - 8643 * u - 2437) / 8

/-- `z`-coordinate polynomial of the lower `x-z` mirror orbit `F±`. -/
def zF (u : ℝ) : ℝ :=
  (-11828 * u ^ 9 + 277000 * u ^ 8 - 187040 * u ^ 7 - 299952 * u ^ 6 + 297074 * u ^ 5 +
    106064 * u ^ 4 - 147775 * u ^ 3 - 32699 * u ^ 2 + 25481 * u + 7059) / 8

/-- `z`-coordinate polynomial of the lower `y-z` mirror orbit `G±`. -/
def zG (u : ℝ) : ℝ :=
  (2980 * u ^ 9 - 69844 * u ^ 8 + 48444 * u ^ 7 + 74124 * u ^ 6 - 75502 * u ^ 5 -
    25158 * u ^ 4 + 37029 * u ^ 3 + 7704 * u ^ 2 - 6341 * u - 1712) / 4

/-- Numerator of `zD(u)` from `u^2 (1 - zC)/(1 + zC) + u^2 (1 - zD)/(1 + zD) = 1 - u^2`. -/
def zDNum (u : ℝ) : ℝ :=
  3 * u ^ 2 - 1 + (u ^ 2 - 1) * zC u

/-- Denominator of `zD(u)`. -/
def zDDen (u : ℝ) : ℝ :=
  1 - u ^ 2 + (1 + u ^ 2) * zC u

/-- `z`-coordinate of the `y-z` mirror orbit `D±`. -/
def zD (u : ℝ) : ℝ :=
  zDNum u / zDDen u

/-- Radicand `1 - zC^2` for the `x`-scale factor `sx`. -/
def sx2 (u : ℝ) : ℝ := 1 - zC u ^ 2

/-- Radicand `1 - zD^2` for the `y`-scale factor `sy`. -/
def sy2 (u : ℝ) : ℝ := 1 - zD u ^ 2

/-- Positive `x`-plane scale `√(1 - zC^2)`. -/
def sx (u : ℝ) : ℝ := Real.sqrt (sx2 u)

/-- Positive `y`-plane scale `√(1 - zD^2)`. -/
def sy (u : ℝ) : ℝ := Real.sqrt (sy2 u)

def rxB (u : ℝ) : ℝ := u / (1 + zC u)
def rxC (_u : ℝ) : ℝ := 1
def rxE (u : ℝ) : ℝ := (u - zC u * zE u) / sx2 u
def rxF (u : ℝ) : ℝ := (u - zC u * zF u) / sx2 u

def ryB (u : ℝ) : ℝ := u / (1 + zD u)
def ryD (_u : ℝ) : ℝ := 1
def ryE (u : ℝ) : ℝ := (u - zD u * zE u) / sy2 u
def ryG (u : ℝ) : ℝ := (u - zE u * zG u) / (u - zD u * zE u)

/-- Ambient Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Explicit 3D Euclidean vector constructor. -/
def mkVec (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

/-- Exact coordinate assignment for all 17 vertices (`C_{2v}` aligned with `A = (0,0,1)`). -/
def X_D (i : Fin 17) : E3 :=
  match i.1 with
  | 0  => mkVec 0 0 1
  | 1  => mkVec (rxB uD * sx uD) (ryB uD * sy uD) uD
  | 2  => mkVec (rxB uD * sx uD) (-(ryB uD * sy uD)) uD
  | 3  => mkVec (-(rxB uD * sx uD)) (ryB uD * sy uD) uD
  | 4  => mkVec (-(rxB uD * sx uD)) (-(ryB uD * sy uD)) uD
  | 5  => mkVec (rxC uD * sx uD) 0 (zC uD)
  | 6  => mkVec (-(rxC uD * sx uD)) 0 (zC uD)
  | 7  => mkVec 0 (ryD uD * sy uD) (zD uD)
  | 8  => mkVec 0 (-(ryD uD * sy uD)) (zD uD)
  | 9  => mkVec (rxE uD * sx uD) (ryE uD * sy uD) (zE uD)
  | 10 => mkVec (rxE uD * sx uD) (-(ryE uD * sy uD)) (zE uD)
  | 11 => mkVec (-(rxE uD * sx uD)) (ryE uD * sy uD) (zE uD)
  | 12 => mkVec (-(rxE uD * sx uD)) (-(ryE uD * sy uD)) (zE uD)
  | 13 => mkVec (rxF uD * sx uD) 0 (zF uD)
  | 14 => mkVec (-(rxF uD * sx uD)) 0 (zF uD)
  | 15 => mkVec 0 (ryG uD * sy uD) (zG uD)
  | _  => mkVec 0 (-(ryG uD * sy uD)) (zG uD)

theorem X_D_0  : X_D 0  = mkVec 0 0 1 := rfl
theorem X_D_1  : X_D 1  = mkVec (rxB uD * sx uD) (ryB uD * sy uD) uD := rfl
theorem X_D_2  : X_D 2  = mkVec (rxB uD * sx uD) (-(ryB uD * sy uD)) uD := rfl
theorem X_D_3  : X_D 3  = mkVec (-(rxB uD * sx uD)) (ryB uD * sy uD) uD := rfl
theorem X_D_4  : X_D 4  = mkVec (-(rxB uD * sx uD)) (-(ryB uD * sy uD)) uD := rfl
theorem X_D_5  : X_D 5  = mkVec (rxC uD * sx uD) 0 (zC uD) := rfl
theorem X_D_6  : X_D 6  = mkVec (-(rxC uD * sx uD)) 0 (zC uD) := rfl
theorem X_D_7  : X_D 7  = mkVec 0 (ryD uD * sy uD) (zD uD) := rfl
theorem X_D_8  : X_D 8  = mkVec 0 (-(ryD uD * sy uD)) (zD uD) := rfl
theorem X_D_9  : X_D 9  = mkVec (rxE uD * sx uD) (ryE uD * sy uD) (zE uD) := rfl
theorem X_D_10 : X_D 10 = mkVec (rxE uD * sx uD) (-(ryE uD * sy uD)) (zE uD) := rfl
theorem X_D_11 : X_D 11 = mkVec (-(rxE uD * sx uD)) (ryE uD * sy uD) (zE uD) := rfl
theorem X_D_12 : X_D 12 = mkVec (-(rxE uD * sx uD)) (-(ryE uD * sy uD)) (zE uD) := rfl
theorem X_D_13 : X_D 13 = mkVec (rxF uD * sx uD) 0 (zF uD) := rfl
theorem X_D_14 : X_D 14 = mkVec (-(rxF uD * sx uD)) 0 (zF uD) := rfl
theorem X_D_15 : X_D 15 = mkVec 0 (ryG uD * sy uD) (zG uD) := rfl
theorem X_D_16 : X_D 16 = mkVec 0 (-(ryG uD * sy uD)) (zG uD) := rfl

/-! ## Compact verified real interval helper -/

/-- Closed rational-endpoint enclosure `lo ≤ x ≤ hi`. -/
structure Ival (x : ℝ) where
  lo : ℝ
  hi : ℝ
  lo_le : lo ≤ x
  le_hi : x ≤ hi

namespace Ival

@[simp] def const (c : ℝ) : Ival c := ⟨c, c, le_rfl, le_rfl⟩

def widen {x : ℝ} (a b : ℝ) (h : Ival x) (hla : a ≤ h.lo) (hhb : h.hi ≤ b) : Ival x :=
  ⟨a, b, hla.trans h.lo_le, h.le_hi.trans hhb⟩

@[simp] def subst {x y : ℝ} (heq : x = y) (h : Ival x) : Ival y :=
  ⟨h.lo, h.hi, heq ▸ h.lo_le, heq ▸ h.le_hi⟩

@[simp] def neg {x : ℝ} (h : Ival x) : Ival (-x) :=
  ⟨-h.hi, -h.lo, neg_le_neg h.le_hi, neg_le_neg h.lo_le⟩

@[simp] def add {x y : ℝ} (hx : Ival x) (hy : Ival y) : Ival (x + y) :=
  ⟨hx.lo + hy.lo, hx.hi + hy.hi, add_le_add hx.lo_le hy.lo_le, add_le_add hx.le_hi hy.le_hi⟩

@[simp] def sub {x y : ℝ} (hx : Ival x) (hy : Ival y) : Ival (x - y) :=
  ⟨hx.lo - hy.hi, hx.hi - hy.lo, sub_le_sub hx.lo_le hy.le_hi, sub_le_sub hx.le_hi hy.lo_le⟩

@[simp] def sqNonneg {x : ℝ} (hx : Ival x) (hx0 : 0 ≤ hx.lo) : Ival (x ^ 2) :=
  ⟨hx.lo ^ 2, hx.hi ^ 2,
    pow_le_pow_left₀ hx0 hx.lo_le 2,
    pow_le_pow_left₀ (hx0.trans hx.lo_le) hx.le_hi 2⟩

private theorem mul_mem_left {a b x y : ℝ} (hx : a ≤ x ∧ x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 hy),
           le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 hy)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 hy),
           le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 hy)⟩

private theorem mul_mem_right {u c d y : ℝ} (hy : c ≤ y ∧ y ≤ d) :
    min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
  rcases le_total 0 u with hu | hu
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hy.1 hu),
           le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hu)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hy.2 hu),
           le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1 hu)⟩

@[simp] def mul {x y : ℝ} (hx : Ival x) (hy : Ival y) : Ival (x * y) :=
  ⟨min (min (hx.lo * hy.lo) (hx.lo * hy.hi)) (min (hx.hi * hy.lo) (hx.hi * hy.hi)),
   max (max (hx.lo * hy.lo) (hx.lo * hy.hi)) (max (hx.hi * hy.lo) (hx.hi * hy.hi)),
   by
     have hxy := (mul_mem_left ⟨hx.lo_le, hx.le_hi⟩ (y := y)).1
     have ha := (mul_mem_right (u := hx.lo) ⟨hy.lo_le, hy.le_hi⟩).1
     have hb := (mul_mem_right (u := hx.hi) ⟨hy.lo_le, hy.le_hi⟩).1
     exact le_trans (le_min (le_trans (min_le_left _ _) ha) (le_trans (min_le_right _ _) hb)) hxy,
   by
     have hxy := (mul_mem_left ⟨hx.lo_le, hx.le_hi⟩ (y := y)).2
     have ha := (mul_mem_right (u := hx.lo) ⟨hy.lo_le, hy.le_hi⟩).2
     have hb := (mul_mem_right (u := hx.hi) ⟨hy.lo_le, hy.le_hi⟩).2
     exact le_trans hxy (max_le (le_trans ha (le_max_left _ _)) (le_trans hb (le_max_right _ _)))⟩

@[simp] def invPos {y : ℝ} (hy : Ival y) (hypos : 0 < hy.lo) : Ival y⁻¹ :=
  ⟨hy.hi⁻¹, hy.lo⁻¹,
    inv_anti₀ (hypos.trans_le hy.lo_le) hy.le_hi,
    inv_anti₀ hypos hy.lo_le⟩

@[simp] def divPos {x y : ℝ} (hx : Ival x) (hy : Ival y) (hypos : 0 < hy.lo) : Ival (x / y) :=
  subst (div_eq_mul_inv x y).symm (hx.mul (hy.invPos hypos))

end Ival

/-! ## Tight rational enclosures at `uD` from `uD_mem_JD` -/

theorem uD_bounds : (6280944 / 10000000 : ℝ) ≤ uD ∧ uD ≤ (6280945 / 10000000 : ℝ) := by
  rcases uD_mem_JD with ⟨hlo, hhi⟩
  constructor <;> linarith [show (6280944 / 10000000 : ℝ) ≤ JD_lo by norm_num [JD_lo],
                         show JD_hi ≤ (6280945 / 10000000 : ℝ) by norm_num [JD_hi]]

def iv_uD : Ival uD := ⟨6280944 / 10000000, 6280945 / 10000000, uD_bounds.1, uD_bounds.2⟩

theorem zC_uD_bounds : (36948 / 1000000 : ℝ) ≤ zC uD ∧ zC uD ≤ (36949 / 1000000 : ℝ) := by
  rcases uD_mem_JD with ⟨hlo, hhi⟩
  have h0 : (0 : ℝ) ≤ JD_lo := by norm_num [JD_lo]
  have hu0 : (0 : ℝ) ≤ uD := le_trans h0 hlo
  have h2l := pow_le_pow_left₀ h0 hlo 2
  have h2u := pow_le_pow_left₀ hu0 hhi 2
  have h3l := pow_le_pow_left₀ h0 hlo 3
  have h3u := pow_le_pow_left₀ hu0 hhi 3
  have h4l := pow_le_pow_left₀ h0 hlo 4
  have h4u := pow_le_pow_left₀ hu0 hhi 4
  have h5l := pow_le_pow_left₀ h0 hlo 5
  have h5u := pow_le_pow_left₀ hu0 hhi 5
  have h6l := pow_le_pow_left₀ h0 hlo 6
  have h6u := pow_le_pow_left₀ hu0 hhi 6
  have h7l := pow_le_pow_left₀ h0 hlo 7
  have h7u := pow_le_pow_left₀ hu0 hhi 7
  have h8l := pow_le_pow_left₀ h0 hlo 8
  have h8u := pow_le_pow_left₀ hu0 hhi 8
  have h9l := pow_le_pow_left₀ h0 hlo 9
  have h9u := pow_le_pow_left₀ hu0 hhi 9
  have hnum_lo : (36948 / 1000000 : ℝ) ≤
      (6012 * JD_lo ^ 9 - 140872 * JD_hi ^ 8 + 96912 * JD_lo ^ 7 + 150272 * JD_lo ^ 6 -
        151734 * JD_hi ^ 5 - 51528 * JD_hi ^ 4 + 74477 * JD_lo ^ 3 + 15965 * JD_lo ^ 2 -
        12779 * JD_hi - 3517) / 8 := by
    norm_num [JD_lo, JD_hi]
  have hnum_hi :
      (6012 * JD_hi ^ 9 - 140872 * JD_lo ^ 8 + 96912 * JD_hi ^ 7 + 150272 * JD_hi ^ 6 -
        151734 * JD_lo ^ 5 - 51528 * JD_lo ^ 4 + 74477 * JD_hi ^ 3 + 15965 * JD_hi ^ 2 -
        12779 * JD_lo - 3517) / 8 ≤ (36949 / 1000000 : ℝ) := by
    norm_num [JD_lo, JD_hi]
  unfold zC
  constructor <;> linarith

def iv_zC : Ival (zC uD) := ⟨36948 / 1000000, 36949 / 1000000, zC_uD_bounds.1, zC_uD_bounds.2⟩

theorem zE_uD_bounds : (-276782 / 1000000 : ℝ) ≤ zE uD ∧ zE uD ≤ (-276781 / 1000000 : ℝ) := by
  rcases uD_mem_JD with ⟨hlo, hhi⟩
  have h0 : (0 : ℝ) ≤ JD_lo := by norm_num [JD_lo]
  have hu0 : (0 : ℝ) ≤ uD := le_trans h0 hlo
  have h2l := pow_le_pow_left₀ h0 hlo 2
  have h2u := pow_le_pow_left₀ hu0 hhi 2
  have h3l := pow_le_pow_left₀ h0 hlo 3
  have h3u := pow_le_pow_left₀ hu0 hhi 3
  have h4l := pow_le_pow_left₀ h0 hlo 4
  have h4u := pow_le_pow_left₀ hu0 hhi 4
  have h5l := pow_le_pow_left₀ h0 hlo 5
  have h5u := pow_le_pow_left₀ hu0 hhi 5
  have h6l := pow_le_pow_left₀ h0 hlo 6
  have h6u := pow_le_pow_left₀ hu0 hhi 6
  have h7l := pow_le_pow_left₀ h0 hlo 7
  have h7u := pow_le_pow_left₀ hu0 hhi 7
  have h8l := pow_le_pow_left₀ h0 hlo 8
  have h8u := pow_le_pow_left₀ hu0 hhi 8
  have h9l := pow_le_pow_left₀ h0 hlo 9
  have h9u := pow_le_pow_left₀ hu0 hhi 9
  have hnum_lo : (-276782 / 1000000 : ℝ) ≤
      (3932 * JD_lo ^ 9 - 92008 * JD_hi ^ 8 + 60368 * JD_lo ^ 7 + 101888 * JD_lo ^ 6 -
        97894 * JD_hi ^ 5 - 37656 * JD_hi ^ 4 + 49653 * JD_lo ^ 3 + 11597 * JD_lo ^ 2 -
        8643 * JD_hi - 2437) / 8 := by
    norm_num [JD_lo, JD_hi]
  have hnum_hi :
      (3932 * JD_hi ^ 9 - 92008 * JD_lo ^ 8 + 60368 * JD_hi ^ 7 + 101888 * JD_hi ^ 6 -
        97894 * JD_lo ^ 5 - 37656 * JD_lo ^ 4 + 49653 * JD_hi ^ 3 + 11597 * JD_hi ^ 2 -
        8643 * JD_lo - 2437) / 8 ≤ (-276781 / 1000000 : ℝ) := by
    norm_num [JD_lo, JD_hi]
  unfold zE
  constructor <;> linarith

def iv_zE : Ival (zE uD) := ⟨-276782 / 1000000, -276781 / 1000000, zE_uD_bounds.1, zE_uD_bounds.2⟩

theorem zF_uD_bounds : (-754399 / 1000000 : ℝ) ≤ zF uD ∧ zF uD ≤ (-754398 / 1000000 : ℝ) := by
  rcases uD_mem_JD with ⟨hlo, hhi⟩
  have h0 : (0 : ℝ) ≤ JD_lo := by norm_num [JD_lo]
  have hu0 : (0 : ℝ) ≤ uD := le_trans h0 hlo
  have h2l := pow_le_pow_left₀ h0 hlo 2
  have h2u := pow_le_pow_left₀ hu0 hhi 2
  have h3l := pow_le_pow_left₀ h0 hlo 3
  have h3u := pow_le_pow_left₀ hu0 hhi 3
  have h4l := pow_le_pow_left₀ h0 hlo 4
  have h4u := pow_le_pow_left₀ hu0 hhi 4
  have h5l := pow_le_pow_left₀ h0 hlo 5
  have h5u := pow_le_pow_left₀ hu0 hhi 5
  have h6l := pow_le_pow_left₀ h0 hlo 6
  have h6u := pow_le_pow_left₀ hu0 hhi 6
  have h7l := pow_le_pow_left₀ h0 hlo 7
  have h7u := pow_le_pow_left₀ hu0 hhi 7
  have h8l := pow_le_pow_left₀ h0 hlo 8
  have h8u := pow_le_pow_left₀ hu0 hhi 8
  have h9l := pow_le_pow_left₀ h0 hlo 9
  have h9u := pow_le_pow_left₀ hu0 hhi 9
  have hnum_lo : (-754399 / 1000000 : ℝ) ≤
      (-11828 * JD_hi ^ 9 + 277000 * JD_lo ^ 8 - 187040 * JD_hi ^ 7 - 299952 * JD_hi ^ 6 +
        297074 * JD_lo ^ 5 + 106064 * JD_lo ^ 4 - 147775 * JD_hi ^ 3 - 32699 * JD_hi ^ 2 +
        25481 * JD_lo + 7059) / 8 := by
    norm_num [JD_lo, JD_hi]
  have hnum_hi :
      (-11828 * JD_lo ^ 9 + 277000 * JD_hi ^ 8 - 187040 * JD_lo ^ 7 - 299952 * JD_lo ^ 6 +
        297074 * JD_hi ^ 5 + 106064 * JD_hi ^ 4 - 147775 * JD_lo ^ 3 - 32699 * JD_lo ^ 2 +
        25481 * JD_hi + 7059) / 8 ≤ (-754398 / 1000000 : ℝ) := by
    norm_num [JD_lo, JD_hi]
  unfold zF
  constructor <;> linarith

def iv_zF : Ival (zF uD) := ⟨-754399 / 1000000, -754398 / 1000000, zF_uD_bounds.1, zF_uD_bounds.2⟩

theorem zG_uD_bounds : (-832577 / 1000000 : ℝ) ≤ zG uD ∧ zG uD ≤ (-832576 / 1000000 : ℝ) := by
  rcases uD_mem_JD with ⟨hlo, hhi⟩
  have h0 : (0 : ℝ) ≤ JD_lo := by norm_num [JD_lo]
  have hu0 : (0 : ℝ) ≤ uD := le_trans h0 hlo
  have h2l := pow_le_pow_left₀ h0 hlo 2
  have h2u := pow_le_pow_left₀ hu0 hhi 2
  have h3l := pow_le_pow_left₀ h0 hlo 3
  have h3u := pow_le_pow_left₀ hu0 hhi 3
  have h4l := pow_le_pow_left₀ h0 hlo 4
  have h4u := pow_le_pow_left₀ hu0 hhi 4
  have h5l := pow_le_pow_left₀ h0 hlo 5
  have h5u := pow_le_pow_left₀ hu0 hhi 5
  have h6l := pow_le_pow_left₀ h0 hlo 6
  have h6u := pow_le_pow_left₀ hu0 hhi 6
  have h7l := pow_le_pow_left₀ h0 hlo 7
  have h7u := pow_le_pow_left₀ hu0 hhi 7
  have h8l := pow_le_pow_left₀ h0 hlo 8
  have h8u := pow_le_pow_left₀ hu0 hhi 8
  have h9l := pow_le_pow_left₀ h0 hlo 9
  have h9u := pow_le_pow_left₀ hu0 hhi 9
  have hnum_lo : (-832577 / 1000000 : ℝ) ≤
      (2980 * JD_lo ^ 9 - 69844 * JD_hi ^ 8 + 48444 * JD_lo ^ 7 + 74124 * JD_lo ^ 6 -
        75502 * JD_hi ^ 5 - 25158 * JD_hi ^ 4 + 37029 * JD_lo ^ 3 + 7704 * JD_lo ^ 2 -
        6341 * JD_hi - 1712) / 4 := by
    norm_num [JD_lo, JD_hi]
  have hnum_hi :
      (2980 * JD_hi ^ 9 - 69844 * JD_lo ^ 8 + 48444 * JD_hi ^ 7 + 74124 * JD_hi ^ 6 -
        75502 * JD_lo ^ 5 - 25158 * JD_lo ^ 4 + 37029 * JD_hi ^ 3 + 7704 * JD_hi ^ 2 -
        6341 * JD_lo - 1712) / 4 ≤ (-832576 / 1000000 : ℝ) := by
    norm_num [JD_lo, JD_hi]
  unfold zG
  constructor <;> linarith

def iv_zG : Ival (zG uD) := ⟨-832577 / 1000000, -832576 / 1000000, zG_uD_bounds.1, zG_uD_bounds.2⟩

private theorem uD_sq_bounds :
    (6280944 / 10000000 : ℝ) ^ 2 ≤ uD ^ 2 ∧ uD ^ 2 ≤ (6280945 / 10000000 : ℝ) ^ 2 :=
  ⟨pow_le_pow_left₀ (by norm_num) uD_bounds.1 2,
   pow_le_pow_left₀ (by linarith [uD_bounds.1]) uD_bounds.2 2⟩

private theorem zDNum_bounds :
    (1611352 / 10000000 : ℝ) ≤ zDNum uD ∧ zDNum uD ≤ (1611362 / 10000000 : ℝ) := by
  unfold zDNum
  rcases uD_sq_bounds with ⟨hu1, hu2⟩
  rcases zC_uD_bounds with ⟨hc1, hc2⟩
  constructor <;> nlinarith

private theorem zDDen_bounds :
    (6570213 / 10000000 : ℝ) ≤ zDDen uD ∧ zDDen uD ≤ (6570230 / 10000000 : ℝ) := by
  unfold zDDen
  rcases uD_sq_bounds with ⟨hu1, hu2⟩
  rcases zC_uD_bounds with ⟨hc1, hc2⟩
  constructor <;> nlinarith

theorem zDDen_uD_pos : 0 < zDDen uD := by
  linarith [zDDen_bounds.1]

theorem zD_uD_bounds : (245250 / 1000000 : ℝ) ≤ zD uD ∧ zD uD ≤ (245253 / 1000000 : ℝ) := by
  have hp := zDDen_uD_pos
  rcases zDNum_bounds with ⟨hn1, hn2⟩
  rcases zDDen_bounds with ⟨hd1, hd2⟩
  constructor
  · rw [zD, le_div_iff₀ hp]; nlinarith
  · rw [zD, div_le_iff₀ hp]; nlinarith

def iv_zD : Ival (zD uD) := ⟨245250 / 1000000, 245253 / 1000000, zD_uD_bounds.1, zD_uD_bounds.2⟩

theorem sx2_uD_bounds : (998634 / 1000000 : ℝ) ≤ sx2 uD ∧ sx2 uD ≤ (998635 / 1000000 : ℝ) := by
  unfold sx2
  rcases zC_uD_bounds with ⟨hc1, hc2⟩
  constructor <;> nlinarith

def iv_sx2 : Ival (sx2 uD) := ⟨998634 / 1000000, 998635 / 1000000, sx2_uD_bounds.1, sx2_uD_bounds.2⟩

theorem sy2_uD_bounds : (939850 / 1000000 : ℝ) ≤ sy2 uD ∧ sy2 uD ≤ (939853 / 1000000 : ℝ) := by
  unfold sy2
  rcases zD_uD_bounds with ⟨hd1, hd2⟩
  constructor <;> nlinarith

def iv_sy2 : Ival (sy2 uD) := ⟨939850 / 1000000, 939853 / 1000000, sy2_uD_bounds.1, sy2_uD_bounds.2⟩

theorem radicand_sx_uD_pos : 0 < sx2 uD := by
  linarith [sx2_uD_bounds.1]

theorem radicand_sy_uD_pos : 0 < sy2 uD := by
  linarith [sy2_uD_bounds.1]

theorem one_add_zC_uD_pos : 0 < 1 + zC uD := by
  linarith [zC_uD_bounds.1]

theorem one_add_zD_uD_pos : 0 < 1 + zD uD := by
  linarith [zD_uD_bounds.1]

theorem uD_sub_zD_zE_pos : 0 < uD - zD uD * zE uD := by
  rcases uD_bounds with ⟨hu1, _⟩
  rcases zD_uD_bounds with ⟨hd1, hd2⟩
  rcases zE_uD_bounds with ⟨he1, he2⟩
  nlinarith

theorem rxB_uD_bounds : (605713 / 1000000 : ℝ) ≤ rxB uD ∧ rxB uD ≤ (605715 / 1000000 : ℝ) := by
  have hp := one_add_zC_uD_pos
  rcases uD_bounds with ⟨hu1, hu2⟩
  rcases zC_uD_bounds with ⟨hc1, hc2⟩
  constructor
  · rw [rxB, le_div_iff₀ hp]; nlinarith
  · rw [rxB, div_le_iff₀ hp]; nlinarith

def iv_rxB : Ival (rxB uD) := ⟨605713 / 1000000, 605715 / 1000000, rxB_uD_bounds.1, rxB_uD_bounds.2⟩

theorem rxE_uD_bounds : (639193 / 1000000 : ℝ) ≤ rxE uD ∧ rxE uD ≤ (639195 / 1000000 : ℝ) := by
  have hp := radicand_sx_uD_pos
  rcases uD_bounds with ⟨hu1, hu2⟩
  rcases zC_uD_bounds with ⟨hc1, hc2⟩
  rcases zE_uD_bounds with ⟨he1, he2⟩
  rcases sx2_uD_bounds with ⟨hs1, hs2⟩
  constructor
  · rw [rxE, le_div_iff₀ hp]; nlinarith
  · rw [rxE, div_le_iff₀ hp]; nlinarith

def iv_rxE : Ival (rxE uD) := ⟨639193 / 1000000, 639195 / 1000000, rxE_uD_bounds.1, rxE_uD_bounds.2⟩

theorem rxF_uD_bounds : (656864 / 1000000 : ℝ) ≤ rxF uD ∧ rxF uD ≤ (656867 / 1000000 : ℝ) := by
  have hp := radicand_sx_uD_pos
  rcases uD_bounds with ⟨hu1, hu2⟩
  rcases zC_uD_bounds with ⟨hc1, hc2⟩
  rcases zF_uD_bounds with ⟨hf1, hf2⟩
  rcases sx2_uD_bounds with ⟨hs1, hs2⟩
  constructor
  · rw [rxF, le_div_iff₀ hp]; nlinarith
  · rw [rxF, div_le_iff₀ hp]; nlinarith

def iv_rxF : Ival (rxF uD) := ⟨656864 / 1000000, 656867 / 1000000, rxF_uD_bounds.1, rxF_uD_bounds.2⟩

theorem ryB_uD_bounds : (504390 / 1000000 : ℝ) ≤ ryB uD ∧ ryB uD ≤ (504393 / 1000000 : ℝ) := by
  have hp := one_add_zD_uD_pos
  rcases uD_bounds with ⟨hu1, hu2⟩
  rcases zD_uD_bounds with ⟨hd1, hd2⟩
  constructor
  · rw [ryB, le_div_iff₀ hp]; nlinarith
  · rw [ryB, div_le_iff₀ hp]; nlinarith

def iv_ryB : Ival (ryB uD) := ⟨504390 / 1000000, 504393 / 1000000, ryB_uD_bounds.1, ryB_uD_bounds.2⟩

theorem ryE_uD_bounds : (740514 / 1000000 : ℝ) ≤ ryE uD ∧ ryE uD ≤ (740519 / 1000000 : ℝ) := by
  have hp := radicand_sy_uD_pos
  rcases uD_bounds with ⟨hu1, hu2⟩
  rcases zD_uD_bounds with ⟨hd1, hd2⟩
  rcases zE_uD_bounds with ⟨he1, he2⟩
  rcases sy2_uD_bounds with ⟨hs1, hs2⟩
  constructor
  · rw [ryE, le_div_iff₀ hp]; nlinarith
  · rw [ryE, div_le_iff₀ hp]; nlinarith

def iv_ryE : Ival (ryE uD) := ⟨740514 / 1000000, 740519 / 1000000, ryE_uD_bounds.1, ryE_uD_bounds.2⟩

theorem ryG_uD_bounds : (571358 / 1000000 : ℝ) ≤ ryG uD ∧ ryG uD ≤ (571362 / 1000000 : ℝ) := by
  have hp := uD_sub_zD_zE_pos
  rcases uD_bounds with ⟨hu1, hu2⟩
  rcases zD_uD_bounds with ⟨hd1, hd2⟩
  rcases zE_uD_bounds with ⟨he1, he2⟩
  rcases zG_uD_bounds with ⟨hg1, hg2⟩
  constructor
  · rw [ryG, le_div_iff₀ hp]; nlinarith
  · rw [ryG, div_le_iff₀ hp]; nlinarith

def iv_ryG : Ival (ryG uD) := ⟨571358 / 1000000, 571362 / 1000000, ryG_uD_bounds.1, ryG_uD_bounds.2⟩

end

end TammesContactGraphs.Danzer17
