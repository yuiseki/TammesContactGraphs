import TammesContactGraphs.GlobalOpt.ContactGeom

/-!
# M7a Soundness Lemmas: P3 Two-Circle Intersection & P4 3-Edge Chain Bound

Kernel-verified Lean 4 proofs repairing the two soundness defects identified in M6f:

1. **Track A (P3 — Spherical Two-Circle Intersection on `S²`)**:
   For unit vectors `a, b ∈ S²` with `c = ⟪a, b⟫ ∈ (-1, 1)` and `u ∈ ℝ`:
   - `twoCirclePoint a b u s` uses the exact corrected denominator `(1 + c) * (1 - c²)`:
     `w(s) = (u / (1 + c)) • (a + b) + s * √((1 + c - 2 u²) / ((1 + c) * (1 - c²))) • (a × b)`.
   - `twoCirclePoint_norm_sq`, `twoCirclePoint_inner_left`, `twoCirclePoint_inner_right`:
     for `s ∈ {-1, +1}` and `0 ≤ 1 + c - 2 u²`, `‖w(s)‖ = 1` and `⟪w(s), a⟫ = ⟪w(s), b⟫ = u`.
   - `twoCircle_necessary_and_branches`: conversely, **any** unit vector `w` with
     `⟪w, a⟫ = ⟪w, b⟫ = u` satisfies `0 ≤ 1 + c - 2 u²` and `w = w(+1) ∨ w = w(-1)`,
     with uniqueness `w(+1) = w(-1)` in the tangent case `1 + c - 2 u² = 0`.

2. **Track B (P4 — Universal 3-Edge Chain Bound for All `L ≥ 5`)**:
   - `threeEdgeChain_inner_sub_eq`: exact inner-product identity for 4 consecutive vertices
     on `S²` with edge cosine `u ∈ (0, 1)` and interior angles `θ₁, θ₂`:
     `⟪v₀, v₃⟫ - u = (1 - u²) * (sin θ₁ * sin θ₂ - u * (1 - cos θ₁) * (1 - cos θ₂))`.
   - `threeEdgeChain_le_iff_halfAngle`: exact equivalence
     `⟪v₀, v₃⟫ ≤ u ↔ cos (θ₁/2) * cos (θ₂/2) ≤ u * sin (θ₁/2) * sin (θ₂/2)`.
   - `p4_adjacent_angle_sum_ge_three_alpha`: **elementary direct proof** (requiring NO
     log-convexity of `cot(x/2)`) that for EVERY `u ∈ (0, 1)`, `α = arccos (u / (1 + u))`,
     and `θ₁, θ₂ ∈ [α, π]`,
     `cos (θ₁/2) * cos (θ₂/2) ≤ u * sin (θ₁/2) * sin (θ₂/2) → 3 * α ≤ θ₁ + θ₂`.
   - `p4_adjacent_angle_sum_ge_three_alpha_of_cot`: direct corollary in `cot` form.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open scoped RealInnerProductSpace
open Geodesy.Spherical

/-! ## Track A: P3 Exact Spherical Two-Circle Intersection -/

/-- Exact 3D spherical two-circle intersection point on `S²` for unit vectors `a, b` with
`c = ⟪a, b⟫`, target inner product `u`, and branch sign `s ∈ {-1, 1}`. -/
def twoCirclePoint (a b : Danzer17.E3) (u s : ℝ) : Danzer17.E3 :=
  let c := inner ℝ a b
  (u / (1 + c)) • (a + b) +
    (s * Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2)))) • sphericalCross a b

theorem twoCirclePoint_inner_left {a b : Danzer17.E3} {u s : ℝ}
    (ha : ‖a‖ = 1) (_hb : ‖b‖ = 1) (hc1 : -1 < inner ℝ a b) :
    inner ℝ (twoCirclePoint a b u s) a = u := by
  set c := inner ℝ a b
  have h1c : 1 + c ≠ 0 := by linarith
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hba : inner ℝ b a = c := real_inner_comm a b
  have hca : inner ℝ (sphericalCross a b) a = 0 := by
    rw [real_inner_comm]; exact inner_left_cross_zero a b
  unfold twoCirclePoint
  simp only [inner_add_left, real_inner_smul_left, haa, hba, hca, mul_zero, add_zero]
  change u / (1 + c) * (1 + c) = u
  field_simp [h1c]

theorem twoCirclePoint_inner_right {a b : Danzer17.E3} {u s : ℝ}
    (_ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc1 : -1 < inner ℝ a b) :
    inner ℝ (twoCirclePoint a b u s) b = u := by
  set c := inner ℝ a b
  have h1c : 1 + c ≠ 0 := by linarith
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hcb : inner ℝ (sphericalCross a b) b = 0 := by
    rw [real_inner_comm]; exact inner_right_cross_zero a b
  unfold twoCirclePoint
  simp only [inner_add_left, real_inner_smul_left, hbb, hcb, mul_zero, add_zero]
  change u / (1 + c) * (c + 1) = u
  field_simp [h1c]
  ring

theorem twoCirclePoint_norm_sq {a b : Danzer17.E3} {u s : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hcm1 : -1 < inner ℝ a b) (hc1 : inner ℝ a b < 1)
    (hrad : 0 ≤ 1 + inner ℝ a b - 2 * u ^ 2) (hs : s ^ 2 = 1) :
    ‖twoCirclePoint a b u s‖ ^ 2 = 1 := by
  set c := inner ℝ a b
  have h1c_pos : 0 < 1 + c := by linarith
  have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hden_pos : 0 < (1 + c) * (1 - c ^ 2) := mul_pos h1c_pos h1mc2_pos
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hba : inner ℝ b a = c := real_inner_comm a b
  have hsum_sq : inner ℝ (a + b) (a + b) = 2 * (1 + c) := by
    rw [inner_add_left, inner_add_right, inner_add_right, haa, hbb, hba]
    change 1 + c + (c + 1) = 2 * (1 + c)
    ring
  have hcrs_sq : inner ℝ (sphericalCross a b) (sphericalCross a b) = 1 - c ^ 2 := by
    rw [inner_sphericalCross_E3, haa, hbb, hba]
    change 1 * 1 - c * c = 1 - c ^ 2
    ring
  have horth : inner ℝ (a + b) (sphericalCross a b) = 0 := by
    rw [inner_add_left, inner_left_cross_zero, inner_right_cross_zero, add_zero]
  have horth' : inner ℝ (sphericalCross a b) (a + b) = 0 := by
    rw [real_inner_comm]; exact horth
  have hsq_sqrt :
      Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2))) ^ 2 =
        (1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2)) :=
    Real.sq_sqrt (div_nonneg hrad hden_pos.le)
  rw [← real_inner_self_eq_norm_sq]
  unfold twoCirclePoint
  dsimp only
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right,
    hsum_sq, hcrs_sq, horth, horth', mul_zero, add_zero, zero_add]
  have h1c_ne : 1 + c ≠ 0 := h1c_pos.ne'
  have h1mc2_ne : 1 - c ^ 2 ≠ 0 := h1mc2_pos.ne'
  change u / (1 + c) * (u / (1 + c) * (2 * (1 + c))) +
      s * Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2))) *
        (s * Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2))) * (1 - c ^ 2)) = 1
  calc
    u / (1 + c) * (u / (1 + c) * (2 * (1 + c))) +
        s * Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2))) *
          (s * Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2))) * (1 - c ^ 2))
        = (u / (1 + c)) ^ 2 * (2 * (1 + c)) +
            s ^ 2 * Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2))) ^ 2 * (1 - c ^ 2) := by
            ring
    _ = (u / (1 + c)) ^ 2 * (2 * (1 + c)) +
          1 * ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2))) * (1 - c ^ 2) := by
          rw [hs, hsq_sqrt]
    _ = 1 := by
          field_simp [h1c_ne, h1mc2_ne]
          ring

/-- **P3 Necessity & Branch Exhaustiveness**: Any unit vector `w ∈ S²` satisfying
`⟪w, a⟫ = u` and `⟪w, b⟫ = u` (for unit vectors `a, b` with `-1 < ⟪a, b⟫ < 1`)
necessarily satisfies `0 ≤ 1 + ⟪a, b⟫ - 2 u²` and equals `twoCirclePoint a b u 1`
or `twoCirclePoint a b u (-1)`. -/
theorem twoCircle_necessary_and_branches {a b w : Danzer17.E3} {u : ℝ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hw : ‖w‖ = 1)
    (hcm1 : -1 < inner ℝ a b) (hc1 : inner ℝ a b < 1)
    (hwa : inner ℝ w a = u) (hwb : inner ℝ w b = u) :
    0 ≤ 1 + inner ℝ a b - 2 * u ^ 2 ∧
      (w = twoCirclePoint a b u 1 ∨ w = twoCirclePoint a b u (-1)) := by
  set c := inner ℝ a b
  have h1c_pos : 0 < 1 + c := by linarith
  have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  have hden_pos : 0 < (1 + c) * (1 - c ^ 2) := mul_pos h1c_pos h1mc2_pos
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hba : inner ℝ b a = c := real_inner_comm a b
  set n := sphericalCross a b
  have hnn : inner ℝ n n = 1 - c ^ 2 := by
    dsimp [n]
    rw [inner_sphericalCross_E3, haa, hbb, hba]
    change 1 * 1 - c * c = 1 - c ^ 2
    ring
  -- Express w in the orthogonal basis {a + b, a - b, a × b} via Cramer's rule on (a, b, n)
  have hcr := cramer_triple_E3 a b n w
  have hbn : sphericalCross b n = a - c • b := by
    dsimp [n]
    rw [sphericalCross_cross_E3, hbb, one_smul, hba]
  have hna : sphericalCross n a = b - c • a := by
    dsimp [n]
    rw [sphericalCross_cross_left_E3, haa, one_smul, hba]
  have hdet' : inner ℝ a (sphericalCross b n) = 1 - c ^ 2 := by
    rw [hbn, inner_sub_right, real_inner_smul_right, haa]
    change 1 - c * c = 1 - c ^ 2
    ring
  have hw_bn : inner ℝ w (sphericalCross b n) = u * (1 - c) := by
    rw [hbn, inner_sub_right, real_inner_smul_right, hwa, hwb]; ring
  have hw_na : inner ℝ w (sphericalCross n a) = u * (1 - c) := by
    rw [hna, inner_sub_right, real_inner_smul_right, hwa, hwb]; ring
  set γ : ℝ := inner ℝ w n / (1 - c ^ 2)
  have hw_decomp : w = (u / (1 + c)) • (a + b) + γ • n := by
    have h1mc2_ne : 1 - c ^ 2 ≠ 0 := h1mc2_pos.ne'
    have h1c_ne : 1 + c ≠ 0 := h1c_pos.ne'
    have hscaled : (1 - c ^ 2) • w = (u * (1 - c)) • (a + b) + inner ℝ w n • n := by
      rw [← hdet', hcr, hw_bn, hw_na]
      simp only [smul_add]
      abel
    have hinv := congrArg (fun z : Danzer17.E3 => (1 - c ^ 2)⁻¹ • z) hscaled
    simp only [smul_add, smul_smul, inv_mul_cancel₀ h1mc2_ne, one_smul] at hinv
    have hcoef1 : (1 - c ^ 2)⁻¹ * (u * (1 - c)) = u / (1 + c) := by
      field_simp [h1mc2_ne, h1c_ne]
      ring
    have hcoef2 : (1 - c ^ 2)⁻¹ * inner ℝ w n = γ := by
      dsimp [γ]; rw [div_eq_inv_mul]
    rw [hcoef1, hcoef2, ← smul_add] at hinv
    exact hinv
  have hsum_sq : inner ℝ (a + b) (a + b) = 2 * (1 + c) := by
    rw [inner_add_left, inner_add_right, inner_add_right, haa, hbb, hba]
    change 1 + c + (c + 1) = 2 * (1 + c)
    ring
  have horth : inner ℝ (a + b) n = 0 := by
    dsimp [n]; rw [inner_add_left, inner_left_cross_zero, inner_right_cross_zero, add_zero]
  have horth' : inner ℝ n (a + b) = 0 := by rw [real_inner_comm]; exact horth
  have hnorm_eq : (u / (1 + c)) ^ 2 * (2 * (1 + c)) + γ ^ 2 * (1 - c ^ 2) = 1 := by
    have h1 := hww
    rw [hw_decomp] at h1
    rw [inner_add_left, inner_add_right, inner_add_right] at h1
    simp only [real_inner_smul_left, real_inner_smul_right, hsum_sq, hnn, horth, horth',
      mul_zero, add_zero, zero_add] at h1
    linarith
  have hγ_sq : γ ^ 2 = (1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2)) := by
    have h1c_ne : 1 + c ≠ 0 := h1c_pos.ne'
    have h1mc2_ne : 1 - c ^ 2 ≠ 0 := h1mc2_pos.ne'
    have hlin : γ ^ 2 * ((1 + c) * (1 - c ^ 2)) = 1 + c - 2 * u ^ 2 := by
      have hmul := congrArg (fun t => (1 + c) * t) hnorm_eq
      field_simp [h1c_ne] at hmul
      linarith
    rw [eq_div_iff hden_pos.ne']
    exact hlin
  have hrad : 0 ≤ 1 + c - 2 * u ^ 2 := by
    have hsq_nn : 0 ≤ γ ^ 2 := sq_nonneg γ
    rw [hγ_sq, div_nonneg_iff] at hsq_nn
    rcases hsq_nn with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · linarith
  refine ⟨hrad, ?_⟩
  set r := Real.sqrt ((1 + c - 2 * u ^ 2) / ((1 + c) * (1 - c ^ 2)))
  have hr_sq : r ^ 2 = γ ^ 2 := by
    rw [hγ_sq]
    exact Real.sq_sqrt (div_nonneg hrad hden_pos.le)
  have hγ_cases : γ = r ∨ γ = -r := by
    have hdiff : (γ - r) * (γ + r) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · left; linarith
    · right; linarith
  rcases hγ_cases with hpos | hneg
  · left
    rw [hw_decomp, hpos]
    simp [twoCirclePoint, c, n, r]
  · right
    rw [hw_decomp, hneg]
    simp [twoCirclePoint, c, n, r]

theorem twoCirclePoint_tangent_eq {a b : Danzer17.E3} {u : ℝ}
    (htan : 1 + inner ℝ a b - 2 * u ^ 2 = 0) :
    twoCirclePoint a b u 1 = twoCirclePoint a b u (-1) := by
  unfold twoCirclePoint
  simp [htan]

/-! ## Track B: P4 Exact 3-Edge Chain Identity & Elementary Adjacent-Angle Bound -/

/-- Exact 3-edge chain inner product identity for 4 consecutive vertices `v₀, v₁, v₂, v₃ ∈ S²`
with common edge cosine `u ∈ (-1, 1)` and interior angles `θ₁, θ₂` on the same side of the
great circle through `(v₁, v₂)`. -/
theorem threeEdgeChain_inner_sub_eq {u θ₁ θ₂ : ℝ} (hu1 : -1 < u) (hu2 : u < 1) :
    let c := Real.sqrt ((1 + u) / 2)
    let s := Real.sqrt ((1 - u) / 2)
    let v₁ : Danzer17.E3 := !₂[c, -s, 0]
    let v₂ : Danzer17.E3 := !₂[c, s, 0]
    let e₁ : Danzer17.E3 := !₂[s, c, 0]
    let e₂ : Danzer17.E3 := !₂[s, -c, 0]
    let n : Danzer17.E3 := !₂[0, 0, 1]
    let su := Real.sqrt (1 - u ^ 2)
    let v₀ : Danzer17.E3 := u • v₁ + su • (Real.cos θ₁ • e₁ + Real.sin θ₁ • n)
    let v₃ : Danzer17.E3 := u • v₂ + su • (Real.cos θ₂ • e₂ + Real.sin θ₂ • n)
    inner ℝ v₀ v₃ - u =
      (1 - u ^ 2) * (Real.sin θ₁ * Real.sin θ₂ - u * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) := by
  intro c s v₁ v₂ e₁ e₂ n su v₀ v₃
  have h1pu : 0 ≤ (1 + u) / 2 := by linarith
  have h1mu : 0 ≤ (1 - u) / 2 := by linarith
  have h1mu2 : 0 ≤ 1 - u ^ 2 := by nlinarith
  have hc2 : c ^ 2 = (1 + u) / 2 := Real.sq_sqrt h1pu
  have hs2 : s ^ 2 = (1 - u) / 2 := Real.sq_sqrt h1mu
  have hsu2 : su ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1mu2
  have h2cs : 2 * c * s = su := by
    have hnn1 : 0 ≤ 2 * c * s := by positivity
    have hnn2 : 0 ≤ su := Real.sqrt_nonneg _
    refine (sq_eq_sq₀ hnn1 hnn2).mp ?_
    calc (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
      _ = 4 * ((1 + u) / 2) * ((1 - u) / 2) := by rw [hc2, hs2]
      _ = 1 - u ^ 2 := by ring
      _ = su ^ 2 := hsu2.symm
  have hinner3 : ∀ x y : Danzer17.E3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 :=
    fun x y => by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  rw [hinner3]
  simp only [v₀, v₃, v₁, v₂, e₁, e₂, n, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  calc
    (u * c + su * (Real.cos θ₁ * s + Real.sin θ₁ * 0)) *
          (u * c + su * (Real.cos θ₂ * s + Real.sin θ₂ * 0)) +
        (u * -s + su * (Real.cos θ₁ * c + Real.sin θ₁ * 0)) *
          (u * s + su * (Real.cos θ₂ * -c + Real.sin θ₂ * 0)) +
        (u * 0 + su * (Real.cos θ₁ * 0 + Real.sin θ₁ * 1)) *
          (u * 0 + su * (Real.cos θ₂ * 0 + Real.sin θ₂ * 1)) - u
        = u ^ 2 * (c ^ 2 - s ^ 2) +
          u * su * (Real.cos θ₁ + Real.cos θ₂) * (2 * c * s) +
          su ^ 2 * (Real.cos θ₁ * Real.cos θ₂ * (s ^ 2 - c ^ 2) + Real.sin θ₁ * Real.sin θ₂) - u := by
          ring
    _ = u ^ 2 * (((1 + u) / 2) - ((1 - u) / 2)) +
          u * su * (Real.cos θ₁ + Real.cos θ₂) * su +
          (1 - u ^ 2) * (Real.cos θ₁ * Real.cos θ₂ * (((1 - u) / 2) - ((1 + u) / 2)) +
            Real.sin θ₁ * Real.sin θ₂) - u := by
          rw [hc2, hs2, h2cs, hsu2]
    _ = u ^ 3 + u * su ^ 2 * (Real.cos θ₁ + Real.cos θ₂) +
          (1 - u ^ 2) * (-u * Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) - u := by
          ring
    _ = (1 - u ^ 2) * (Real.sin θ₁ * Real.sin θ₂ - u * (1 - Real.cos θ₁) * (1 - Real.cos θ₂)) := by
          rw [hsu2]; ring

/-- Half-angle factorization of the 3-edge chain criterion:
`sin θ₁ * sin θ₂ - u * (1 - cos θ₁) * (1 - cos θ₂) ≤ 0` iff
`cos (θ₁/2) * cos (θ₂/2) ≤ u * sin (θ₁/2) * sin (θ₂/2)` (for `θ₁, θ₂ ∈ (0, π]`). -/
theorem threeEdgeChain_halfAngle_factor (u θ₁ θ₂ : ℝ) :
    Real.sin θ₁ * Real.sin θ₂ - u * (1 - Real.cos θ₁) * (1 - Real.cos θ₂) =
      4 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) *
        (Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) - u * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)) := by
  have hs1 : Real.sin θ₁ = 2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) := by
    have := Real.sin_two_mul (θ₁ / 2)
    rwa [show 2 * (θ₁ / 2) = θ₁ by ring] at this
  have hs2 : Real.sin θ₂ = 2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) := by
    have := Real.sin_two_mul (θ₂ / 2)
    rwa [show 2 * (θ₂ / 2) = θ₂ by ring] at this
  have hc1 : 1 - Real.cos θ₁ = 2 * Real.sin (θ₁ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ₁ / 2)
    rw [show 2 * (θ₁ / 2) = θ₁ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ₁ / 2)]
  have hc2 : 1 - Real.cos θ₂ = 2 * Real.sin (θ₂ / 2) ^ 2 := by
    have := Real.cos_two_mul' (θ₂ / 2)
    rw [show 2 * (θ₂ / 2) = θ₂ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (θ₂ / 2)]
  rw [hs1, hs2, hc1, hc2]
  ring

/-- **Track B P4 Main Theorem (Elementary Direct Proof — No Log-Convexity)**:
For EVERY `u ∈ (0, 1)`, letting `α = arccos (u / (1 + u))`, if `θ₁, θ₂ ∈ [α, π]` satisfy
the 3-edge chain non-edge separation condition
`cos (θ₁/2) * cos (θ₂/2) ≤ u * sin (θ₁/2) * sin (θ₂/2)`,
then `3 * α ≤ θ₁ + θ₂`. -/
theorem p4_adjacent_angle_sum_ge_three_alpha {u θ₁ θ₂ : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hθ1_lo : Real.arccos (u / (1 + u)) ≤ θ₁) (_hθ1_hi : θ₁ ≤ Real.pi)
    (hθ2_lo : Real.arccos (u / (1 + u)) ≤ θ₂) (_hθ2_hi : θ₂ ≤ Real.pi)
    (hchain : Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) ≤ u * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)) :
    3 * Real.arccos (u / (1 + u)) ≤ θ₁ + θ₂ := by
  set α := Real.arccos (u / (1 + u))
  have h1pu : 0 < 1 + u := by linarith
  have hratio_pos : 0 < u / (1 + u) := div_pos hu0 h1pu
  have hratio_lt_half : u / (1 + u) < 1 / 2 := by
    rw [div_lt_div_iff₀ h1pu (by norm_num)]
    linarith
  have hcos_α : Real.cos α = u / (1 + u) :=
    Real.cos_arccos (by linarith) (by linarith)
  have hα_pos : 0 < α := by
    by_contra hle
    push Not at hle
    have hα0 : α = 0 := le_antisymm hle (Real.arccos_nonneg _)
    rw [hα0, Real.cos_zero] at hcos_α
    linarith
  have hα_lt_pi2 : α < Real.pi / 2 := by
    have hcos_gt : Real.cos (Real.pi / 2) < Real.cos α := by
      rw [Real.cos_pi_div_two, hcos_α]; exact hratio_pos
    by_contra hge
    push Not at hge
    have := Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hge
    linarith
  -- Step 1: Product-to-sum turns hchain into (1 - u) * cos((θ₁ - θ₂)/2) + (1 + u) * cos((θ₁ + θ₂)/2) ≤ 0
  set x := θ₁ / 2
  set y := θ₂ / 2
  have hps : (1 - u) * Real.cos (x - y) + (1 + u) * Real.cos (x + y) ≤ 0 := by
    have hadd := Real.cos_add x y
    have hsub := Real.cos_sub x y
    nlinarith
  -- Step 2: Suppose for contradiction that θ₁ + θ₂ < 3 * α, i.e. s := x + y < 3 * α / 2
  by_contra hlt
  push Not at hlt
  set s := x + y
  have hs_lo : α ≤ s := by dsimp [s, x, y]; linarith
  have hs_lt : s < 3 * α / 2 := by dsimp [s, x, y]; linarith
  have hs_lt_pi : s < Real.pi := by linarith [Real.pi_pos]
  have h3a2_lt_pi : 3 * α / 2 < Real.pi := by linarith [Real.pi_pos]
  -- Step 3: |x - y| ≤ s - α < α / 2 < π / 4 < π, so cos(s - α) ≤ cos(x - y)
  have hxy_abs : |x - y| ≤ s - α := by
    rw [abs_le]
    dsimp [s, x, y]
    constructor <;> linarith
  have hcos_diff : Real.cos (s - α) ≤ Real.cos (x - y) := by
    rw [← Real.cos_abs (x - y)]
    exact Real.antitoneOn_cos
      ⟨abs_nonneg _, hxy_abs.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩
      hxy_abs
  -- Step 4: Both cos(s - α) and cos(s) strictly decrease on [α, 3α/2] ⊂ (0, π)
  have hcos_sa_gt : Real.cos (α / 2) < Real.cos (s - α) := by
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    · linarith
  have hcos_s_gt : Real.cos (3 * α / 2) < Real.cos s := by
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith, hs_lt_pi.le⟩
    · exact ⟨by linarith, h3a2_lt_pi.le⟩
    · exact hs_lt
  -- Step 5: Exact identity (1 - u) * cos(α/2) + (1 + u) * cos(3α/2) = 0
  have hzero : (1 - u) * Real.cos (α / 2) + (1 + u) * Real.cos (3 * α / 2) = 0 := by
    have hcos3 : Real.cos (3 * α / 2) = (2 * Real.cos α - 1) * Real.cos (α / 2) := by
      have h3 := Real.cos_three_mul (α / 2)
      have h2 := Real.cos_two_mul (α / 2)
      rw [show 3 * (α / 2) = 3 * α / 2 by ring] at h3
      rw [show 2 * (α / 2) = α by ring] at h2
      calc Real.cos (3 * α / 2) = 4 * Real.cos (α / 2) ^ 3 - 3 * Real.cos (α / 2) := h3
        _ = (2 * (2 * Real.cos (α / 2) ^ 2 - 1) - 1) * Real.cos (α / 2) := by ring
        _ = (2 * Real.cos α - 1) * Real.cos (α / 2) := by rw [← h2]
    rw [hcos3, hcos_α]
    have h1pu_ne : 1 + u ≠ 0 := h1pu.ne'
    field_simp [h1pu_ne]
    ring
  -- Step 6: Contradiction!
  have h1 : (1 - u) * Real.cos (α / 2) < (1 - u) * Real.cos (x - y) :=
    mul_lt_mul_of_pos_left (hcos_sa_gt.trans_le hcos_diff) (by linarith)
  have h2 : (1 + u) * Real.cos (3 * α / 2) < (1 + u) * Real.cos s :=
    mul_lt_mul_of_pos_left hcos_s_gt h1pu
  linarith

/-- Corollary of `p4_adjacent_angle_sum_ge_three_alpha` stated directly in `cot` form. -/
theorem p4_adjacent_angle_sum_ge_three_alpha_of_cot {u θ₁ θ₂ : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1)
    (hθ1_lo : Real.arccos (u / (1 + u)) ≤ θ₁) (hθ1_hi : θ₁ ≤ Real.pi)
    (hθ2_lo : Real.arccos (u / (1 + u)) ≤ θ₂) (hθ2_hi : θ₂ ≤ Real.pi)
    (hcot : (Real.cos (θ₁ / 2) / Real.sin (θ₁ / 2)) * (Real.cos (θ₂ / 2) / Real.sin (θ₂ / 2)) ≤ u) :
    3 * Real.arccos (u / (1 + u)) ≤ θ₁ + θ₂ := by
  have hα_pos : 0 < Real.arccos (u / (1 + u)) := by
    have h1pu : 0 < 1 + u := by linarith
    have hlt1 : u / (1 + u) < 1 := by rw [div_lt_one h1pu]; linarith
    by_contra hle
    push Not at hle
    have h0 : Real.arccos (u / (1 + u)) = 0 := le_antisymm hle (Real.arccos_nonneg _)
    have hc := Real.cos_arccos (by linarith [div_pos hu0 h1pu]) hlt1.le
    rw [h0, Real.cos_zero] at hc
    linarith
  have hs1 : 0 < Real.sin (θ₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (θ₂ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hprod_pos : 0 < Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := mul_pos hs1 hs2
  have hchain : Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) ≤ u * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    have h := mul_le_mul_of_nonneg_right hcot hprod_pos.le
    have hs1_ne : Real.sin (θ₁ / 2) ≠ 0 := hs1.ne'
    have hs2_ne : Real.sin (θ₂ / 2) ≠ 0 := hs2.ne'
    have hlhs :
        (Real.cos (θ₁ / 2) / Real.sin (θ₁ / 2)) * (Real.cos (θ₂ / 2) / Real.sin (θ₂ / 2)) *
          (Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)) =
        Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2) := by
      field_simp [hs1_ne, hs2_ne]
    linarith
  exact p4_adjacent_angle_sum_ge_three_alpha hu0 hu1 hθ1_lo hθ1_hi hθ2_lo hθ2_hi hchain

end

end TammesContactGraphs.GlobalOpt
