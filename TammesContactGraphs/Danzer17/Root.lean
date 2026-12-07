import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Degree-10 minimal polynomial and unique root for Danzer's 17-point configuration

Proves existence and uniqueness of the algebraic cosine threshold `uD` for Danzer's
conjectured optimal 17-point configuration inside the unified closed rational interval
`I_D = [157/250, 629/1000]` (`[0.628, 0.629]`), and refines `uD` to the tight
12-digit rational bracket `J_D = [628094415070/10^12, 628094415071/10^12] ⊆ I_D`.
-/

namespace TammesContactGraphs.Danzer17

noncomputable section

/-- Minimal polynomial `P_17(u)` for `cos(t_D)` of Danzer's `N = 17` configuration. -/
def P17 (u : ℝ) : ℝ :=
  4 * u ^ 10 - 92 * u ^ 9 + 24 * u ^ 8 + 128 * u ^ 7 - 58 * u ^ 6 - 78 * u ^ 5 +
    35 * u ^ 4 + 32 * u ^ 3 - 4 * u ^ 2 - 6 * u - 1

/-- Formal derivative `P_17'(u)`. -/
def P17Deriv (u : ℝ) : ℝ :=
  40 * u ^ 9 - 828 * u ^ 8 + 192 * u ^ 7 + 896 * u ^ 6 - 348 * u ^ 5 - 390 * u ^ 4 +
    140 * u ^ 3 + 96 * u ^ 2 - 8 * u - 6

/-- Lower endpoint `157 / 250 = 0.628` of the unified interval `I_D`. -/
def ID_lo : ℝ := 157 / 250

/-- Upper endpoint `629 / 1000 = 0.629` of the unified interval `I_D`. -/
def ID_hi : ℝ := 629 / 1000

/-- Unified closed root-isolation interval `I_D = [157/250, 629/1000]`. -/
def I_D : Set ℝ := Set.Icc ID_lo ID_hi

/-- Tight 12-digit rational lower bracket inside `I_D`. -/
def JD_lo : ℝ := 628094415070 / 1000000000000

/-- Tight 12-digit rational upper bracket inside `I_D`. -/
def JD_hi : ℝ := 628094415071 / 1000000000000

/-- Tight rational enclosure interval `J_D ⊆ I_D`. -/
def J_D : Set ℝ := Set.Icc JD_lo JD_hi

theorem hasDerivAt_P17 (u : ℝ) : HasDerivAt P17 (P17Deriv u) u := by
  unfold P17 P17Deriv
  convert
    (((((((((((hasDerivAt_pow 10 u).const_mul 4).sub
      ((hasDerivAt_pow 9 u).const_mul 92)).add
      ((hasDerivAt_pow 8 u).const_mul 24)).add
      ((hasDerivAt_pow 7 u).const_mul 128)).sub
      ((hasDerivAt_pow 6 u).const_mul 58)).sub
      ((hasDerivAt_pow 5 u).const_mul 78)).add
      ((hasDerivAt_pow 4 u).const_mul 35)).add
      ((hasDerivAt_pow 3 u).const_mul 32)).sub
      ((hasDerivAt_pow 2 u).const_mul 4)).sub
      ((hasDerivAt_id u).const_mul 6)).sub_const 1 using 1
  norm_num
  ring

theorem P17Deriv_pos_on_ID {u : ℝ} (hu : u ∈ I_D) : 0 < P17Deriv u := by
  rcases hu with ⟨hlo, hhi⟩
  have hID0 : (0 : ℝ) ≤ ID_lo := by norm_num [ID_lo]
  have hu0 : (0 : ℝ) ≤ u := le_trans hID0 hlo
  have h2u : u ^ 2 ≤ ID_hi ^ 2 := pow_le_pow_left₀ hu0 hhi 2
  have h3l : ID_lo ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hID0 hlo 3
  have h4u : u ^ 4 ≤ ID_hi ^ 4 := pow_le_pow_left₀ hu0 hhi 4
  have h5u : u ^ 5 ≤ ID_hi ^ 5 := pow_le_pow_left₀ hu0 hhi 5
  have h6l : ID_lo ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ hID0 hlo 6
  have h7l : ID_lo ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ hID0 hlo 7
  have h8u : u ^ 8 ≤ ID_hi ^ 8 := pow_le_pow_left₀ hu0 hhi 8
  have h9l : ID_lo ^ 9 ≤ u ^ 9 := pow_le_pow_left₀ hID0 hlo 9
  have hnum : (0 : ℝ) <
      40 * ID_lo ^ 9 - 828 * ID_hi ^ 8 + 192 * ID_lo ^ 7 + 896 * ID_lo ^ 6 -
        348 * ID_hi ^ 5 - 390 * ID_hi ^ 4 + 140 * ID_lo ^ 3 + 96 * ID_lo ^ 2 -
        8 * ID_hi - 6 := by
    norm_num [ID_lo, ID_hi]
  have h2l : ID_lo ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hID0 hlo 2
  unfold P17Deriv
  linarith

theorem P17_strictMonoOn_ID : StrictMonoOn P17 I_D := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ID_lo ID_hi)
  · unfold P17
    fun_prop
  · intro u hu
    rw [(hasDerivAt_P17 u).deriv]
    exact P17Deriv_pos_on_ID (interior_subset hu)

theorem P17_ID_lo_neg : P17 ID_lo < 0 := by
  norm_num [P17, ID_lo]

theorem P17_ID_hi_pos : 0 < P17 ID_hi := by
  norm_num [P17, ID_hi]

theorem exists_root_P17_in_ID : ∃ u ∈ I_D, P17 u = 0 := by
  have hle : ID_lo ≤ ID_hi := by norm_num [ID_lo, ID_hi]
  have hcont : ContinuousOn P17 I_D := by
    unfold P17
    fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (P17 ID_lo) (P17 ID_hi) :=
    ⟨P17_ID_lo_neg.le, P17_ID_hi_pos.le⟩
  exact intermediate_value_Icc hle hcont h0

/-- Primary root existence and uniqueness statement on the unified interval `I_D`. -/
theorem existsUnique_root_P17_in_ID :
    ∃! u : ℝ, (157 / 250 : ℝ) ≤ u ∧ u ≤ (629 / 1000 : ℝ) ∧ P17 u = 0 := by
  rcases exists_root_P17_in_ID with ⟨u, hu, hP⟩
  refine ⟨u, ⟨hu.1, hu.2, hP⟩, ?_⟩
  rintro v ⟨hv1, hv2, hvP⟩
  exact P17_strictMonoOn_ID.injOn ⟨hv1, hv2⟩ hu (hvP.trans hP.symm)

/-- The unique algebraic cosine root `u_D` in `I_D = [157/250, 629/1000]`. -/
noncomputable def uD : ℝ := Classical.choose exists_root_P17_in_ID

theorem uD_mem_ID : uD ∈ I_D := (Classical.choose_spec exists_root_P17_in_ID).1

theorem P17_uD : P17 uD = 0 := (Classical.choose_spec exists_root_P17_in_ID).2

theorem uD_unique {u : ℝ} (hu : u ∈ I_D) (hP : P17 u = 0) : u = uD :=
  P17_strictMonoOn_ID.injOn hu uD_mem_ID (hP.trans P17_uD.symm)

theorem P17_JD_lo_neg : P17 JD_lo < 0 := by
  norm_num [P17, JD_lo]

theorem P17_JD_hi_pos : 0 < P17 JD_hi := by
  norm_num [P17, JD_hi]

theorem JD_lo_mem_ID : JD_lo ∈ I_D := by
  norm_num [I_D, ID_lo, ID_hi, JD_lo]

theorem JD_hi_mem_ID : JD_hi ∈ I_D := by
  norm_num [I_D, ID_lo, ID_hi, JD_hi]

/-- Corollary from monotonicity on `I_D`: `uD` lies in the tight bracket `J_D`. -/
theorem uD_mem_JD : uD ∈ J_D := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hlt_P : P17 uD < P17 JD_lo := P17_strictMonoOn_ID uD_mem_ID JD_lo_mem_ID hlt
    linarith [P17_uD, P17_JD_lo_neg]
  · by_contra hlt
    push Not at hlt
    have hlt_P : P17 JD_hi < P17 uD := P17_strictMonoOn_ID JD_hi_mem_ID uD_mem_ID hlt
    linarith [P17_uD, P17_JD_hi_pos]

end

end TammesContactGraphs.Danzer17
