import LeanGeodesy.Spherical.Packing
import LeanGeodesy.Spherical.Topology
import LeanGeodesy.Spherical.CapAreaAll
import LeanGeodesy.Spherical.Legendre16
import TammesContactGraphs.Danzer17.Separation

/-!
# Global Optimum Attainment, M3 Lower Bound, and Universal Upper Bounds for Tammes N = 17

Establishes the foundation for Mission M5 with strict quantifier discipline:

1. **Global attainment (`∃` optimal 17-point packing)**:
   Defines `tammes17` and `uOpt17 = Real.cos tammes17` via `Geodesy.Spherical.exists_optimal_packing`
   and proves `exists_optimal_tammes17 : ∃ p, IsOptimal17 p`.
2. **M3 connection and ultimate goal equivalence**:
   Connects `Danzer17.X_D` to `arccos uD ≤ tammes17` (`uOpt17 ≤ uD`), and proves
   `ultimate_goal_iff_tammes17_eq`: resolving `∀ X : Fin 17 → E3, (∀ i, ‖X i‖ = 1) → ∃ i ≠ j, uD ≤ ⟪X i, X j⟫`
   is equivalent to proving `tammes17 = Real.arccos Danzer17.uD`.
3. **Universal (`∀`) upper bounds on `T(17)`**:
   * **Spherical cap-area upper bound** (`cap_area_upper_bound_17`):
     `∀ p θ, 0 ≤ θ → θ ≤ π → IsSeparated p θ → θ ≤ arccos (161 / 289)` (`≈ 56.1450°`).
   * **Delsarte degree-11 (`≤ 16`) universal bound** (`delsarte11_no_code_17`):
     Uses `Geodesy.Spherical.bachocVallentin_cheb_bound_with_legendre16` (zero 3-point matrix `d = 0`,
     zero float/SDP axioms) with an exact rational factored polynomial at `s = 3/5`, proving
     `∀ p : Fin 17 → UnitSphere, ¬ IsSphericalCode p (3 / 5)` and hence
     `tammes17 < Real.arccos (3 / 5)` (`≈ 53.1301°`), i.e. `3 / 5 < uOpt17`.
   * Derives `Real.pi / 4 < tammes17` (`8 * tammes17 > 2π`) and `tammes17 < Real.pi / 3`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Geodesy.Spherical MeasureTheory

/-- Transport a unit-norm `17`-point configuration in `E3` to `Fin 17 → UnitSphere`. -/
def toUnitSphere {n : ℕ} (x : Fin n → Danzer17.E3) (hx : ∀ i, ‖x i‖ = 1) :
    Fin n → UnitSphere :=
  fun i => ⟨x i, hx i⟩

/-- Forget unit-norm proofs to obtain `Fin n → E3`. -/
def fromUnitSphere {n : ℕ} (p : Fin n → UnitSphere) : Fin n → Danzer17.E3 :=
  fun i => (p i).1

/-- Danzer's `17`-point M3 configuration packaged as points on `UnitSphere`. -/
def XDUnit : Fin 17 → UnitSphere :=
  toUnitSphere Danzer17.X_D Danzer17.X_D_norm

theorem optimalPacking17_exists :
    ∃ p : Fin 17 → UnitSphere,
      ∀ q : Fin 17 → UnitSphere, minGeoDist (by decide) q ≤ minGeoDist (by decide) p :=
  exists_optimal_packing (by decide)

/-- Chosen global maximizer of `minGeoDist` over `17`-point spherical configurations. -/
def optimalPacking17Witness : Fin 17 → UnitSphere :=
  Classical.choose optimalPacking17_exists

/-- The exact Tammes optimum `T(17)` on `S²` (in radians). -/
def tammes17 : ℝ :=
  minGeoDist (by decide) optimalPacking17Witness

/-- Optimal inner-product cosine threshold `uOpt17 = cos T(17)`. -/
def uOpt17 : ℝ :=
  Real.cos tammes17

/-- Predicate asserting that `p : Fin 17 → UnitSphere` globally attains `tammes17`. -/
def IsOptimal17 (p : Fin 17 → UnitSphere) : Prop :=
  minGeoDist (by decide) p = tammes17

theorem minGeoDist_le_tammes17 (q : Fin 17 → UnitSphere) :
    minGeoDist (by decide) q ≤ tammes17 :=
  Classical.choose_spec optimalPacking17_exists q

theorem exists_optimal_tammes17 :
    ∃ p : Fin 17 → UnitSphere, IsOptimal17 p :=
  ⟨optimalPacking17Witness, rfl⟩

theorem isOptimal17_iff_minGeoDist_ge (p : Fin 17 → UnitSphere) :
    IsOptimal17 p ↔ tammes17 ≤ minGeoDist (by decide) p :=
  ⟨fun h => h.ge, fun h => le_antisymm (minGeoDist_le_tammes17 p) h⟩

theorem isOptimal17_iff_isSeparated (p : Fin 17 → UnitSphere) :
    IsOptimal17 p ↔ IsSeparated p tammes17 := by
  rw [isOptimal17_iff_minGeoDist_ge, le_minGeoDist_iff]

theorem geoDist_XDUnit_ge :
    ∀ i j : Fin 17, i ≠ j → Real.arccos Danzer17.uD ≤ geoDist (XDUnit i) (XDUnit j) := by
  intro i j hij
  exact Danzer17.X_D_angle_ge_arccos hij

theorem arccos_uD_le_tammes17 : Real.arccos Danzer17.uD ≤ tammes17 := by
  have hsep : IsSeparated XDUnit (Real.arccos Danzer17.uD) := geoDist_XDUnit_ge
  exact ((le_minGeoDist_iff (by decide) XDUnit _).2 hsep).trans (minGeoDist_le_tammes17 XDUnit)

private theorem uD_mem_ID_bounds :
    (157 / 250 : ℝ) ≤ Danzer17.uD ∧ Danzer17.uD ≤ 629 / 1000 := by
  simpa [Danzer17.I_D, Danzer17.ID_lo, Danzer17.ID_hi] using Danzer17.uD_mem_ID

theorem tammes17_pos : 0 < tammes17 := by
  have hlt1 : Danzer17.uD < 1 := by linarith [uD_mem_ID_bounds.2]
  have harc_pos : 0 < Real.arccos Danzer17.uD := Real.arccos_pos.mpr hlt1
  exact lt_of_lt_of_le harc_pos arccos_uD_le_tammes17

theorem tammes17_lt_pi_div_two : tammes17 < Real.pi / 2 := by
  obtain ⟨p, hp⟩ := exists_optimal_tammes17
  have hsep : IsSeparated p tammes17 := (isOptimal17_iff_isSeparated p).mp hp
  exact isSeparated_lt_pi_div_two_of_seven_le (by decide : 7 ≤ 17) hsep

theorem tammes17_le_pi : tammes17 ≤ Real.pi := by
  linarith [tammes17_lt_pi_div_two, Real.pi_pos]

theorem arccos_uOpt17 : Real.arccos uOpt17 = tammes17 :=
  Real.arccos_cos tammes17_pos.le tammes17_le_pi

theorem isOptimal17_iff_isSphericalCode (p : Fin 17 → UnitSphere) :
    IsOptimal17 p ↔ IsSphericalCode p uOpt17 := by
  rw [isOptimal17_iff_isSeparated, isSeparated_iff_isSphericalCode p tammes17_pos.le tammes17_le_pi]
  rfl

theorem uOpt17_le_uD : uOpt17 ≤ Danzer17.uD := by
  have huD1 : -1 ≤ Danzer17.uD := by linarith [uD_mem_ID_bounds.1]
  have huD2 : Danzer17.uD ≤ 1 := by linarith [uD_mem_ID_bounds.2]
  have hcos := Real.antitoneOn_cos
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    ⟨tammes17_pos.le, tammes17_le_pi⟩
    arccos_uD_le_tammes17
  rw [Real.cos_arccos huD1 huD2] at hcos
  exact hcos

theorem danzer17_optimal_iff_tammes17_eq :
    (∀ (p : Fin 17 → UnitSphere) (θ : ℝ), IsSeparated p θ → θ ≤ Real.arccos Danzer17.uD) ↔
      tammes17 = Real.arccos Danzer17.uD := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_optimal_tammes17
    exact le_antisymm (h p tammes17 ((isOptimal17_iff_isSeparated p).mp hp)) arccos_uD_le_tammes17
  · intro heq p θ hsep
    have hle : θ ≤ tammes17 := ((le_minGeoDist_iff (by decide) p θ).2 hsep).trans (minGeoDist_le_tammes17 p)
    rwa [← heq]

/-- Equivalence between `tammes17 = arccos uD` and the universal `N = 17` packing bound. -/
theorem ultimate_goal_iff_tammes17_eq :
    (∀ X : Fin 17 → Danzer17.E3, (∀ i, ‖X i‖ = 1) →
        ∃ i j : Fin 17, i ≠ j ∧ Danzer17.uD ≤ ⟪X i, X j⟫) ↔
      tammes17 = Real.arccos Danzer17.uD := by
  constructor
  · intro h
    apply le_antisymm _ arccos_uD_le_tammes17
    obtain ⟨p, hp⟩ := exists_optimal_tammes17
    have hsep : IsSeparated p tammes17 := (isOptimal17_iff_isSeparated p).mp hp
    obtain ⟨i, j, hij, hge⟩ := h (fromUnitSphere p) (fun k => (p k).2)
    have hangle : geoDist (p i) (p j) ≤ Real.arccos Danzer17.uD := by
      rw [geoDist_eq_arccos_inner]
      exact Real.arccos_le_arccos hge
    exact (hsep i j hij).trans hangle
  · intro heq X hX
    let p : Fin 17 → UnitSphere := toUnitSphere X hX
    have hlt1 : Danzer17.uD < 1 := by linarith [uD_mem_ID_bounds.2]
    have hm1 : -1 ≤ Danzer17.uD := by linarith [uD_mem_ID_bounds.1]
    have hnot : ¬ ∀ i j : Fin 17, i ≠ j → ⟪X i, X j⟫ < Danzer17.uD := by
      intro hlt
      have hcode : IsSphericalCode p Danzer17.uD := fun i j hij => (hlt i j hij).le
      have hmin : Real.arccos Danzer17.uD < minGeoDist (by decide) p := by
        obtain ⟨ij, hij_mem, hij_eq⟩ :=
          Finset.exists_mem_eq_inf' (offDiagPairs_nonempty (by decide : 2 ≤ 17))
            fun ij => geoDist (p ij.1) (p ij.2)
        have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij_mem).2
        change minGeoDist (by decide) p = geoDist (p ij.1) (p ij.2) at hij_eq
        rw [hij_eq, geoDist_eq_arccos_inner]
        exact Real.arccos_lt_arccos (neg_one_le_inner (p ij.1) (p ij.2)) (hlt ij.1 ij.2 hne) hlt1.le
      have hle := minGeoDist_le_tammes17 p
      linarith [heq]
    push Not at hnot
    exact hnot

/-! ## Universal (`∀`) Verified Upper Bounds on `T(17)` -/

/-- Universal (`∀`) spherical cap-area upper bound: `θ ≤ arccos (161 / 289)` (`≈ 56.1450°`). -/
theorem cap_area_upper_bound_17 :
    ∀ (p : Fin 17 → UnitSphere) (θ : ℝ),
      0 ≤ θ → θ ≤ Real.pi → IsSeparated p θ → θ ≤ Real.arccos (161 / 289) := by
  intro p θ hθ0 hθπ hsep
  have hdisj : Pairwise fun i j : Fin 17 =>
      Disjoint (openCap (p i) (θ / 2)) (openCap (p j) (θ / 2)) :=
    (isSeparated_iff_pairwise_disjoint_openCap p hθπ).mp hsep
  have hmeas : ∀ i : Fin 17, MeasurableSet (openCap (p i) (θ / 2)) := fun i =>
    measurableSet_openCap (p i) (θ / 2)
  have hunion_eq :
      surfaceAreaMeasure (⋃ i : Fin 17, openCap (p i) (θ / 2)) =
        ∑' i : Fin 17, surfaceAreaMeasure (openCap (p i) (θ / 2)) :=
    measure_iUnion hdisj hmeas
  have hcap_eq : ∀ i : Fin 17,
      surfaceAreaMeasure (openCap (p i) (θ / 2)) =
        ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (θ / 2))) := fun i =>
    surfaceAreaMeasure_openCap_ennreal (by linarith) (by linarith)
  have hsum_le :
      (17 : ℝ) * (2 * Real.pi * (1 - Real.cos (θ / 2))) ≤ 4 * Real.pi := by
    have hmono : surfaceAreaMeasure (⋃ i : Fin 17, openCap (p i) (θ / 2)) ≤
        surfaceAreaMeasure Set.univ :=
      measure_mono (Set.subset_univ _)
    have hreal := ENNReal.toReal_mono (surfaceAreaMeasure_apply_lt_top Set.univ).ne hmono
    have hnn : 0 ≤ 2 * Real.pi * (1 - Real.cos (θ / 2)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
    have h4pi : 0 ≤ 4 * Real.pi := by positivity
    rw [hunion_eq, tsum_fintype, Finset.sum_congr rfl (fun i _ => hcap_eq i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      surfaceAreaMeasure_univ_ennreal, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal h4pi] at hreal
    exact hreal
  have hcos_half : 15 / 17 ≤ Real.cos (θ / 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hcos_theta : (161 / 289 : ℝ) ≤ Real.cos θ := by
    have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    have hsq : (15 / 17 : ℝ) ^ 2 ≤ Real.cos (θ / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hcos_half 2
    linarith
  calc θ = Real.arccos (Real.cos θ) := (Real.arccos_cos hθ0 hθπ).symm
    _ ≤ Real.arccos (161 / 289) := Real.arccos_le_arccos hcos_theta

/-- Specialization of `Geodesy.Spherical.bachocVallentin_cheb_bound_with_legendre16`
to pure two-point Delsarte LP bounds (`d = 0, F = 0`). -/
theorem delsarte16_bound {n : ℕ} {s : ℝ} {p : Fin n → UnitSphere}
    (c2 : Fin 16 → ℝ) (hc2 : ∀ k, 0 ≤ c2 k)
    (h2 : ∀ t, -1 ≤ t → t ≤ s → ∑ k : Fin 16, c2 k * legendreP16 (k.val + 1) t ≤ -1)
    (hp : IsSphericalCode p s) :
    (n : ℝ) ≤ 1 + ∑ k : Fin 16, c2 k := by
  let F : (k : Fin 1) → Matrix (Fin (0 - k.val + 1)) (Fin (0 - k.val + 1)) ℝ := fun _ => 0
  have hF : ∀ k : Fin 1, (F k).PosSemidef := fun _ => Matrix.PosSemidef.zero
  have hG2 : ∀ t : ℝ, bvChebG2Unaug F t = 0 := fun t => by
    simp [bvChebG2Unaug, F]
  have hG3 : ∀ u v t : ℝ, InThreePointDomain s u v t → sym3 (bvChebG3Unaug F) u v t ≤ 0 := by
    intro u v t _
    simp [sym3, bvChebG3Unaug, F]
  have hbound := bachocVallentin_cheb_bound_with_legendre16 (d := 0) F hF c2 hc2
    (fun t ht1 hts => by rw [hG2 t, zero_add]; exact h2 t ht1 hts) hG3 hp
  simpa [F] using hbound

/-- Rational Delsarte degree-11 coefficients for `s = 3 / 5`, generated by
`scripts/verify_m5_certificates.py`. -/
private def delsarte17Coeffs (k : Fin 16) : ℝ :=
  match k.1 with
  | 0 => 41001207365262019225 / 14670224471921633173
  | 1 => 56581186066379563850 / 14670224471921633173
  | 2 => 172255372947101461850 / 44010673415764899519
  | 3 => 42720766227576180000 / 14670224471921633173
  | 4 => 1162635919352022500000 / 748181448068003291823
  | 5 => 7743507393500000000 / 19184139694051366457
  | 6 => 19230259825000000000 / 4738482504430687514879
  | 7 => 1795136000000000000 / 278734264966511030287
  | 8 => 43768000000000000000 / 249393816022667763941
  | 9 => 756000000000000000000 / 4738482504430687514879
  | 10 => 440000000000000000000 / 4738482504430687514879
  | _ => 0

private def delsarte17NormFactor : ℝ :=
  36093750000000000000 / 1128478805532433321

private def delsarte17Factored (t : ℝ) : ℝ :=
  (3 / 5 - t) * (t + 87 / 100) ^ 2 * (t + 7 / 10) ^ 2 * (t + 6 / 25) ^ 2 *
    (t - 1 / 100) ^ 2 * ((t - 21 / 20) ^ 2 + (29 / 100) ^ 2)

private theorem delsarte17Coeffs_nonneg : ∀ k : Fin 16, 0 ≤ delsarte17Coeffs k := by
  intro k
  fin_cases k <;> norm_num [delsarte17Coeffs]

private theorem delsarte17_sum_lt : 1 + ∑ k : Fin 16, delsarte17Coeffs k < (17 : ℝ) := by
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, delsarte17Coeffs]
  norm_num

private theorem delsarte17_poly_id (t : ℝ) :
    1 + ∑ k : Fin 16, delsarte17Coeffs k * legendreP16 (k.val + 1) t =
      -(delsarte17NormFactor * delsarte17Factored t) := by
  simp only [Fin.sum_univ_succ, Fin.val_succ, Fin.val_zero, delsarte17Coeffs,
    delsarte17NormFactor, delsarte17Factored, legendreP16, legendreP12]
  ring

/-- Universal (`∀`) Delsarte degree-11 infeasibility at inner product `3 / 5` (`≈ 53.1301°`):
no `17`-point spherical code has all pairwise angles `≥ arccos (3 / 5)`. -/
theorem delsarte11_no_code_17 : ∀ p : Fin 17 → UnitSphere, ¬ IsSphericalCode p (3 / 5) := by
  intro p hp
  have hpoly : ∀ t : ℝ, -1 ≤ t → t ≤ 3 / 5 →
      ∑ k : Fin 16, delsarte17Coeffs k * legendreP16 (k.val + 1) t ≤ -1 := by
    intro t _ hts
    have hst : 0 ≤ (3 / 5 : ℝ) - t := sub_nonneg.mpr hts
    have hfac : 0 ≤ delsarte17NormFactor * delsarte17Factored t := by
      dsimp [delsarte17NormFactor, delsarte17Factored]
      positivity
    linarith [delsarte17_poly_id t]
  have hle := delsarte16_bound delsarte17Coeffs delsarte17Coeffs_nonneg hpoly hp
  norm_cast at hle
  linarith [delsarte17_sum_lt]

/-- Universal (`∀`) strict upper bound `tammes17 < arccos (3 / 5)` (`≈ 53.1301°`). -/
theorem tammes17_lt_arccos_three_fifths : tammes17 < Real.arccos (3 / 5) := by
  by_contra hge
  push Not at hge
  obtain ⟨p, hp⟩ := exists_optimal_tammes17
  have hsep_th : IsSeparated p (Real.arccos (3 / 5)) := fun i j hij =>
    hge.trans (((isOptimal17_iff_isSeparated p).mp hp) i j hij)
  have h0 : 0 ≤ Real.arccos (3 / 5 : ℝ) := Real.arccos_nonneg _
  have hpi : Real.arccos (3 / 5 : ℝ) ≤ Real.pi := Real.arccos_le_pi _
  have hcode : IsSphericalCode p (3 / 5) := by
    rw [isSeparated_iff_isSphericalCode p h0 hpi, Real.cos_arccos (by norm_num) (by norm_num)] at hsep_th
    exact hsep_th
  exact delsarte11_no_code_17 p hcode

theorem three_fifths_lt_uOpt17 : (3 / 5 : ℝ) < uOpt17 := by
  have hcos := Real.strictAntiOn_cos
    ⟨tammes17_pos.le, tammes17_le_pi⟩
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    tammes17_lt_arccos_three_fifths
  rwa [Real.cos_arccos (by norm_num) (by norm_num)] at hcos

/-- Certified rational bounds on `uOpt17 = cos tammes17`. -/
theorem uOpt17_bounds :
    (3 / 5 : ℝ) < uOpt17 ∧ uOpt17 ≤ Danzer17.uD ∧
      (157 / 250 : ℝ) ≤ Danzer17.uD ∧ Danzer17.uD ≤ 629 / 1000 :=
  ⟨three_fifths_lt_uOpt17, uOpt17_le_uD, uD_mem_ID_bounds.1, uD_mem_ID_bounds.2⟩

/-- `π / 4 < tammes17` (hence `8 * tammes17 > 2π`, so convex faces of perimeter `< 2π`
have at most `7` sides). -/
theorem pi_div_four_lt_tammes17 : Real.pi / 4 < tammes17 := by
  have hcos4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have huD_lt : Danzer17.uD < Real.sqrt 2 / 2 := by
    have h1 : (629 / 1000 : ℝ) < Real.sqrt 2 / 2 := by
      have hsq : ((629 / 500 : ℝ)) ^ 2 < 2 := by norm_num
      have h2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact uD_mem_ID_bounds.2.trans_lt h1
  have hu_lt : uOpt17 < Real.cos (Real.pi / 4) := by
    rw [hcos4]
    exact uOpt17_le_uD.trans_lt huD_lt
  have harc := Real.arccos_lt_arccos (by linarith [three_fifths_lt_uOpt17]) hu_lt (Real.cos_le_one _)
  rw [arccos_uOpt17, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
  exact harc

/-- `tammes17 < π / 3`. -/
theorem tammes17_lt_pi_div_three : tammes17 < Real.pi / 3 := by
  have hlt : Real.cos (Real.pi / 3) < uOpt17 := by
    rw [Real.cos_pi_div_three]
    linarith [three_fifths_lt_uOpt17]
  have hcos_le1 : uOpt17 ≤ 1 := Real.cos_le_one tammes17
  have hm1 : (-1 : ℝ) ≤ Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    norm_num
  have harc := Real.arccos_lt_arccos hm1 hlt hcos_le1
  rw [arccos_uOpt17, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])] at harc
  exact harc

end

end TammesContactGraphs.GlobalOpt
