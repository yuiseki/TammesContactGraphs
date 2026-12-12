import TammesContactGraphs.Danzer17.LocalOpt

/-!
# M7b Track F — Danzer Boundary Closure & Certificate Soundness Primitives

Kernel-verified Lean 4 theorems reducing the Trusted Computing Base (TCB) of the M7b
certified residual closure pipeline (`m2-v3.0`):

1. **Track C3/C4 — Danzer Boundary Gram-Ball Closure (`danzer17_gram_ball_no_strict_improvement`)**:
   Directly connects M4's kernel-verified local optimality theorem
   (`Danzer17.danzer17_gram_bridge_local_optimality`, with `deltaGramDanzer = 1 / 2000000`)
   to the `TNODE_DANZER_BALL` certificate leaf of the M7b residual solver:
   - `danzer17_inner_0_1`: `⟪X_D 0, X_D 1⟫ = uD`.
   - `danzer17_gram_ball_equiv_XD`: any 17-point unit-sphere code `q` with pairwise inner
     products `≤ uD` whose Gram matrix lies within `deltaGramDanzer` of `X_D ∘ σ` satisfies
     `SameO3Perm q X_D ∧ SameSO3Perm q X_D`.
   - `danzer17_gram_ball_no_strict_improvement`: no 17-point unit-sphere code inside that
     Gram ball can achieve a strictly smaller maximum inner product (`∀ i ≠ j, ⟪q i, q j⟫ < uD`
     is impossible). Hence any spanning subgraph of Danzer's contact graph whose feasible
     sub-box is enclosed inside the Danzer Gram ball is rigorously closed.

2. **Track B / Track F — Exact Rational Interval & Explicit Split-Tree Coverage**:
   - `RatInterval`: exact rational interval `[lo, hi]` with real membership predicate.
   - `RatInterval.mem_bisect`: unconditional coverage of bisection at any rational `m`.
   - `SplitTree` & `SplitTree.sound`: inductive soundness of zero-search explicit binary
     split trees over rational boxes (formalizing `TNODE_SPLIT_U` / `TNODE_SPLIT_ANG`).

3. **Track B3 / Track F — Exact Rational Box-LP Farkas Dual Soundness (`farkas_box_infeasible`)**:
   Directly formalizes the exact GMP `mpq_t` Farkas dual verification used by both
   `S1_angle_lp` and `TNODE_LP_LEAF` in `scripts/verify_m2_strict_mpfr.c`:
   if `y ≥ 0` satisfies `∑ i, y i * b i < ∑ j, min_box(r j, lb j, ub j)` where
   `r j = ∑ i, y i * A i j`, then no real vector `x` satisfies `lb ≤ x ≤ ub` and `A x ≤ b`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open TammesContactGraphs.LocalOpt
open TammesContactGraphs.Danzer17

/-! ## 1. Track C3/C4: Danzer Boundary Gram-Ball Closure -/

/-- Exact contact inner product between vertex `0` (north pole) and vertex `1` in `X_D`. -/
theorem danzer17_inner_0_1 : ⟪X_D 0, X_D 1⟫ = uD := by
  rw [inner_E3_eq, X_D_0, X_D_1]
  simp [mkVec]

/-- Bridge theorem for `TNODE_DANZER_BALL`: any 17-point spherical code `q` with
`⟪q i, q j⟫ ≤ uD` (for all `i ≠ j`) whose Gram matrix lies within `deltaGramDanzer`
(`1 / 2000000`) of `X_D ∘ σ` is rigidly congruent (`O(3)` and `SO(3)`) to `X_D`. -/
theorem danzer17_gram_ball_equiv_XD {q : Fin 17 → LocalOpt.E3}
    (hq : ∀ i, ‖q i‖ = 1)
    (hq_code : ∀ i j : Fin 17, i ≠ j → ⟪q i, q j⟫ ≤ uD)
    (hgram : ∃ σ : Equiv.Perm (Fin 17), ∀ i j : Fin 17,
      |⟪q i, q j⟫ - ⟪X_D (σ i), X_D (σ j)⟫| ≤ deltaGramDanzer) :
    SameO3Perm q X_D ∧ SameSO3Perm q X_D :=
  danzer17_gram_bridge_local_optimality hq hq_code hgram

/-- **Danzer Boundary No-Strict-Improvement Theorem**:
No 17-point unit-sphere configuration `q` inside the `deltaGramDanzer` Gram ball around
`X_D ∘ σ` can strictly improve on Danzer's separation (`∀ i ≠ j, ⟪q i, q j⟫ < uD`).
In particular, any `TNODE_DANZER_BALL` certificate leaf for a spanning subgraph of Danzer's
contact graph rigorously excludes all strictly better codes in that sub-box. -/
theorem danzer17_gram_ball_no_strict_improvement {q : Fin 17 → LocalOpt.E3}
    (hq : ∀ i, ‖q i‖ = 1)
    (hgram : ∃ σ : Equiv.Perm (Fin 17), ∀ i j : Fin 17,
      |⟪q i, q j⟫ - ⟪X_D (σ i), X_D (σ j)⟫| ≤ deltaGramDanzer) :
    ¬ (∀ i j : Fin 17, i ≠ j → ⟪q i, q j⟫ < uD) := by
  intro hstrict
  have hcode : ∀ i j : Fin 17, i ≠ j → ⟪q i, q j⟫ ≤ uD :=
    fun i j hij => (hstrict i j hij).le
  have ⟨hO3, _⟩ := danzer17_gram_bridge_local_optimality hq hcode hgram
  rcases hO3 with ⟨R, σ, hR, hqR⟩
  have hRT : Rᵀ * R = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hR
  have hne : σ.symm 0 ≠ σ.symm 1 := by
    intro heq
    have h01 : (0 : Fin 17) = 1 := σ.symm.injective heq
    exact absurd h01 (by decide)
  have heq : ⟪q (σ.symm 0), q (σ.symm 1)⟫ = uD := by
    rw [hqR (σ.symm 0), hqR (σ.symm 1), inner_actMat_actMat hRT,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact danzer17_inner_0_1
  linarith [hstrict (σ.symm 0) (σ.symm 1) hne]

/-! ## 2. Exact Rational Interval & Explicit Split-Tree Soundness -/

/-- Exact rational closed interval `[lo, hi]`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ

/-- Real membership in a rational interval `[I.lo, I.hi]`. -/
def RatInterval.mem (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Unconditional bisection coverage at any rational midpoint `m`. -/
theorem RatInterval.mem_bisect (I : RatInterval) (m : ℚ) {x : ℝ} (hx : I.mem x) :
    (RatInterval.mk I.lo m).mem x ∨ (RatInterval.mk m I.hi).mem x := by
  rcases le_total x (m : ℝ) with hle | hge
  · left; exact ⟨hx.1, hle⟩
  · right; exact ⟨hge, hx.2⟩

/-- Pointwise membership of a real vector `x : Fin d → ℝ` in a rational box `B : Fin d → RatInterval`. -/
def BoxMem {d : ℕ} (B : Fin d → RatInterval) (x : Fin d → ℝ) : Prop :=
  ∀ k : Fin d, (B k).mem (x k)

/-- Replace coordinate `dim` of box `B` with a sub-interval `J`. -/
def updateBox {d : ℕ} (B : Fin d → RatInterval) (dim : Fin d) (J : RatInterval) :
    Fin d → RatInterval :=
  fun k => if k = dim then J else B k

/-- Explicit finite binary split tree over a `d`-dimensional rational box. -/
inductive SplitTree (d : ℕ) where
  | leaf : SplitTree d
  | split (dim : Fin d) (mid : ℚ) (left right : SplitTree d) : SplitTree d

/-- Zero-search verification predicate: every leaf box is disjoint from feasible set `P`. -/
def SplitTree.Verified {d : ℕ} (P : (Fin d → ℝ) → Prop) :
    (Fin d → RatInterval) → SplitTree d → Prop
  | B, .leaf => ∀ x, BoxMem B x → ¬ P x
  | B, .split dim mid left right =>
      SplitTree.Verified P (updateBox B dim ⟨(B dim).lo, mid⟩) left ∧
      SplitTree.Verified P (updateBox B dim ⟨mid, (B dim).hi⟩) right

/-- **Explicit Split-Tree Soundness**: if a finite split tree is verified for `P` on box `B`,
then no point `x ∈ B` satisfies `P x`. -/
theorem SplitTree.sound {d : ℕ} {P : (Fin d → ℝ) → Prop} :
    ∀ {t : SplitTree d} {B : Fin d → RatInterval},
      t.Verified P B → ∀ x, BoxMem B x → ¬ P x
  | .leaf, _, hV, x, hx => hV x hx
  | .split dim mid left right, B, ⟨hL, hR⟩, x, hx => by
      rcases (B dim).mem_bisect mid (hx dim) with hleft | hright
      · refine SplitTree.sound hL x (fun k => ?_)
        by_cases hk : k = dim
        · subst hk; simp [updateBox, hleft]
        · simp [updateBox, hk, hx k]
      · refine SplitTree.sound hR x (fun k => ?_)
        by_cases hk : k = dim
        · subst hk; simp [updateBox, hright]
        · simp [updateBox, hk, hx k]

/-! ## 3. Exact Rational Box-LP Farkas Dual Soundness (`S1_angle_lp` & `TNODE_LP_LEAF`) -/

/-- Rational box-LP lower bound contribution for dual reduced cost `r_j` on `[lb_j, ub_j]`. -/
def farkasBoxTerm (r lb ub : ℚ) : ℚ :=
  if 0 ≤ r then r * lb else r * ub

theorem farkasBoxTerm_le_mul {r lb ub : ℚ} {x : ℝ}
    (hlb : (lb : ℝ) ≤ x) (hub : x ≤ (ub : ℝ)) :
    (farkasBoxTerm r lb ub : ℝ) ≤ (r : ℝ) * x := by
  unfold farkasBoxTerm
  split_ifs with hr
  · push_cast
    exact mul_le_mul_of_nonneg_left hlb (by exact_mod_cast hr)
  · push_cast
    have hr_neg : (r : ℝ) ≤ 0 := by
      have : r < 0 := lt_of_not_ge hr
      exact_mod_cast this.le
    exact mul_le_mul_of_nonpos_left hub hr_neg

/-- **Exact Rational Box-LP Farkas Soundness**:
If rational multipliers `y : Fin m → ℚ` are nonnegative (`∀ i, 0 ≤ y i`) and the exact
rational inequality
`∑ i, y i * b i < ∑ j, farkasBoxTerm (∑ i, y i * A i j) (lb j) (ub j)`
holds, then NO real vector `x : Fin n → ℝ` can satisfy both the box bounds `lb ≤ x ≤ ub`
and the linear inequalities `A x ≤ b`. -/
theorem farkas_box_infeasible {m n : ℕ}
    (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (lb ub : Fin n → ℚ) (y : Fin m → ℚ)
    (hy : ∀ i, 0 ≤ y i)
    (hcert : (∑ i : Fin m, y i * b i) <
      ∑ j : Fin n, farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j)) :
    ¬ ∃ x : Fin n → ℝ,
        (∀ j : Fin n, (lb j : ℝ) ≤ x j ∧ x j ≤ (ub j : ℝ)) ∧
        (∀ i : Fin m, (∑ j : Fin n, (A i j : ℝ) * x j) ≤ (b i : ℝ)) := by
  rintro ⟨x, hbox, hAx⟩
  -- Upper bound: ∑_i y_i * (A x)_i ≤ ∑_i y_i * b_i
  have h_upper :
      (∑ i : Fin m, (y i : ℝ) * (∑ j : Fin n, (A i j : ℝ) * x j)) ≤
        ∑ i : Fin m, (y i : ℝ) * (b i : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (hAx i) (by exact_mod_cast hy i)
  -- Swap sums: ∑_i y_i * (∑_j A_{ij} x_j) = ∑_j (∑_i y_i A_{ij}) * x_j
  have h_swap :
      (∑ i : Fin m, (y i : ℝ) * (∑ j : Fin n, (A i j : ℝ) * x j)) =
        ∑ j : Fin n, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j := by
    calc (∑ i : Fin m, (y i : ℝ) * (∑ j : Fin n, (A i j : ℝ) * x j))
        = ∑ i : Fin m, ∑ j : Fin n, (y i : ℝ) * ((A i j : ℝ) * x j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ j : Fin n, ∑ i : Fin m, (y i : ℝ) * ((A i j : ℝ) * x j) :=
            Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin m, ((y i : ℝ) * (A i j : ℝ)) * x j := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j := by
            refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  -- Lower bound from box bounds on each coordinate j
  have h_lower :
      (∑ j : Fin n, (farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j) : ℝ)) ≤
        ∑ j : Fin n, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hcast : ((∑ i : Fin m, y i * A i j : ℚ) : ℝ) = ∑ i : Fin m, (y i : ℝ) * (A i j : ℝ) := by
      push_cast; rfl
    rw [← hcast]
    exact farkasBoxTerm_le_mul (hbox j).1 (hbox j).2
  -- Cast the strict rational certificate inequality to ℝ
  have hcert_real :
      (∑ i : Fin m, (y i : ℝ) * (b i : ℝ)) <
        ∑ j : Fin n, (farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j) : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hcert
    simpa only [Rat.cast_sum, Rat.cast_mul] using h
  linarith

end

end TammesContactGraphs.GlobalOpt
