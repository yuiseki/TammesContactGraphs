import TammesContactGraphs.GlobalOpt.M7bBoundaryAndCert
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# M7c Track D — Contraction-Based Certified Closure Soundness Primitives

Kernel-verified Lean 4 theorems reducing the Trusted Computing Base (TCB) of the M7c
contraction-based residual closure pipeline (`m2-v4.0`):

1. **Exact Rational LP-OBBT Bound Soundness (`farkas_box_upper_bound`, `farkas_box_lower_bound`)**:
   Formalizes `TNODE_CONTRACT_LP_BOUND` (`"t":"B"`): a nonnegative rational dual vector
   `y : Fin m → ℚ` certifies a sound tighter upper or lower bound on coordinate `k0` for
   every real point `x` satisfying `lb ≤ x ≤ ub` and `A x ≤ b`.

2. **Krawczyk / Mean-Value Operator Solution Preservation (`krawczyk_preserves_zero`)**:
   Formalizes `TNODE_CONTRACT_KRAWCZYK` (`"t":"K"`): if `F(x) = 0` for `x ∈ X` and a
   mean-value Jacobian `J` satisfies `F(x) - F(c) = J (x - c)` with the Krawczyk image
   `c - Y F(c) + (I - Y J)(x - c)` enclosed in `K`, then `x ∈ K`.

3. **Empty Intersection Refutation (`empty_intersection_refutes`)**:
   Formalizes `TNODE_CONTRACT_EMPTY` (`"t":"E"`): if a solution-preserving contraction
   produces a box `K` disjoint from `X` in some coordinate `i`, then `X` contains no
   solution.

4. **Mixed Split + Contraction Proof-Tree Soundness (`ContractSplitTree.sound`)**:
   Inductive soundness of finite proof trees combining exact bisection (`U`, `A`) and
   solution-preserving contractions (`B`, `G`, `K`, `E`).

5. **4-Point Spherical Gram Determinant Necessity (`gram4_det_eq_zero`)**:
   Formalizes `TNODE_CONTRACT_GRAM` (`"t":"G"`): for any four vectors `v : Fin 4 → E3`,
   the 4x4 Gram matrix `G i j = ⟪v i, v j⟫` satisfies `G.det = 0`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open TammesContactGraphs.LocalOpt

/-! ## 1. Exact Rational LP-OBBT Bound Soundness (`TNODE_CONTRACT_LP_BOUND`) -/

/-- **Exact Rational LP-OBBT Upper-Bound Soundness**:
If `y ≥ 0` and for coordinate `k0` the reduced cost `r k0 = ∑ i, y i * A i k0` satisfies
`r k0 > 0`, and
`∑ i, y i * b i - ∑ j ≠ k0, farkasBoxTerm (∑ i, y i * A i j) (lb j) (ub j) ≤ r k0 * B`,
then every real `x` satisfying `lb ≤ x ≤ ub` and `A x ≤ b` satisfies `x k0 ≤ B`. -/
theorem farkas_box_upper_bound {m n : ℕ}
    (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (lb ub : Fin n → ℚ) (y : Fin m → ℚ)
    (k0 : Fin n) (B : ℚ)
    (hy : ∀ i, 0 ≤ y i)
    (hrpos : 0 < ∑ i : Fin m, y i * A i k0)
    (hcert : (∑ i : Fin m, y i * b i) -
      ∑ j ∈ Finset.univ.erase k0, farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j)
      ≤ (∑ i : Fin m, y i * A i k0) * B) :
    ∀ x : Fin n → ℝ,
      (∀ j : Fin n, (lb j : ℝ) ≤ x j ∧ x j ≤ (ub j : ℝ)) →
      (∀ i : Fin m, (∑ j : Fin n, (A i j : ℝ) * x j) ≤ (b i : ℝ)) →
      x k0 ≤ (B : ℝ) := by
  intro x hbox hAx
  have h_upper :
      (∑ i : Fin m, (y i : ℝ) * (∑ j : Fin n, (A i j : ℝ) * x j)) ≤
        ∑ i : Fin m, (y i : ℝ) * (b i : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (hAx i) (by exact_mod_cast hy i)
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
  have h_split :
      (∑ j : Fin n, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j) =
        (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * x k0 +
        ∑ j ∈ Finset.univ.erase k0, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ k0)).symm
  have h_rest :
      (∑ j ∈ Finset.univ.erase k0,
          (farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j) : ℝ)) ≤
        ∑ j ∈ Finset.univ.erase k0, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hcast : ((∑ i : Fin m, y i * A i j : ℚ) : ℝ) = ∑ i : Fin m, (y i : ℝ) * (A i j : ℝ) := by
      push_cast; rfl
    rw [← hcast]
    exact farkasBoxTerm_le_mul (hbox j).1 (hbox j).2
  have hcert_real :
      (∑ i : Fin m, (y i : ℝ) * (b i : ℝ)) -
        (∑ j ∈ Finset.univ.erase k0,
          (farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j) : ℝ)) ≤
        (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * (B : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hcert
    simpa only [Rat.cast_sub, Rat.cast_sum, Rat.cast_mul] using h
  have hrpos_real : 0 < ∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hrpos
    simpa only [Rat.cast_zero, Rat.cast_sum, Rat.cast_mul] using h
  have hmul : (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * x k0 ≤
      (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * (B : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left hmul hrpos_real

/-- **Exact Rational LP-OBBT Lower-Bound Soundness**:
If `y ≥ 0` and for coordinate `k0` the reduced cost `r k0 = ∑ i, y i * A i k0` satisfies
`r k0 < 0`, and
`∑ i, y i * b i - ∑ j ≠ k0, farkasBoxTerm (∑ i, y i * A i j) (lb j) (ub j) ≤ r k0 * B`,
then every real `x` satisfying `lb ≤ x ≤ ub` and `A x ≤ b` satisfies `B ≤ x k0`. -/
theorem farkas_box_lower_bound {m n : ℕ}
    (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (lb ub : Fin n → ℚ) (y : Fin m → ℚ)
    (k0 : Fin n) (B : ℚ)
    (hy : ∀ i, 0 ≤ y i)
    (hrneg : ∑ i : Fin m, y i * A i k0 < 0)
    (hcert : (∑ i : Fin m, y i * b i) -
      ∑ j ∈ Finset.univ.erase k0, farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j)
      ≤ (∑ i : Fin m, y i * A i k0) * B) :
    ∀ x : Fin n → ℝ,
      (∀ j : Fin n, (lb j : ℝ) ≤ x j ∧ x j ≤ (ub j : ℝ)) →
      (∀ i : Fin m, (∑ j : Fin n, (A i j : ℝ) * x j) ≤ (b i : ℝ)) →
      (B : ℝ) ≤ x k0 := by
  intro x hbox hAx
  have h_upper :
      (∑ i : Fin m, (y i : ℝ) * (∑ j : Fin n, (A i j : ℝ) * x j)) ≤
        ∑ i : Fin m, (y i : ℝ) * (b i : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (hAx i) (by exact_mod_cast hy i)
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
  have h_split :
      (∑ j : Fin n, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j) =
        (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * x k0 +
        ∑ j ∈ Finset.univ.erase k0, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j := by
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ k0)).symm
  have h_rest :
      (∑ j ∈ Finset.univ.erase k0,
          (farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j) : ℝ)) ≤
        ∑ j ∈ Finset.univ.erase k0, (∑ i : Fin m, (y i : ℝ) * (A i j : ℝ)) * x j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hcast : ((∑ i : Fin m, y i * A i j : ℚ) : ℝ) = ∑ i : Fin m, (y i : ℝ) * (A i j : ℝ) := by
      push_cast; rfl
    rw [← hcast]
    exact farkasBoxTerm_le_mul (hbox j).1 (hbox j).2
  have hcert_real :
      (∑ i : Fin m, (y i : ℝ) * (b i : ℝ)) -
        (∑ j ∈ Finset.univ.erase k0,
          (farkasBoxTerm (∑ i : Fin m, y i * A i j) (lb j) (ub j) : ℝ)) ≤
        (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * (B : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hcert
    simpa only [Rat.cast_sub, Rat.cast_sum, Rat.cast_mul] using h
  have hrneg_real : ∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ) < 0 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hrneg
    simpa only [Rat.cast_zero, Rat.cast_sum, Rat.cast_mul] using h
  have hmul : (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * x k0 ≤
      (∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) * (B : ℝ) := by
    linarith
  have hpos : 0 < -(∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ)) := by linarith
  have hmul' : (-(∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ))) * (B : ℝ) ≤
      (-(∑ i : Fin m, (y i : ℝ) * (A i k0 : ℝ))) * x k0 := by
    linarith
  exact le_of_mul_le_mul_left hmul' hpos

/-! ## 2. Krawczyk / Mean-Value Operator Solution Preservation (`TNODE_CONTRACT_KRAWCZYK`) -/

/-- **Krawczyk Solution-Preservation Theorem**:
Let `F : (Fin d → ℝ) → (Fin d → ℝ)`, center `c`, preconditioner `Y`, and target box `K`.
If `x` is a zero of `F` (`F x = 0`) and `J` is a mean-value slope matrix satisfying
`F x - F c = J *ᵥ (x - c)`, then the Krawczyk expression `c - Y *ᵥ F c + (1 - Y * J) *ᵥ (x - c)`
equals `x`. Consequently, whenever `K` encloses that Krawczyk image, `x ∈ K`. -/
theorem krawczyk_preserves_zero {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (c x : Fin d → ℝ)
    (Y J : Matrix (Fin d) (Fin d) ℝ)
    (K : Fin d → RatInterval)
    (hFx : F x = 0)
    (hmv : F x - F c = J *ᵥ (x - c))
    (hencl : BoxMem K (c - Y *ᵥ F c + (1 - Y * J) *ᵥ (x - c))) :
    BoxMem K x := by
  have hident : c - Y *ᵥ F c + (1 - Y * J) *ᵥ (x - c) = x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hmv, hFx]
    ext i
    simp [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_neg]
  rwa [hident] at hencl

/-! ## 3. Empty Intersection Refutation (`TNODE_CONTRACT_EMPTY`) -/

/-- **Empty Intersection Refutation Theorem**:
If a contraction operator maps `X` to `K` preserving all solutions of `P` inside `X`, and
`X` and `K` are disjoint in some coordinate `i`, then no point in `X` satisfies `P`. -/
theorem empty_intersection_refutes {d : ℕ}
    (P : (Fin d → ℝ) → Prop)
    (X K : Fin d → RatInterval)
    (hpres : ∀ x, BoxMem X x → P x → BoxMem K x)
    (hdisj : ∃ i : Fin d, (X i).hi < (K i).lo ∨ (K i).hi < (X i).lo) :
    ¬ ∃ x : Fin d → ℝ, BoxMem X x ∧ P x := by
  rintro ⟨x, hxX, hPx⟩
  have hxK := hpres x hxX hPx
  rcases hdisj with ⟨i, h1 | h2⟩
  · have hlt : ((X i).hi : ℝ) < ((K i).lo : ℝ) := Rat.cast_lt.mpr h1
    linarith [(hxX i).2, (hxK i).1]
  · have hlt : ((K i).hi : ℝ) < ((X i).lo : ℝ) := Rat.cast_lt.mpr h2
    linarith [(hxK i).2, (hxX i).1]

/-! ## 4. Mixed Split + Contraction Proof-Tree Soundness -/

/-- Explicit finite proof tree combining exact bisection (`U`, `A`) and
solution-preserving contraction (`B`, `G`, `K`, `E`). -/
inductive ContractSplitTree (d : ℕ) where
  | leaf : ContractSplitTree d
  | contract (B' : Fin d → RatInterval) (child : ContractSplitTree d) : ContractSplitTree d
  | split (dim : Fin d) (mid : ℚ) (left right : ContractSplitTree d) : ContractSplitTree d

/-- Zero-search verification predicate for a mixed split+contraction proof tree. -/
def ContractSplitTree.Verified {d : ℕ} (P : (Fin d → ℝ) → Prop) :
    (Fin d → RatInterval) → ContractSplitTree d → Prop
  | B, .leaf => ∀ x, BoxMem B x → ¬ P x
  | B, .contract B' child =>
      (∀ x, BoxMem B x → P x → BoxMem B' x) ∧
      ContractSplitTree.Verified P B' child
  | B, .split dim mid left right =>
      ContractSplitTree.Verified P (updateBox B dim ⟨(B dim).lo, mid⟩) left ∧
      ContractSplitTree.Verified P (updateBox B dim ⟨mid, (B dim).hi⟩) right

/-- **Mixed Split + Contraction Proof-Tree Soundness**:
If a finite `ContractSplitTree` is verified for `P` on box `B`, then no point `x ∈ B`
satisfies `P x`. -/
theorem ContractSplitTree.sound {d : ℕ} {P : (Fin d → ℝ) → Prop} :
    ∀ {t : ContractSplitTree d} {B : Fin d → RatInterval},
      t.Verified P B → ∀ x, BoxMem B x → ¬ P x
  | .leaf, _, hV, x, hx => hV x hx
  | .contract B' child, B, ⟨hpres, hchild⟩, x, hx => by
      intro hPx
      exact ContractSplitTree.sound hchild x (hpres x hx hPx) hPx
  | .split dim mid left right, B, ⟨hL, hR⟩, x, hx => by
      rcases (B dim).mem_bisect mid (hx dim) with hleft | hright
      · refine ContractSplitTree.sound hL x (fun k => ?_)
        by_cases hk : k = dim
        · subst hk; simp [updateBox, hleft]
        · simp [updateBox, hk, hx k]
      · refine ContractSplitTree.sound hR x (fun k => ?_)
        by_cases hk : k = dim
        · subst hk; simp [updateBox, hright]
        · simp [updateBox, hk, hx k]

/-! ## 5. 4-Point Spherical Gram Determinant Necessity (`TNODE_CONTRACT_GRAM`) -/

/-- **4-Point Gram Determinant Necessity in `ℝ³`**:
For any four vectors `v : Fin 4 → E3`, their 4x4 Gram matrix `G i j = ⟪v i, v j⟫`
is singular (`G.det = 0`). This justifies the exact rank-3 Gram-determinant constraint
used by `TNODE_CONTRACT_GRAM` to contract pairwise dot products on `S²`. -/
theorem gram4_det_eq_zero (v : Fin 4 → LocalOpt.E3) :
    (Matrix.of fun i j : Fin 4 => ⟪v i, v j⟫).det = 0 := by
  let M : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i k => v i k
  have hG : (Matrix.of fun i j : Fin 4 => ⟪v i, v j⟫) = M * Mᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, M, inner_E3_eq]
    rw [Fin.sum_univ_three]
  rw [hG]
  -- `Mᵀ.mulVecLin : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)` cannot be injective since 3 < 4.
  have hnotinj : ¬ Function.Injective (Matrix.mulVecLin Mᵀ) := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  unfold Function.Injective at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨u, u', hu_eq, hu_ne⟩
  let w : Fin 4 → ℝ := u - u'
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hu_ne
  have hw_zero : Mᵀ *ᵥ w = 0 := by
    have h1 : Mᵀ *ᵥ u = Mᵀ *ᵥ u' := hu_eq
    simp [w, Matrix.mulVec_sub, h1]
  by_contra hdet
  have hinv : (M * Mᵀ)⁻¹ * (M * Mᵀ) = 1 :=
    Matrix.nonsing_inv_mul (M * Mᵀ) (isUnit_iff_ne_zero.mpr hdet)
  have hGw : (M * Mᵀ) *ᵥ w = 0 := by
    rw [← Matrix.mulVec_mulVec, hw_zero, Matrix.mulVec_zero]
  have hw0 : w = 0 := by
    calc w = (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = ((M * Mᵀ)⁻¹ * (M * Mᵀ)) *ᵥ w := by rw [hinv]
      _ = (M * Mᵀ)⁻¹ *ᵥ ((M * Mᵀ) *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (M * Mᵀ)⁻¹ *ᵥ 0 := by rw [hGw]
      _ = 0 := Matrix.mulVec_zero _
  exact hw_ne hw0

end

end TammesContactGraphs.GlobalOpt
