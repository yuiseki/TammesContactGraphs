import LeanGeometricRigidity.Algebra
import LeanGeometricRigidity.Local
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Order.Compact

/-!
# SO(3) orbit minimization, orthogonal rotation slice, and M4 symmetry relations

Reuses `GeometricRigidity` definitions (`Placement`, `IsSphericalCode`, `innerAt`, `innerRate`)
and proved lemmas (`innerAt_add_smul`, `barRate`, `dot`) from `LeanGeometricRigidity` to:
1. Formulate the four explicit symmetry equivalences (`SameSO3`, `SameO3`, `SameSO3Perm`, `SameO3Perm`).
2. Prove compactness of `SO(3)` and existence of an `SO(3)` L2-minimizer `R_*`.
3. Prove by explicit 1-parameter axis rotations that `u = R_* q - p` lies in `orthSlice p`.
4. Prove `‖tanProj p u‖_2 ≥ (√3 / 2) ‖u‖_2` for `‖u‖_2 ≤ 1` and the conservative contact
   inner-product quadratic remainder lower bound `-((1 + u0) / 2) ‖u‖_2^2`.
-/

namespace TammesContactGraphs.LocalOpt

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace Topology
open Matrix Filter

/-- Ambient 3D Euclidean space matching `TammesContactGraphs.Danzer17.E3`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Orthogonal group `O(3)` as a submonoid/set of `3 × 3` real matrices. -/
abbrev O3Mat := Matrix.orthogonalGroup (Fin 3) ℝ

/-- Special orthogonal group `SO(3)` as a submonoid/set of `3 × 3` real matrices. -/
abbrev SO3Mat := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Embed `Fin N → E3` into `GeometricRigidity.Placement N 3`. -/
def toPlacement {N : ℕ} (p : Fin N → E3) : GeometricRigidity.Placement N 3 :=
  fun c => p c.1 c.2

/-- Apply a `3 × 3` matrix to a vector in `E3`. -/
def actMat (R : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 (R.mulVec x.ofLp)

/-- Squared Euclidean `L²` norm across all `N` vertices. -/
def l2NormSq {N : ℕ} (u : Fin N → E3) : ℝ :=
  ∑ i : Fin N, ‖u i‖ ^ 2

/-- Euclidean `L²` norm across all `N` vertices. -/
def l2Norm {N : ℕ} (u : Fin N → E3) : ℝ :=
  Real.sqrt (l2NormSq u)

/-- Explicit 3D cross product on `E3`. -/
def cross3 (a b : E3) : E3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Orthogonal rotation-slice subspace `S_p = { u | ∑ i, p_i × u_i = 0 }`. -/
def orthSlice {N : ℕ} (p : Fin N → E3) : Submodule ℝ (Fin N → E3) where
  carrier := {u | ∑ i : Fin N, cross3 (p i) (u i) = 0}
  zero_mem' := by
    change (∑ i : Fin N, cross3 (p i) 0) = 0
    refine Finset.sum_eq_zero fun i _ => ?_
    ext k
    fin_cases k <;> simp [cross3]
  add_mem' := by
    intro u v hu hv
    change (∑ i : Fin N, cross3 (p i) (u i + v i)) = 0
    have hsplit : (∑ i : Fin N, cross3 (p i) (u i + v i)) =
        (∑ i : Fin N, cross3 (p i) (u i)) + (∑ i : Fin N, cross3 (p i) (v i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext k
      fin_cases k <;> simp [cross3] <;> ring
    rw [hsplit, hu, hv, add_zero]
  smul_mem' := by
    intro c u hu
    change (∑ i : Fin N, cross3 (p i) (c • u i)) = 0
    have hpull : (∑ i : Fin N, cross3 (p i) (c • u i)) =
        c • (∑ i : Fin N, cross3 (p i) (u i)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext k
      fin_cases k <;> simp [cross3, smul_eq_mul] <;> ring
    rw [hpull, hu, smul_zero]

/-- Fixed-label `SO(3)` congruence (`q = R p`, `R ∈ SO(3)`). -/
def SameSO3 {N : ℕ} (q p : Fin N → E3) : Prop :=
  ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ SO3Mat ∧ ∀ i : Fin N, q i = actMat R (p i)

/-- Fixed-label `O(3)` congruence (`q = R p`, `R ∈ O(3)`). -/
def SameO3 {N : ℕ} (q p : Fin N → E3) : Prop :=
  ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ O3Mat ∧ ∀ i : Fin N, q i = actMat R (p i)

/-- Congruence modulo `SO(3)` and vertex permutations (`SO(3) × S_N`). -/
def SameSO3Perm {N : ℕ} (q p : Fin N → E3) : Prop :=
  ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin N)),
    R ∈ SO3Mat ∧ ∀ i : Fin N, q i = actMat R (p (σ i))

/-- Congruence modulo `O(3)` and vertex permutations (`O(3) × S_N`). -/
def SameO3Perm {N : ℕ} (q p : Fin N → E3) : Prop :=
  ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (σ : Equiv.Perm (Fin N)),
    R ∈ O3Mat ∧ ∀ i : Fin N, q i = actMat R (p (σ i))

theorem SameSO3.toO3 {N : ℕ} {q p : Fin N → E3} (h : SameSO3 q p) : SameO3 q p :=
  let ⟨R, hR, hq⟩ := h
  ⟨R, (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1, hq⟩

theorem SameO3.toO3Perm {N : ℕ} {q p : Fin N → E3} (h : SameO3 q p) : SameO3Perm q p :=
  let ⟨R, hR, hq⟩ := h
  ⟨R, Equiv.refl _, hR, hq⟩

theorem SameSO3.toSO3Perm {N : ℕ} {q p : Fin N → E3} (h : SameSO3 q p) : SameSO3Perm q p :=
  let ⟨R, hR, hq⟩ := h
  ⟨R, Equiv.refl _, hR, hq⟩

theorem SameSO3Perm.toO3Perm {N : ℕ} {q p : Fin N → E3} (h : SameSO3Perm q p) : SameO3Perm q p :=
  let ⟨R, σ, hR, hq⟩ := h
  ⟨R, σ, (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1, hq⟩

/-! ## Inner products and bridge to `LeanGeometricRigidity` -/

theorem inner_E3_eq (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply]
  ring

theorem norm_sq_E3_eq (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E3_eq]
  ring

theorem l2NormSq_nonneg {N : ℕ} (u : Fin N → E3) : 0 ≤ l2NormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem l2Norm_nonneg {N : ℕ} (u : Fin N → E3) : 0 ≤ l2Norm u :=
  Real.sqrt_nonneg _

theorem l2Norm_sq {N : ℕ} (u : Fin N → E3) : l2Norm u ^ 2 = l2NormSq u :=
  Real.sq_sqrt (l2NormSq_nonneg u)

theorem l2NormSq_eq_zero_iff {N : ℕ} {u : Fin N → E3} : l2NormSq u = 0 ↔ u = 0 := by
  rw [l2NormSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (‖u i‖))]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem l2Norm_eq_zero_iff {N : ℕ} {u : Fin N → E3} : l2Norm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply l2NormSq_eq_zero_iff.mp
    have hsq := congrArg (· ^ 2) h
    simpa [l2Norm_sq u] using hsq
  · intro h
    simp [l2Norm, l2NormSq, h]

theorem l2Norm_le_of_sq_le {N : ℕ} {u : Fin N → E3} {r : ℝ} (hr : 0 ≤ r)
    (h : l2NormSq u ≤ r ^ 2) : l2Norm u ≤ r := by
  rw [l2Norm]
  exact (Real.sqrt_le_iff).mpr ⟨hr, h⟩

theorem inner_eq_innerAt {N : ℕ} (p : Fin N → E3) (i j : Fin N) :
    ⟪p i, p j⟫ = GeometricRigidity.innerAt (toPlacement p) i j := by
  rw [inner_E3_eq, GeometricRigidity.innerAt, GeometricRigidity.dot, Fin.sum_univ_three]
  rfl

theorem isSphericalCode_toPlacement_iff {N : ℕ} (p : Fin N → E3) (t : ℝ) :
    GeometricRigidity.IsSphericalCode (toPlacement p) t ↔
      (∀ i, ‖p i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ t := by
  constructor
  · rintro ⟨hdiag, hoff⟩
    refine ⟨fun i => ?_, fun i j hne => ?_⟩
    · have h1 : ⟪p i, p i⟫ = 1 := by rw [inner_eq_innerAt]; exact hdiag i
      have hsq : ‖p i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq
    · rw [inner_eq_innerAt]; exact hoff i j hne
  · rintro ⟨hnorm, hoff⟩
    refine ⟨fun i => ?_, fun i j hne => ?_⟩
    · rw [← inner_eq_innerAt, real_inner_self_eq_norm_sq, hnorm i, one_pow]
    · rw [← inner_eq_innerAt]; exact hoff i j hne

theorem inner_actMat_actMat {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (x y : E3) :
    ⟪actMat R x, actMat R y⟫ = ⟪x, y⟫ := by
  have h1 : ∀ a b, (Rᵀ * R) a b = if a = b then 1 else 0 := fun a b => by
    rw [hR, Matrix.one_apply]
  have hact : ∀ (v : E3) (a : Fin 3),
      (actMat R v) a = R a 0 * v 0 + R a 1 * v 1 + R a 2 * v 2 := fun v a => by
    change (R.mulVec v.ofLp) a = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [inner_E3_eq, inner_E3_eq, hact x 0, hact x 1, hact x 2, hact y 0, hact y 1, hact y 2]
  have h00 := h1 0 0; have h01 := h1 0 1; have h02 := h1 0 2
  have h11 := h1 1 1; have h12 := h1 1 2; have h22 := h1 2 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h00 h01 h02 h11 h12 h22
  norm_num at h00 h01 h02 h11 h12 h22
  linear_combination
    x 0 * y 0 * h00 + (x 0 * y 1 + x 1 * y 0) * h01 + (x 0 * y 2 + x 2 * y 0) * h02 +
      x 1 * y 1 * h11 + (x 1 * y 2 + x 2 * y 1) * h12 + x 2 * y 2 * h22

theorem norm_actMat {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (x : E3) :
    ‖actMat R x‖ = ‖x‖ := by
  have hsq : ‖actMat R x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact inner_actMat_actMat hR x x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem actMat_one (x : E3) : actMat 1 x = x := by
  ext a
  simp [actMat]

theorem actMat_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    actMat (R₁ * R₂) x = actMat R₁ (actMat R₂ x) := by
  ext a
  simp [actMat, Matrix.mulVec_mulVec]

/-! ## Compactness of `SO(3)` and existence of an L2-minimizer -/

theorem O3Mat_entry_mem_Icc {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ O3Mat) (i j : Fin 3) :
    R i j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hT : Rᵀ * R = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hR
  have hjj : (Rᵀ * R) j j = 1 := by rw [hT]; simp
  rw [Matrix.mul_apply] at hjj
  have hsq_le : R i j ^ 2 ≤ 1 := by
    calc R i j ^ 2 = Rᵀ j i * R i j := by simp [sq]
      _ ≤ ∑ a : Fin 3, Rᵀ j a * R a j :=
        Finset.single_le_sum (f := fun a => Rᵀ j a * R a j)
          (fun a _ => by simp only [Matrix.transpose_apply]; exact mul_self_nonneg _) (Finset.mem_univ i)
      _ = 1 := hjj
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hsq_le)

theorem SO3Set_isCompact : IsCompact (SO3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  let B : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hBc : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (SO3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆ B := fun R hR i _ j _ =>
    O3Mat_entry_mem_Icc (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1 i j
  have hclosed1 : IsClosed {R : Matrix (Fin 3) (Fin 3) ℝ | Rᵀ * R = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const
  have hclosed2 : IsClosed {R : Matrix (Fin 3) (Fin 3) ℝ | R.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hclosed : IsClosed (SO3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    have heq : (SO3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        {R : Matrix (Fin 3) (Fin 3) ℝ | Rᵀ * R = 1} ∩
          {R : Matrix (Fin 3) (Fin 3) ℝ | R.det = 1} := by
      ext R
      simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    rw [heq]
    exact hclosed1.inter hclosed2
  exact hBc.of_isClosed_subset hclosed hsub

theorem continuous_actMat (x : E3) : Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ => actMat R x := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun a => ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => (continuous_id.matrix_elem a j).mul continuous_const

theorem continuous_l2DistSq {N : ℕ} (q p : Fin N → E3) :
    Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ => l2NormSq (fun i => actMat R (q i) - p i) := by
  unfold l2NormSq
  refine continuous_finsetSum _ fun i _ => ?_
  have hsub : Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ => actMat R (q i) - p i :=
    (continuous_actMat (q i)).sub continuous_const
  exact (hsub.norm).pow 2

theorem exists_SO3_minimizer {N : ℕ} (q p : Fin N → E3) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ SO3Mat ∧
      IsMinOn (fun R' => l2NormSq (fun i => actMat R' (q i) - p i)) SO3Mat R :=
  SO3Set_isCompact.exists_isMinOn ⟨1, OneMemClass.one_mem _⟩ (continuous_l2DistSq q p).continuousOn

/-- Minimum `L²` distance from `q` to `p` modulo fixed-label `SO(3)` actions. -/
def distSO3 {N : ℕ} (q p : Fin N → E3) : ℝ :=
  sInf ((fun R => l2Norm (fun i => actMat R (q i) - p i)) ''
    (SO3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)))

theorem l2Norm_eq_distSO3_of_isMinOn {N : ℕ} {q p : Fin N → E3} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ SO3Mat)
    (hmin : IsMinOn (fun R' => l2NormSq (fun i => actMat R' (q i) - p i)) SO3Mat R) :
    l2Norm (fun i => actMat R (q i) - p i) = distSO3 q p := by
  let S : Set ℝ :=
    (fun R' => l2Norm (fun i => actMat R' (q i) - p i)) ''
      (SO3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ))
  have hmem : l2Norm (fun i => actMat R (q i) - p i) ∈ S := ⟨R, hR, rfl⟩
  have hlb : ∀ x ∈ S, l2Norm (fun i => actMat R (q i) - p i) ≤ x := by
    rintro x ⟨R', hR', rfl⟩
    exact Real.sqrt_le_sqrt (hmin hR')
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb)
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact l2Norm_nonneg _⟩ hmem)

theorem O3Set_isCompact : IsCompact (O3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  let B : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hBc : IsCompact B :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (O3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) ⊆ B := fun R hR i _ j _ =>
    O3Mat_entry_mem_Icc hR i j
  have hclosed : IsClosed (O3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    have heq : (O3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
        {R : Matrix (Fin 3) (Fin 3) ℝ | Rᵀ * R = 1} := by
      ext R
      simp [Matrix.mem_orthogonalGroup_iff']
    rw [heq]
    exact isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const
  exact hBc.of_isClosed_subset hclosed hsub

theorem exists_O3_minimizer {N : ℕ} (q p : Fin N → E3) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ O3Mat ∧
      IsMinOn (fun R' => l2NormSq (fun i => actMat R' (q i) - p i)) O3Mat R :=
  O3Set_isCompact.exists_isMinOn ⟨1, OneMemClass.one_mem _⟩ (continuous_l2DistSq q p).continuousOn

/-- Minimum `L²` distance from `q` to `p` modulo fixed-label `O(3)` actions. -/
def distO3 {N : ℕ} (q p : Fin N → E3) : ℝ :=
  sInf ((fun R => l2Norm (fun i => actMat R (q i) - p i)) ''
    (O3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ)))

theorem l2Norm_eq_distO3_of_isMinOn {N : ℕ} {q p : Fin N → E3} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ O3Mat)
    (hmin : IsMinOn (fun R' => l2NormSq (fun i => actMat R' (q i) - p i)) O3Mat R) :
    l2Norm (fun i => actMat R (q i) - p i) = distO3 q p := by
  let S : Set ℝ :=
    (fun R' => l2Norm (fun i => actMat R' (q i) - p i)) ''
      (O3Mat : Set (Matrix (Fin 3) (Fin 3) ℝ))
  have hmem : l2Norm (fun i => actMat R (q i) - p i) ∈ S := ⟨R, hR, rfl⟩
  have hlb : ∀ x ∈ S, l2Norm (fun i => actMat R (q i) - p i) ≤ x := by
    rintro x ⟨R', hR', rfl⟩
    exact Real.sqrt_le_sqrt (hmin hR')
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb)
    (csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact l2Norm_nonneg _⟩ hmem)

theorem O3Mat_det_eq_one_or_neg_one {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ O3Mat) :
    R.det = 1 ∨ R.det = -1 := by
  have hT : Rᵀ * R = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hR
  have hdet := congrArg Matrix.det hT
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hmul : (R.det - 1) * (R.det + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · left; linarith
  · right; linarith

/-! ## Explicit 1-parameter axis rotations and Euler–Lagrange orthogonal slice theorem -/

private def rotX (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

private def rotY (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

private def rotZ (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

private theorem rotX_mem_SO3 (t : ℝ) : rotX t ∈ SO3Mat := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, Matrix.mul_apply, Fin.sum_univ_three]
    · nlinarith [Real.sin_sq_add_cos_sq t]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rotX, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem rotY_mem_SO3 (t : ℝ) : rotY t ∈ SO3Mat := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotY, Matrix.mul_apply, Fin.sum_univ_three]
    · nlinarith [Real.sin_sq_add_cos_sq t]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rotY, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem rotZ_mem_SO3 (t : ℝ) : rotZ t ∈ SO3Mat := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three]
    · nlinarith [Real.sin_sq_add_cos_sq t]
    · ring
    · ring
    · nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [rotZ, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem norm_sq_actMat_sub (R : Matrix (Fin 3) (Fin 3) ℝ) (w p : E3) :
    ‖actMat R w - p‖ ^ 2 =
      ((actMat R w) 0 - p 0) ^ 2 + ((actMat R w) 1 - p 1) ^ 2 + ((actMat R w) 2 - p 2) ^ 2 := by
  rw [norm_sq_E3_eq]
  simp [PiLp.sub_apply]

private theorem rotX_mulVec_0 (t : ℝ) (w : E3) : (actMat (rotX t) w) 0 = w 0 := by
  simp [actMat, rotX, dotProduct, Fin.sum_univ_three]

private theorem rotX_mulVec_1 (t : ℝ) (w : E3) :
    (actMat (rotX t) w) 1 = Real.cos t * w 1 - Real.sin t * w 2 := by
  simp [actMat, rotX, dotProduct, Fin.sum_univ_three]
  ring

private theorem rotX_mulVec_2 (t : ℝ) (w : E3) :
    (actMat (rotX t) w) 2 = Real.sin t * w 1 + Real.cos t * w 2 := by
  simp [actMat, rotX, dotProduct, Fin.sum_univ_three]

private theorem rotY_mulVec_0 (t : ℝ) (w : E3) :
    (actMat (rotY t) w) 0 = Real.cos t * w 0 + Real.sin t * w 2 := by
  simp [actMat, rotY, dotProduct, Fin.sum_univ_three]

private theorem rotY_mulVec_1 (t : ℝ) (w : E3) : (actMat (rotY t) w) 1 = w 1 := by
  simp [actMat, rotY, dotProduct, Fin.sum_univ_three]

private theorem rotY_mulVec_2 (t : ℝ) (w : E3) :
    (actMat (rotY t) w) 2 = -Real.sin t * w 0 + Real.cos t * w 2 := by
  simp [actMat, rotY, dotProduct, Fin.sum_univ_three]

private theorem rotZ_mulVec_0 (t : ℝ) (w : E3) :
    (actMat (rotZ t) w) 0 = Real.cos t * w 0 - Real.sin t * w 1 := by
  simp [actMat, rotZ, dotProduct, Fin.sum_univ_three]
  ring

private theorem rotZ_mulVec_1 (t : ℝ) (w : E3) :
    (actMat (rotZ t) w) 1 = Real.sin t * w 0 + Real.cos t * w 1 := by
  simp [actMat, rotZ, dotProduct, Fin.sum_univ_three]

private theorem rotZ_mulVec_2 (t : ℝ) (w : E3) : (actMat (rotZ t) w) 2 = w 2 := by
  simp [actMat, rotZ, dotProduct, Fin.sum_univ_three]

/-- If `R_* ∈ SO(3)` minimizes `R ↦ ∑_i ‖R q_i - p_i‖²` over `SO(3)`, then `R_* q - p ∈ S_p`. -/
theorem SO3_minimizer_mem_slice {N : ℕ} {q p : Fin N → E3} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ SO3Mat)
    (hmin : IsMinOn (fun R' => l2NormSq (fun i => actMat R' (q i) - p i)) SO3Mat R) :
    (fun i => actMat R (q i) - p i) ∈ orthSlice p := by
  let w : Fin N → E3 := fun i => actMat R (q i)
  change (∑ i : Fin N, cross3 (p i) (w i - p i)) = 0
  have hX : (∑ i : Fin N, (p i 1 * (w i 2 - p i 2) - p i 2 * (w i 1 - p i 1))) = 0 := by
    let f : ℝ → ℝ := fun t => l2NormSq (fun i => actMat (rotX t * R) (q i) - p i)
    have hf0 : f = fun t => ∑ i : Fin N,
        ((w i 0 - p i 0) ^ 2 + ((Real.cos t * w i 1 - Real.sin t * w i 2) - p i 1) ^ 2 +
          ((Real.sin t * w i 1 + Real.cos t * w i 2) - p i 2) ^ 2) := by
      ext t
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖actMat (rotX t * R) (q i) - p i‖ ^ 2 = _
      rw [actMat_mul, norm_sq_actMat_sub, rotX_mulVec_0, rotX_mulVec_1, rotX_mulVec_2]
    have hloc : IsLocalMin f 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have h0 : rotX 0 * R = R := by
        have hrx : rotX 0 = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [rotX]
        rw [hrx, one_mul]
      change l2NormSq (fun i => actMat (rotX 0 * R) (q i) - p i) ≤
          l2NormSq (fun i => actMat (rotX t * R) (q i) - p i)
      rw [h0]
      exact hmin (Submonoid.mul_mem SO3Mat (rotX_mem_SO3 t) hR)
    have hderiv : HasDerivAt f
        (2 * ∑ i : Fin N, (p i 1 * (w i 2 - p i 2) - p i 2 * (w i 1 - p i 1))) 0 := by
      rw [hf0]
      have hterm : ∀ i : Fin N, HasDerivAt
          (fun t => (w i 0 - p i 0) ^ 2 + ((Real.cos t * w i 1 - Real.sin t * w i 2) - p i 1) ^ 2 +
            ((Real.sin t * w i 1 + Real.cos t * w i 2) - p i 2) ^ 2)
          (2 * (p i 1 * (w i 2 - p i 2) - p i 2 * (w i 1 - p i 1))) 0 := by
        intro i
        have hd1 : HasDerivAt (fun t => (Real.cos t * w i 1 - Real.sin t * w i 2) - p i 1)
            (0 * w i 1 - 1 * w i 2) 0 := by
          convert (((Real.hasDerivAt_cos 0).mul_const (w i 1)).fun_sub
            ((Real.hasDerivAt_sin 0).mul_const (w i 2))).fun_sub (hasDerivAt_const 0 (p i 1))
            using 1
          simp
        have hd2 : HasDerivAt (fun t => (Real.sin t * w i 1 + Real.cos t * w i 2) - p i 2)
            (1 * w i 1 + 0 * w i 2) 0 := by
          convert (((Real.hasDerivAt_sin 0).mul_const (w i 1)).fun_add
            ((Real.hasDerivAt_cos 0).mul_const (w i 2))).fun_sub (hasDerivAt_const 0 (p i 2))
            using 1
          simp
        have hdsq1 : HasDerivAt (fun t => ((Real.cos t * w i 1 - Real.sin t * w i 2) - p i 1) ^ 2)
            (2 * ((1 * w i 1 - 0 * w i 2) - p i 1) * (0 * w i 1 - 1 * w i 2)) 0 := by
          convert hd1.fun_pow 2 using 1
          norm_num [Real.cos_zero, Real.sin_zero]
        have hdsq2 : HasDerivAt (fun t => ((Real.sin t * w i 1 + Real.cos t * w i 2) - p i 2) ^ 2)
            (2 * ((0 * w i 1 + 1 * w i 2) - p i 2) * (1 * w i 1 + 0 * w i 2)) 0 := by
          convert hd2.fun_pow 2 using 1
          norm_num [Real.cos_zero, Real.sin_zero]
        convert ((hasDerivAt_const 0 ((w i 0 - p i 0) ^ 2)).fun_add hdsq1).fun_add hdsq2 using 1
        ring
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
      convert hsum using 1
      rw [Finset.mul_sum]
    linarith [hloc.hasDerivAt_eq_zero hderiv]
  have hY : (∑ i : Fin N, (p i 2 * (w i 0 - p i 0) - p i 0 * (w i 2 - p i 2))) = 0 := by
    let f : ℝ → ℝ := fun t => l2NormSq (fun i => actMat (rotY t * R) (q i) - p i)
    have hf0 : f = fun t => ∑ i : Fin N,
        (((Real.cos t * w i 0 + Real.sin t * w i 2) - p i 0) ^ 2 + (w i 1 - p i 1) ^ 2 +
          ((-Real.sin t * w i 0 + Real.cos t * w i 2) - p i 2) ^ 2) := by
      ext t
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖actMat (rotY t * R) (q i) - p i‖ ^ 2 = _
      rw [actMat_mul, norm_sq_actMat_sub, rotY_mulVec_0, rotY_mulVec_1, rotY_mulVec_2]
    have hloc : IsLocalMin f 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have h0 : rotY 0 * R = R := by
        have hry : rotY 0 = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [rotY]
        rw [hry, one_mul]
      change l2NormSq (fun i => actMat (rotY 0 * R) (q i) - p i) ≤
          l2NormSq (fun i => actMat (rotY t * R) (q i) - p i)
      rw [h0]
      exact hmin (Submonoid.mul_mem SO3Mat (rotY_mem_SO3 t) hR)
    have hderiv : HasDerivAt f
        (2 * ∑ i : Fin N, (p i 2 * (w i 0 - p i 0) - p i 0 * (w i 2 - p i 2))) 0 := by
      rw [hf0]
      have hterm : ∀ i : Fin N, HasDerivAt
          (fun t => ((Real.cos t * w i 0 + Real.sin t * w i 2) - p i 0) ^ 2 + (w i 1 - p i 1) ^ 2 +
            ((-Real.sin t * w i 0 + Real.cos t * w i 2) - p i 2) ^ 2)
          (2 * (p i 2 * (w i 0 - p i 0) - p i 0 * (w i 2 - p i 2))) 0 := by
        intro i
        have hd0 : HasDerivAt (fun t => (Real.cos t * w i 0 + Real.sin t * w i 2) - p i 0)
            (0 * w i 0 + 1 * w i 2) 0 := by
          convert (((Real.hasDerivAt_cos 0).mul_const (w i 0)).fun_add
            ((Real.hasDerivAt_sin 0).mul_const (w i 2))).fun_sub (hasDerivAt_const 0 (p i 0))
            using 1
          simp
        have hd2 : HasDerivAt (fun t => (-Real.sin t * w i 0 + Real.cos t * w i 2) - p i 2)
            (-1 * w i 0 + 0 * w i 2) 0 := by
          convert ((((Real.hasDerivAt_sin 0).neg).mul_const (w i 0)).fun_add
            ((Real.hasDerivAt_cos 0).mul_const (w i 2))).fun_sub (hasDerivAt_const 0 (p i 2))
            using 1
          simp
        have hdsq0 : HasDerivAt (fun t => ((Real.cos t * w i 0 + Real.sin t * w i 2) - p i 0) ^ 2)
            (2 * ((1 * w i 0 + 0 * w i 2) - p i 0) * (0 * w i 0 + 1 * w i 2)) 0 := by
          convert hd0.fun_pow 2 using 1
          norm_num [Real.cos_zero, Real.sin_zero]
        have hdsq2 : HasDerivAt (fun t => ((-Real.sin t * w i 0 + Real.cos t * w i 2) - p i 2) ^ 2)
            (2 * ((0 * w i 0 + 1 * w i 2) - p i 2) * (-1 * w i 0 + 0 * w i 2)) 0 := by
          convert hd2.fun_pow 2 using 1
          norm_num [Real.cos_zero, Real.sin_zero]
        convert ((hdsq0.fun_add (hasDerivAt_const 0 ((w i 1 - p i 1) ^ 2))).fun_add hdsq2) using 1
        ring
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
      convert hsum using 1
      rw [Finset.mul_sum]
    linarith [hloc.hasDerivAt_eq_zero hderiv]
  have hZ : (∑ i : Fin N, (p i 0 * (w i 1 - p i 1) - p i 1 * (w i 0 - p i 0))) = 0 := by
    let f : ℝ → ℝ := fun t => l2NormSq (fun i => actMat (rotZ t * R) (q i) - p i)
    have hf0 : f = fun t => ∑ i : Fin N,
        (((Real.cos t * w i 0 - Real.sin t * w i 1) - p i 0) ^ 2 +
          ((Real.sin t * w i 0 + Real.cos t * w i 1) - p i 1) ^ 2 + (w i 2 - p i 2) ^ 2) := by
      ext t
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖actMat (rotZ t * R) (q i) - p i‖ ^ 2 = _
      rw [actMat_mul, norm_sq_actMat_sub, rotZ_mulVec_0, rotZ_mulVec_1, rotZ_mulVec_2]
    have hloc : IsLocalMin f 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have h0 : rotZ 0 * R = R := by
        have hrz : rotZ 0 = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [rotZ]
        rw [hrz, one_mul]
      change l2NormSq (fun i => actMat (rotZ 0 * R) (q i) - p i) ≤
          l2NormSq (fun i => actMat (rotZ t * R) (q i) - p i)
      rw [h0]
      exact hmin (Submonoid.mul_mem SO3Mat (rotZ_mem_SO3 t) hR)
    have hderiv : HasDerivAt f
        (2 * ∑ i : Fin N, (p i 0 * (w i 1 - p i 1) - p i 1 * (w i 0 - p i 0))) 0 := by
      rw [hf0]
      have hterm : ∀ i : Fin N, HasDerivAt
          (fun t => ((Real.cos t * w i 0 - Real.sin t * w i 1) - p i 0) ^ 2 +
            ((Real.sin t * w i 0 + Real.cos t * w i 1) - p i 1) ^ 2 + (w i 2 - p i 2) ^ 2)
          (2 * (p i 0 * (w i 1 - p i 1) - p i 1 * (w i 0 - p i 0))) 0 := by
        intro i
        have hd0 : HasDerivAt (fun t => (Real.cos t * w i 0 - Real.sin t * w i 1) - p i 0)
            (0 * w i 0 - 1 * w i 1) 0 := by
          convert (((Real.hasDerivAt_cos 0).mul_const (w i 0)).fun_sub
            ((Real.hasDerivAt_sin 0).mul_const (w i 1))).fun_sub (hasDerivAt_const 0 (p i 0))
            using 1
          simp
        have hd1 : HasDerivAt (fun t => (Real.sin t * w i 0 + Real.cos t * w i 1) - p i 1)
            (1 * w i 0 + 0 * w i 1) 0 := by
          convert (((Real.hasDerivAt_sin 0).mul_const (w i 0)).fun_add
            ((Real.hasDerivAt_cos 0).mul_const (w i 1))).fun_sub (hasDerivAt_const 0 (p i 1))
            using 1
          simp
        have hdsq0 : HasDerivAt (fun t => ((Real.cos t * w i 0 - Real.sin t * w i 1) - p i 0) ^ 2)
            (2 * ((1 * w i 0 - 0 * w i 1) - p i 0) * (0 * w i 0 - 1 * w i 1)) 0 := by
          convert hd0.fun_pow 2 using 1
          norm_num [Real.cos_zero, Real.sin_zero]
        have hdsq1 : HasDerivAt (fun t => ((Real.sin t * w i 0 + Real.cos t * w i 1) - p i 1) ^ 2)
            (2 * ((0 * w i 0 + 1 * w i 1) - p i 1) * (1 * w i 0 + 0 * w i 1)) 0 := by
          convert hd1.fun_pow 2 using 1
          norm_num [Real.cos_zero, Real.sin_zero]
        convert ((hdsq0.fun_add hdsq1).fun_add (hasDerivAt_const 0 ((w i 2 - p i 2) ^ 2))) using 1
        ring
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
      convert hsum using 1
      rw [Finset.mul_sum]
    linarith [hloc.hasDerivAt_eq_zero hderiv]
  ext k
  fin_cases k <;> simp only [PiLp.zero_apply]
  · simpa [cross3] using hX
  · simpa [cross3] using hY
  · simpa [cross3] using hZ

/-! ## Tangent projection, norm lower bound, and quadratic remainder -/

/-- Orthogonal projection of displacement `u_i` onto `T_{p_i}(S^2)`. -/
def tanProj {N : ℕ} (p u : Fin N → E3) : Fin N → E3 :=
  fun i => u i - ⟪u i, p i⟫ • p i

theorem tanProj_perp {N : ℕ} {p : Fin N → E3} (hp : ∀ i, ‖p i‖ = 1) (u : Fin N → E3) (i : Fin N) :
    ⟪tanProj p u i, p i⟫ = 0 := by
  have hpp : ⟪p i, p i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp i, one_pow]
  simp only [tanProj, inner_sub_left, real_inner_smul_left, hpp]
  ring

theorem tanProj_mem_slice {N : ℕ} {p u : Fin N → E3} (hu : u ∈ orthSlice p) :
    tanProj p u ∈ orthSlice p := by
  change (∑ i : Fin N, cross3 (p i) (tanProj p u i)) = 0
  have heq : (∑ i : Fin N, cross3 (p i) (tanProj p u i)) = ∑ i : Fin N, cross3 (p i) (u i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ext k
    fin_cases k <;> simp [tanProj, cross3, smul_eq_mul] <;> ring
  rw [heq]
  exact hu

theorem inner_sub_sphere_eq {w p : E3} (hw : ‖w‖ = 1) (hp : ‖p‖ = 1) :
    ⟪w - p, p⟫ = -(1 / 2 : ℝ) * ‖w - p‖ ^ 2 := by
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hwp : ⟪w - p, p⟫ = ⟪w, p⟫ - 1 := by rw [inner_sub_left, hpp]
  have hsq : ‖w - p‖ ^ 2 = 2 - 2 * ⟪w, p⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hww, hpp, real_inner_comm p w]
    ring
  linarith

theorem tanProj_norm_sq_vertex {w p : E3} (hw : ‖w‖ = 1) (hp : ‖p‖ = 1) :
    ‖w - p - ⟪w - p, p⟫ • p‖ ^ 2 = ‖w - p‖ ^ 2 - (1 / 4 : ℝ) * ‖w - p‖ ^ 4 := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hup : ⟪w - p, p⟫ = -(1 / 2 : ℝ) * ‖w - p‖ ^ 2 := inner_sub_sphere_eq hw hp
  have hsq : ‖(w - p) - ⟪w - p, p⟫ • p‖ ^ 2 = ‖w - p‖ ^ 2 - ⟪w - p, p⟫ ^ 2 := by
    let u := w - p
    let c := ⟪u, p⟫
    change ‖u - c • p‖ ^ 2 = ‖u‖ ^ 2 - c ^ 2
    have hpu : ⟪p, u⟫ = c := real_inner_comm u p
    have huc : ⟪u, p⟫ = c := rfl
    calc ‖u - c • p‖ ^ 2 = ⟪u - c • p, u - c • p⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = ‖u‖ ^ 2 - c ^ 2 := by
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
            hpp, hpu, huc, real_inner_self_eq_norm_sq u]
          ring
  rw [hsq, hup]
  ring

theorem tanProj_norm_ge {N : ℕ} {q p : Fin N → E3} (hq : ∀ i, ‖q i‖ = 1) (hp : ∀ i, ‖p i‖ = 1)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ O3Mat)
    (hle : l2Norm (fun i => actMat R (q i) - p i) ≤ 1) :
    (Real.sqrt 3 / 2) * l2Norm (fun i => actMat R (q i) - p i) ≤
      l2Norm (tanProj p (fun i => actMat R (q i) - p i)) := by
  let u : Fin N → E3 := fun i => actMat R (q i) - p i
  have hR' : Rᵀ * R = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hR
  have hu_sq_le_1 : l2NormSq u ≤ 1 := by
    have hsq := pow_le_pow_left₀ (l2Norm_nonneg u) hle 2
    simpa [l2Norm_sq] using hsq
  have hvertex : ∀ i : Fin N, (3 / 4 : ℝ) * ‖u i‖ ^ 2 ≤ ‖tanProj p u i‖ ^ 2 := by
    intro i
    have hw : ‖actMat R (q i)‖ = 1 := by rw [norm_actMat hR', hq i]
    have hvi : ‖tanProj p u i‖ ^ 2 = ‖u i‖ ^ 2 - (1 / 4 : ℝ) * ‖u i‖ ^ 4 :=
      tanProj_norm_sq_vertex hw (hp i)
    have hui_le : ‖u i‖ ^ 2 ≤ 1 :=
      le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (‖u j‖)) (Finset.mem_univ i)) hu_sq_le_1
    have h4 : ‖u i‖ ^ 4 ≤ ‖u i‖ ^ 2 := by
      have : ‖u i‖ ^ 4 = ‖u i‖ ^ 2 * ‖u i‖ ^ 2 := by ring
      rw [this]
      exact mul_le_of_le_one_right (sq_nonneg _) hui_le
    linarith
  have hsum_ge : (3 / 4 : ℝ) * l2NormSq u ≤ l2NormSq (tanProj p u) := by
    rw [l2NormSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hvertex i
  have hsqrt : Real.sqrt ((3 / 4 : ℝ) * l2NormSq u) ≤ l2Norm (tanProj p u) :=
    Real.sqrt_le_sqrt hsum_ge
  have hlhs : Real.sqrt ((3 / 4 : ℝ) * l2NormSq u) = (Real.sqrt 3 / 2) * l2Norm u := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    rfl
  rwa [hlhs] at hsqrt

theorem contact_inner_quadratic_lower_bound {N : ℕ} {q p : Fin N → E3}
    (hq : ∀ i, ‖q i‖ = 1) (hp : ∀ i, ‖p i‖ = 1)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ O3Mat)
    {i j : Fin N} (hij : i ≠ j) {u0 : ℝ} (hu0_0 : 0 ≤ u0) (_hu0_1 : u0 ≤ 1)
    (hcontact : ⟪p i, p j⟫ = u0) :
    (⟪p i, tanProj p (fun k => actMat R (q k) - p k) j⟫ +
      ⟪tanProj p (fun k => actMat R (q k) - p k) i, p j⟫) -
        ((1 + u0) / 2) * l2Norm (fun k => actMat R (q k) - p k) ^ 2 ≤
      ⟪actMat R (q i), actMat R (q j)⟫ - u0 := by
  let w : Fin N → E3 := fun k => actMat R (q k)
  let u : Fin N → E3 := fun k => w k - p k
  let v : Fin N → E3 := tanProj p u
  have hR' : Rᵀ * R = 1 := by simpa [Matrix.mem_orthogonalGroup_iff'] using hR
  have hwi : ‖w i‖ = 1 := by rw [show w i = actMat R (q i) from rfl, norm_actMat hR', hq i]
  have hwj : ‖w j‖ = 1 := by rw [show w j = actMat R (q j) from rfl, norm_actMat hR', hq j]
  -- Reuse LeanGeometricRigidity.Proved.innerAt_add_smul at s = 1
  have hexp_pl := GeometricRigidity.Proved.innerAt_add_smul (toPlacement p) (toPlacement u) 1 i j
  have hpu : toPlacement p + (1 : ℝ) • toPlacement u = toPlacement w := by
    ext ⟨k, a⟩
    simp [toPlacement, u, w]
  rw [hpu] at hexp_pl
  have hexp : ⟪w i, w j⟫ = u0 + (⟪p i, u j⟫ + ⟪u i, p j⟫) + ⟪u i, u j⟫ := by
    have h1 := hexp_pl
    rw [← inner_eq_innerAt w i j, ← inner_eq_innerAt p i j, ← inner_eq_innerAt u i j, hcontact] at h1
    have hrate : GeometricRigidity.innerRate (toPlacement p) (toPlacement u) i j =
        ⟪p i, u j⟫ + ⟪u i, p j⟫ := by
      simp only [GeometricRigidity.innerRate, GeometricRigidity.dot, GeometricRigidity.point,
        toPlacement, inner_E3_eq, Fin.sum_univ_three]
    rw [hrate] at h1
    linarith
  have htan : ⟪p i, u j⟫ + ⟪u i, p j⟫ =
      (⟪p i, v j⟫ + ⟪v i, p j⟫) - (u0 / 2) * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
    have hui : ⟪u i, p i⟫ = -(1 / 2 : ℝ) * ‖u i‖ ^ 2 := inner_sub_sphere_eq hwi (hp i)
    have huj : ⟪u j, p j⟫ = -(1 / 2 : ℝ) * ‖u j‖ ^ 2 := inner_sub_sphere_eq hwj (hp j)
    simp only [v, tanProj, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hcontact, hui, huj]
    ring
  have hcs : -(1 / 2 : ℝ) * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) ≤ ⟪u i, u j⟫ := by
    have habs : |⟪u i, u j⟫| ≤ ‖u i‖ * ‖u j‖ := abs_real_inner_le_norm (u i) (u j)
    have hneg : -(‖u i‖ * ‖u j‖) ≤ ⟪u i, u j⟫ := neg_le_of_abs_le habs
    have ham : 2 * (‖u i‖ * ‖u j‖) ≤ ‖u i‖ ^ 2 + ‖u j‖ ^ 2 := by
      linarith [two_mul_le_add_sq ‖u i‖ ‖u j‖]
    linarith
  have hpair_le : ‖u i‖ ^ 2 + ‖u j‖ ^ 2 ≤ l2Norm u ^ 2 := by
    rw [l2Norm_sq u, l2NormSq]
    have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hs : ∑ k ∈ ({i, j} : Finset (Fin N)), ‖u k‖ ^ 2 ≤ ∑ k : Fin N, ‖u k‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => sq_nonneg (‖u k‖)
    rw [Finset.sum_pair hij] at hs
    exact hs
  have hcoef : 0 ≤ (1 + u0) / 2 := by linarith
  have htail := mul_le_mul_of_nonneg_left hpair_le hcoef
  linarith

end

end TammesContactGraphs.LocalOpt
