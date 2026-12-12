import TammesContactGraphs.GlobalOpt.M6Completeness
import TammesContactGraphs.GlobalOpt.M7bBoundaryAndCert

/-!
# M8a Tracks A & B — Necessary Optimality Stress Conditions and Gram-Space Farkas Soundness

This module establishes the kernel-level mathematical foundation for M8a
(Optimality-Aware Gram Refutation):

1. **Track A — Necessary Optimality Condition (`exists_normalized_nonneg_equilibrium_stress_of_isLocalOptimal`)**:
   Every locally (and hence globally) optimal spherical code `p : Fin N → UnitSphere`
   at contact inner-product level `u ∈ [0, 1)` admits a normalized nonnegative equilibrium
   stress `w : Fin N × Fin N → ℝ` supported on the true contact graph
   `E(p, u) = { (i, j) | i < j ∧ ⟪p i, p j⟫ = u }`:
   - `w_e ≥ 0` for all `e ∈ E(p, u)`,
   - `∑_{e ∈ E(p, u)} w_e = 1`,
   - `∑_{j : {i, j} ∈ E(p, u)} w_{ij} (p_j - u p_i) = 0` for every vertex `i`.
   Note: this is strictly a necessary condition for optimality (never a sufficient condition),
   and allows `w_e = 0` on zero-stress contact edges and zero incident stress at rattlers.

2. **M6 + M8a Integrated Completeness (`tammes17_m8a_integrated_completeness`)**:
   Combines `tammes17_m6_integrated_completeness` with `isOptimal17_exists_equilibrium_stress`
   without altering any existing M6 trusted statement.

3. **Track B — Gram-Space Projection and Interval-Coefficient Stress LP Soundness**:
   - `gram_equilibrium_stress_necessary`: inner-product projection of the vertex equilibrium
     equations against every `p_k` yields linear homogeneous equations in `w` whose coefficients
     depend solely on `u` and the Gram matrix `G_{jk} = ⟪p_j, p_k⟫`.
   - `interval_stress_farkas_refutes` and `interval_stress_lp_signed_sound`: exact rational
     Farkas dual soundness for interval-enclosed Gram stress linear systems, matching
     `verify_stress_farkas_mpq` in `scripts/verify_m2_strict_mpfr.c`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open scoped BigOperators RealInnerProductSpace
open TammesContactGraphs.Danzer17

/-! ## 1. True Contact Graph and Equilibrium Stress Definitions -/

/-- The true contact edge set `E(p, u) = { (i, j) | i < j ∧ ⟪p i, p j⟫ = u }`. -/
def trueContactEdges {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ inner ℝ (p e.1).1 (p e.2).1 = u

/-- Contribution of an undirected contact edge `e = (a, b)` (`a < b`) to the tangential
equilibrium force at vertex `i`. -/
def edgeForceAt {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ) (i : Fin N) (e : Fin N × Fin N) : E3 :=
  if e.1 = i then (p e.2).1 - u • (p e.1).1
  else if e.2 = i then (p e.1).1 - u • (p e.2).1
  else 0

/-- A normalized nonnegative equilibrium stress on the true contact graph `E(p, u)`. -/
def IsEquilibriumStress {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ)
    (w : Fin N × Fin N → ℝ) : Prop :=
  (∀ e ∈ trueContactEdges p u, 0 ≤ w e) ∧
  (∑ e ∈ trueContactEdges p u, w e = 1) ∧
  (∀ i : Fin N, ∑ e ∈ trueContactEdges p u, w e • edgeForceAt p u i e = 0)

/-- Local optimality of a spherical code `p` at contact threshold `u`:
`p` is a valid spherical code at level `u` and no sufficiently close configuration on `S²`
strictly separates all pairs below `u`. -/
def IsLocalOptimalCode {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ) : Prop :=
  IsSphericalCode p u ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ q : Fin N → UnitSphere,
    (∀ i : Fin N, ‖(q i).1 - (p i).1‖ < δ) →
    ∃ i j : Fin N, i ≠ j ∧ u ≤ inner ℝ (q i).1 (q j).1

/-- Every globally optimal 17-point Tammes configuration is locally optimal at `uOpt17`. -/
theorem isLocalOptimalCode_of_isOptimal17 {p : Fin 17 → UnitSphere} (hp : IsOptimal17 p) :
    IsLocalOptimalCode p uOpt17 := by
  refine ⟨(isOptimal17_iff_isSphericalCode p).mp hp, 1, zero_lt_one, fun q _ => ?_⟩
  by_contra h
  push_neg at h
  have hcode_q : IsSphericalCode q uOpt17 := fun i j hij => le_of_lt (h i j hij)
  have hmax : ∃ u' : ℝ, u' < uOpt17 ∧ IsSphericalCode q u' := by
    let S : Finset (Fin 17 × Fin 17) := Finset.univ.filter fun e => e.1 ≠ e.2
    have hSne : S.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
    let M : ℝ := S.sup' hSne (fun e => inner ℝ (q e.1).1 (q e.2).1)
    refine ⟨M, ?_, ?_⟩
    · rw [Finset.sup'_lt_iff]
      intro e he
      exact h e.1 e.2 (Finset.mem_filter.mp he).2
    · intro i j hij
      exact Finset.le_sup' (f := fun e : Fin 17 × Fin 17 => inner ℝ (q e.1).1 (q e.2).1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  obtain ⟨u', hu'_lt, hq_u'⟩ := hmax
  have hopt_le : tammes17 < Real.arccos u' := by
    rw [← arccos_uOpt17]
    have hu'_ge : -1 ≤ u' := by
      have h01 := hq_u' 0 1 (by decide)
      have hlb : (-1 : ℝ) ≤ inner ℝ (q 0).1 (q 1).1 := by
        have hcs := (abs_le.mp (abs_real_inner_le_norm (q 0).1 (q 1).1)).1
        rw [(q 0).2, (q 1).2, mul_one] at hcs
        exact hcs
      linarith
    have huOpt_le : uOpt17 ≤ 1 := by
      linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
    exact Real.arccos_lt_arccos hu'_ge hu'_lt huOpt_le
  have hsep : ∀ i j : Fin 17, i ≠ j → Real.arccos u' ≤ geoDist (q i) (q j) := by
    intro i j hij
    exact Real.arccos_le_arccos (hq_u' i j hij)
  have hmin : Real.arccos u' ≤ minGeoDist q := by
    exact le_minGeoDist_of_forall_ge q hsep
  linarith [minGeoDist_le_tammes17 q]

/-! ## 2. Track A: Necessary Equilibrium Stress via Hahn-Banach Separation -/

/-- Stacked configuration tangent space `ℝ^{N × 3}` equipped with Euclidean inner product. -/
abbrev ConfigSpace (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)

/-- Contact-edge gradient vector `g_e ∈ ConfigSpace N` whose vertex-`i` block is
`edgeForceAt p u i e`. -/
def edgeGrad {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ) (e : Fin N × Fin N) : ConfigSpace N :=
  WithLp.toLp 2 fun ic : Fin N × Fin 3 => edgeForceAt p u ic.1 e ic.2

/-- Extract the vertex-`i` 3D vector block from `v : ConfigSpace N`. -/
def configBlock {N : ℕ} (v : ConfigSpace N) (i : Fin N) : E3 :=
  WithLp.toLp 2 fun c : Fin 3 => v (i, c)

private lemma inner_edgeGrad {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ)
    {e : Fin N × Fin N} (he : e.1 < e.2) (v : ConfigSpace N) :
    inner ℝ (edgeGrad p u e) v =
      inner ℝ ((p e.2).1 - u • (p e.1).1) (configBlock v e.1) +
      inner ℝ ((p e.1).1 - u • (p e.2).1) (configBlock v e.2) := by
  have hne : e.1 ≠ e.2 := ne_of_lt he
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fintype.sum_prod_type]
  have hterm : ∀ i : Fin N,
      ∑ c : Fin 3, v (i, c) * edgeGrad p u e (i, c) =
        inner ℝ (edgeForceAt p u i e) (configBlock v i) := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, edgeGrad, configBlock, WithLp.ofLp_toLp]
  simp_rw [hterm]
  rw [Finset.sum_eq_add e.1 e.2 hne]
  · simp [edgeForceAt, hne, hne.symm]
  · intro i _ hi1 hi2
    simp [edgeForceAt, hi1.symm, hi2.symm]
  · intro _; exact Finset.mem_univ _
  · intro _; exact Finset.mem_univ _

private lemma edgeForceAt_perp {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ)
    {e : Fin N × Fin N} (he : e ∈ trueContactEdges p u) (i : Fin N) :
    inner ℝ (edgeForceAt p u i e) (p i).1 = 0 := by
  have hmem := (Finset.mem_filter.mp he).2
  have hdot : inner ℝ (p e.1).1 (p e.2).1 = u := hmem.2
  have hne : e.1 ≠ e.2 := ne_of_lt hmem.1
  unfold edgeForceAt
  split_ifs with h1 h2
  · subst h1
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, (p e.1).2, one_pow,
      real_inner_comm, hdot]
    ring
  · subst h2
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, (p e.2).2, one_pow, hdot]
    ring
  · simp

private lemma inner_tangential_proj {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ)
    {e : Fin N × Fin N} (he : e ∈ trueContactEdges p u) (v : ConfigSpace N) :
    let t : Fin N → E3 := fun i => configBlock v i - inner ℝ (configBlock v i) (p i).1 • (p i).1
    inner ℝ (p e.2).1 (t e.1) + inner ℝ (p e.1).1 (t e.2) = inner ℝ (edgeGrad p u e) v := by
  intro t
  have hmem := (Finset.mem_filter.mp he).2
  have hlt : e.1 < e.2 := hmem.1
  have hdot : inner ℝ (p e.1).1 (p e.2).1 = u := hmem.2
  rw [inner_edgeGrad p u hlt v]
  have h1 : inner ℝ (p e.2).1 (t e.1) =
      inner ℝ ((p e.2).1 - u • (p e.1).1) (configBlock v e.1) := by
    simp only [t, inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
      real_inner_comm (p e.2).1 (p e.1).1, hdot, real_inner_comm (configBlock v e.1) (p e.1).1]
    ring
  have h2 : inner ℝ (p e.1).1 (t e.2) =
      inner ℝ ((p e.1).1 - u • (p e.2).1) (configBlock v e.2) := by
    simp only [t, inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
      hdot, real_inner_comm (configBlock v e.2) (p e.2).1]
    ring
  linarith

private lemma exists_pos_lt_finset_m8a {α : Type*} (S : Finset α) {B : α → ℝ}
    (hB : ∀ a ∈ S, 0 < B a) (top : ℝ) (htop : 0 < top) :
    ∃ ε : ℝ, 0 < ε ∧ ε < top ∧ ∀ a ∈ S, ε < B a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨top / 2, by positivity, by linarith, by simp⟩
  | @insert a S ha ih =>
    have hBS : ∀ x ∈ S, 0 < B x := fun x hx => hB x (Finset.mem_insert_of_mem hx)
    obtain ⟨ε₀, hε0_pos, hε0_top, hε0_mem⟩ := ih hBS
    have ha_pos : 0 < B a := hB a (Finset.mem_insert_self a S)
    refine ⟨min ε₀ (B a / 2), lt_min hε0_pos (by positivity),
      (min_le_left _ _).trans_lt hε0_top, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (hε0_mem x hxS)

/-- **Track A Main Theorem (Necessary Optimality Condition)**:
Every locally optimal spherical code `p : Fin N → UnitSphere` at contact level `u ∈ [0, 1)`
admits a normalized nonnegative equilibrium stress `w` on its true contact graph `E(p, u)`. -/
theorem exists_normalized_nonneg_equilibrium_stress_of_isLocalOptimal {N : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) {p : Fin N → UnitSphere}
    (hloc : IsLocalOptimalCode p u) :
    ∃ w : Fin N × Fin N → ℝ, IsEquilibriumStress p u w := by
  classical
  rcases hloc with ⟨hcode, δ, hδ_pos, hopt⟩
  let E := trueContactEdges p u
  let S_fin : Finset (ConfigSpace N) := E.image (edgeGrad p u)
  let S : Set (ConfigSpace N) := (S_fin : Set (ConfigSpace N))
  have hzero : (0 : ConfigSpace N) ∈ convexHull ℝ S := by
    by_contra hnot
    have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
    have hclosed : IsClosed (convexHull ℝ S) := S_fin.finite_toSet.isClosed_convexHull ℝ
    obtain ⟨f, sep, hf0, hfs⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
    let v0 : ConfigSpace N := (InnerProductSpace.toDual ℝ (ConfigSpace N)).symm f
    have hfv : ∀ x : ConfigSpace N, inner ℝ v0 x = f x := fun _ =>
      InnerProductSpace.toDual_symm_apply
    let v : ConfigSpace N := -v0
    have hv_neg : ∀ e ∈ E, inner ℝ (edgeGrad p u e) v < 0 := by
      intro e he
      have hmem : edgeGrad p u e ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, rfl⟩))
      have hlt : f 0 < f (edgeGrad p u e) := hf0.trans (hfs _ hmem)
      rw [map_zero] at hlt
      rw [← hfv (edgeGrad p u e)] at hlt
      simp only [v, inner_neg_right, real_inner_comm (edgeGrad p u e) v0]
      linarith
    -- Tangential velocity field `t i ⊥ p i`
    let t : Fin N → E3 := fun i =>
      configBlock v i - inner ℝ (configBlock v i) (p i).1 • (p i).1
    have ht_perp : ∀ i : Fin N, inner ℝ (t i) (p i).1 = 0 := by
      intro i
      simp only [t, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, (p i).2, one_pow]
      ring
    have ht_rate : ∀ e ∈ E, inner ℝ (p e.2).1 (t e.1) + inner ℝ (p e.1).1 (t e.2) < 0 := by
      intro e he
      rw [inner_tangential_proj p u he v]
      exact hv_neg e he
    -- Define normalized spherical perturbation `q ε i = (p i + ε t i) / ‖p i + ε t i‖`
    have hnorm_sq : ∀ (ε : ℝ) (i : Fin N),
        ‖(p i).1 + ε • t i‖ ^ 2 = 1 + ε ^ 2 * ‖t i‖ ^ 2 := by
      intro ε i
      rw [norm_add_sq_real, (p i).2, one_pow, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, inner_smul_right, real_inner_comm (p i).1 (t i), ht_perp i]
      ring
    have hnorm_ge_one : ∀ (ε : ℝ) (i : Fin N), 1 ≤ ‖(p i).1 + ε • t i‖ := by
      intro ε i
      have hsq : 1 ≤ ‖(p i).1 + ε • t i‖ ^ 2 := by
        rw [hnorm_sq ε i]; nlinarith [sq_nonneg ε, sq_nonneg ‖t i‖]
      nlinarith [norm_nonneg ((p i).1 + ε • t i)]
    have hnorm_pos : ∀ (ε : ℝ) (i : Fin N), 0 < ‖(p i).1 + ε • t i‖ :=
      fun ε i => lt_of_lt_of_le zero_lt_one (hnorm_ge_one ε i)
    let q : ℝ → Fin N → UnitSphere := fun ε i =>
      ⟨‖(p i).1 + ε • t i‖⁻¹ • ((p i).1 + ε • t i), by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hnorm_pos ε i),
          inv_mul_cancel₀ (ne_of_gt (hnorm_pos ε i))]⟩
    -- Distance bound: `‖q ε i - p i‖ ≤ 2 * ε * ‖t i‖` for `ε > 0`
    have hdist : ∀ (ε : ℝ) (hε : 0 < ε) (i : Fin N),
        ‖(q ε i).1 - (p i).1‖ ≤ 2 * ε * ‖t i‖ := by
      intro ε hε i
      set r := ‖(p i).1 + ε • t i‖
      have hr1 : 1 ≤ r := hnorm_ge_one ε i
      have hr0 : 0 < r := hnorm_pos ε i
      have hdecomp : (q ε i).1 - (p i).1 =
          (r⁻¹ - 1) • (p i).1 + (r⁻¹ * ε) • t i := by
        simp only [q, smul_add, sub_smul, one_smul, smul_smul]
        abel
      rw [hdecomp]
      have htri := norm_add_le ((r⁻¹ - 1) • (p i).1) ((r⁻¹ * ε) • t i)
      rw [norm_smul, norm_smul, (p i).2, mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at htri
      have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have hinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
      have h1 : |r⁻¹ - 1| ≤ ε * ‖t i‖ := by
        rw [abs_of_nonpos (by linarith)]
        have hr_le : r ≤ 1 + ε * ‖t i‖ := by
          have hsq : r ^ 2 ≤ (1 + ε * ‖t i‖) ^ 2 := by
            rw [hnorm_sq ε i]; nlinarith [hε, norm_nonneg (t i)]
          nlinarith [hε, norm_nonneg (t i)]
        have hdiff : 1 - r⁻¹ = (r - 1) / r := by field_simp [ne_of_gt hr0]
        rw [show -(r⁻¹ - 1) = 1 - r⁻¹ by ring, hdiff]
        exact (div_le_iff₀ hr0).mpr (by nlinarith [hr1, hr_le])
      have h2 : |r⁻¹ * ε| * ‖t i‖ ≤ ε * ‖t i‖ := by
        rw [abs_of_pos (mul_pos hinv_pos hε)]
        nlinarith [hinv_le, hε, norm_nonneg (t i)]
      linarith
    -- Collect finitely many positive step-size bounds for:
    -- (a) staying inside the δ-ball, (b) contact edges strictly decreasing, (c) non-contact pairs < u
    let M_t : ℝ := 1 + ∑ i : Fin N, ‖t i‖
    have hMt_pos : 0 < M_t := by
      have : (0 : ℝ) ≤ ∑ i : Fin N, ‖t i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
      linarith
    have hti_le : ∀ i : Fin N, ‖t i‖ ≤ M_t := fun i => by
      have hle : ‖t i‖ ≤ ∑ j : Fin N, ‖t j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (t j)) (Finset.mem_univ i)
      linarith
    let NonContact : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun e => e.1 < e.2 ∧ inner ℝ (p e.1).1 (p e.2).1 < u
    -- Step bound for contact edges
    obtain ⟨ε₁, hε1_pos, hε1_top, hε1_E⟩ := exists_pos_lt_finset_m8a E
      (B := fun e => (-(inner ℝ (p e.2).1 (t e.1) + inner ℝ (p e.1).1 (t e.2))) / (M_t ^ 2))
      (fun e he => div_pos (by linarith [ht_rate e he]) (pow_pos hMt_pos 2))
      (δ / (2 * M_t)) (div_pos hδ_pos (by positivity))
    -- Step bound for non-contact pairs
    obtain ⟨ε, hε_pos, hε_lt1, hε_NC⟩ := exists_pos_lt_finset_m8a NonContact
      (B := fun e => (u - inner ℝ (p e.1).1 (p e.2).1) / (4 * M_t))
      (fun e he => div_pos (by linarith [(Finset.mem_filter.mp he).2.2]) (by positivity))
      ε₁ hε1_pos
    have hε_delta : ∀ i : Fin N, ‖(q ε i).1 - (p i).1‖ < δ := by
      intro i
      have hε_bound : ε < δ / (2 * M_t) := hε_lt1.trans hε1_top
      have hmul : 2 * ε * M_t < δ := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_t)).mp hε_bound
        linarith
      calc ‖(q ε i).1 - (p i).1‖ ≤ 2 * ε * ‖t i‖ := hdist ε hε_pos i
        _ ≤ 2 * ε * M_t := by nlinarith [hti_le i, hε_pos]
        _ < δ := hmul
    obtain ⟨i, j, hij, hij_ge⟩ := hopt (q ε) hε_delta
    -- WLOG assume a < b
    suffices hstrict : ∀ a b : Fin N, a < b → inner ℝ (q ε a).1 (q ε b).1 < u by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hstrict i j hlt]
      · rw [real_inner_comm] at hij_ge
        linarith [hstrict j i hgt]
    intro a b hab
    have hle : inner ℝ (p a).1 (p b).1 ≤ u := hcode a b (ne_of_lt hab)
    rcases lt_or_eq_of_le hle with hlt_ab | heq_ab
    · -- Non-contact pair: `⟪q a, q b⟫ - ⟪p a, p b⟫ ≤ ‖q a - p a‖ + ‖q b - p b‖ < u - ⟪p a, p b⟫`
      have hdiff : inner ℝ (q ε a).1 (q ε b).1 - inner ℝ (p a).1 (p b).1 ≤
          ‖(q ε a).1 - (p a).1‖ + ‖(q ε b).1 - (p b).1‖ := by
        have hrew : inner ℝ (q ε a).1 (q ε b).1 - inner ℝ (p a).1 (p b).1 =
            inner ℝ ((q ε a).1 - (p a).1) (q ε b).1 +
            inner ℝ (p a).1 ((q ε b).1 - (p b).1) := by
          rw [inner_sub_left, inner_sub_right]; ring
        rw [hrew]
        have h1 : inner ℝ ((q ε a).1 - (p a).1) (q ε b).1 ≤ ‖(q ε a).1 - (p a).1‖ := by
          have := (abs_le.mp (abs_real_inner_le_norm ((q ε a).1 - (p a).1) (q ε b).1)).2
          rw [(q ε b).2, mul_one] at this; exact this
        have h2 : inner ℝ (p a).1 ((q ε b).1 - (p b).1) ≤ ‖(q ε b).1 - (p b).1‖ := by
          have := (abs_le.mp (abs_real_inner_le_norm (p a).1 ((q ε b).1 - (p b).1))).2
          rw [(p a).2, one_mul] at this; exact this
        linarith
      have hmemNC : (a, b) ∈ NonContact := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt_ab⟩
      have hε_ab : ε < (u - inner ℝ (p a).1 (p b).1) / (4 * M_t) := hε_NC (a, b) hmemNC
      have h4 : 4 * ε * M_t < u - inner ℝ (p a).1 (p b).1 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_t)).mp hε_ab
        linarith
      have hda := hdist ε hε_pos a
      have hdb := hdist ε hε_pos b
      nlinarith [hti_le a, hti_le b, hε_pos]
    · -- Contact edge `(a, b) ∈ E`: numerator `< u` and denominator `≥ 1` (with `u ≥ 0`)
      have hmemE : (a, b) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, heq_ab⟩
      have hε_ab : ε < (-(inner ℝ (p b).1 (t a) + inner ℝ (p a).1 (t b))) / (M_t ^ 2) :=
        hε_lt1.trans (hε1_E (a, b) hmemE)
      have hquad : ε * (M_t ^ 2) < -(inner ℝ (p b).1 (t a) + inner ℝ (p a).1 (t b)) := by
        exact (lt_div_iff₀ (pow_pos hMt_pos 2)).mp hε_ab
      have hcs : inner ℝ (t a) (t b) ≤ M_t ^ 2 := by
        have := (abs_le.mp (abs_real_inner_le_norm (t a) (t b))).2
        have hta := hti_le a
        have htb := hti_le b
        nlinarith [norm_nonneg (t a), norm_nonneg (t b)]
      have hnum : inner ℝ ((p a).1 + ε • t a) ((p b).1 + ε • t b) < u := by
        rw [inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          heq_ab, real_inner_comm (t a) (p b).1]
        nlinarith [hε_pos, hquad, hcs]
      have hden_ge : 1 ≤ ‖(p a).1 + ε • t a‖ * ‖(p b).1 + ε • t b‖ := by
        nlinarith [hnorm_ge_one ε a, hnorm_ge_one ε b]
      have hden_pos : 0 < ‖(p a).1 + ε • t a‖ * ‖(p b).1 + ε • t b‖ :=
        mul_pos (hnorm_pos ε a) (hnorm_pos ε b)
      have hq_dot : inner ℝ (q ε a).1 (q ε b).1 =
          inner ℝ ((p a).1 + ε • t a) ((p b).1 + ε • t b) /
          (‖(p a).1 + ε • t a‖ * ‖(p b).1 + ε • t b‖) := by
        simp only [q, inner_smul_left, inner_smul_right]
        field_simp [ne_of_gt (hnorm_pos ε a), ne_of_gt (hnorm_pos ε b)]
      rw [hq_dot, div_lt_iff₀ hden_pos]
      nlinarith [hu0, hden_ge, hnum]
  -- Extract nonnegative normalized stress weights `w` from `0 ∈ convexHull ℝ S`
  rw [convexHull_eq] at hzero
  rcases hzero with ⟨ι, t, w0, z, hw0_nonneg, hw0_sum, hz_mem, hcm⟩
  rw [Finset.centerMass_eq_of_sum_1 _ hw0_sum] at hcm
  have hpick : ∀ k : ι, k ∈ t → ∃ e ∈ E, edgeGrad p u e = z k := by
    intro k hk
    have hm : z k ∈ S_fin := Finset.mem_coe.mp (hz_mem k hk)
    exact Finset.mem_image.mp hm
  have hEne : E.Nonempty := by
    by_contra hEempty
    rw [Finset.not_nonempty_iff_eq_empty] at hEempty
    have hSempty : S = ∅ := by simp [S, S_fin, hEempty]
    have ht_empty : t = ∅ := by
      by_contra hne
      obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := hz_mem k hk
      rw [hSempty] at this
      exact this
    rw [ht_empty, Finset.sum_empty] at hw0_sum
    exact zero_ne_one hw0_sum
  let e0 := hEne.choose
  let edgeMap : ι → Fin N × Fin N := fun k =>
    if hk : k ∈ t then (hpick k hk).choose else e0
  have hedgeMap_mem : ∀ k ∈ t, edgeMap k ∈ E := fun k hk => by
    simp only [edgeMap, dif_pos hk]
    exact (hpick k hk).choose_spec.1
  have hedgeMap_eq : ∀ k ∈ t, edgeGrad p u (edgeMap k) = z k := fun k hk => by
    simp only [edgeMap, dif_pos hk]
    exact (hpick k hk).choose_spec.2
  let w : Fin N × Fin N → ℝ := fun e => ∑ k ∈ t.filter (fun k => edgeMap k = e), w0 k
  refine ⟨w, ?_, ?_, ?_⟩
  · intro e _
    exact Finset.sum_nonneg fun k hk => hw0_nonneg k (Finset.mem_filter.mp hk).1
  · have hfib := Finset.sum_fiberwise_of_maps_to (s := t) (t := E) (g := edgeMap)
      (f := w0) hedgeMap_mem
    exact hfib.trans hw0_sum
  · have hsum_grad : ∑ e ∈ E, w e • edgeGrad p u e = 0 := by
      have hfib : ∑ e ∈ E, (∑ k ∈ t.filter (fun k => edgeMap k = e), w0 k • edgeGrad p u (edgeMap k)) =
          ∑ k ∈ t, w0 k • edgeGrad p u (edgeMap k) :=
        Finset.sum_fiberwise_of_maps_to (s := t) (t := E) (g := edgeMap)
          (f := fun k => w0 k • edgeGrad p u (edgeMap k)) hedgeMap_mem
      have hstep : ∑ e ∈ E, w e • edgeGrad p u e =
          ∑ k ∈ t, w0 k • edgeGrad p u (edgeMap k) := by
        rw [← hfib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
      rw [hstep]
      have hcongr : ∑ k ∈ t, w0 k • edgeGrad p u (edgeMap k) = ∑ k ∈ t, w0 k • z k :=
        Finset.sum_congr rfl fun k hk => by rw [hedgeMap_eq k hk]
      rw [hcongr]
      exact hcm
    intro i
    ext c
    have hcomp : (∑ e ∈ E, w e • edgeGrad p u e) (i, c) = (0 : ConfigSpace N) (i, c) :=
      congrFun (congrArg WithLp.ofLp hsum_grad) (i, c)
    simpa [edgeGrad, Finset.sum_apply, Pi.smul_apply] using hcomp

/-- **Tammes `N = 17` Necessary Optimality Stress Corollary**:
Every globally optimal 17-point spherical code admits a normalized nonnegative equilibrium
stress on its true contact graph `E(p, uOpt17)`. -/
theorem isOptimal17_exists_equilibrium_stress {p : Fin 17 → UnitSphere} (hp : IsOptimal17 p) :
    ∃ w : Fin 17 × Fin 17 → ℝ, IsEquilibriumStress p uOpt17 w := by
  have hu0 : 0 ≤ uOpt17 := by linarith [three_fifths_lt_uOpt17]
  have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
  exact exists_normalized_nonneg_equilibrium_stress_of_isLocalOptimal hu0 hu1
    (isLocalOptimalCode_of_isOptimal17 hp)

/-- **M6 + M8a Integrated Completeness**:
There exists a minimum-edge globally optimal 17-point spherical code satisfying BOTH
M6's `AdmissibleL17Pruned` AND M8a's normalized nonnegative equilibrium stress necessity. -/
theorem tammes17_m8a_integrated_completeness :
    ∃ p : Fin 17 → UnitSphere,
      IsMinEdgeOptimal17 p ∧
      AdmissibleL17Pruned p ∧
      ∃ w : Fin 17 × Fin 17 → ℝ, IsEquilibriumStress p uOpt17 w := by
  obtain ⟨p, hp, hadm⟩ := tammes17_m6_integrated_completeness
  exact ⟨p, hp, hadm, isOptimal17_exists_equilibrium_stress hp.1⟩

/-! ## 3. Track B: Gram-Space Projection and Interval-Coefficient Stress LP Soundness -/

/-- Gram-space linear coefficient of contact edge `e` in the `(i, k)` projected equilibrium
equation `⟪∑_e w_e edgeForceAt p u i e, p_k⟫ = 0`. -/
def gramStressCoeff {N : ℕ} (p : Fin N → UnitSphere) (u : ℝ)
    (i k : Fin N) (e : Fin N × Fin N) : ℝ :=
  if e.1 = i then inner ℝ (p e.2).1 (p k).1 - u * inner ℝ (p i).1 (p k).1
  else if e.2 = i then inner ℝ (p e.1).1 (p k).1 - u * inner ℝ (p i).1 (p k).1
  else 0

/-- **Track B.1 — Gram-Space Equilibrium Necessity**:
Projecting the vertex-`i` equilibrium equation against any vertex `p_k` yields a homogeneous
linear equation in `w` whose coefficients depend solely on `u` and the Gram matrix
`G_{jk} = ⟪p_j, p_k⟫`. -/
theorem gram_equilibrium_stress_necessary {N : ℕ} {p : Fin N → UnitSphere} {u : ℝ}
    {w : Fin N × Fin N → ℝ} (hw : IsEquilibriumStress p u w) (i k : Fin N) :
    ∑ e ∈ trueContactEdges p u, w e * gramStressCoeff p u i k e = 0 := by
  have hvi := hw.2.2 i
  have hdot : inner ℝ (∑ e ∈ trueContactEdges p u, w e • edgeForceAt p u i e) (p k).1 = 0 := by
    rw [hvi, inner_zero_left]
  rw [sum_inner] at hdot
  rw [← hdot]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inner_smul_left, starRingEnd_apply, star_trivial]
  congr 1
  unfold edgeForceAt gramStressCoeff
  split_ifs with h1 h2
  · subst h1; rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
  · subst h2; rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
  · rw [inner_zero_left]

/-- Exact simplification of `gramStressCoeff` when `{i, k}` is a contact edge (`⟪p_i, p_k⟫ = u`):
- For `e = {i, k}`, the coefficient is `1 - u^2`.
- For `e = {i, j}` (`j ≠ k`), the coefficient is `⟪p_j, p_k⟫ - u^2`. -/
theorem gramStressCoeff_of_contact {N : ℕ} {p : Fin N → UnitSphere} {u : ℝ}
    {i k : Fin N} (hik : inner ℝ (p i).1 (p k).1 = u) (e : Fin N × Fin N) :
    gramStressCoeff p u i k e =
      if e.1 = i then
        if e.2 = k then 1 - u ^ 2 else inner ℝ (p e.2).1 (p k).1 - u ^ 2
      else if e.2 = i then
        if e.1 = k then 1 - u ^ 2 else inner ℝ (p e.1).1 (p k).1 - u ^ 2
      else 0 := by
  unfold gramStressCoeff
  split_ifs with h1 h2 h3 h4
  · subst h2; rw [real_inner_self_eq_norm_sq, (p k).2, one_pow, hik]; ring
  · rw [hik]; ring
  · subst h4; rw [real_inner_self_eq_norm_sq, (p k).2, one_pow, hik]; ring
  · rw [hik]; ring
  · rfl

/-- **Track B.2 — Exact Rational Interval-Coefficient Farkas Refutation**:
Given an interval enclosure `lo r e ≤ C r e ≤ hi r e` of an `m × n_e` real coefficient matrix `C`,
if a nonnegative rational dual vector `y : Fin m → ℚ` certifies that every column lower bound
`∑ r, y r * lo r e` is strictly positive, then NO nonnegative normalized vector `w`
(`w ≥ 0`, `∑ e, w e = 1`) can satisfy `∑ e, C r e * w e = 0` for all `r`. -/
theorem interval_stress_farkas_refutes {m n_e : ℕ}
    (lo hi : Fin m → Fin n_e → ℚ) (C : Fin m → Fin n_e → ℝ)
    (hencl : ∀ r e, (lo r e : ℝ) ≤ C r e ∧ C r e ≤ (hi r e : ℝ))
    (y : Fin m → ℚ) (hy : ∀ r, 0 ≤ y r)
    (hcert : ∀ e : Fin n_e, (0 : ℚ) < ∑ r : Fin m, y r * lo r e) :
    ¬ ∃ w : Fin n_e → ℝ,
      (∀ e, 0 ≤ w e) ∧ (∑ e, w e = 1) ∧ (∀ r, ∑ e, C r e * w e = 0) := by
  rintro ⟨w, hw_nonneg, hw_sum, hw_eq⟩
  have hcol_pos : ∀ e : Fin n_e, 0 < ∑ r : Fin m, (y r : ℝ) * C r e := by
    intro e
    have hq : (0 : ℝ) < ((∑ r : Fin m, y r * lo r e : ℚ) : ℝ) := by exact_mod_cast hcert e
    push_cast at hq
    have hle : ∑ r : Fin m, (y r : ℝ) * (lo r e : ℝ) ≤ ∑ r : Fin m, (y r : ℝ) * C r e :=
      Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hencl r e).1 (by exact_mod_cast hy r)
    linarith
  have hzero : ∑ e : Fin n_e, w e * (∑ r : Fin m, (y r : ℝ) * C r e) = 0 := by
    calc ∑ e : Fin n_e, w e * (∑ r : Fin m, (y r : ℝ) * C r e)
        = ∑ e : Fin n_e, ∑ r : Fin m, (y r : ℝ) * (C r e * w e) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin m, ∑ e : Fin n_e, (y r : ℝ) * (C r e * w e) := Finset.sum_comm
      _ = ∑ r : Fin m, (y r : ℝ) * (∑ e : Fin n_e, C r e * w e) := by
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            rw [hw_eq r, mul_zero]
  have hne : ∃ e0 : Fin n_e, 0 < w e0 := by
    by_contra hall
    push_neg at hall
    have hsum0 : ∑ e : Fin n_e, w e = 0 :=
      Finset.sum_eq_zero fun e _ => le_antisymm (hall e) (hw_nonneg e)
    linarith
  obtain ⟨e0, he0⟩ := hne
  have hpos : 0 < ∑ e : Fin n_e, w e * (∑ r : Fin m, (y r : ℝ) * C r e) := by
    have hterm_nonneg : ∀ e ∈ (Finset.univ : Finset (Fin n_e)),
        0 ≤ w e * (∑ r : Fin m, (y r : ℝ) * C r e) :=
      fun e _ => mul_nonneg (hw_nonneg e) (le_of_lt (hcol_pos e))
    have hsingle : w e0 * (∑ r : Fin m, (y r : ℝ) * C r e0) ≤
        ∑ e : Fin n_e, w e * (∑ r : Fin m, (y r : ℝ) * C r e) :=
      Finset.single_le_sum hterm_nonneg (Finset.mem_univ e0)
    have hstrict : 0 < w e0 * (∑ r : Fin m, (y r : ℝ) * C r e0) :=
      mul_pos he0 (hcol_pos e0)
    linarith
  linarith

/-- **Track B.3 — Signed-Row Soundness Wrapper (Exact Match to `verify_stress_farkas_mpq`)**:
Each dual entry chooses either `+C r` (sign `false`, lower bound `lo r e`) or `-C r`
(sign `true`, lower bound `-hi r e`). If `y ≥ 0` certifies strict positivity on every edge
column, then no normalized nonnegative equilibrium stress exists. -/
theorem interval_stress_lp_signed_sound {m n_e : ℕ}
    (lo hi : Fin m → Fin n_e → ℚ) (C : Fin m → Fin n_e → ℝ)
    (hencl : ∀ r e, (lo r e : ℝ) ≤ C r e ∧ C r e ≤ (hi r e : ℝ))
    (sign : Fin m → Bool) (y : Fin m → ℚ) (hy : ∀ r, 0 ≤ y r)
    (hcert : ∀ e : Fin n_e,
      (0 : ℚ) < ∑ r : Fin m, y r * (if sign r then -hi r e else lo r e)) :
    ¬ ∃ w : Fin n_e → ℝ,
      (∀ e, 0 ≤ w e) ∧ (∑ e, w e = 1) ∧ (∀ r, ∑ e, C r e * w e = 0) := by
  let lo' : Fin m → Fin n_e → ℚ := fun r e => if sign r then -hi r e else lo r e
  let hi' : Fin m → Fin n_e → ℚ := fun r e => if sign r then -lo r e else hi r e
  let C' : Fin m → Fin n_e → ℝ := fun r e => if sign r then -C r e else C r e
  have hencl' : ∀ r e, (lo' r e : ℝ) ≤ C' r e ∧ C' r e ≤ (hi' r e : ℝ) := by
    intro r e
    cases hs : sign r <;> simp only [lo', hi', C', hs, Bool.false_eq_true, ↓reduceIte, Rat.cast_neg]
    · exact hencl r e
    · exact ⟨neg_le_neg (hencl r e).2, neg_le_neg (hencl r e).1⟩
  have href := interval_stress_farkas_refutes lo' hi' C' hencl' y hy hcert
  rintro ⟨w, hw0, hw1, hweq⟩
  apply href
  refine ⟨w, hw0, hw1, fun r => ?_⟩
  cases hs : sign r <;> simp only [C', hs, Bool.false_eq_true, ↓reduceIte]
  · exact hweq r
  · simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib, hweq r, neg_zero]

end

end TammesContactGraphs.GlobalOpt
