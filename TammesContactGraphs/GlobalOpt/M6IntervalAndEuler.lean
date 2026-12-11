import TammesContactGraphs.GlobalOpt.M6TrustedStatements

/-!
# M6 Interval Split (`2π/7`) and Exact `ℤ` Euler–Degree–Face Identities (Tracks B1 & C1a)

Proves:
1. `tammes17_interval_split_two_pi_div_seven` (`Trusted_tammes17_interval_split_two_pi_div_seven`):
   Exact dichotomy at `2π / 7` on any active contact map `M` satisfying `M5CommonMapWitness p M`.
2. `activeMap_euler_degree_face_identities` (`Trusted_activeMap_euler_degree_face_identities`):
   All 8 exact `ℤ` Euler–degree–face identities for any Euler-2 active contact map `M` with
   vertex degrees in `[3, 5]` and face lengths in `[3, 7]`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## Theorem 11 (Track B1): Interval Split at `2π / 7` -/

/-- **M6 Theorem 11 (Track B1)**: Exact dichotomy at `2 * Real.pi / 7` on the common active
contact map `M`. -/
theorem tammes17_interval_split_two_pi_div_seven :
    Trusted_tammes17_interval_split_two_pi_div_seven := by
  intro p _hp D _ _ M hM
  obtain ⟨hedge, _, _, _, _, _, _, hconv, _, _, hperim, _, _, _, _⟩ := hM
  constructor
  · intro hge d
    have hp_lt := hperim d
    have hside : ∀ i : Fin (faceLen M d),
        geoDist (faceCyclePoly (activeCorePts p) M d i)
          (faceCyclePoly (activeCorePts p) M d (cycNext i)) = tammes17 :=
      fun i => activeMap_face_edge_geoDist_eq_tammes17 M hedge d i
    have hsum :
        (∑ i : Fin (faceLen M d),
          geoDist (faceCyclePoly (activeCorePts p) M d i)
            (faceCyclePoly (activeCorePts p) M d (cycNext i))) =
        (faceLen M d : ℝ) * tammes17 := by
      simp [hside]
    rw [hsum] at hp_lt
    have hmul : (faceLen M d : ℝ) * (2 * Real.pi / 7) < 2 * Real.pi := by
      have hnn : (0 : ℝ) ≤ (faceLen M d : ℝ) := Nat.cast_nonneg _
      have hle : (faceLen M d : ℝ) * (2 * Real.pi / 7) ≤ (faceLen M d : ℝ) * tammes17 :=
        mul_le_mul_of_nonneg_left hge hnn
      linarith
    have hlt7 : (faceLen M d : ℝ) < 7 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hlt7_nat : faceLen M d < 7 := by exact_mod_cast hlt7
    omega
  · intro hlt
    have hcos_eq : Real.cos tammes17 = uOpt17 := by
      rw [← arccos_uOpt17, Real.cos_arccos]
      · linarith [three_fifths_lt_uOpt17]
      · linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
    have ht_nonneg : 0 ≤ tammes17 := by
      rw [← arccos_uOpt17]
      exact Real.arccos_nonneg _
    have h2pi7_le_pi : 2 * Real.pi / 7 ≤ Real.pi := by linarith [Real.pi_pos]
    have hcos_lt : Real.cos (2 * Real.pi / 7) < Real.cos tammes17 :=
      Real.strictAntiOn_cos ⟨ht_nonneg, hlt.le.trans h2pi7_le_pi⟩
        ⟨by linarith [Real.pi_pos], h2pi7_le_pi⟩ hlt
    rw [hcos_eq] at hcos_lt
    exact ⟨hcos_lt, uOpt17_bounds.2.1⟩

/-! ## Theorem 12 (Track C1a): Exact `ℤ` Euler–Degree–Face Identities -/

private lemma card_filter_eq_sum_three {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → ℕ) (hg : ∀ x : α, 3 ≤ g x ∧ g x ≤ 5) :
    Fintype.card α =
      (Finset.univ.filter fun x => g x = 3).card +
      (Finset.univ.filter fun x => g x = 4).card +
      (Finset.univ.filter fun x => g x = 5).card ∧
    (∑ x : α, g x) =
      3 * (Finset.univ.filter fun x => g x = 3).card +
      4 * (Finset.univ.filter fun x => g x = 4).card +
      5 * (Finset.univ.filter fun x => g x = 5).card := by
  let S3 := Finset.univ.filter fun x : α => g x = 3
  let S4 := Finset.univ.filter fun x : α => g x = 4
  let S5 := Finset.univ.filter fun x : α => g x = 5
  have h34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have h345 : Disjoint (S3 ∪ S4) S5 := by
    rw [Finset.disjoint_left]
    intro x hx hx5
    simp only [S3, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx5
    omega
  have hunion : S3 ∪ S4 ∪ S5 = Finset.univ := by
    ext x
    simp only [S3, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hg x
    omega
  have hcard : Fintype.card α = S3.card + S4.card + S5.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint h345,
      Finset.card_union_of_disjoint h34]
  have hsum : (∑ x : α, g x) = 3 * S3.card + 4 * S4.card + 5 * S5.card := by
    rw [← hunion, Finset.sum_union h345, Finset.sum_union h34]
    have hs3 : ∑ x ∈ S3, g x = 3 * S3.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ x ∈ S4, g x = 4 * S4.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hs5 : ∑ x ∈ S5, g x = 5 * S5.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs3, hs4, hs5]
  exact ⟨hcard, hsum⟩

private lemma card_filter_eq_sum_five {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → ℕ) (hg : ∀ x : α, 3 ≤ g x ∧ g x ≤ 7) :
    Fintype.card α =
      (Finset.univ.filter fun x => g x = 3).card +
      (Finset.univ.filter fun x => g x = 4).card +
      (Finset.univ.filter fun x => g x = 5).card +
      (Finset.univ.filter fun x => g x = 6).card +
      (Finset.univ.filter fun x => g x = 7).card ∧
    (∑ x : α, g x) =
      3 * (Finset.univ.filter fun x => g x = 3).card +
      4 * (Finset.univ.filter fun x => g x = 4).card +
      5 * (Finset.univ.filter fun x => g x = 5).card +
      6 * (Finset.univ.filter fun x => g x = 6).card +
      7 * (Finset.univ.filter fun x => g x = 7).card := by
  let S3 := Finset.univ.filter fun x : α => g x = 3
  let S4 := Finset.univ.filter fun x : α => g x = 4
  let S5 := Finset.univ.filter fun x : α => g x = 5
  let S6 := Finset.univ.filter fun x : α => g x = 6
  let S7 := Finset.univ.filter fun x : α => g x = 7
  have h34 : Disjoint S3 S4 := by rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have h34_5 : Disjoint (S3 ∪ S4) S5 := by
    rw [Finset.disjoint_left]; intro x hx hx5
    simp only [S3, S4, S5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx5
    omega
  have h345_6 : Disjoint (S3 ∪ S4 ∪ S5) S6 := by
    rw [Finset.disjoint_left]; intro x hx hx6
    simp only [S3, S4, S5, S6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx6
    omega
  have h3456_7 : Disjoint (S3 ∪ S4 ∪ S5 ∪ S6) S7 := by
    rw [Finset.disjoint_left]; intro x hx hx7
    simp only [S3, S4, S5, S6, S7, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx7
    omega
  have hunion : S3 ∪ S4 ∪ S5 ∪ S6 ∪ S7 = Finset.univ := by
    ext x
    simp only [S3, S4, S5, S6, S7, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hg x
    omega
  have hcard : Fintype.card α = S3.card + S4.card + S5.card + S6.card + S7.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint h3456_7,
      Finset.card_union_of_disjoint h345_6, Finset.card_union_of_disjoint h34_5,
      Finset.card_union_of_disjoint h34]
  have hsum : (∑ x : α, g x) =
      3 * S3.card + 4 * S4.card + 5 * S5.card + 6 * S6.card + 7 * S7.card := by
    rw [← hunion, Finset.sum_union h3456_7, Finset.sum_union h345_6,
      Finset.sum_union h34_5, Finset.sum_union h34]
    have hs3 : ∑ x ∈ S3, g x = 3 * S3.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hs4 : ∑ x ∈ S4, g x = 4 * S4.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hs5 : ∑ x ∈ S5, g x = 5 * S5.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hs6 : ∑ x ∈ S6, g x = 6 * S6.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    have hs7 : ∑ x ∈ S7, g x = 7 * S7.card := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2), Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hs3, hs4, hs5, hs6, hs7]
  exact ⟨hcard, hsum⟩

/-- General Euler–degree–face identities over `ℤ` for any Euler-2 combinatorial map `M` with
vertex degrees in `[3, 5]` and face lengths in `[3, 7]`. -/
lemma euler_degree_face_identities_of_bounds {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D)
    (heuler : M.eulerChar = 2)
    (hdeg : ∀ v : V, 3 ≤ M.vertexDeg v ∧ M.vertexDeg v ≤ 5)
    (hflen : ∀ d : D, 3 ≤ faceLen M d ∧ faceLen M d ≤ 7) :
    EulerDegreeFaceIdentitiesInt M := by
  classical
  let s := Equiv.Perm.SameCycle.setoid M.facePerm
  let Q := Quotient s
  let _ : DecidableRel s.r := Classical.decRel s.r
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : Fintype Q := Quotient.fintype s
  let lenQ : Q → ℕ := Quotient.lift (faceLen M) (fun _ _ h => faceLen_eq_of_sameCycle M h)
  have hv := card_filter_eq_sum_three M.vertexDeg hdeg
  have hdart_v : Fintype.card D = ∑ v : V, M.vertexDeg v := by
    have h := Finset.card_eq_sum_card_fiberwise (f := M.src) (s := (Finset.univ : Finset D))
      (t := (Finset.univ : Finset V)) (fun d _ => Finset.mem_univ (M.src d))
    simpa [CombMap.vertexDeg] using h
  have hQ_bounds : ∀ c : Q, 3 ≤ lenQ c ∧ lenQ c ≤ 7 := by
    intro c
    induction c using Quotient.inductionOn with
    | h d => exact hflen d
  have hf := card_filter_eq_sum_five lenQ hQ_bounds
  have hdart_f : Fintype.card D = ∑ c : Q, lenQ c := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s) (s := (Finset.univ : Finset D))
      (t := (Finset.univ : Finset Q)) (fun d _ => Finset.mem_univ (Quotient.mk s d))
    rw [Finset.card_univ] at h
    rw [h]
    refine Finset.sum_congr rfl fun c _ => ?_
    induction c using Quotient.inductionOn with
    | h d =>
      change (Finset.univ.filter fun x : D => Quotient.mk s x = Quotient.mk s d).card = faceLen M d
      unfold faceLen faceOrbitFinset
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Quotient.eq]
      exact ⟨fun hxd => hxd.symm, fun hdx => hdx.symm⟩
  have hF_eq : M.faceCount = Fintype.card Q := by
    unfold CombMap.faceCount cycleCount
    exact Fintype.card_congr (Equiv.refl Q)
  have hf_count_eq : ∀ k : ℕ, faceCountOfLen M k = (Finset.univ.filter fun c : Q => lenQ c = k).card := by
    intro k
    unfold faceCountOfLen
    congr 1
  have h2E : 2 * M.edgeCount = Fintype.card D := M.card_darts_eq_two_mul_edgeCount
  have hn_nat : Fintype.card V = vertexCountOfDeg M 3 + vertexCountOfDeg M 4 + vertexCountOfDeg M 5 :=
    hv.1
  have h2E_v_nat : 2 * M.edgeCount =
      3 * vertexCountOfDeg M 3 + 4 * vertexCountOfDeg M 4 + 5 * vertexCountOfDeg M 5 := by
    rw [h2E, hdart_v]; exact hv.2
  have h2E_f_nat : 2 * M.edgeCount =
      3 * faceCountOfLen M 3 + 4 * faceCountOfLen M 4 + 5 * faceCountOfLen M 5 +
      6 * faceCountOfLen M 6 + 7 * faceCountOfLen M 7 := by
    rw [h2E, hdart_f, hf_count_eq 3, hf_count_eq 4, hf_count_eq 5, hf_count_eq 6, hf_count_eq 7]
    exact hf.2
  have hF_nat : M.faceCount =
      faceCountOfLen M 3 + faceCountOfLen M 4 + faceCountOfLen M 5 +
      faceCountOfLen M 6 + faceCountOfLen M 7 := by
    rw [hF_eq, hf_count_eq 3, hf_count_eq 4, hf_count_eq 5, hf_count_eq 6, hf_count_eq 7]
    exact hf.1
  have hn_int : (Fintype.card V : ℤ) =
      (vertexCountOfDeg M 3 : ℤ) + (vertexCountOfDeg M 4 : ℤ) + (vertexCountOfDeg M 5 : ℤ) := by
    exact_mod_cast hn_nat
  have h2E_v_int : 2 * (M.edgeCount : ℤ) =
      3 * (vertexCountOfDeg M 3 : ℤ) + 4 * (vertexCountOfDeg M 4 : ℤ) + 5 * (vertexCountOfDeg M 5 : ℤ) := by
    exact_mod_cast h2E_v_nat
  have h2E_f_int : 2 * (M.edgeCount : ℤ) =
      3 * (faceCountOfLen M 3 : ℤ) + 4 * (faceCountOfLen M 4 : ℤ) + 5 * (faceCountOfLen M 5 : ℤ) +
      6 * (faceCountOfLen M 6 : ℤ) + 7 * (faceCountOfLen M 7 : ℤ) := by
    exact_mod_cast h2E_f_nat
  have hF_int : (M.faceCount : ℤ) =
      (faceCountOfLen M 3 : ℤ) + (faceCountOfLen M 4 : ℤ) + (faceCountOfLen M 5 : ℤ) +
      (faceCountOfLen M 6 : ℤ) + (faceCountOfLen M 7 : ℤ) := by
    exact_mod_cast hF_nat
  have heuler_int : (Fintype.card V : ℤ) - (M.edgeCount : ℤ) + (M.faceCount : ℤ) = 2 := heuler
  refine ⟨hn_int, h2E_v_int, h2E_f_int, hF_int, heuler_int, ?_, ?_, ?_⟩ <;> linarith

/-- **M6 Theorem 12 (Track C1a)**: Corrected exact `ℤ` Euler–degree–face identities on any
active contact map `M` satisfying `M5CommonMapWitness p M`. -/
theorem activeMap_euler_degree_face_identities :
    Trusted_activeMap_euler_degree_face_identities := by
  intro p _hp D _ _ M hM
  obtain ⟨_, hdeg, _, _, _, heuler, _, _, _, _, _, hflen, _, _, _⟩ := hM
  exact euler_degree_face_identities_of_bounds M heuler (fun v => (hdeg v).2) hflen

end

end TammesContactGraphs.GlobalOpt
