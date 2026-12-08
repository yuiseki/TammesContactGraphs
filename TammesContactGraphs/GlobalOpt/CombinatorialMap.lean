import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Combinatorial Maps, Ribbon Euler Inequality, Edge Deletion & 2-Connectivity

Pure finite permutation machinery (zero spherical geometry) underlying Stage 2 of M5:

1. **Cycle counts & transposition algebra**:
   `cycleCount`, `cycleCount_inv`, `cycleCount_conj`, `cycleCount_mul_comm`,
   `cycleCount_subtypePerm_compl`, and `cycleCount_mul_swap` / `cycleCount_swap_mul`.
2. **General ribbon-graph Euler inequality**:
   `compCount` and `ribbon_euler_le`:
   `(cycleCount rot : ℤ) - (Fintype.card D / 2 : ℤ) + (cycleCount (rot.symm * inv) : ℤ) ≤ 2 * (compCount rot inv : ℤ)`.
3. **Simple combinatorial maps (`CombMap V D`)**:
   Euler inequality `combMap_euler_le`, connectivity-preserving edge deletion `CombMap.deleteEdge`
   (proving that deleting a non-bridge edge in an Euler-2 map merges two distinct faces and preserves
   `V - E + F = 2`), and `two_connected_of_vertex_simple_faces`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

/-! ## Cycle Counts and Permutation Algebra -/

/-- Number of cycles (orbits of `SameCycle`) of a permutation `π` on a finite type `D`. -/
def cycleCount {D : Type*} [Fintype D] (π : Equiv.Perm D) : ℕ := by
  classical
  exact Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid π))

/-- Component equivalence setoid of a ribbon graph `(rot, inv)` on `D`. -/
def compSetoid {D : Type*} (rot inv : Equiv.Perm D) : Setoid D where
  r := Relation.EqvGen (fun x y => y = rot x ∨ y = inv x)
  iseqv := ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
    fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2⟩

/-- Number of connected components of `(rot, inv)` on `D`. -/
def compCount {D : Type*} [Fintype D] (rot inv : Equiv.Perm D) : ℕ := by
  classical
  exact Fintype.card (Quotient (compSetoid rot inv))

private lemma card_subtype_ne_add_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  let e : {x : α // x ≠ a} ≃ (Finset.univ.erase a) :=
    { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
      invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h_eq : Fintype.card {x : α // x ≠ a} = (Finset.univ.erase a).card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  have h_erase : (Finset.univ.erase a).card + 1 = Fintype.card α :=
    Finset.card_erase_add_one (Finset.mem_univ a)
  omega

private theorem cycleCount_eq_of_equiv {D₁ D₂ : Type*} [Fintype D₁] [Fintype D₂]
    (π₁ : Equiv.Perm D₁) (π₂ : Equiv.Perm D₂) (e : D₁ ≃ D₂)
    (he : ∀ x y : D₁, π₁.SameCycle x y ↔ π₂.SameCycle (e x) (e y)) :
    cycleCount π₁ = cycleCount π₂ := by
  classical
  dsimp [cycleCount]
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid π₂) (e x))
        (fun _ _ h => @Quotient.sound _ (Equiv.Perm.SameCycle.setoid π₂) _ _ ((he _ _).mp h))
      invFun := Quotient.lift (fun u => Quotient.mk (Equiv.Perm.SameCycle.setoid π₁) (e.symm u))
        (fun u₁ u₂ h => by
          change π₂.SameCycle u₁ u₂ at h
          exact @Quotient.sound _ (Equiv.Perm.SameCycle.setoid π₁) _ _
            ((he _ _).mpr (by simpa using h)))
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quotient.inductionOn with
    | h x => simp
  · intro q
    induction q using Quotient.inductionOn with
    | h u => simp

theorem cycleCount_inv {D : Type*} [Fintype D] (π : Equiv.Perm D) :
    cycleCount π⁻¹ = cycleCount π :=
  cycleCount_eq_of_equiv π⁻¹ π (Equiv.refl D) (fun _ _ => Equiv.Perm.sameCycle_inv)

theorem cycleCount_conj {D : Type*} [Fintype D] (g π : Equiv.Perm D) :
    cycleCount (g * π * g⁻¹) = cycleCount π := by
  refine (cycleCount_eq_of_equiv π (g * π * g⁻¹) g fun x y => ?_).symm
  rw [Equiv.Perm.sameCycle_conj]
  simp

theorem cycleCount_mul_comm {D : Type*} [Fintype D] (a b : Equiv.Perm D) :
    cycleCount (a * b) = cycleCount (b * a) := by
  have h : b * a = a⁻¹ * (a * b) * (a⁻¹)⁻¹ := by group
  rw [h]
  exact (cycleCount_conj a⁻¹ (a * b)).symm

theorem cycleCount_rot_symm_mul_eq {D : Type*} [Fintype D] (rot inv : Equiv.Perm D)
    (hinv : inv * inv = 1) :
    cycleCount (rot.symm * inv) = cycleCount (rot * inv) := by
  rw [← cycleCount_inv (rot.symm * inv)]
  have hinv_inv : inv⁻¹ = inv := inv_eq_of_mul_eq_one_right hinv
  have h1 : (rot.symm * inv)⁻¹ = inv * rot := by
    rw [mul_inv_rev, hinv_inv]
    rfl
  rw [h1, cycleCount_mul_comm]

private lemma compl_pres_of_fix {D : Type*} (π : Equiv.Perm D) (a : D) (ha : π a = a) :
    ∀ x : D, π x ≠ a ↔ x ≠ a := fun x =>
  ⟨fun hx heq => hx (by subst heq; exact ha),
   fun hx heq => hx (π.injective (heq.trans ha.symm))⟩

/-- Removing one fixed point from `D` lowers `cycleCount` by exactly `1`. -/
theorem cycleCount_subtypePerm_compl {D : Type*} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) (a : D) (ha : π a = a) :
    cycleCount (π.subtypePerm (p := fun x => x ≠ a) (compl_pres_of_fix π a ha)) + 1 = cycleCount π := by
  classical
  let D' := {x : D // x ≠ a}
  let π' : Equiv.Perm D' := π.subtypePerm (p := fun x => x ≠ a) (compl_pres_of_fix π a ha)
  have ha_same : ∀ y : D, π.SameCycle a y ↔ y = a := fun y =>
    ⟨fun h => (h.eq_of_left ha).symm, fun hy => hy ▸ Equiv.Perm.SameCycle.refl π a⟩
  dsimp [cycleCount]
  rw [← Fintype.card_option]
  symm
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift (fun x : D =>
        if hx : x = a then none else some (Quotient.mk (Equiv.Perm.SameCycle.setoid π') ⟨x, hx⟩))
        (fun x y hxy => by
          change π.SameCycle x y at hxy
          by_cases hx : x = a
          · have hy : y = a := (ha_same y).mp (hx ▸ hxy)
            simp [hx, hy]
          · have hy : y ≠ a := fun hy' => hx ((ha_same x).mp (hy' ▸ hxy.symm))
            simp only [hx, hy, ↓reduceDIte]
            exact congrArg some (@Quotient.sound _ (Equiv.Perm.SameCycle.setoid π') _ _
              ((Equiv.Perm.sameCycle_subtypePerm (f := π)).mpr hxy)))
      invFun := fun o => match o with
        | none => Quotient.mk _ a
        | some q => Quotient.lift (fun x : D' => Quotient.mk (Equiv.Perm.SameCycle.setoid π) x.1)
            (fun x y h => @Quotient.sound _ (Equiv.Perm.SameCycle.setoid π) _ _
              ((Equiv.Perm.sameCycle_subtypePerm (f := π)).mp h)) q
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      dsimp only
      rw [Quotient.lift_mk]
      by_cases hx : x = a
      · subst hx; simp
      · rw [dite_eq_right_of_eq_false (eq_false hx)]
        exact Quotient.lift_mk _ _ _
  · rintro (none | q)
    · simp
    · induction q using Quotient.inductionOn with
      | h x =>
        dsimp only
        rw [Quotient.lift_mk, Quotient.lift_mk, dite_eq_right_of_eq_false (eq_false x.2)]

private theorem exists_min_pos_pow_eq {D : Type*} [Fintype D] (π : Equiv.Perm D) (a : D) :
    ∃ m : ℕ, 0 < m ∧ (π ^ m) a = a ∧ ∀ k : ℕ, 0 < k → k < m → (π ^ k) a ≠ a := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (π ^ m) a = a := by
    obtain ⟨i, hi, j, hj, hij, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := (Finset.univ : Finset (Fin (Fintype.card D + 1))))
        (t := (Finset.univ : Finset D))
        (f := fun k => (π ^ k.1) a)
        (by simp)
        (fun _ _ => Finset.mem_univ _)
    clear hi hj
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
    refine ⟨j.1 - i.1, Nat.sub_pos_of_lt hlt, ?_⟩
    have hpow : (π ^ (i.1 + (j.1 - i.1))) a = (π ^ i.1) a := by
      rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm
    rw [pow_add, Equiv.Perm.mul_apply] at hpow
    exact (π ^ i.1).injective hpow
  let m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  refine ⟨m, hm_pos, hm_eq, fun k hk0 hkm heq => ?_⟩
  exact Nat.find_min hex hkm ⟨hk0, heq⟩

private lemma mod_pow_eq {D : Type*} (π : Equiv.Perm D) (a : D) {m : ℕ}
    (hm_eq : (π ^ m) a = a) (k : ℕ) : (π ^ k) a = (π ^ (k % m)) a := by
  have hdiv : k = k % m + m * (k / m) := by linarith [Nat.div_add_mod k m]
  conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul]
  have hfix : ∀ t : ℕ, ((π ^ m) ^ t) a = a := fun t => by
    induction t with
    | zero => simp
    | succ t iht => rw [pow_succ', Equiv.Perm.mul_apply, iht, hm_eq]
  rw [hfix]

private theorem sameCycle_mul_swap_of_not_sameCycle {D : Type*} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) {a b : D} (_hab : a ≠ b) (hnot : ¬ π.SameCycle a b) (x y : D) :
    (π * Equiv.swap a b).SameCycle x y ↔
      π.SameCycle x y ∨ (π.SameCycle x a ∧ π.SameCycle y b) ∨ (π.SameCycle x b ∧ π.SameCycle y a) := by
  let σ := π * Equiv.swap a b
  have hσa : σ a = π b := by simp [σ]
  have hσb : σ b = π a := by simp [σ, Equiv.swap_apply_right]
  have hσother : ∀ z, z ≠ a → z ≠ b → σ z = π z := fun z hza hzb => by
    simp [σ, Equiv.swap_apply_of_ne_of_ne hza hzb]
  let R : D → D → Prop := fun u v =>
    π.SameCycle u v ∨ (π.SameCycle u a ∧ π.SameCycle v b) ∨ (π.SameCycle u b ∧ π.SameCycle v a)
  have hR_refl : ∀ u, R u u := fun u => Or.inl (Equiv.Perm.SameCycle.refl π u)
  have hR_symm : ∀ u v, R u v → R v u := by
    rintro u v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
  have hR_trans : ∀ u v w, R u v → R v w → R u w := by
    intro u v w huv hvw
    rcases huv with huv | ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · rcases hvw with hvw | ⟨hva, hwb⟩ | ⟨hvb, hwa⟩
      · exact Or.inl (huv.trans hvw)
      · exact Or.inr (Or.inl ⟨huv.trans hva, hwb⟩)
      · exact Or.inr (Or.inr ⟨huv.trans hvb, hwa⟩)
    · rcases hvw with hvw | ⟨hva, hwb⟩ | ⟨hvb, hwa⟩
      · exact Or.inr (Or.inl ⟨hua, hvw.symm.trans hvb⟩)
      · exact absurd (hva.symm.trans hvb) hnot
      · exact Or.inl (hua.trans hwa.symm)
    · rcases hvw with hvw | ⟨hva, hwb⟩ | ⟨hvb, hwa⟩
      · exact Or.inr (Or.inr ⟨hub, hvw.symm.trans hva⟩)
      · exact Or.inl (hub.trans hwb.symm)
      · exact absurd (hva.symm.trans hvb) hnot
  have hR_step : ∀ u, R u (σ u) := fun u => by
    by_cases hua : u = a
    · subst hua; right; left
      refine ⟨Equiv.Perm.SameCycle.rfl, ?_⟩
      rw [hσa]
      exact (Equiv.Perm.sameCycle_apply_left).mpr Equiv.Perm.SameCycle.rfl
    · by_cases hub : u = b
      · subst hub; right; right
        refine ⟨Equiv.Perm.SameCycle.rfl, ?_⟩
        rw [hσb]
        exact (Equiv.Perm.sameCycle_apply_left).mpr Equiv.Perm.SameCycle.rfl
      · left; rw [hσother u hua hub]
        exact (Equiv.Perm.sameCycle_apply_right).mpr Equiv.Perm.SameCycle.rfl
  constructor
  · intro hσ
    obtain ⟨k, hk⟩ := hσ.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => simpa using hR_refl x
    | succ k ihk =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hR_trans x ((σ ^ k) x) (σ ((σ ^ k) x)) ihk (hR_step _)
  · have h_cycle_a : ∀ z, π.SameCycle z a → σ.SameCycle z a := by
      intro z hza
      obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq π a
      have hpow_orbit : ∀ k : ℕ, 1 ≤ k → k ≤ m → σ.SameCycle (π a) ((π ^ k) a) := by
        intro k hk1 hkm
        induction k, hk1 using Nat.le_induction with
        | base => simp [Equiv.Perm.SameCycle.rfl]
        | succ k hk1 ih =>
          have hih := ih (Nat.le_of_succ_le hkm)
          have hka_ne_a : (π ^ k) a ≠ a := hm_min k hk1 (Nat.lt_of_succ_le hkm)
          have hka_ne_b : (π ^ k) a ≠ b := fun h => hnot ⟨k, h⟩
          have hstep : σ ((π ^ k) a) = (π ^ (k + 1)) a := by
            rw [hσother _ hka_ne_a hka_ne_b, pow_succ', Equiv.Perm.mul_apply]
          rw [← hstep]
          exact hih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
      have hpa_a : σ.SameCycle (π a) a := by
        have h := hpow_orbit m hm_pos le_rfl
        rwa [hm_eq] at h
      have hz_mem : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (π ^ k) a = z := by
        obtain ⟨k, hk⟩ := hza.symm.exists_nat_pow_eq
        have hmod : k % m < m := Nat.mod_lt k hm_pos
        have hpow_mod : (π ^ (k % m)) a = z := (mod_pow_eq π a hm_eq k).symm.trans hk
        by_cases h0 : k % m = 0
        · refine ⟨m, hm_pos, le_rfl, ?_⟩
          rw [hm_eq]; rw [h0, pow_zero] at hpow_mod; exact hpow_mod
        · exact ⟨k % m, Nat.pos_of_ne_zero h0, hmod.le, hpow_mod⟩
      obtain ⟨k, hk1, hkm, hkz⟩ := hz_mem
      rw [← hkz]
      exact ((hpow_orbit k hk1 hkm).symm).trans hpa_a
    have h_cycle_b : ∀ z, π.SameCycle z b → σ.SameCycle z b := by
      intro z hzb
      obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq π b
      have hpow_orbit : ∀ k : ℕ, 1 ≤ k → k ≤ m → σ.SameCycle (π b) ((π ^ k) b) := by
        intro k hk1 hkm
        induction k, hk1 using Nat.le_induction with
        | base => simp [Equiv.Perm.SameCycle.rfl]
        | succ k hk1 ih =>
          have hih := ih (Nat.le_of_succ_le hkm)
          have hkb_ne_b : (π ^ k) b ≠ b := hm_min k hk1 (Nat.lt_of_succ_le hkm)
          have hkb_ne_a : (π ^ k) b ≠ a := fun h => hnot (Equiv.Perm.SameCycle.symm ⟨k, h⟩)
          have hstep : σ ((π ^ k) b) = (π ^ (k + 1)) b := by
            rw [hσother _ hkb_ne_a hkb_ne_b, pow_succ', Equiv.Perm.mul_apply]
          rw [← hstep]
          exact hih.trans (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
      have hpb_b : σ.SameCycle (π b) b := by
        have h := hpow_orbit m hm_pos le_rfl
        rwa [hm_eq] at h
      have hz_mem : ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (π ^ k) b = z := by
        obtain ⟨k, hk⟩ := hzb.symm.exists_nat_pow_eq
        have hmod : k % m < m := Nat.mod_lt k hm_pos
        have hpow_mod : (π ^ (k % m)) b = z := (mod_pow_eq π b hm_eq k).symm.trans hk
        by_cases h0 : k % m = 0
        · refine ⟨m, hm_pos, le_rfl, ?_⟩
          rw [hm_eq]; rw [h0, pow_zero] at hpow_mod; exact hpow_mod
        · exact ⟨k % m, Nat.pos_of_ne_zero h0, hmod.le, hpow_mod⟩
      obtain ⟨k, hk1, hkm, hkz⟩ := hz_mem
      rw [← hkz]
      exact ((hpow_orbit k hk1 hkm).symm).trans hpb_b
    have hσ_ab : σ.SameCycle a b := by
      have h1 : σ.SameCycle a (π b) := by rw [← hσa]; exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
      have hpb_b : π.SameCycle (π b) b := Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
      exact h1.trans (h_cycle_b (π b) hpb_b)
    rintro (hxy | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩)
    · by_cases hxa : π.SameCycle x a
      · exact (h_cycle_a x hxa).trans (h_cycle_a y (hxy.symm.trans hxa)).symm
      · by_cases hxb : π.SameCycle x b
        · exact (h_cycle_b x hxb).trans (h_cycle_b y (hxy.symm.trans hxb)).symm
        · obtain ⟨k, hk⟩ := hxy.exists_nat_pow_eq
          have hpow : ∀ n : ℕ, (σ ^ n) x = (π ^ n) x := fun n => by
            induction n with
            | zero => rfl
            | succ n ihn =>
              rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihn]
              have hne_a : (π ^ n) x ≠ a := fun h => hxa ⟨n, h⟩
              have hne_b : (π ^ n) x ≠ b := fun h => hxb ⟨n, h⟩
              exact hσother _ hne_a hne_b
          refine ⟨(k : ℤ), ?_⟩
          simpa using (hpow k).trans hk
    · exact (h_cycle_a x hxa).trans (hσ_ab.trans (h_cycle_b y hyb).symm)
    · exact (h_cycle_b x hxb).trans (hσ_ab.symm.trans (h_cycle_a y hya).symm)

theorem cycleCount_mul_swap_of_not_sameCycle {D : Type*} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) {a b : D} (hab : a ≠ b) (hnot : ¬ π.SameCycle a b) :
    cycleCount (π * Equiv.swap a b) + 1 = cycleCount π := by
  classical
  let σ := π * Equiv.swap a b
  have hiff := sameCycle_mul_swap_of_not_sameCycle π hab hnot
  let qB : Quotient (Equiv.Perm.SameCycle.setoid π) := Quotient.mk _ b
  have hcard_split : Fintype.card {q : Quotient (Equiv.Perm.SameCycle.setoid π) // q ≠ qB} + 1 =
      cycleCount π := by
    dsimp [cycleCount]
    exact card_subtype_ne_add_one qB
  rw [← hcard_split]
  congr 1
  dsimp [cycleCount]
  refine (Fintype.card_congr ?_).symm
  refine
    { toFun := fun ⟨q, _⟩ => Quotient.lift (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x)
        (fun x y hxy => by
          change π.SameCycle x y at hxy
          exact @Quotient.sound _ (Equiv.Perm.SameCycle.setoid σ) _ _ ((hiff x y).mpr (Or.inl hxy))) q
      invFun := Quotient.lift (fun x =>
        if hx : π.SameCycle x b then
          ⟨Quotient.mk _ a, fun heq => hnot (Quotient.exact heq)⟩
        else
          ⟨Quotient.mk _ x, fun heq => hx (Quotient.exact heq)⟩)
        (fun x y hxy => by
          change σ.SameCycle x y at hxy
          have hR := (hiff x y).mp hxy
          by_cases hxb : π.SameCycle x b
          · have hyb : π.SameCycle y b ∨ π.SameCycle y a := by
              rcases hR with h | ⟨hxa, hyb⟩ | ⟨_, hya⟩
              · exact Or.inl (h.symm.trans hxb)
              · exact absurd (hxa.symm.trans hxb) hnot
              · exact Or.inr hya
            rcases hyb with hyb | hya
            · simp [hxb, hyb]
            · have hyb' : ¬ π.SameCycle y b := fun hy => hnot (hya.symm.trans hy)
              simp only [hxb, hyb', ↓reduceDIte]
              exact Subtype.ext (@Quotient.sound _ (Equiv.Perm.SameCycle.setoid π) _ _ hya.symm)
          · by_cases hyb : π.SameCycle y b
            · have hxa : π.SameCycle x a := by
                rcases hR with h | ⟨hxa, _⟩ | ⟨hxb', _⟩
                · exact absurd (h.trans hyb) hxb
                · exact hxa
                · exact absurd hxb' hxb
              simp only [hxb, hyb, ↓reduceDIte]
              exact Subtype.ext (@Quotient.sound _ (Equiv.Perm.SameCycle.setoid π) _ _ hxa)
            · have hxy_pi : π.SameCycle x y := by
                rcases hR with h | ⟨_, hyb'⟩ | ⟨hxb', _⟩
                · exact h
                · exact absurd hyb' hyb
                · exact absurd hxb' hxb
              simp only [hxb, hyb, ↓reduceDIte]
              exact Subtype.ext (@Quotient.sound _ (Equiv.Perm.SameCycle.setoid π) _ _ hxy_pi))
      left_inv := ?_
      right_inv := ?_ }
  · intro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h x =>
      have hxb : ¬ π.SameCycle x b := fun h => hq (@Quotient.sound _ (Equiv.Perm.SameCycle.setoid π) _ _ h)
      dsimp only
      rw [Quotient.lift_mk, Quotient.lift_mk]
      split_ifs
      rfl
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      by_cases hxb : π.SameCycle x b
      · dsimp only
        rw [Quotient.lift_mk]
        simp only [hxb, ↓reduceDIte]
        rw [Quotient.lift_mk]
        exact @Quotient.sound _ (Equiv.Perm.SameCycle.setoid σ) _ _
          ((hiff a x).mpr (Or.inr (Or.inl ⟨Equiv.Perm.SameCycle.rfl, hxb⟩)))
      · dsimp only
        rw [Quotient.lift_mk]
        simp only [hxb, ↓reduceDIte]
        rw [Quotient.lift_mk]

theorem cycleCount_mul_swap_of_sameCycle {D : Type*} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) {a b : D} (hab : a ≠ b) (hsame : π.SameCycle a b) :
    cycleCount (π * Equiv.swap a b) = cycleCount π + 1 := by
  let σ := π * Equiv.swap a b
  have hpi : π = σ * Equiv.swap a b := by
    simp [σ, mul_assoc]
  have hnot : ¬ σ.SameCycle b a := by
    have hex : ∃ m : ℕ, 0 < m ∧ (π ^ m) a = b := by
      obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
      refine ⟨k, Nat.pos_of_ne_zero fun h0 => hab ?_, hk⟩
      rw [h0, pow_zero] at hk
      exact hk
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hm_pos : 0 < m := hm_spec.1
    have hm_eq : (π ^ m) a = b := hm_spec.2
    have hm_min : ∀ k : ℕ, 0 < k → k < m → ¬ (0 < k ∧ (π ^ k) a = b) := fun k _ hkm =>
      Nat.find_min hex hkm
    have hσb : σ b = π a := by simp [σ, Equiv.swap_apply_right]
    have hσother : ∀ z, z ≠ a → z ≠ b → σ z = π z := fun z hza hzb => by
      simp [σ, Equiv.swap_apply_of_ne_of_ne hza hzb]
    have hpow_eq : ∀ k : ℕ, 1 ≤ k → k ≤ m → (σ ^ k) b = (π ^ k) a := by
      intro k hk1 hkm
      induction k, hk1 using Nat.le_induction with
      | base => simp [hσb]
      | succ k hk1 ih =>
        have hih := ih (Nat.le_of_succ_le hkm)
        have hlt : k < m := Nat.lt_of_succ_le hkm
        have hk_ne_b : (π ^ k) a ≠ b := fun h => hm_min k hk1 hlt ⟨hk1, h⟩
        have hk_ne_a : (π ^ k) a ≠ a := fun h => by
          have hm_sub : (π ^ (m - k)) a = b := by
            have h1 : (π ^ (m - k + k)) a = b := by
              rw [Nat.sub_add_cancel hlt.le]; exact hm_eq
            rwa [pow_add, Equiv.Perm.mul_apply, h] at h1
          exact hm_min (m - k) (Nat.sub_pos_of_lt hlt) (Nat.sub_lt hm_pos hk1) ⟨Nat.sub_pos_of_lt hlt, hm_sub⟩
        rw [pow_succ', Equiv.Perm.mul_apply, hih, hσother _ hk_ne_a hk_ne_b,
          ← Equiv.Perm.mul_apply, ← pow_succ']
    have hperiod : (σ ^ m) b = b := (hpow_eq m hm_pos le_rfl).trans hm_eq
    intro hba_sig
    obtain ⟨k, hk⟩ := hba_sig.exists_nat_pow_eq
    have hmod : k % m < m := Nat.mod_lt k hm_pos
    have hkm_eq : (σ ^ (k % m)) b = a := (mod_pow_eq σ b hperiod k).symm.trans hk
    by_cases h0 : k % m = 0
    · rw [h0, pow_zero] at hkm_eq; exact hab hkm_eq.symm
    · have h1le : 1 ≤ k % m := Nat.pos_of_ne_zero h0
      have heq_pi : (π ^ (k % m)) a = a := (hpow_eq (k % m) h1le hmod.le).symm.trans hkm_eq
      have hm_sub : (π ^ (m - k % m)) a = b := by
        have h1 : (π ^ (m - k % m + k % m)) a = b := by
          rw [Nat.sub_add_cancel hmod.le]; exact hm_eq
        rwa [pow_add, Equiv.Perm.mul_apply, heq_pi] at h1
      exact hm_min (m - k % m) (Nat.sub_pos_of_lt hmod) (Nat.sub_lt hm_pos h1le)
        ⟨Nat.sub_pos_of_lt hmod, hm_sub⟩
  have h1 := cycleCount_mul_swap_of_not_sameCycle σ hab (fun h => hnot h.symm)
  rw [← hpi] at h1
  exact h1.symm

theorem cycleCount_swap_mul_of_sameCycle {D : Type*} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) {a b : D} (hab : a ≠ b) (hsame : π.SameCycle a b) :
    cycleCount (Equiv.swap a b * π) = cycleCount π + 1 := by
  rw [cycleCount_mul_comm]
  exact cycleCount_mul_swap_of_sameCycle π hab hsame

/-! ## General Ribbon-Graph Euler Inequality -/

private theorem eqvGen_of_perm_zpow {D : Type*} (rot inv : Equiv.Perm D) (x : D) :
    ∀ k : ℤ, (compSetoid rot inv).r x ((rot ^ k) x) := by
  intro k
  induction k using Int.induction_on with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rfl))
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply]
    have hback : (compSetoid rot inv).r (rot⁻¹ ((rot ^ (-(k : ℤ))) x)) ((rot ^ (-(k : ℤ))) x) :=
      Relation.EqvGen.rel _ _ (Or.inl (by simp))
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ hback)

private lemma del_fix_props {D : Type} [DecidableEq D] (rot inv : Equiv.Perm D) (hinv : inv * inv = 1)
    (hinv_ne : ∀ d : D, inv d ≠ d) (d : D) :
    let e := inv d
    let rot₁ := Equiv.swap d (rot d) * rot
    let rot₂ := Equiv.swap e (rot₁ e) * rot₁
    let inv₂ := inv * Equiv.swap d e
    rot₂ d = d ∧ rot₂ e = e ∧ inv₂ d = d ∧ inv₂ e = e := by
  intro e rot₁ rot₂ inv₂
  have hed : e ≠ d := hinv_ne d
  have he_inv : inv e = d := by
    calc inv e = (inv * inv) d := rfl
      _ = d := by rw [hinv, Equiv.Perm.one_apply]
  have hr1d : rot₁ d = d := by simp [rot₁]
  have hr1e_ne : rot₁ e ≠ d := fun h => hed (rot₁.injective (h.trans hr1d.symm))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [rot₂, hr1d, Equiv.swap_apply_of_ne_of_ne hed.symm hr1e_ne.symm]
  · simp [rot₂]
  · simp [inv₂, he_inv]
  · simp [inv₂, e, Equiv.swap_apply_right]

private lemma compl2_pres {D : Type} (π : Equiv.Perm D) {d e : D} (hfd : π d = d) (hfe : π e = e) :
    ∀ x : D, (π x ≠ d ∧ π x ≠ e) ↔ (x ≠ d ∧ x ≠ e) := fun x =>
  ⟨fun ⟨h1, h2⟩ => ⟨fun h => h1 (by subst h; exact hfd), fun h => h2 (by subst h; exact hfe)⟩,
   fun ⟨h1, h2⟩ => ⟨fun h => h1 (π.injective (h.trans hfd.symm)),
     fun h => h2 (π.injective (h.trans hfe.symm))⟩⟩

private lemma card_compl2_add_two {D : Type} [Fintype D] [DecidableEq D] {d e : D} (hed : e ≠ d) :
    Fintype.card {x : D // x ≠ d ∧ x ≠ e} + 2 = Fintype.card D := by
  let e₂ : {x : D // x ≠ d ∧ x ≠ e} ≃ ((Finset.univ.erase d).erase e) :=
    { toFun := fun ⟨x, hxd, hxe⟩ =>
        ⟨x, Finset.mem_erase.mpr ⟨hxe, Finset.mem_erase.mpr ⟨hxd, Finset.mem_univ x⟩⟩⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨x, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h1 : ((Finset.univ.erase d).erase e).card + 1 = (Finset.univ.erase d).card :=
    Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hed, Finset.mem_univ e⟩)
  have h2 : (Finset.univ.erase d).card + 1 = Fintype.card D :=
    Finset.card_erase_add_one (Finset.mem_univ d)
  have h_eq : Fintype.card {x : D // x ≠ d ∧ x ≠ e} = ((Finset.univ.erase d).erase e).card := by
    rw [Fintype.card_congr e₂, Fintype.card_coe]
  omega

private lemma cycleCount_subtypePerm_compl2 {D : Type} [Fintype D] [DecidableEq D]
    (π : Equiv.Perm D) {d e : D} (hed : e ≠ d) (hd : π d = d) (he : π e = e) :
    cycleCount (π.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres π hd he)) + 2 = cycleCount π := by
  let D₁ := {x : D // x ≠ d}
  let D₂ := {x : D // x ≠ d ∧ x ≠ e}
  let π₁ : Equiv.Perm D₁ := π.subtypePerm (p := fun x => x ≠ d) (compl_pres_of_fix π d hd)
  have hπ1_e : π₁ ⟨e, hed⟩ = ⟨e, hed⟩ := Subtype.ext he
  have hs1 : cycleCount π₁ + 1 = cycleCount π := cycleCount_subtypePerm_compl π d hd
  have hs2 : cycleCount (π₁.subtypePerm (p := fun x => x ≠ ⟨e, hed⟩)
      (compl_pres_of_fix π₁ ⟨e, hed⟩ hπ1_e)) + 1 = cycleCount π₁ :=
    cycleCount_subtypePerm_compl π₁ ⟨e, hed⟩ hπ1_e
  let eqv : D₂ ≃ {x : D₁ // x ≠ ⟨e, hed⟩} :=
    { toFun := fun ⟨x, hx1, hx2⟩ => ⟨⟨x, hx1⟩, fun h => hx2 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨x, hx1⟩, hx2⟩ => ⟨x, hx1, fun h => hx2 (Subtype.ext h)⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have heq : cycleCount (π.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres π hd he)) =
      cycleCount (π₁.subtypePerm (p := fun x => x ≠ ⟨e, hed⟩) (compl_pres_of_fix π₁ ⟨e, hed⟩ hπ1_e)) := by
    refine cycleCount_eq_of_equiv _ _ eqv fun x y => ?_
    rw [Equiv.Perm.sameCycle_subtypePerm, Equiv.Perm.sameCycle_subtypePerm, Equiv.Perm.sameCycle_subtypePerm]
    rfl
  omega

private lemma subtypePerm_mul {D : Type} (f g : Equiv.Perm D) {P : D → Prop}
    (hf : ∀ x, P (f x) ↔ P x) (hg : ∀ x, P (g x) ↔ P x) (hfg : ∀ x, P ((f * g) x) ↔ P x) :
    f.subtypePerm hf * g.subtypePerm hg = (f * g).subtypePerm hfg := by
  ext x
  rfl

private theorem comp_isolated_pair {D : Type} [Fintype D] [DecidableEq D]
    (rot inv : Equiv.Perm D) (hinv : inv * inv = 1) (hinv_ne : ∀ x : D, inv x ≠ x)
    (d : D) (hclosed : ∀ x : D, rot x = d ∨ rot x = inv d ↔ x = d ∨ x = inv d) :
    let e := inv d
    let hfix := del_fix_props rot inv hinv hinv_ne d
    let rot₁ := Equiv.swap d (rot d) * rot
    let rot₂ := Equiv.swap e (rot₁ e) * rot₁
    let inv₂ := inv * Equiv.swap d e
    let rot' := rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres rot₂ hfix.1 hfix.2.1)
    let inv' := inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres inv₂ hfix.2.2.1 hfix.2.2.2)
    compCount rot' inv' + 1 ≤ compCount rot inv := by
  classical
  intro e hfix rot₁ rot₂ inv₂ rot' inv'
  have hed : e ≠ d := hinv_ne d
  have he_inv : inv e = d := by
    calc inv e = (inv * inv) d := rfl
      _ = d := by rw [hinv, Equiv.Perm.one_apply]
  let toOpt : Quotient (compSetoid rot inv) → Option (Quotient (compSetoid rot' inv')) :=
    Quotient.lift (fun x : D =>
      if hx : x ≠ d ∧ x ≠ e then some (Quotient.mk (compSetoid rot' inv') ⟨x, hx⟩) else none)
      (fun x y hxy => by
        induction hxy with
        | rel a b r =>
          rcases r with rfl | rfl
          · by_cases ha : a ≠ d ∧ a ≠ e
            · have hrot_not : rot a ≠ d ∧ rot a ≠ e := by
                constructor <;> intro h
                · rcases (hclosed a).mp (Or.inl h) with h' | h' <;> [exact ha.1 h'; exact ha.2 h']
                · rcases (hclosed a).mp (Or.inr h) with h' | h' <;> [exact ha.1 h'; exact ha.2 h']
              have hrot'a : rot' ⟨a, ha⟩ = ⟨rot a, hrot_not⟩ := by
                apply Subtype.ext
                change rot₂ a = rot a
                have h1 : rot a ≠ d := hrot_not.1
                have h2 : rot a ≠ rot d := fun h => ha.1 (rot.injective h)
                have hr1a : rot₁ a = rot a := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
                have h3 : rot₁ a ≠ e := by rw [hr1a]; exact hrot_not.2
                have h4 : rot₁ a ≠ rot₁ e := fun h => ha.2 (rot₁.injective h)
                rw [show rot₂ a = Equiv.swap e (rot₁ e) (rot₁ a) from rfl, hr1a]
                exact Equiv.swap_apply_of_ne_of_ne (hr1a ▸ h3) (hr1a ▸ h4)
              rw [dite_eq_left_of_eq_true (eq_true hrot_not), dite_eq_left_of_eq_true (eq_true ha)]
              rw [← hrot'a]
              exact congrArg some (@Quotient.sound _ (compSetoid rot' inv') _ _
                (Relation.EqvGen.rel _ _ (Or.inl rfl)))
            · have hrot_in : ¬ (rot a ≠ d ∧ rot a ≠ e) := by
                intro hnot
                have ha_de : a = d ∨ a = e := by tauto
                rcases (hclosed a).mpr ha_de with hr | hr
                · exact hnot.1 hr
                · exact hnot.2 hr
              rw [dite_eq_right_of_eq_false (eq_false hrot_in), dite_eq_right_of_eq_false (eq_false ha)]
          · by_cases ha : a ≠ d ∧ a ≠ e
            · have hi_not : inv a ≠ d ∧ inv a ≠ e :=
                ⟨fun h => ha.2 (inv.injective (h.trans he_inv.symm)), fun h => ha.1 (inv.injective h)⟩
              have hinv'a : inv' ⟨a, ha⟩ = ⟨inv a, hi_not⟩ := by
                apply Subtype.ext
                change inv₂ a = inv a
                simp [inv₂, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
              rw [dite_eq_left_of_eq_true (eq_true hi_not), dite_eq_left_of_eq_true (eq_true ha)]
              rw [← hinv'a]
              exact congrArg some (@Quotient.sound _ (compSetoid rot' inv') _ _
                (Relation.EqvGen.rel _ _ (Or.inr rfl)))
            · have hi_in : ¬ (inv a ≠ d ∧ inv a ≠ e) := by
                intro hnot
                by_cases had : a = d
                · subst had; exact hnot.2 rfl
                · by_cases hae : a = e
                  · subst hae; exact hnot.1 he_inv
                  · exact ha ⟨had, hae⟩
              rw [dite_eq_right_of_eq_false (eq_false hi_in), dite_eq_right_of_eq_false (eq_false ha)]
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  have hsurj : Function.Surjective toOpt := by
    rintro (none | q)
    · refine ⟨Quotient.mk _ d, ?_⟩
      simp [toOpt]
    · induction q using Quotient.inductionOn with
      | h x =>
        refine ⟨Quotient.mk _ x.1, ?_⟩
        simp [toOpt, x.2]
  have hcard := Fintype.card_le_of_surjective toOpt hsurj
  simpa [compCount, Fintype.card_option] using hcard

private theorem ribbon_euler_pendant {D : Type} [Fintype D] [DecidableEq D]
    (ih : ∀ m < Fintype.card D, ∀ {E : Type} [Fintype E] [DecidableEq E] (r i : Equiv.Perm E),
      Fintype.card E ≤ m → i * i = 1 → (∀ x, i x ≠ x) →
      (cycleCount r : ℤ) - (Fintype.card E / 2 : ℤ) + (cycleCount (r * i) : ℤ) ≤
        2 * (compCount r i : ℤ))
    (rot inv : Equiv.Perm D) (hinv : inv * inv = 1) (hinv_ne : ∀ x : D, inv x ≠ x)
    (d : D) (hrd : rot d = d) (hre : rot (inv d) ≠ inv d) :
    (cycleCount rot : ℤ) - (Fintype.card D / 2 : ℤ) + (cycleCount (rot * inv) : ℤ) ≤
      2 * (compCount rot inv : ℤ) := by
  classical
  let e := inv d
  have hed : e ≠ d := hinv_ne d
  have hde : d ≠ e := hed.symm
  have he_inv : inv e = d := by
    calc inv e = (inv * inv) d := rfl
      _ = d := by rw [hinv, Equiv.Perm.one_apply]
  let rot₁ : Equiv.Perm D := Equiv.swap d (rot d) * rot
  let rot₂ : Equiv.Perm D := Equiv.swap e (rot₁ e) * rot₁
  let inv₂ : Equiv.Perm D := inv * Equiv.swap d e
  have hfix := del_fix_props rot inv hinv hinv_ne d
  let D₂ := {x : D // x ≠ d ∧ x ≠ e}
  let rot' : Equiv.Perm D₂ := rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres rot₂ hfix.1 hfix.2.1)
  let inv' : Equiv.Perm D₂ := inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres inv₂ hfix.2.2.1 hfix.2.2.2)
  have hinv'_sq : inv' * inv' = 1 := by
    ext ⟨x, hx1, hx2⟩
    change inv₂ (inv₂ x) = x
    simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    have hix1 : inv x ≠ d := fun h => hx2 (inv.injective (h.trans he_inv.symm))
    have hix2 : inv x ≠ e := fun h => hx1 (inv.injective h)
    simp only [Equiv.swap_apply_of_ne_of_ne hix1 hix2]
    exact congrArg (fun g => g x) hinv
  have hinv'_ne : ∀ x : D₂, inv' x ≠ x := fun ⟨x, hx1, hx2⟩ heq => by
    have hv : inv₂ x = x := congrArg Subtype.val heq
    simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hv
    exact hinv_ne x hv
  have hcardD₂ : Fintype.card D₂ + 2 = Fintype.card D := card_compl2_add_two hed
  have hIH := ih (Fintype.card D₂) (by omega) rot' inv' le_rfl hinv'_sq hinv'_ne
  have hE_eq : Fintype.card D₂ / 2 + 1 = Fintype.card D / 2 := by omega
  have hrot1_eq : rot₁ = rot := by ext x; simp [rot₁, hrd]
  have hrot'_card : cycleCount rot' + 2 = cycleCount rot₂ :=
    cycleCount_subtypePerm_compl2 rot₂ hed hfix.1 hfix.2.1
  have hstep_rot : cycleCount rot₂ = cycleCount rot + 1 := by
    rw [show rot₂ = Equiv.swap e (rot e) * rot by simp [rot₂, hrot1_eq]]
    exact cycleCount_swap_mul_of_sameCycle rot (fun h => hre h.symm) ⟨1, rfl⟩
  have hV : cycleCount rot' + 1 = cycleCount rot := by omega
  obtain ⟨hrot2d, hrot2e, hinv2d, hinv2e⟩ := hfix
  change rot₂ d = d at hrot2d
  change rot₂ e = e at hrot2e
  change inv₂ d = d at hinv2d
  change inv₂ e = e at hinv2e
  have hf2d : (rot₂ * inv₂) d = d := by simp [Equiv.Perm.mul_apply, hinv2d, hrot2d]
  have hf2e : (rot₂ * inv₂) e = e := by simp [Equiv.Perm.mul_apply, hinv2e, hrot2e]
  have hf_pres := compl2_pres (rot₂ * inv₂) hf2d hf2e
  have hf_card : cycleCount (rot' * inv') + 2 = cycleCount (rot₂ * inv₂) := by
    change cycleCount (rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) _ *
      inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) _) + 2 = cycleCount (rot₂ * inv₂)
    rw [subtypePerm_mul rot₂ inv₂ _ _ hf_pres]
    exact cycleCount_subtypePerm_compl2 (rot₂ * inv₂) hed hf2d hf2e
  have hfe_eq_d : (rot * inv) e = d := by simp [Equiv.Perm.mul_apply, he_inv, hrd]
  have hf_same : (rot * inv).SameCycle d e :=
    Equiv.Perm.SameCycle.symm ⟨1, by simpa using hfe_eq_d⟩
  have hf_step1 : cycleCount ((rot * inv) * Equiv.swap d e) = cycleCount (rot * inv) + 1 :=
    cycleCount_mul_swap_of_sameCycle (rot * inv) hde hf_same
  have hf2_eq : rot₂ * inv₂ = Equiv.swap e (rot e) * ((rot * inv) * Equiv.swap d e) := by
    simp only [rot₂, hrot1_eq, inv₂, mul_assoc]
  have hfs_same : ((rot * inv) * Equiv.swap d e).SameCycle e (rot e) :=
    ⟨1, by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, e]⟩
  have hf_step2 : cycleCount (rot₂ * inv₂) = cycleCount ((rot * inv) * Equiv.swap d e) + 1 := by
    rw [hf2_eq]
    exact cycleCount_swap_mul_of_sameCycle _ (fun h => hre h.symm) hfs_same
  have hF : cycleCount (rot' * inv') = cycleCount (rot * inv) := by omega
  have hre_ne_d : rot e ≠ d := fun h => hed (rot.injective (h.trans hrd.symm))
  let a : D₂ := ⟨rot e, hre_ne_d, fun h => hre h⟩
  let φ : D → D₂ := fun x => if hx1 : x ≠ d then if hx2 : x ≠ e then ⟨x, hx1, hx2⟩ else a else a
  have hC : compCount rot' inv' ≤ compCount rot inv := by
    let toQ : Quotient (compSetoid rot inv) → Quotient (compSetoid rot' inv') :=
      Quotient.lift (fun x => Quotient.mk (compSetoid rot' inv') (φ x)) (fun x y hxy => by
        apply @Quotient.sound _ (compSetoid rot' inv')
        induction hxy with
        | rel u v r =>
          rcases r with rfl | rfl
          · by_cases hud : u = d
            · subst hud; simp [φ, hrd]
            · by_cases hue : u = e
              · subst hue
                have hre' : rot e ≠ e := hre
                have ha_eq : φ (rot e) = a := by
                  dsimp only [φ]
                  rw [dite_eq_left_of_eq_true (eq_true hre_ne_d), dite_eq_left_of_eq_true (eq_true hre')]
                have he_eq : φ e = a := by
                  dsimp only [φ]
                  rw [dite_eq_left_of_eq_true (eq_true hed), dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                rw [he_eq, ha_eq]
              · by_cases hrud : rot u = d
                · exfalso; exact hud (rot.injective (hrud.trans hrd.symm))
                · by_cases hrue : rot u = e
                  · have hrot'eq : rot' ⟨u, hud, hue⟩ = a := by
                      apply Subtype.ext
                      change rot₂ u = a.1
                      have hu_ne : rot u ≠ rot e := fun h => hue (rot.injective h)
                      simp [rot₂, hrot1_eq, hrue, a]
                    have hlhs : φ u = ⟨u, hud, hue⟩ := by simp [φ, hud, hue]
                    have hrhs : φ (rot u) = a := by
                      dsimp only [φ]
                      rw [dite_eq_left_of_eq_true (eq_true hrud), dite_eq_right_of_eq_false (eq_false (not_not.mpr hrue))]
                    rw [hlhs, hrhs, ← hrot'eq]
                    exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                  · have hrot'eq : rot' ⟨u, hud, hue⟩ = ⟨rot u, hrud, hrue⟩ := by
                      apply Subtype.ext
                      change rot₂ u = rot u
                      have h2 : rot u ≠ rot e := fun h => hue (rot.injective h)
                      simp [rot₂, hrot1_eq, Equiv.swap_apply_of_ne_of_ne hrue h2]
                    have hlhs : φ u = ⟨u, hud, hue⟩ := by simp [φ, hud, hue]
                    have hrhs : φ (rot u) = ⟨rot u, hrud, hrue⟩ := by simp [φ, hrud, hrue]
                    rw [hlhs, hrhs, ← hrot'eq]
                    exact Relation.EqvGen.rel _ _ (Or.inl rfl)
          · by_cases hud : u = d
            · subst hud; simp [φ, e]
            · by_cases hue : u = e
              · subst hue; simp [φ, he_inv]
              · have hi1 : inv u ≠ d := fun h => hue (inv.injective (h.trans he_inv.symm))
                have hi2 : inv u ≠ e := fun h => hud (inv.injective h)
                have hinv'eq : inv' ⟨u, hud, hue⟩ = ⟨inv u, hi1, hi2⟩ := by
                  apply Subtype.ext
                  change inv₂ u = inv u
                  simp [inv₂, Equiv.swap_apply_of_ne_of_ne hud hue]
                have hlhs : φ u = ⟨u, hud, hue⟩ := by simp [φ, hud, hue]
                have hrhs : φ (inv u) = ⟨inv u, hi1, hi2⟩ := by simp [φ, hi1, hi2]
                rw [hlhs, hrhs, ← hinv'eq]
                exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        | refl => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
    refine Fintype.card_le_of_surjective toQ fun q => ?_
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨Quotient.mk _ x.1, ?_⟩
      simp [toQ, φ, x.2.1, x.2.2]
  omega

private theorem ribbon_euler_le_aux :
    ∀ (N : ℕ) {D : Type} [Fintype D] [DecidableEq D] (rot inv : Equiv.Perm D),
      Fintype.card D ≤ N → inv * inv = 1 → (∀ d : D, inv d ≠ d) →
      (cycleCount rot : ℤ) - (Fintype.card D / 2 : ℤ) + (cycleCount (rot * inv) : ℤ) ≤
        2 * (compCount rot inv : ℤ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro D _ _ rot inv hcardN hinv_sq hinv_ne
    by_cases hDempty : IsEmpty D
    · have h0 : Fintype.card D = 0 := Fintype.card_eq_zero
      have hv0 : cycleCount rot = 0 := by classical dsimp [cycleCount]; exact Fintype.card_eq_zero
      have hf0 : cycleCount (rot * inv) = 0 := by classical dsimp [cycleCount]; exact Fintype.card_eq_zero
      have hc0 : compCount rot inv = 0 := by classical dsimp [compCount]; exact Fintype.card_eq_zero
      simp only [h0, hv0, hf0, hc0]
      decide
    · obtain ⟨d⟩ := not_isEmpty_iff.mp hDempty
      let e := inv d
      have hed : e ≠ d := hinv_ne d
      have hde : d ≠ e := hed.symm
      have he_inv : inv e = d := by
        calc inv e = (inv * inv) d := rfl
          _ = d := by rw [hinv_sq, Equiv.Perm.one_apply]
      by_cases hrd : rot d = d
      · by_cases hre : rot e = e
        · -- Case 1: Isolated edge `{d, e}`
          let rot₁ : Equiv.Perm D := Equiv.swap d (rot d) * rot
          let rot₂ : Equiv.Perm D := Equiv.swap e (rot₁ e) * rot₁
          let inv₂ : Equiv.Perm D := inv * Equiv.swap d e
          have hfix := del_fix_props rot inv hinv_sq hinv_ne d
          let D₂ := {x : D // x ≠ d ∧ x ≠ e}
          let rot' : Equiv.Perm D₂ := rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres rot₂ hfix.1 hfix.2.1)
          let inv' : Equiv.Perm D₂ := inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres inv₂ hfix.2.2.1 hfix.2.2.2)
          have hinv'_sq : inv' * inv' = 1 := by
            ext ⟨x, hx1, hx2⟩
            change inv₂ (inv₂ x) = x
            simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
            have hix1 : inv x ≠ d := fun h => hx2 (inv.injective (h.trans he_inv.symm))
            have hix2 : inv x ≠ e := fun h => hx1 (inv.injective h)
            simp only [Equiv.swap_apply_of_ne_of_ne hix1 hix2]
            exact congrArg (fun g => g x) hinv_sq
          have hinv'_ne : ∀ x : D₂, inv' x ≠ x := fun ⟨x, hx1, hx2⟩ heq => by
            have hv : inv₂ x = x := congrArg Subtype.val heq
            simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hv
            exact hinv_ne x hv
          have hcardD₂ : Fintype.card D₂ + 2 = Fintype.card D := card_compl2_add_two hed
          have hIH := ih (Fintype.card D₂) (by omega) rot' inv' le_rfl hinv'_sq hinv'_ne
          have hE_eq : Fintype.card D₂ / 2 + 1 = Fintype.card D / 2 := by omega
          have hrot2_eq : rot₂ = rot := by ext x; simp [rot₂, rot₁, hrd, hre]
          have hrot'_card : cycleCount rot' + 2 = cycleCount rot₂ :=
            cycleCount_subtypePerm_compl2 rot₂ hed hfix.1 hfix.2.1
          have hV : cycleCount rot' + 2 = cycleCount rot := by rwa [← hrot2_eq]
          obtain ⟨hrot2d, hrot2e, hinv2d, hinv2e⟩ := hfix
          change rot₂ d = d at hrot2d
          change rot₂ e = e at hrot2e
          change inv₂ d = d at hinv2d
          change inv₂ e = e at hinv2e
          have hf2d : (rot₂ * inv₂) d = d := by simp [Equiv.Perm.mul_apply, hinv2d, hrot2d]
          have hf2e : (rot₂ * inv₂) e = e := by simp [Equiv.Perm.mul_apply, hinv2e, hrot2e]
          have hf_pres := compl2_pres (rot₂ * inv₂) hf2d hf2e
          have hf'_card : cycleCount (rot' * inv') + 2 = cycleCount (rot₂ * inv₂) := by
            change cycleCount (rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) _ *
              inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) _) + 2 = cycleCount (rot₂ * inv₂)
            rw [subtypePerm_mul rot₂ inv₂ _ _ hf_pres]
            exact cycleCount_subtypePerm_compl2 (rot₂ * inv₂) hed hf2d hf2e
          have hf2_eq : rot₂ * inv₂ = (rot * inv) * Equiv.swap d e := by
            simp [inv₂, hrot2_eq, mul_assoc]
          have hf_same : (rot * inv).SameCycle d e := ⟨1, by simp [Equiv.Perm.mul_apply, e, hre]⟩
          have hf_step : cycleCount (rot₂ * inv₂) = cycleCount (rot * inv) + 1 := by
            rw [hf2_eq]; exact cycleCount_mul_swap_of_sameCycle (rot * inv) hde hf_same
          have hF : cycleCount (rot' * inv') + 1 = cycleCount (rot * inv) := by omega
          have hclosed : ∀ x : D, rot x = d ∨ rot x = inv d ↔ x = d ∨ x = inv d := fun x => by
            constructor
            · rintro (h | h)
              · left; exact rot.injective (h.trans hrd.symm)
              · right; exact rot.injective (h.trans hre.symm)
            · rintro (rfl | rfl) <;> [left; right] <;> assumption
          have hC := comp_isolated_pair rot inv hinv_sq hinv_ne d hclosed
          change compCount rot' inv' + 1 ≤ compCount rot inv at hC
          omega
        · -- Case 2: Pendant leaf `d` (`rot d = d`, `rot e ≠ e`)
          exact ribbon_euler_pendant (fun m hm => ih m (lt_of_lt_of_le hm hcardN)) rot inv hinv_sq hinv_ne d hrd hre
      · by_cases hre : rot e = e
        · -- Case 3: Pendant leaf `e` (`rot e = e`, `rot d ≠ d`): mirror Case 2 on `e`
          have hrd' : rot (inv e) ≠ inv e := by rwa [he_inv]
          exact ribbon_euler_pendant (fun m hm => ih m (lt_of_lt_of_le hm hcardN)) rot inv hinv_sq hinv_ne e hre hrd'
        · -- Case 4: `rot d ≠ d ∧ rot e ≠ e`
          let rot₁ : Equiv.Perm D := Equiv.swap d (rot d) * rot
          let rot₂ : Equiv.Perm D := Equiv.swap e (rot₁ e) * rot₁
          let inv₂ : Equiv.Perm D := inv * Equiv.swap d e
          have hfix := del_fix_props rot inv hinv_sq hinv_ne d
          let D₂ := {x : D // x ≠ d ∧ x ≠ e}
          let rot' : Equiv.Perm D₂ := rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres rot₂ hfix.1 hfix.2.1)
          let inv' : Equiv.Perm D₂ := inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres inv₂ hfix.2.2.1 hfix.2.2.2)
          have hinv'_sq : inv' * inv' = 1 := by
            ext ⟨x, hx1, hx2⟩
            change inv₂ (inv₂ x) = x
            simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
            have hix1 : inv x ≠ d := fun h => hx2 (inv.injective (h.trans he_inv.symm))
            have hix2 : inv x ≠ e := fun h => hx1 (inv.injective h)
            simp only [Equiv.swap_apply_of_ne_of_ne hix1 hix2]
            exact congrArg (fun g => g x) hinv_sq
          have hinv'_ne : ∀ x : D₂, inv' x ≠ x := fun ⟨x, hx1, hx2⟩ heq => by
            have hv : inv₂ x = x := congrArg Subtype.val heq
            simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hv
            exact hinv_ne x hv
          have hcardD₂ : Fintype.card D₂ + 2 = Fintype.card D := card_compl2_add_two hed
          have hIH := ih (Fintype.card D₂) (by omega) rot' inv' le_rfl hinv'_sq hinv'_ne
          have hE_eq : Fintype.card D₂ / 2 + 1 = Fintype.card D / 2 := by omega
          have hrot'_card : cycleCount rot' + 2 = cycleCount rot₂ :=
            cycleCount_subtypePerm_compl2 rot₂ hed hfix.1 hfix.2.1
          obtain ⟨hrot2d, hrot2e, hinv2d, hinv2e⟩ := hfix
          change rot₂ d = d at hrot2d
          change rot₂ e = e at hrot2e
          change inv₂ d = d at hinv2d
          change inv₂ e = e at hinv2e
          have hf2d : (rot₂ * inv₂) d = d := by simp [Equiv.Perm.mul_apply, hinv2d, hrot2d]
          have hf2e : (rot₂ * inv₂) e = e := by simp [Equiv.Perm.mul_apply, hinv2e, hrot2e]
          have hf_pres := compl2_pres (rot₂ * inv₂) hf2d hf2e
          have hf'_card : cycleCount (rot' * inv') + 2 = cycleCount (rot₂ * inv₂) := by
            change cycleCount (rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) _ *
              inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) _) + 2 = cycleCount (rot₂ * inv₂)
            rw [subtypePerm_mul rot₂ inv₂ _ _ hf_pres]
            exact cycleCount_subtypePerm_compl2 (rot₂ * inv₂) hed hf2d hf2e
          by_cases h2cyc : rot d = e ∧ rot e = d
          · -- Subcase 4a: Isolated 2-cycle of `rot`
            have hrot1e : rot₁ e = e := by simp [rot₁, h2cyc.1, h2cyc.2]
            have hrot2_eq : rot₂ = rot₁ := by ext x; simp [rot₂, hrot1e]
            have hrot_step : cycleCount rot₁ = cycleCount rot + 1 :=
              cycleCount_swap_mul_of_sameCycle rot (fun h => hrd h.symm) ⟨1, rfl⟩
            have hV : cycleCount rot' + 1 = cycleCount rot := by rw [hrot2_eq] at hrot'_card; omega
            have hf2_eq : rot₂ * inv₂ = Equiv.swap d e * (rot * inv) * Equiv.swap d e := by
              simp [hrot2_eq, rot₁, h2cyc.1, inv₂, mul_assoc]
            have hf_conj : cycleCount (rot₂ * inv₂) = cycleCount (rot * inv) := by
              have hc := cycleCount_conj (Equiv.swap d e) (rot * inv)
              simp only [Equiv.swap_inv] at hc
              rw [hf2_eq, hc]
            have hF : cycleCount (rot' * inv') + 2 = cycleCount (rot * inv) := by omega
            have hclosed : ∀ x : D, rot x = d ∨ rot x = inv d ↔ x = d ∨ x = inv d := fun x => by
              constructor
              · rintro (h | h)
                · right; exact rot.injective (h.trans h2cyc.2.symm)
                · left; exact rot.injective (h.trans h2cyc.1.symm)
              · rintro (rfl | rfl) <;> [right; left] <;> [exact h2cyc.1; exact h2cyc.2]
            have hC := comp_isolated_pair rot inv hinv_sq hinv_ne d hclosed
            change compCount rot' inv' + 1 ≤ compCount rot inv at hC
            omega
          · -- Subcase 4b: Generic case
            classical
            have hrot1e_ne : rot₁ e ≠ e := by
              intro heq
              by_cases hred : rot e = d
              · have h1 : rot₁ e = rot d := by simp [rot₁, hred]
                rw [h1] at heq; exact h2cyc ⟨heq, hred⟩
              · have hre_ne_rd : rot e ≠ rot d := fun h => hed (rot.injective h)
                have h1 : rot₁ e = rot e := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne hred hre_ne_rd]
                rw [h1] at heq; exact hre heq
            have hrot_step1 : cycleCount rot₁ = cycleCount rot + 1 :=
              cycleCount_swap_mul_of_sameCycle rot (fun h => hrd h.symm) ⟨1, rfl⟩
            have hrot_step2 : cycleCount rot₂ = cycleCount rot₁ + 1 :=
              cycleCount_swap_mul_of_sameCycle rot₁ (fun h => hrot1e_ne h.symm) ⟨1, rfl⟩
            have hV : cycleCount rot' = cycleCount rot := by omega
            let σ₁ : Equiv.Perm D := (rot * inv) * Equiv.swap d e
            let σ₂ : Equiv.Perm D := Equiv.swap d (rot d) * σ₁
            have hσ1_same : σ₁.SameCycle d (rot d) := ⟨1, by simp [σ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left, he_inv]⟩
            have hσ_step2 : cycleCount σ₂ = cycleCount σ₁ + 1 :=
              cycleCount_swap_mul_of_sameCycle σ₁ (fun h => hrd h.symm) hσ1_same
            have hf2_eq_σ : rot₂ * inv₂ = Equiv.swap e (rot₁ e) * σ₂ := by
              simp only [rot₂, rot₁, inv₂, σ₂, σ₁, mul_assoc]
            have hσ2_e : σ₂ e = rot₁ e := by
              apply (Equiv.swap e (rot₁ e)).injective
              calc (Equiv.swap e (rot₁ e)) (σ₂ e) = (Equiv.swap e (rot₁ e) * σ₂) e := rfl
                _ = (rot₂ * inv₂) e := by rw [← hf2_eq_σ]
                _ = e := by simp [Equiv.Perm.mul_apply, hinv2e, hrot2e]
                _ = (Equiv.swap e (rot₁ e)) (rot₁ e) := (Equiv.swap_apply_right e (rot₁ e)).symm
            have hσ2_same : σ₂.SameCycle e (rot₁ e) := ⟨1, by simpa using hσ2_e⟩
            have hf_step3 : cycleCount (rot₂ * inv₂) = cycleCount σ₂ + 1 := by
              rw [hf2_eq_σ]
              exact cycleCount_swap_mul_of_sameCycle σ₂ (fun h => hrot1e_ne h.symm) hσ2_same
            have hF_σ1 : cycleCount (rot' * inv') = cycleCount σ₁ := by omega
            let a₀ : D₂ :=
              if h1 : rot d ≠ e then ⟨rot d, hrd, h1⟩
              else
                have hr2 : rot (rot d) ≠ d ∧ rot (rot d) ≠ e := by
                  have hd_eq : rot d = e := not_ne_iff.mp h1
                  rw [hd_eq]; exact ⟨fun h => h2cyc ⟨hd_eq, h⟩, hre⟩
                ⟨rot (rot d), hr2.1, hr2.2⟩
            let b₀ : D₂ :=
              if h2 : rot e ≠ d then ⟨rot e, h2, hre⟩
              else
                have he2 : rot (rot e) ≠ d ∧ rot (rot e) ≠ e := by
                  have he_eq : rot e = d := not_ne_iff.mp h2
                  rw [he_eq]; exact ⟨hrd, fun h => h2cyc ⟨h, he_eq⟩⟩
                ⟨rot (rot e), he2.1, he2.2⟩
            let φ : D → D₂ := fun x =>
              if hx1 : x ≠ d then if hx2 : x ≠ e then ⟨x, hx1, hx2⟩ else b₀ else a₀
            let R_merge : D₂ → D₂ → Prop := fun x y =>
              (compSetoid rot' inv').r x y ∨
                (((compSetoid rot' inv').r x a₀ ∨ (compSetoid rot' inv').r x b₀) ∧
                 ((compSetoid rot' inv').r y a₀ ∨ (compSetoid rot' inv').r y b₀))
            have hRm_setoid : Equivalence R_merge :=
              { refl := fun x => Or.inl (Relation.EqvGen.refl x)
                symm := fun {x} {y} h => by
                  rcases h with h | ⟨h1, h2⟩
                  · exact Or.inl (Relation.EqvGen.symm _ _ h)
                  · exact Or.inr ⟨h2, h1⟩
                trans := fun {x} {y} {z} h1 h2 => by
                  rcases h1 with h1 | ⟨h1a, h1b⟩
                  · rcases h2 with h2 | ⟨h2a, h2b⟩
                    · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
                    · refine Or.inr ⟨?_, h2b⟩
                      rcases h2a with h | h <;> [left; right] <;> exact Relation.EqvGen.trans _ _ _ h1 h
                  · rcases h2 with h2 | ⟨_, h2b⟩
                    · refine Or.inr ⟨h1a, ?_⟩
                      rcases h1b with h | h <;> [left; right] <;>
                        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h
                    · exact Or.inr ⟨h1a, h2b⟩ }
            let mergeSetoid : Setoid D₂ := ⟨R_merge, hRm_setoid⟩
            have h_rot_step_merge : ∀ x : D, R_merge (φ x) (φ (rot x)) := by
              intro x
              by_cases hxd : x = d
              · rw [hxd]
                by_cases hrde : rot d = e
                · have ha0_eq : a₀ = b₀ := by
                    have hne : rot e ≠ d := fun h => h2cyc ⟨hrde, h⟩
                    dsimp [a₀, b₀]
                    simp [hrde, hne]
                  have h1 : φ d = a₀ := by
                    dsimp only [φ]
                    rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                  have h2 : φ (rot d) = b₀ := by
                    have h1' : rot d ≠ d := hrd
                    dsimp only [φ]
                    rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_right_of_eq_false (eq_false (not_not.mpr hrde))]
                  rw [h1, h2, ha0_eq]; exact hRm_setoid.refl _
                · have h1 : φ d = a₀ := by
                    dsimp only [φ]
                    rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                  have h2 : φ (rot d) = a₀ := by
                    have h1' : rot d ≠ d := hrd
                    dsimp only [φ, a₀]
                    rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true hrde),
                      dite_eq_left_of_eq_true (eq_true hrde)]
                  rw [h1, h2]; exact hRm_setoid.refl _
              · by_cases hxe : x = e
                · rw [hxe]
                  by_cases hred : rot e = d
                  · have hb0_eq : b₀ = a₀ := by
                      have hne : rot d ≠ e := fun h => h2cyc ⟨h, hred⟩
                      dsimp [a₀, b₀]
                      simp [hred, hne]
                    have h1 : φ e = b₀ := by
                      dsimp only [φ]
                      rw [dite_eq_left_of_eq_true (eq_true hed), dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                    have h2 : φ (rot e) = a₀ := by
                      dsimp only [φ]
                      rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr hred))]
                    rw [h1, h2, hb0_eq]; exact hRm_setoid.refl _
                  · have h1 : φ e = b₀ := by
                      dsimp only [φ]
                      rw [dite_eq_left_of_eq_true (eq_true hed), dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                    have h2 : φ (rot e) = b₀ := by
                      have h2' : rot e ≠ e := hre
                      dsimp only [φ, b₀]
                      rw [dite_eq_left_of_eq_true (eq_true hred), dite_eq_left_of_eq_true (eq_true h2'),
                        dite_eq_left_of_eq_true (eq_true hred)]
                    rw [h1, h2]; exact hRm_setoid.refl _
                · by_cases hrxd : rot x = d
                  · have hrot'x : rot' ⟨x, hxd, hxe⟩ = a₀ := by
                      apply Subtype.ext
                      change rot₂ x = a₀.1
                      by_cases hrde : rot d = e
                      · have hne : rot e ≠ d := fun h => h2cyc ⟨hrde, h⟩
                        have hre_ne_rd : rot e ≠ rot d := fun h => hed (rot.injective h)
                        have hr1e : rot₁ e = rot e := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne hne hre_ne_rd]
                        have hr1x : rot₁ x = e := by simp [rot₁, hrxd, hrde]
                        simp [rot₂, hr1x, hr1e, a₀, hrde]
                      · have hre_ne_rd : rot e ≠ rot d := fun h => hed (rot.injective h)
                        by_cases hred : rot e = d
                        · exact absurd (hrxd.trans hred.symm) (fun h => hxe (rot.injective h))
                        · have hr1e : rot₁ e = rot e := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne hred hre_ne_rd]
                          have hr1x : rot₁ x = rot d := by simp [rot₁, hrxd]
                          simp [rot₂, hr1x, hr1e, a₀, hrde,
                            Equiv.swap_apply_of_ne_of_ne hrde (fun h => hed (rot.injective h.symm))]
                    have hlhs : φ x = ⟨x, hxd, hxe⟩ := by simp [φ, hxd, hxe]
                    have hrhs : φ (rot x) = a₀ := by simp [φ, hrxd]
                    rw [hlhs, hrhs, ← hrot'x]
                    exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl rfl))
                  · by_cases hrxe : rot x = e
                    · have hrot'x : rot' ⟨x, hxd, hxe⟩ = b₀ := by
                        apply Subtype.ext
                        change rot₂ x = b₀.1
                        have hre_ne_rd : e ≠ rot d := fun h => hxd (rot.injective (hrxe.trans h))
                        have hr1x : rot₁ x = e := by simp [rot₁, hrxe, Equiv.swap_apply_of_ne_of_ne hed hre_ne_rd]
                        by_cases hred : rot e = d
                        · have hne : rot d ≠ e := fun h => h2cyc ⟨h, hred⟩
                          have hr1e : rot₁ e = rot d := by simp [rot₁, hred]
                          have hb0' : b₀.1 = rot d := by simp [b₀, hred]
                          rw [show rot₂ x = Equiv.swap e (rot₁ e) (rot₁ x) from rfl, hr1x, hr1e,
                            Equiv.swap_apply_left, hb0']
                        · have hre_rd : rot e ≠ rot d := fun h => hed (rot.injective h)
                          have hr1e : rot₁ e = rot e := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne hred hre_rd]
                          have hb0' : b₀.1 = rot e := by simp [b₀, hred]
                          rw [show rot₂ x = Equiv.swap e (rot₁ e) (rot₁ x) from rfl, hr1x, hr1e,
                            Equiv.swap_apply_left, hb0']
                      have hlhs : φ x = ⟨x, hxd, hxe⟩ := by simp [φ, hxd, hxe]
                      have hrhs : φ (rot x) = b₀ := by
                        dsimp only [φ]
                        rw [dite_eq_left_of_eq_true (eq_true hrxd), dite_eq_right_of_eq_false (eq_false (not_not.mpr hrxe))]
                      rw [hlhs, hrhs, ← hrot'x]
                      exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl rfl))
                    · have hrot'x : rot' ⟨x, hxd, hxe⟩ = ⟨rot x, hrxd, hrxe⟩ := by
                        apply Subtype.ext
                        change rot₂ x = rot x
                        have hx_rd : rot x ≠ rot d := fun h => hxd (rot.injective h)
                        have hr1x : rot₁ x = rot x := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne hrxd hx_rd]
                        have hr1_xe : rot₁ x ≠ rot₁ e := fun h => hxe (rot₁.injective h)
                        have hr1_ne_e : rot₁ x ≠ e := by rw [hr1x]; exact hrxe
                        rw [show rot₂ x = Equiv.swap e (rot₁ e) (rot₁ x) from rfl, hr1x]
                        exact Equiv.swap_apply_of_ne_of_ne (hr1x ▸ hr1_ne_e) (hr1x ▸ hr1_xe)
                      have hlhs : φ x = ⟨x, hxd, hxe⟩ := by simp [φ, hxd, hxe]
                      have hrhs : φ (rot x) = ⟨rot x, hrxd, hrxe⟩ := by simp [φ, hrxd, hrxe]
                      rw [hlhs, hrhs, ← hrot'x]
                      exact Or.inl (Relation.EqvGen.rel _ _ (Or.inl rfl))
            have h_inv_step_merge : ∀ x : D, R_merge (φ x) (φ (inv x)) := by
              intro x
              by_cases hxd : x = d
              · rw [hxd]
                have h1 : φ d = a₀ := by
                  dsimp only [φ]
                  rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                have h2 : φ (inv d) = b₀ := by
                  change φ e = b₀
                  dsimp only [φ]
                  rw [dite_eq_left_of_eq_true (eq_true hed), dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                rw [h1, h2]
                exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
              · by_cases hxe : x = e
                · rw [hxe]
                  have h1 : φ e = b₀ := by
                    dsimp only [φ]
                    rw [dite_eq_left_of_eq_true (eq_true hed), dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                  have h2 : φ (inv e) = a₀ := by
                    rw [he_inv]
                    dsimp only [φ]
                    rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
                  rw [h1, h2]
                  exact Or.inr ⟨Or.inr (Relation.EqvGen.refl _), Or.inl (Relation.EqvGen.refl _)⟩
                · have hi1 : inv x ≠ d := fun h => hxe (inv.injective (h.trans he_inv.symm))
                  have hi2 : inv x ≠ e := fun h => hxd (inv.injective h)
                  have hinv'eq : inv' ⟨x, hxd, hxe⟩ = ⟨inv x, hi1, hi2⟩ := by
                    apply Subtype.ext
                    change inv₂ x = inv x
                    simp [inv₂, Equiv.swap_apply_of_ne_of_ne hxd hxe]
                  have hlhs : φ x = ⟨x, hxd, hxe⟩ := by simp [φ, hxd, hxe]
                  have hrhs : φ (inv x) = ⟨inv x, hi1, hi2⟩ := by simp [φ, hi1, hi2]
                  rw [hlhs, hrhs, ← hinv'eq]
                  exact Or.inl (Relation.EqvGen.rel _ _ (Or.inr rfl))
            have hcard_merge_le_C : Fintype.card (Quotient mergeSetoid) ≤ compCount rot inv := by
              let toM : Quotient (compSetoid rot inv) → Quotient mergeSetoid :=
                Quotient.lift (fun x => Quotient.mk mergeSetoid (φ x)) (fun x y hxy => by
                  apply @Quotient.sound _ mergeSetoid
                  induction hxy with
                  | rel u v r =>
                    rcases r with rfl | rfl
                    · exact h_rot_step_merge u
                    · exact h_inv_step_merge u
                  | refl => exact hRm_setoid.refl _
                  | symm _ _ _ ih => exact hRm_setoid.symm ih
                  | trans _ _ _ _ _ ih1 ih2 => exact hRm_setoid.trans ih1 ih2)
              refine Fintype.card_le_of_surjective toM fun q => ?_
              induction q using Quotient.inductionOn with
              | h x => refine ⟨Quotient.mk _ x.1, ?_⟩; simp [toM, φ, x.2.1, x.2.2]
            by_cases hf_same : (rot * inv).SameCycle d e
            · have hf_step1 : cycleCount σ₁ = cycleCount (rot * inv) + 1 :=
                cycleCount_mul_swap_of_sameCycle (rot * inv) hde hf_same
              have hF : cycleCount (rot' * inv') = cycleCount (rot * inv) + 1 := by omega
              have hC_le : compCount rot' inv' ≤ compCount rot inv + 1 := by
                let qB : Quotient (compSetoid rot' inv') := Quotient.mk _ b₀
                let toOpt : Quotient (compSetoid rot' inv') → Option (Quotient mergeSetoid) :=
                  fun q => if q = qB then none else some (Quotient.lift (fun x : D₂ => Quotient.mk mergeSetoid x)
                    (fun _ _ h => @Quotient.sound _ mergeSetoid _ _ (Or.inl h)) q)
                have hinj : Function.Injective toOpt := by
                  intro q₁ q₂ heq
                  dsimp [toOpt] at heq
                  by_cases h1 : q₁ = qB <;> by_cases h2 : q₂ = qB
                  · exact h1.trans h2.symm
                  · simp [h1, h2] at heq
                  · simp [h1, h2] at heq
                  · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at heq
                    induction q₁ using Quotient.inductionOn with
                    | h x =>
                      induction q₂ using Quotient.inductionOn with
                      | h y =>
                        have hxy_m : R_merge x y := Quotient.exact heq
                        rcases hxy_m with hxy | ⟨hxab, hyab⟩
                        · exact @Quotient.sound _ (compSetoid rot' inv') _ _ hxy
                        · have hx_a : (compSetoid rot' inv').r x a₀ := by
                            rcases hxab with h | h
                            · exact h
                            · exact absurd (@Quotient.sound _ (compSetoid rot' inv') _ _ h) h1
                          have hy_a : (compSetoid rot' inv').r y a₀ := by
                            rcases hyab with h | h
                            · exact h
                            · exact absurd (@Quotient.sound _ (compSetoid rot' inv') _ _ h) h2
                          exact @Quotient.sound _ (compSetoid rot' inv') _ _
                            (Relation.EqvGen.trans _ _ _ hx_a (Relation.EqvGen.symm _ _ hy_a))
                have hle := Fintype.card_le_of_injective toOpt hinj
                rw [Fintype.card_option] at hle
                change compCount rot' inv' ≤ Fintype.card (Quotient mergeSetoid) + 1 at hle
                omega
              omega
            · have hf_step1 : cycleCount σ₁ + 1 = cycleCount (rot * inv) :=
                cycleCount_mul_swap_of_not_sameCycle (rot * inv) hde hf_same
              have hF : cycleCount (rot' * inv') + 1 = cycleCount (rot * inv) := by omega
              have ha0b0 : (compSetoid rot' inv').r a₀ b₀ := by
                by_cases hrde : rot d = e
                · have ha0_eq : a₀ = b₀ := by
                    have hne : rot e ≠ d := fun h => h2cyc ⟨hrde, h⟩
                    dsimp [a₀, b₀]; simp [hrde, hne]
                  rw [ha0_eq]
                · by_cases hred : rot e = d
                  · have hb0_eq : b₀ = a₀ := by
                      dsimp [a₀, b₀]; simp [hrde, hred]
                    rw [hb0_eq]
                  · obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq (rot * inv) d
                    have hm2 : 2 ≤ m := by
                      by_contra hlt
                      have hm1 : m = 1 := by omega
                      rw [hm1, pow_one] at hm_eq
                      exact hred hm_eq
                    have hz_mem : ∀ k : ℕ, 1 ≤ k → k < m → ((rot * inv) ^ k) d ≠ d ∧ ((rot * inv) ^ k) d ≠ e :=
                      fun k hk1 hkm => ⟨hm_min k hk1 hkm, fun h => hf_same ⟨k, h⟩⟩
                    have hwalk : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkm : k < m) →
                        (compSetoid rot' inv').r b₀ ⟨((rot * inv) ^ k) d, hz_mem k hk1 hkm⟩ := by
                      intro k hk1 hkm
                      induction k, hk1 using Nat.le_induction with
                      | base =>
                        have hb0_val : b₀ = ⟨((rot * inv) ^ 1) d, hz_mem 1 (le_refl 1) hm2⟩ := by
                          apply Subtype.ext; simp [b₀, hred, e]
                        rw [← hb0_val]
                      | succ k hk1 ihk =>
                        have ih_prev := ihk (Nat.lt_of_succ_lt hkm)
                        let zk : D₂ := ⟨((rot * inv) ^ k) d, hz_mem k hk1 (Nat.lt_of_succ_lt hkm)⟩
                        let zk1 : D₂ := ⟨((rot * inv) ^ (k + 1)) d, hz_mem (k + 1) (Nat.le_succ_of_le hk1) hkm⟩
                        have hinv_zk : inv zk.1 ≠ d ∧ inv zk.1 ≠ e :=
                          ⟨fun h => zk.2.2 (inv.injective (h.trans he_inv.symm)),
                           fun h => zk.2.1 (inv.injective h)⟩
                        let izk : D₂ := ⟨inv zk.1, hinv_zk⟩
                        have hstep1 : (compSetoid rot' inv').r zk izk := by
                          have heq : inv' zk = izk := by
                            apply Subtype.ext; change inv₂ zk.1 = inv zk.1
                            simp [inv₂, Equiv.swap_apply_of_ne_of_ne zk.2.1 zk.2.2]
                          rw [← heq]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                        have hrot_izk : rot izk.1 = zk1.1 := by
                          change rot (inv (((rot * inv) ^ k) d)) = ((rot * inv) ^ (k + 1)) d
                          rw [pow_succ', Equiv.Perm.mul_apply]; rfl
                        have hstep2 : (compSetoid rot' inv').r izk zk1 := by
                          have heq : rot' izk = zk1 := by
                            apply Subtype.ext; change rot₂ izk.1 = zk1.1
                            have h1 : rot₁ izk.1 = rot izk.1 := by
                              rw [show rot₁ izk.1 = Equiv.swap d (rot d) (rot izk.1) from rfl, hrot_izk]
                              exact Equiv.swap_apply_of_ne_of_ne zk1.2.1
                                (fun h => hinv_zk.1 (rot.injective (hrot_izk.trans h)))
                            have h2 : rot₂ izk.1 = rot₁ izk.1 := by
                              have ha_ne : rot₁ izk.1 ≠ e := by rw [h1, hrot_izk]; exact zk1.2.2
                              have ha_ne2 : rot₁ izk.1 ≠ rot₁ e := fun h => hinv_zk.2 (rot₁.injective h)
                              rw [show rot₂ izk.1 = Equiv.swap e (rot₁ e) (rot₁ izk.1) from rfl]
                              exact Equiv.swap_apply_of_ne_of_ne ha_ne ha_ne2
                            rw [h2, h1, hrot_izk]
                          rw [← heq]; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                        exact Relation.EqvGen.trans _ _ _ ih_prev (Relation.EqvGen.trans _ _ _ hstep1 hstep2)
                    let zlast : D₂ := ⟨((rot * inv) ^ (m - 1)) d, hz_mem (m - 1) (by omega) (by omega)⟩
                    have hw_last : (compSetoid rot' inv').r b₀ zlast := hwalk (m - 1) (by omega) (by omega)
                    have hinv_last : inv zlast.1 ≠ d ∧ inv zlast.1 ≠ e :=
                      ⟨fun h => zlast.2.2 (inv.injective (h.trans he_inv.symm)),
                       fun h => zlast.2.1 (inv.injective h)⟩
                    let izlast : D₂ := ⟨inv zlast.1, hinv_last⟩
                    have hstep_inv : (compSetoid rot' inv').r zlast izlast := by
                      have heq : inv' zlast = izlast := by
                        apply Subtype.ext; change inv₂ zlast.1 = inv zlast.1
                        simp [inv₂, Equiv.swap_apply_of_ne_of_ne zlast.2.1 zlast.2.2]
                      rw [← heq]; exact Relation.EqvGen.rel _ _ (Or.inr rfl)
                    have hrot_last_d : rot izlast.1 = d := by
                      change rot (inv (((rot * inv) ^ (m - 1)) d)) = d
                      calc rot (inv (((rot * inv) ^ (m - 1)) d))
                          = ((rot * inv) * (rot * inv) ^ (m - 1)) d := rfl
                        _ = ((rot * inv) ^ m) d := by rw [← pow_succ', show m - 1 + 1 = m by omega]
                        _ = d := hm_eq
                    have hrot_izlast_a0 : rot' izlast = a₀ := by
                      apply Subtype.ext; change rot₂ izlast.1 = a₀.1
                      have hr1_last : rot₁ izlast.1 = rot d := by simp [rot₁, hrot_last_d]
                      have hr1_e : rot₁ e = rot e := by
                        have hre_ne_rd : rot e ≠ rot d := fun h => hed (rot.injective h)
                        simp [rot₁, Equiv.swap_apply_of_ne_of_ne hred hre_ne_rd]
                      have hr2_last : rot₂ izlast.1 = rot d := by
                        have hre_ne_rd : rot d ≠ rot e := fun h => hed (rot.injective h.symm)
                        rw [show rot₂ izlast.1 = Equiv.swap e (rot₁ e) (rot₁ izlast.1) from rfl,
                          hr1_e, hr1_last, Equiv.swap_apply_of_ne_of_ne hrde hre_ne_rd]
                      rw [hr2_last]; simp [a₀, hrde]
                    have hstep_rot : (compSetoid rot' inv').r izlast a₀ := by
                      rw [← hrot_izlast_a0]; exact Relation.EqvGen.rel _ _ (Or.inl rfl)
                    exact Relation.EqvGen.symm _ _
                      (Relation.EqvGen.trans _ _ _ hw_last (Relation.EqvGen.trans _ _ _ hstep_inv hstep_rot))
              have hC_le : compCount rot' inv' ≤ compCount rot inv := by
                have hRm_iff : ∀ x y : D₂, R_merge x y ↔ (compSetoid rot' inv').r x y := fun x y => by
                  constructor
                  · rintro (h | ⟨hx, hy⟩)
                    · exact h
                    · have hxa : (compSetoid rot' inv').r x a₀ := by
                        rcases hx with h | h <;> [exact h; exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ ha0b0)]
                      have hya : (compSetoid rot' inv').r y a₀ := by
                        rcases hy with h | h <;> [exact h; exact Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ ha0b0)]
                      exact Relation.EqvGen.trans _ _ _ hxa (Relation.EqvGen.symm _ _ hya)
                  · exact Or.inl
                have hcard_eq : compCount rot' inv' = Fintype.card (Quotient mergeSetoid) := by
                  dsimp [compCount]
                  refine Fintype.card_congr ?_
                  exact
                    { toFun := Quotient.lift (fun x => Quotient.mk mergeSetoid x)
                        (fun _ _ h => @Quotient.sound _ mergeSetoid _ _ ((hRm_iff _ _).mpr h))
                      invFun := Quotient.lift (fun x => Quotient.mk (compSetoid rot' inv') x)
                        (fun _ _ h => @Quotient.sound _ (compSetoid rot' inv') _ _ ((hRm_iff _ _).mp h))
                      left_inv := fun q => by induction q using Quotient.inductionOn with | h _ => rfl
                      right_inv := fun q => by induction q using Quotient.inductionOn with | h _ => rfl }
                omega
              omega

/-- **General Ribbon-Graph Euler Inequality**: for every finite dart set `D` with arbitrary vertex
rotation `rot` and fixed-point-free edge involution `inv`,
`V - E + F ≤ 2 C`. -/
theorem ribbon_euler_le {D : Type} [Fintype D] [DecidableEq D]
    (rot inv : Equiv.Perm D) (hinv : inv * inv = 1) (hinv_ne : ∀ d : D, inv d ≠ d) :
    (cycleCount rot : ℤ) - (Fintype.card D / 2 : ℤ) + (cycleCount (rot.symm * inv) : ℤ) ≤
      2 * (compCount rot inv : ℤ) := by
  rw [cycleCount_rot_symm_mul_eq rot inv hinv]
  exact ribbon_euler_le_aux (Fintype.card D) rot inv le_rfl hinv hinv_ne

/-! ## Simple Combinatorial Maps, Edge Deletion, & 2-Connectivity -/

/-- Finite simple combinatorial map (ribbon graph without self-loops or multi-edges, and with
every vertex having `≥ 1` incident dart whose cyclic `rot` order acts transitively). -/
structure CombMap (V D : Type) [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] where
  src : D → V
  rot : Equiv.Perm D
  inv : Equiv.Perm D
  inv_inv : inv * inv = 1
  inv_ne : ∀ d : D, inv d ≠ d
  src_rot : ∀ d : D, src (rot d) = src d
  rot_transitive : ∀ d₁ d₂ : D, src d₁ = src d₂ → rot.SameCycle d₁ d₂
  src_surj : Function.Surjective src
  no_self_loop : ∀ d : D, src (inv d) ≠ src d
  no_multi_edge : ∀ d₁ d₂ : D, src d₁ = src d₂ → src (inv d₁) = src (inv d₂) → d₁ = d₂

namespace CombMap

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

def facePerm (M : CombMap V D) : Equiv.Perm D := M.rot.symm * M.inv

def edgeCount (_M : CombMap V D) : ℕ := Fintype.card D / 2

def faceCount (M : CombMap V D) : ℕ := cycleCount M.facePerm

def isConnected (M : CombMap V D) : Prop := compCount M.rot M.inv = 1

def vertexDeg (M : CombMap V D) (v : V) : ℕ :=
  (Finset.univ.filter fun d => M.src d = v).card

def eulerChar (M : CombMap V D) : ℤ :=
  (Fintype.card V : ℤ) - (M.edgeCount : ℤ) + (M.faceCount : ℤ)

theorem cycleCount_rot_eq_card (M : CombMap V D) :
    cycleCount M.rot = Fintype.card V := by
  classical
  dsimp [cycleCount]
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift M.src (fun d₁ d₂ h => by
        change M.rot.SameCycle d₁ d₂ at h
        obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        rw [← hk]
        clear hk
        induction k with
        | zero => rfl
        | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, M.src_rot, ihk])
      invFun := fun v => Quotient.mk _ (Classical.choose (M.src_surj v))
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quotient.inductionOn with
    | h d =>
      apply @Quotient.sound _ (Equiv.Perm.SameCycle.setoid M.rot)
      exact M.rot_transitive _ d (Classical.choose_spec (M.src_surj (M.src d)))
  · intro v
    exact Classical.choose_spec (M.src_surj v)

theorem combMap_euler_le (M : CombMap V D) :
    M.eulerChar ≤ 2 * (compCount M.rot M.inv : ℤ) := by
  have h := ribbon_euler_le M.rot M.inv M.inv_inv M.inv_ne
  rw [M.cycleCount_rot_eq_card] at h
  exact h

theorem vertexDeg_pos (M : CombMap V D) (v : V) : 0 < M.vertexDeg v := by
  obtain ⟨d, hd⟩ := M.src_surj v
  exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩

theorem card_darts_eq_two_mul_edgeCount (M : CombMap V D) :
    2 * M.edgeCount = Fintype.card D := by
  classical
  have heven : Even (Fintype.card D) := by
    let invOrb : D → Finset D := fun x => {x, M.inv x}
    have hinv_inv : ∀ x, M.inv (M.inv x) = x := fun x => by
      calc M.inv (M.inv x) = (M.inv * M.inv) x := rfl
        _ = x := by rw [M.inv_inv, Equiv.Perm.one_apply]
    have hpart : ∀ x y : D, invOrb x = invOrb y ∨ Disjoint (invOrb x) (invOrb y) := by
      intro x y
      by_cases hy : y = x ∨ y = M.inv x
      · left; ext z
        rcases hy with rfl | rfl
        · rfl
        · simp [invOrb, hinv_inv, or_comm]
      · right; rw [Finset.disjoint_left]
        intro z hzx hzy
        have hzx' : z = x ∨ z = M.inv x := by simpa [invOrb] using hzx
        have hzy' : z = y ∨ z = M.inv y := by simpa [invOrb] using hzy
        rcases hzx' with rfl | hzx_eq <;> rcases hzy' with hzy_eq | hzy_eq
        · exact hy (Or.inl hzy_eq.symm)
        · exact hy (Or.inr (by rw [hzy_eq, hinv_inv]))
        · exact hy (Or.inr (by rw [← hzx_eq, hzy_eq]))
        · exact hy (Or.inl (M.inv.injective (hzy_eq.symm.trans hzx_eq)))
    have hsum : ∑ S ∈ Finset.univ.image invOrb, S.card = Fintype.card D := by
      have hdisj : (Finset.univ.image invOrb : Set (Finset D)).PairwiseDisjoint id := by
        intro S hS T hT hne
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hT
        exact (hpart x y).resolve_left hne
      have hbu := Finset.card_biUnion (s := Finset.univ.image invOrb) (t := id) hdisj
      simp only [id] at hbu
      have hcov : (Finset.univ.image invOrb).biUnion id = Finset.univ := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨invOrb x, ⟨x, rfl⟩, by simp [invOrb]⟩
      rw [hcov, Finset.card_univ] at hbu
      exact hbu.symm
    have hconst : ∑ S ∈ Finset.univ.image invOrb, S.card = (Finset.univ.image invOrb).card * 2 := by
      have h2 : ∑ S ∈ Finset.univ.image invOrb, S.card = ∑ _S ∈ Finset.univ.image invOrb, 2 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
        exact Finset.card_pair (M.inv_ne x).symm
      rw [h2]; simp
    rw [hsum] at hconst
    exact ⟨(Finset.univ.image invOrb).card, by omega⟩
  obtain ⟨k, hk⟩ := heven
  dsimp [edgeCount]
  omega

def delRot {D : Type} [DecidableEq D] (rot inv : Equiv.Perm D) (hinv : inv * inv = 1)
    (hinv_ne : ∀ d : D, inv d ≠ d) (d : D) :
    Equiv.Perm {x : D // x ≠ d ∧ x ≠ inv d} :=
  let rot₁ := Equiv.swap d (rot d) * rot
  let rot₂ := Equiv.swap (inv d) (rot₁ (inv d)) * rot₁
  let hfix := del_fix_props rot inv hinv hinv_ne d
  rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ inv d) (compl2_pres rot₂ hfix.1 hfix.2.1)

def delInv {D : Type} [DecidableEq D] (rot inv : Equiv.Perm D) (hinv : inv * inv = 1)
    (hinv_ne : ∀ d : D, inv d ≠ d) (d : D) :
    Equiv.Perm {x : D // x ≠ d ∧ x ≠ inv d} :=
  let inv₂ := inv * Equiv.swap d (inv d)
  let hfix := del_fix_props rot inv hinv hinv_ne d
  inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ inv d) (compl2_pres inv₂ hfix.2.2.1 hfix.2.2.2)

theorem isConnected_of_vertex_connected {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) [Nonempty D]
    (hVconn : ∀ u w : V, Relation.ReflTransGen (fun a b => ∃ d : D, M.src d = a ∧ M.src (M.inv d) = b) u w) :
    M.isConnected := by
  classical
  have hdart_rel : ∀ x y : D, (compSetoid M.rot M.inv).r x y := by
    intro x y
    have hreach_v : ∀ a b : V,
        Relation.ReflTransGen (fun u w => ∃ z : D, M.src z = u ∧ M.src (M.inv z) = w) a b →
        ∀ da : D, M.src da = a → ∃ db : D, M.src db = b ∧ (compSetoid M.rot M.inv).r da db := by
      intro a b h
      induction h with
      | refl => exact fun da hda => ⟨da, hda, Relation.EqvGen.refl _⟩
      | @tail b c _ hbc ih =>
        intro da hda
        obtain ⟨db, hdb, hrab⟩ := ih da hda
        obtain ⟨z, hzb, hzc⟩ := hbc
        have hsc : M.rot.SameCycle db z := M.rot_transitive db z (hdb.trans hzb.symm)
        have hrz : (compSetoid M.rot M.inv).r db z := by
          obtain ⟨k, hk⟩ := hsc
          rw [← hk]; exact eqvGen_of_perm_zpow M.rot M.inv db k
        have hri : (compSetoid M.rot M.inv).r z (M.inv z) :=
          Relation.EqvGen.rel _ _ (Or.inr rfl)
        exact ⟨M.inv z, hzc, Relation.EqvGen.trans _ _ _ hrab (Relation.EqvGen.trans _ _ _ hrz hri)⟩
    obtain ⟨y', hy', hry'⟩ := hreach_v (M.src x) (M.src y) (hVconn (M.src x) (M.src y)) x rfl
    obtain ⟨k, hk⟩ := M.rot_transitive y' y hy'
    have hry'y : (compSetoid M.rot M.inv).r y' y := by
      rw [← hk]; exact eqvGen_of_perm_zpow M.rot M.inv y' k
    exact Relation.EqvGen.trans _ _ _ hry' hry'y
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hsub : Subsingleton (Quotient (compSetoid M.rot M.inv)) :=
    ⟨fun q₁ q₂ => by
      induction q₁ using Quotient.inductionOn with
      | h x => induction q₂ using Quotient.inductionOn with
        | h y => exact @Quotient.sound _ (compSetoid M.rot M.inv) _ _ (hdart_rel x y)⟩
  dsimp [isConnected, compCount]
  exact Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ d₀, fun q => Subsingleton.elim q _⟩

/-- Deleting a non-bridge edge `{d, M.inv d}` from an Euler-2 connected combinatorial map
yields a connected combinatorial map on `D' := {x : D // x ≠ d ∧ x ≠ M.inv d}` with
`M'.edgeCount + 1 = M.edgeCount`, `M'.faceCount + 1 = M.faceCount`, `M'.eulerChar = 2`,
and the explicit face-cycle splicing law. -/
theorem deleteEdge (M : CombMap V D) (_hconn : M.isConnected) (heuler : M.eulerChar = 2)
    (d : D) (hd1 : 2 ≤ M.vertexDeg (M.src d)) (hd2 : 2 ≤ M.vertexDeg (M.src (M.inv d)))
    (hVconn' : ∀ u w : V,
      Relation.ReflTransGen
        (fun a b => ∃ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, M.src x.1 = a ∧ M.src (M.inv x.1) = b) u w) :
    ¬ M.facePerm.SameCycle d (M.inv d) ∧
    ∃ M' : CombMap V {x : D // x ≠ d ∧ x ≠ M.inv d},
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, M'.src x = M.src x.1) ∧
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, (M'.inv x).1 = M.inv x.1) ∧
      M'.isConnected ∧ M'.edgeCount + 1 = M.edgeCount ∧ M'.faceCount + 1 = M.faceCount ∧ M'.eulerChar = 2 ∧
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.inv d},
        (M'.facePerm x).1 =
          if M.facePerm x.1 = d then M.facePerm (M.inv d)
          else if M.facePerm x.1 = M.inv d then M.facePerm d
          else M.facePerm x.1) := by
  classical
  let e := M.inv d
  have hed : e ≠ d := M.inv_ne d
  have hde : d ≠ e := hed.symm
  have he_inv : M.inv e = d := by
    calc M.inv e = (M.inv * M.inv) d := rfl
      _ = d := by rw [M.inv_inv, Equiv.Perm.one_apply]
  have hrd_ne_d : M.rot d ≠ d := by
    intro hfix
    have hdeg1 : M.vertexDeg (M.src d) ≤ 1 := by
      have hsub : Finset.univ.filter (fun x : D => M.src x = M.src d) ⊆ {d} := by
        intro x hx
        have hsc := M.rot_transitive d x (Finset.mem_filter.mp hx).2.symm
        exact Finset.mem_singleton.mpr (hsc.eq_of_left hfix).symm
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hre_ne_e : M.rot e ≠ e := by
    intro hfix
    have hdeg1 : M.vertexDeg (M.src e) ≤ 1 := by
      have hsub : Finset.univ.filter (fun x : D => M.src x = M.src e) ⊆ {e} := by
        intro x hx
        have hsc := M.rot_transitive e x (Finset.mem_filter.mp hx).2.symm
        exact Finset.mem_singleton.mpr (hsc.eq_of_left hfix).symm
      exact (Finset.card_le_card hsub).trans (by simp)
    change 2 ≤ M.vertexDeg (M.src e) at hd2
    omega
  have hrd_ne_e : M.rot d ≠ e := fun h => by
    change M.rot d = M.inv d at h
    exact M.no_self_loop d (by rw [← h, M.src_rot])
  have hre_ne_d : M.rot e ≠ d := fun h =>
    M.no_self_loop d (by have := M.src_rot e; rw [h] at this; exact this.symm)
  let D' := {x : D // x ≠ d ∧ x ≠ e}
  let rot' : Equiv.Perm D' := delRot M.rot M.inv M.inv_inv M.inv_ne d
  let inv' : Equiv.Perm D' := delInv M.rot M.inv M.inv_inv M.inv_ne d
  let rot₁ : Equiv.Perm D := Equiv.swap d (M.rot d) * M.rot
  let rot₂ : Equiv.Perm D := Equiv.swap e (rot₁ e) * rot₁
  let inv₂ : Equiv.Perm D := M.inv * Equiv.swap d e
  obtain ⟨hrot2d, hrot2e, hinv2d, hinv2e⟩ := del_fix_props M.rot M.inv M.inv_inv M.inv_ne d
  have hinv'_sq : inv' * inv' = 1 := by
    ext ⟨x, hx1, hx2⟩
    change inv₂ (inv₂ x) = x
    simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    have hix1 : M.inv x ≠ d := fun h => hx2 (M.inv.injective (h.trans he_inv.symm))
    have hix2 : M.inv x ≠ e := fun h => hx1 (M.inv.injective h)
    simp only [Equiv.swap_apply_of_ne_of_ne hix1 hix2]
    exact congrArg (fun g => g x) M.inv_inv
  have hinv'_ne : ∀ x : D', inv' x ≠ x := fun ⟨x, hx1, hx2⟩ heq => by
    have hv : inv₂ x = x := congrArg Subtype.val heq
    simp only [inv₂, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hv
    exact M.inv_ne x hv
  have hinv'_val : ∀ x : D', (inv' x).1 = M.inv x.1 := fun ⟨x, hx1, hx2⟩ => by
    change inv₂ x = M.inv x
    simp [inv₂, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  have hr1e_eq : rot₁ e = M.rot e := by
    have hre_ne_rd : M.rot e ≠ M.rot d := fun h => hed (M.rot.injective h)
    simp [rot₁, Equiv.swap_apply_of_ne_of_ne hre_ne_d hre_ne_rd]
  have hrot'_eq_src : ∀ x : D', M.src (rot' x).1 = M.src x.1 := by
    intro x
    change M.src (rot₂ x.1) = M.src x.1
    by_cases hxd : M.rot x.1 = d
    · have hr1x : rot₁ x.1 = M.rot d := by simp [rot₁, hxd]
      have hr2x : rot₂ x.1 = M.rot d := by
        have hre_rd : M.rot d ≠ M.rot e := fun h => hde (M.rot.injective h)
        rw [show rot₂ x.1 = Equiv.swap e (rot₁ e) (rot₁ x.1) from rfl, hr1e_eq, hr1x,
          Equiv.swap_apply_of_ne_of_ne hrd_ne_e hre_rd]
      calc M.src (rot₂ x.1) = M.src (M.rot d) := by rw [hr2x]
        _ = M.src d := M.src_rot d
        _ = M.src (M.rot x.1) := congrArg M.src hxd.symm
        _ = M.src x.1 := M.src_rot x.1
    · by_cases hxe : M.rot x.1 = e
      · have hx_rd : M.rot x.1 ≠ M.rot d := fun h => x.2.1 (M.rot.injective h)
        have hre_rd : e ≠ M.rot d := hxe ▸ hx_rd
        have hr1x : rot₁ x.1 = e := by simp [rot₁, hxe, Equiv.swap_apply_of_ne_of_ne hed hre_rd]
        have hr2x : rot₂ x.1 = M.rot e := by
          rw [show rot₂ x.1 = Equiv.swap e (rot₁ e) (rot₁ x.1) from rfl, hr1e_eq, hr1x,
            Equiv.swap_apply_left]
        calc M.src (rot₂ x.1) = M.src (M.rot e) := by rw [hr2x]
          _ = M.src e := M.src_rot e
          _ = M.src (M.rot x.1) := congrArg M.src hxe.symm
          _ = M.src x.1 := M.src_rot x.1
      · have hx_rd : M.rot x.1 ≠ M.rot d := fun h => x.2.1 (M.rot.injective h)
        have hr1x : rot₁ x.1 = M.rot x.1 := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne hxd hx_rd]
        have hx_re : rot₁ x.1 ≠ rot₁ e := fun h => x.2.2 (rot₁.injective h)
        have hx_e : rot₁ x.1 ≠ e := by rw [hr1x]; exact hxe
        have hr2x : rot₂ x.1 = rot₁ x.1 := by
          rw [show rot₂ x.1 = Equiv.swap e (rot₁ e) (rot₁ x.1) from rfl]
          exact Equiv.swap_apply_of_ne_of_ne hx_e hx_re
        rw [hr2x, hr1x, M.src_rot]
  have hrot'_trans : ∀ x y : D', M.src x.1 = M.src y.1 → rot'.SameCycle x y := by
    intro x y hsrc
    have hsc := M.rot_transitive x.1 y.1 hsrc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    clear hsc
    induction k using Nat.strong_induction_on generalizing x with
    | h k ihk =>
      cases k with
      | zero =>
        rw [pow_zero, Equiv.Perm.one_apply] at hk
        have : x = y := Subtype.ext hk
        subst this; exact Equiv.Perm.SameCycle.rfl
      | succ k =>
        by_cases hn_d : M.rot x.1 = d
        · have hrot'x : (rot' x).1 = M.rot d := by
            change rot₂ x.1 = M.rot d
            have hr1x : rot₁ x.1 = M.rot d := by simp [rot₁, hn_d]
            have hre_rd : M.rot d ≠ M.rot e := fun h => hde (M.rot.injective h)
            rw [show rot₂ x.1 = Equiv.swap e (rot₁ e) (rot₁ x.1) from rfl, hr1e_eq, hr1x,
              Equiv.swap_apply_of_ne_of_ne hrd_ne_e hre_rd]
          cases k with
          | zero =>
            rw [pow_one] at hk
            exact absurd hk (by rw [hn_d]; exact y.2.1.symm)
          | succ k' =>
            have hm : M.rot (M.rot x.1) = (rot' x).1 := by rw [hn_d, hrot'x]
            have hpow : (M.rot ^ k') (rot' x).1 = y.1 := by
              rw [← hm]
              rwa [pow_succ, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply] at hk
            exact Equiv.Perm.SameCycle.trans ⟨1, rfl⟩
              (ihk k' (by omega) (rot' x) (hsrc.symm.trans (hrot'_eq_src x).symm).symm hpow)
        · by_cases hn_e : M.rot x.1 = e
          · have hrot'x : (rot' x).1 = M.rot e := by
              change rot₂ x.1 = M.rot e
              have hx_rd : M.rot x.1 ≠ M.rot d := fun h => x.2.1 (M.rot.injective h)
              have hre_rd : e ≠ M.rot d := hn_e ▸ hx_rd
              have hr1x : rot₁ x.1 = e := by simp [rot₁, hn_e, Equiv.swap_apply_of_ne_of_ne hed hre_rd]
              rw [show rot₂ x.1 = Equiv.swap e (rot₁ e) (rot₁ x.1) from rfl, hr1e_eq, hr1x,
                Equiv.swap_apply_left]
            cases k with
            | zero =>
              rw [pow_one] at hk
              exact absurd hk (by rw [hn_e]; exact y.2.2.symm)
            | succ k' =>
              have hm : M.rot (M.rot x.1) = (rot' x).1 := by rw [hn_e, hrot'x]
              have hpow : (M.rot ^ k') (rot' x).1 = y.1 := by
                rw [← hm]
                rwa [pow_succ, Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply] at hk
              exact Equiv.Perm.SameCycle.trans ⟨1, rfl⟩
                (ihk k' (by omega) (rot' x) (hsrc.symm.trans (hrot'_eq_src x).symm).symm hpow)
          · have hrot'x : rot' x = ⟨M.rot x.1, hn_d, hn_e⟩ := by
              apply Subtype.ext
              change rot₂ x.1 = M.rot x.1
              have hx_rd : M.rot x.1 ≠ M.rot d := fun h => x.2.1 (M.rot.injective h)
              have hr1x : rot₁ x.1 = M.rot x.1 := by simp [rot₁, Equiv.swap_apply_of_ne_of_ne hn_d hx_rd]
              have hx_re : rot₁ x.1 ≠ rot₁ e := fun h => x.2.2 (rot₁.injective h)
              have hx_e : rot₁ x.1 ≠ e := by rw [hr1x]; exact hn_e
              rw [show rot₂ x.1 = Equiv.swap e (rot₁ e) (rot₁ x.1) from rfl, hr1x]
              exact Equiv.swap_apply_of_ne_of_ne (hr1x ▸ hx_e) (hr1x ▸ hx_re)
            have hpow : (M.rot ^ k) (rot' x).1 = y.1 := by
              rw [hrot'x]
              rwa [pow_succ, Equiv.Perm.mul_apply] at hk
            exact Equiv.Perm.SameCycle.trans ⟨1, rfl⟩
              (ihk k (Nat.lt_succ_self k) (rot' x) (hsrc.symm.trans (hrot'_eq_src x).symm).symm hpow)
  have hsrc_surj' : Function.Surjective (fun x : D' => M.src x.1) := by
    intro v
    by_cases hv1 : v = M.src d
    · subst hv1; refine ⟨⟨M.rot d, hrd_ne_d, hrd_ne_e⟩, M.src_rot d⟩
    · by_cases hv2 : v = M.src e
      · subst hv2; refine ⟨⟨M.rot e, hre_ne_d, hre_ne_e⟩, M.src_rot e⟩
      · obtain ⟨x, hx⟩ := M.src_surj v
        refine ⟨⟨x, fun h => hv1 (by rw [← hx, h]), fun h => hv2 (by rw [← hx, h])⟩, hx⟩
  let M' : CombMap V D' :=
    { src := fun x => M.src x.1
      rot := rot'
      inv := inv'
      inv_inv := hinv'_sq
      inv_ne := hinv'_ne
      src_rot := hrot'_eq_src
      rot_transitive := hrot'_trans
      src_surj := hsrc_surj'
      no_self_loop := fun x => by rw [hinv'_val x]; exact M.no_self_loop x.1
      no_multi_edge := fun x₁ x₂ hs1 hs2 => Subtype.ext (M.no_multi_edge x₁.1 x₂.1 hs1 (by
        rwa [← hinv'_val x₁, ← hinv'_val x₂])) }
  have : Nonempty D' := ⟨⟨M.rot d, hrd_ne_d, hrd_ne_e⟩⟩
  have hM'_conn : M'.isConnected :=
    isConnected_of_vertex_connected M' (fun u w =>
      @Relation.ReflTransGen.mono V
        (fun a b => ∃ x : {x : D // x ≠ d ∧ x ≠ M.inv d}, M.src x.1 = a ∧ M.src (M.inv x.1) = b)
        (fun a b => ∃ x : D', M'.src x = a ∧ M'.src (M'.inv x) = b)
        (fun _ _ ⟨x, hx1, hx2⟩ => ⟨⟨x.1, x.2⟩, hx1, by
          change M.src (inv' ⟨x.1, x.2⟩).1 = _; rw [hinv'_val]; exact hx2⟩)
        u w (hVconn' u w))
  have hcardD' : Fintype.card D' + 2 = Fintype.card D := card_compl2_add_two hed
  have hE' : M'.edgeCount + 1 = M.edgeCount := by
    have h1 := M.card_darts_eq_two_mul_edgeCount
    have h2 := M'.card_darts_eq_two_mul_edgeCount
    omega
  have hF_cases :
      (M.facePerm.SameCycle d e → M'.faceCount = M.faceCount + 1) ∧
      (¬ M.facePerm.SameCycle d e → M'.faceCount + 1 = M.faceCount) := by
    have hf_same_iff : M.facePerm.SameCycle d e ↔ (M.rot * M.inv).SameCycle d e := by
      have hinv_inv : M.inv⁻¹ = M.inv := inv_eq_of_mul_eq_one_right M.inv_inv
      have h1 : (M.facePerm)⁻¹ = M.inv * (M.rot * M.inv) * M.inv⁻¹ := by
        calc (M.rot.symm * M.inv)⁻¹ = M.inv⁻¹ * (M.rot.symm)⁻¹ := mul_inv_rev _ _
          _ = M.inv * M.rot := by rw [hinv_inv]; rfl
          _ = M.inv * (M.rot * M.inv) * M.inv⁻¹ := by
              rw [hinv_inv]; ext x
              simp [mul_assoc, show M.inv (M.inv x) = x from congrArg (fun g => g x) M.inv_inv]
      have hsc1 : M.facePerm.SameCycle d e ↔ (M.facePerm)⁻¹.SameCycle d e :=
        Equiv.Perm.sameCycle_inv.symm
      rw [hsc1, h1, Equiv.Perm.sameCycle_conj, hinv_inv]
      change (M.rot * M.inv).SameCycle e (M.inv e) ↔ (M.rot * M.inv).SameCycle d e
      rw [he_inv]
      exact Equiv.Perm.sameCycle_comm
    have hrot1e_ne : rot₁ e ≠ e := by rw [hr1e_eq]; exact hre_ne_e
    change rot₂ d = d at hrot2d
    change rot₂ e = e at hrot2e
    change inv₂ d = d at hinv2d
    change inv₂ e = e at hinv2e
    let σ₁ : Equiv.Perm D := (M.rot * M.inv) * Equiv.swap d e
    let σ₂ : Equiv.Perm D := Equiv.swap d (M.rot d) * σ₁
    have hσ1_same : σ₁.SameCycle d (M.rot d) := ⟨1, by simp [σ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left, he_inv]⟩
    have hσ_step2 : cycleCount σ₂ = cycleCount σ₁ + 1 :=
      cycleCount_swap_mul_of_sameCycle σ₁ (fun h => hrd_ne_d h.symm) hσ1_same
    have hf2_eq_σ : rot₂ * inv₂ = Equiv.swap e (rot₁ e) * σ₂ := by
      simp only [rot₂, rot₁, inv₂, σ₂, σ₁, mul_assoc]
    have hσ2_e : σ₂ e = rot₁ e := by
      apply (Equiv.swap e (rot₁ e)).injective
      calc (Equiv.swap e (rot₁ e)) (σ₂ e) = (Equiv.swap e (rot₁ e) * σ₂) e := rfl
        _ = (rot₂ * inv₂) e := by rw [← hf2_eq_σ]
        _ = e := by simp [Equiv.Perm.mul_apply, hinv2e, hrot2e]
        _ = (Equiv.swap e (rot₁ e)) (rot₁ e) := (Equiv.swap_apply_right e (rot₁ e)).symm
    have hf_step3 : cycleCount (rot₂ * inv₂) = cycleCount σ₂ + 1 := by
      rw [hf2_eq_σ]
      exact cycleCount_swap_mul_of_sameCycle σ₂ (fun h => hrot1e_ne h.symm) ⟨1, by simpa using hσ2_e⟩
    have hF_eq : M'.faceCount + 2 = cycleCount (rot₂ * inv₂) := by
      have hm : M'.faceCount = cycleCount (M'.rot * M'.inv) := by
        dsimp [faceCount, facePerm]
        exact cycleCount_rot_symm_mul_eq M'.rot M'.inv M'.inv_inv
      rw [hm]
      have hf2d : (rot₂ * inv₂) d = d := by simp [Equiv.Perm.mul_apply, hinv2d, hrot2d]
      have hf2e : (rot₂ * inv₂) e = e := by simp [Equiv.Perm.mul_apply, hinv2e, hrot2e]
      have hf_pres := compl2_pres (rot₂ * inv₂) hf2d hf2e
      change cycleCount (rot₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres rot₂ hrot2d hrot2e) *
        inv₂.subtypePerm (p := fun x => x ≠ d ∧ x ≠ e) (compl2_pres inv₂ hinv2d hinv2e)) + 2 =
        cycleCount (rot₂ * inv₂)
      rw [subtypePerm_mul rot₂ inv₂ _ _ hf_pres]
      exact cycleCount_subtypePerm_compl2 (rot₂ * inv₂) hed hf2d hf2e
    have hMc : M.faceCount = cycleCount (M.rot * M.inv) :=
      cycleCount_rot_symm_mul_eq M.rot M.inv M.inv_inv
    constructor
    · intro hsame
      have hs1 := cycleCount_mul_swap_of_sameCycle (M.rot * M.inv) hde (hf_same_iff.mp hsame)
      change cycleCount σ₁ = cycleCount (M.rot * M.inv) + 1 at hs1
      omega
    · intro hnot
      have hs1 := cycleCount_mul_swap_of_not_sameCycle (M.rot * M.inv) hde (fun h => hnot (hf_same_iff.mpr h))
      change cycleCount σ₁ + 1 = cycleCount (M.rot * M.inv) at hs1
      omega
  have hnot_same : ¬ M.facePerm.SameCycle d e := by
    intro hsame
    have hF1 : M'.faceCount = M.faceCount + 1 := hF_cases.1 hsame
    have hbound := M'.combMap_euler_le
    rw [hM'_conn] at hbound
    dsimp [eulerChar] at heuler hbound
    omega
  have hF1 : M'.faceCount + 1 = M.faceCount := hF_cases.2 hnot_same
  have heuler' : M'.eulerChar = 2 := by
    dsimp [eulerChar] at heuler ⊢
    omega
  have hface_splice : ∀ x : D',
      (M'.facePerm x).1 =
        if M.facePerm x.1 = d then M.facePerm e
        else if M.facePerm x.1 = e then M.facePerm d
        else M.facePerm x.1 := by
    intro x
    let w := M.inv x.1
    have hfx : M.facePerm x.1 = M.rot.symm w := rfl
    have hw_ne : w ≠ d ∧ w ≠ e :=
      ⟨fun hw => x.2.2 (M.inv.injective (hw.trans he_inv.symm)),
       fun hw => x.2.1 (M.inv.injective hw)⟩
    let wD' : D' := ⟨w, hw_ne⟩
    have hfx' : (M'.facePerm x).1 = (M'.rot.symm wD').1 := by
      change (M'.rot.symm (M'.inv x)).1 = _
      congr 1; apply congrArg M'.rot.symm; exact Subtype.ext (hinv'_val x)
    rw [hfx']
    have hfe_ne : M.facePerm e ≠ d ∧ M.facePerm e ≠ e := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hrd_ne_d (by
          calc M.rot d = M.rot (M.facePerm e) := by rw [h]
            _ = M.rot (M.rot.symm d) := by dsimp [CombMap.facePerm]; rw [he_inv]
            _ = d := M.rot.apply_symm_apply d)
      · exact hre_ne_d (by
          calc M.rot e = M.rot (M.facePerm e) := by rw [h]
            _ = M.rot (M.rot.symm d) := by dsimp [CombMap.facePerm]; rw [he_inv]
            _ = d := M.rot.apply_symm_apply d)
    have hfd_ne : M.facePerm d ≠ d ∧ M.facePerm d ≠ e := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hrd_ne_e (by
          calc M.rot d = M.rot (M.facePerm d) := by rw [h]
            _ = M.rot (M.rot.symm e) := rfl
            _ = e := M.rot.apply_symm_apply e)
      · exact hre_ne_e (by
          calc M.rot e = M.rot (M.facePerm d) := by rw [h]
            _ = M.rot (M.rot.symm e) := rfl
            _ = e := M.rot.apply_symm_apply e)
    let rhs : D' :=
      if h1 : M.facePerm x.1 = d then ⟨M.facePerm e, hfe_ne⟩
      else if h2 : M.facePerm x.1 = e then ⟨M.facePerm d, hfd_ne⟩
      else ⟨M.facePerm x.1, h1, h2⟩
    have hrhs_val : rhs.1 =
        if M.facePerm x.1 = d then M.facePerm e
        else if M.facePerm x.1 = e then M.facePerm d
        else M.facePerm x.1 := by
      dsimp [rhs]; split_ifs <;> rfl
    have hrot_rhs : M'.rot rhs = wD' := by
      apply Subtype.ext
      change rot₂ rhs.1 = w
      by_cases h1 : M.facePerm x.1 = d
      · have hrhs_eq : rhs.1 = M.rot.symm d := by
          rw [hrhs_val]; simp only [h1, ↓reduceIte]; dsimp [CombMap.facePerm]; rw [he_inv]
        have hm1 : M.rot rhs.1 = d := by rw [hrhs_eq, M.rot.apply_symm_apply]
        have hr1_rhs : rot₁ rhs.1 = M.rot d := by simp [rot₁, hm1]
        have hre_rd : M.rot d ≠ M.rot e := fun h => hde (M.rot.injective h)
        have hr2_rhs : rot₂ rhs.1 = M.rot d := by
          rw [show rot₂ rhs.1 = Equiv.swap e (rot₁ e) (rot₁ rhs.1) from rfl, hr1e_eq, hr1_rhs,
            Equiv.swap_apply_of_ne_of_ne hrd_ne_e hre_rd]
        rw [hr2_rhs, ← h1, hfx, M.rot.apply_symm_apply]
      · by_cases h2 : M.facePerm x.1 = e
        · have hrhs_eq : rhs.1 = M.rot.symm e := by
            rw [hrhs_val]; simp only [h2, hed, ↓reduceIte]; rfl
          have hm1 : M.rot rhs.1 = e := by rw [hrhs_eq, M.rot.apply_symm_apply]
          have hx_rd : M.rot rhs.1 ≠ M.rot d := by rw [hm1]; exact hrd_ne_e.symm
          have hre_rd : e ≠ M.rot d := hm1 ▸ hx_rd
          have hr1_rhs : rot₁ rhs.1 = e := by simp [rot₁, hm1, Equiv.swap_apply_of_ne_of_ne hed hre_rd]
          have hr2_rhs : rot₂ rhs.1 = M.rot e := by
            rw [show rot₂ rhs.1 = Equiv.swap e (rot₁ e) (rot₁ rhs.1) from rfl, hr1e_eq, hr1_rhs,
              Equiv.swap_apply_left]
          rw [hr2_rhs, ← h2, hfx, M.rot.apply_symm_apply]
        · have hrhs_eq : rhs.1 = M.facePerm x.1 := by
            rw [hrhs_val]; simp only [h1, h2, ↓reduceIte]
          have hm1 : M.rot rhs.1 = w := by rw [hrhs_eq, hfx, M.rot.apply_symm_apply]
          have hx_rd : M.rot rhs.1 ≠ M.rot d := fun h => h1 (by have := M.rot.injective h; rwa [← hrhs_eq])
          have hw_rd : w ≠ M.rot d := hm1 ▸ hx_rd
          have hr1_rhs : rot₁ rhs.1 = w := by
            rw [show rot₁ rhs.1 = Equiv.swap d (M.rot d) (M.rot rhs.1) from rfl, hm1]
            exact Equiv.swap_apply_of_ne_of_ne hw_ne.1 hw_rd
          have hr1_ne_re : rot₁ rhs.1 ≠ rot₁ e := fun h => h2 (by have := rot₁.injective h; rwa [← hrhs_eq])
          have hr2_rhs : rot₂ rhs.1 = w := by
            rw [show rot₂ rhs.1 = Equiv.swap e (rot₁ e) (rot₁ rhs.1) from rfl, hr1_rhs]
            exact Equiv.swap_apply_of_ne_of_ne hw_ne.2 (hr1_rhs ▸ hr1_ne_re)
          exact hr2_rhs
    have heq_s := (M'.rot.symm_apply_eq).mpr hrot_rhs.symm
    have hval := congrArg Subtype.val heq_s
    exact hval.trans hrhs_val
  exact ⟨hnot_same, M', fun _ => rfl, hinv'_val, hM'_conn, hE', hF1, heuler', hface_splice⟩

end CombMap

/-- **Vertex-simple faces imply 2-connectivity** (`|V| ≥ 3`). -/
theorem two_connected_of_vertex_simple_faces {V D : Type}
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (hconn : M.isConnected) (hV3 : 3 ≤ Fintype.card V)
    (hsimple : ∀ x y : D, M.facePerm.SameCycle x y → M.src x = M.src y → x = y) :
    ∀ v : V, ∀ u w : V, u ≠ v → w ≠ v →
      Relation.ReflTransGen
        (fun a b => a ≠ v ∧ b ≠ v ∧ ∃ d : D, M.src d = a ∧ M.src (M.inv d) = b) u w := by
  intro v u w huv hwv
  let Avoid : V → V → Prop := fun a b =>
    a ≠ v ∧ b ≠ v ∧ ∃ d : D, M.src d = a ∧ M.src (M.inv d) = b
  have hav_symm : ∀ a b : V, Relation.ReflTransGen Avoid a b → Relation.ReflTransGen Avoid b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨ha, hb, d, hd1, hd2⟩
      have hback : Avoid _ _ := ⟨hb, ha, M.inv d, hd2, by
        calc M.src (M.inv (M.inv d)) = M.src ((M.inv * M.inv) d) := rfl
          _ = M.src d := by rw [M.inv_inv, Equiv.Perm.one_apply]
          _ = _ := hd1⟩
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hback) ih
  have hdeg2_v : ∀ d₀ : D, M.src d₀ = v → M.rot d₀ ≠ d₀ := by
    intro d₀ hd0 hfix
    let x₀ := M.inv d₀
    let y₀ := M.facePerm d₀
    have hy0_src : M.src y₀ = M.src x₀ := by
      have := M.src_rot y₀
      change M.src (M.rot (M.rot.symm x₀)) = M.src y₀ at this
      simpa using this.symm
    have hsc_xy : M.facePerm.SameCycle x₀ y₀ := by
      refine ⟨2, ?_⟩
      change M.facePerm (M.facePerm x₀) = y₀
      have hf_x0 : M.facePerm x₀ = d₀ := by
        calc M.facePerm x₀ = M.rot.symm (M.inv (M.inv d₀)) := rfl
          _ = M.rot.symm d₀ := by
              rw [show M.inv (M.inv d₀) = (M.inv * M.inv) d₀ from rfl, M.inv_inv, Equiv.Perm.one_apply]
          _ = d₀ := M.rot.symm_apply_eq.mpr hfix.symm
      rw [hf_x0]
    have hy0_x0 : y₀ = x₀ := (hsimple x₀ y₀ hsc_xy hy0_src.symm).symm
    have hrot_x0 : M.rot x₀ = x₀ := (M.rot.symm_apply_eq.mp hy0_x0).symm
    have hclosed : ∀ a b : D, (compSetoid M.rot M.inv).r a b → (a = d₀ ∨ a = x₀ ↔ b = d₀ ∨ b = x₀) := by
      intro a b h
      induction h with
      | rel u v r =>
        rcases r with rfl | rfl
        · constructor
          · rintro (rfl | rfl); left; exact hfix; right; exact hrot_x0
          · rintro (h | h); left; exact M.rot.injective (h.trans hfix.symm); right; exact M.rot.injective (h.trans hrot_x0.symm)
        · constructor
          · have hinv_x0 : M.inv x₀ = d₀ := by
              calc M.inv x₀ = (M.inv * M.inv) d₀ := rfl
                _ = d₀ := by rw [M.inv_inv, Equiv.Perm.one_apply]
            rintro (rfl | rfl)
            · right; rfl
            · left; exact hinv_x0
          · have hinv_x0 : M.inv x₀ = d₀ := by
              calc M.inv x₀ = (M.inv * M.inv) d₀ := rfl
                _ = d₀ := by rw [M.inv_inv, Equiv.Perm.one_apply]
            rintro (h | h)
            · right; exact M.inv.injective (h.trans hinv_x0.symm)
            · left; exact M.inv.injective h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hV2 : Fintype.card V ≤ 2 := by
      classical
      have hinj : ∀ a : V, a = v ∨ a = M.src x₀ := fun a => by
        obtain ⟨da, hda⟩ := M.src_surj a
        have hsub : Subsingleton (Quotient (compSetoid M.rot M.inv)) :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [CombMap.isConnected] at hconn; exact hconn.le)
        have hrel : (compSetoid M.rot M.inv).r d₀ da :=
          Quotient.exact (Subsingleton.elim (Quotient.mk _ d₀) (Quotient.mk _ da))
        rcases (hclosed d₀ da hrel).mp (Or.inl rfl) with rfl | rfl
        · left; rw [← hda, hd0]
        · right; rw [← hda]
      have hcard : Fintype.card V ≤ Fintype.card (({v, M.src x₀} : Finset V)) := by
        refine Fintype.card_le_of_injective (fun a => ⟨a, by
          rcases hinj a with rfl | rfl <;> simp⟩) (fun _ _ h => congrArg Subtype.val h)
      have h2 := Finset.card_le_two (a := v) (b := M.src x₀)
      rw [Fintype.card_coe] at hcard
      exact hcard.trans h2
    omega
  have hstep_rot : ∀ d₀ : D, M.src d₀ = v →
      Relation.ReflTransGen Avoid (M.src (M.inv (M.rot.symm d₀))) (M.src (M.inv d₀)) := by
    intro d₀ hd0
    let x₀ := M.inv d₀
    let d₁ := M.rot.symm d₀
    have hd1_src : M.src d₁ = v := by
      have := M.src_rot d₁
      rw [show M.rot d₁ = d₀ from M.rot.apply_symm_apply d₀, hd0] at this
      exact this.symm
    obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow_eq M.facePerm x₀
    have hf_x0 : M.facePerm x₀ = d₁ := by
      change M.rot.symm (M.inv (M.inv d₀)) = d₁
      rw [show M.inv (M.inv d₀) = (M.inv * M.inv) d₀ from rfl, M.inv_inv, Equiv.Perm.one_apply]
    have hm_ne_1 : m ≠ 1 := by
      intro hm1
      rw [hm1, pow_one, hf_x0] at hm_eq
      exact M.no_self_loop d₀ (by rw [show M.inv d₀ = x₀ from rfl, ← hm_eq, hd1_src, hd0])
    by_cases hm2 : m = 2
    · have hf2 : M.facePerm d₁ = x₀ := by
        rw [← hf_x0, ← Equiv.Perm.mul_apply, ← pow_two, ← hm2, hm_eq]
      have heq_src : M.src (M.inv d₁) = M.src x₀ := by
        calc M.src (M.inv d₁) = M.src (M.rot (M.rot.symm (M.inv d₁))) := by rw [M.rot.apply_symm_apply]
          _ = M.src (M.facePerm d₁) := M.src_rot _
          _ = M.src x₀ := by rw [hf2]
      rw [heq_src]
    · have hm3 : 3 ≤ m := by omega
      have hsrc_ne_v : ∀ k : ℕ, 2 ≤ k → k < m → M.src ((M.facePerm ^ k) x₀) ≠ v := by
        intro k hk2 hkm hsrcv
        have hsc : M.facePerm.SameCycle ((M.facePerm ^ k) x₀) d₁ := by
          rw [← hf_x0]
          exact Equiv.Perm.SameCycle.trans (Equiv.Perm.sameCycle_pow_left.mpr Equiv.Perm.SameCycle.rfl)
            (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
        have heq_z : (M.facePerm ^ k) x₀ = d₁ := hsimple _ d₁ hsc (hsrcv.trans hd1_src.symm)
        have hk1 : (M.facePerm ^ (k - 1)) x₀ = x₀ := by
          have : (M.facePerm ^ k) x₀ = M.facePerm ((M.facePerm ^ (k - 1)) x₀) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
          rw [this, ← hf_x0] at heq_z
          exact M.facePerm.injective heq_z
        exact hm_min (k - 1) (by omega) (by omega) hk1
      have hwalk : ∀ k : ℕ, 2 ≤ k → k ≤ m →
          Relation.ReflTransGen Avoid (M.src ((M.facePerm ^ 2) x₀)) (M.src ((M.facePerm ^ k) x₀)) := by
        intro k hk2 hkm
        induction k, hk2 using Nat.le_induction with
        | base => exact Relation.ReflTransGen.refl
        | succ k hk2 ihk =>
          have ih_prev := ihk (Nat.le_of_succ_le hkm)
          let zk := (M.facePerm ^ k) x₀
          have hzk_ne : M.src zk ≠ v := hsrc_ne_v k hk2 (Nat.lt_of_succ_le hkm)
          have hzk1_ne : M.src (M.facePerm zk) ≠ v := by
            have hfzk : M.facePerm zk = (M.facePerm ^ (k + 1)) x₀ := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            rw [hfzk]
            by_cases hkm1 : k + 1 = m
            · rw [hkm1, hm_eq]
              exact fun h => M.no_self_loop d₀ (by rw [hd0, h])
            · exact hsrc_ne_v (k + 1) (by omega) (by omega)
          have hadj : Avoid (M.src zk) (M.src (M.facePerm zk)) := by
            refine ⟨hzk_ne, hzk1_ne, zk, rfl, ?_⟩
            calc M.src (M.inv zk) = M.src (M.rot (M.rot.symm (M.inv zk))) := by rw [M.rot.apply_symm_apply]
              _ = M.src (M.facePerm zk) := M.src_rot _
          have hsucc : M.facePerm zk = (M.facePerm ^ (k + 1)) x₀ := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          dsimp only [zk] at hadj
          rw [hsucc] at hadj
          exact Relation.ReflTransGen.tail ih_prev hadj
      have hfin := hwalk m (by omega) le_rfl
      rw [hm_eq] at hfin
      have hu1_eq : M.src (M.inv d₁) = M.src ((M.facePerm ^ 2) x₀) := by
        calc M.src (M.inv d₁) = M.src (M.rot (M.rot.symm (M.inv d₁))) := by rw [M.rot.apply_symm_apply]
          _ = M.src (M.facePerm d₁) := M.src_rot _
          _ = M.src ((M.facePerm ^ 2) x₀) := by rw [← hf_x0, pow_two, Equiv.Perm.mul_apply]
      rwa [← hu1_eq] at hfin
  let proxy : D → V := fun z => if M.src z = v then M.src (M.inv z) else M.src z
  have hproxy_walk : ∀ a b : D, (compSetoid M.rot M.inv).r a b → Relation.ReflTransGen Avoid (proxy a) (proxy b) := by
    intro a b h
    induction h with
    | rel x y r =>
      rcases r with rfl | rfl
      · by_cases hxv : M.src x = v
        · have hxrv : M.src (M.rot x) = v := (M.src_rot x).trans hxv
          simp only [proxy, hxv, hxrv, ↓reduceIte]
          have h1 := hstep_rot (M.rot x) hxrv
          rw [M.rot.symm_apply_apply] at h1
          exact h1
        · have hxrv : M.src (M.rot x) ≠ v := by rwa [M.src_rot]
          simp only [proxy, hxv, ↓reduceIte, M.src_rot]
          exact Relation.ReflTransGen.refl
      · by_cases hxv : M.src x = v
        · have hixv : M.src (M.inv x) ≠ v := by rw [← hxv]; exact M.no_self_loop x
          simp only [proxy, hxv, hixv, ↓reduceIte]
          exact Relation.ReflTransGen.refl
        · by_cases hixv : M.src (M.inv x) = v
          · have hii : M.inv (M.inv x) = x := by
              calc M.inv (M.inv x) = (M.inv * M.inv) x := rfl
                _ = x := by rw [M.inv_inv, Equiv.Perm.one_apply]
            simp only [proxy, hxv, hixv, ↓reduceIte, hii]
            exact Relation.ReflTransGen.refl
          · simp only [proxy, hxv, hixv, ↓reduceIte]
            exact Relation.ReflTransGen.single ⟨hxv, hixv, x, rfl, rfl⟩
    | refl => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact hav_symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2
  classical
  obtain ⟨du, hdu⟩ := M.src_surj u
  obtain ⟨dw, hdw⟩ := M.src_surj w
  have hsub : Subsingleton (Quotient (compSetoid M.rot M.inv)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [CombMap.isConnected] at hconn; exact hconn.le)
  have hrel : (compSetoid M.rot M.inv).r du dw :=
    Quotient.exact (Subsingleton.elim (Quotient.mk _ du) (Quotient.mk _ dw))
  have hp := hproxy_walk du dw hrel
  simpa [proxy, hdu, hdw, huv, hwv] using hp

end
end TammesContactGraphs.GlobalOpt