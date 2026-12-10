import TammesContactGraphs.GlobalOpt.RattlerFaces

/-!
# M5 Integrated Completeness Theorem (`L_17` Specification and Fallbacks)

Integrates all completed M5 units (`Attainment`, `ContactGeom`, `Normalization`,
`CombinatorialMap`, `ConvexHullTriangulation`, `SphericalFaces`, `ActiveMapConnectivity`,
`SphericalPerimeter`, and `RattlerFaces`) into:

1. **Checkpoint C-1 (Universal `∀` Baseline)**:
   `tammes17_m5_universal_baseline` — packages the verified lower/upper bounds on `tammes17` and
   `uOpt17` together with the universal (`∀`) degree bound `contactDeg ≤ 5` for every separated
   spherical code (`0 < u < 1`) and every 17-point `t`-separated configuration with
   `t ≥ arccos Danzer17.uD`.
2. **Checkpoint C-2 (Integrated Admissibility Specification `AdmissibleL17`)**:
   `activeMap_vertexDeg_eq_contactDeg`, `AdmissibleL17`, and `admissibleL17_of_minEdgeOptimal17`,
   instantiating all active-core, combinatorial-map, geometric-face, perimeter, face-size, and
   rattler-placement guarantees on **one single common active contact map `M`**.
3. **Checkpoint C-3 (Explicit Fallbacks 1–3 Documentation)**:
   This formal specification `AdmissibleL17` intentionally adopts the conservative M5 fallback
   design so that zero unproved pruning assumptions enter `L_17`:
   * **Fallback 1 (Heptagon Retention)**: For all active core sizes `n ∈ [9, 17]`, faces of length
     `7` (heptagons) are retained (`3 ≤ faceLen M d ≤ 7`). No heptagon-elimination claim is made.
   * **Fallback 2 (Conservative Rattler Bound)**: Only the proved global rattler count bound
     `k = |rattlerVertices| ≤ 8` and the proved exclusion of rattlers from all `3`-, `4`-, and
     `5`-gons (`rattler_not_mem_small_face`, `rattler_mem_unique_six_or_seven_face`) are required.
     No unproved per-hexagon capacity bound (`≤ 1` rattler per hexagon) is assumed.
   * **Fallback 3 (Zero Local Pattern Eliminations)**: Zero unproved local combinatorial pattern
     eliminations are applied to `L_17`.
4. **Checkpoint C-4 (M5 Integrated Completeness Theorem)**:
   `tammes17_m5_integrated_completeness : ∃ X_opt : Fin 17 → UnitSphere, IsMinEdgeOptimal17 X_opt ∧ AdmissibleL17 X_opt`.

Note: This completes the M5 mathematical necessity framework (`∃ X_opt ∈ L_17`) only. It does NOT
claim global optimality of Danzer's 17-point configuration (`tammes17 = arccos uD`), nor does it
execute M2 graph enumeration or M5 Task 4 numerical counterexample screening.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## Checkpoint C-1: Universal (`∀`) Baseline -/

/-- **M5 Universal Baseline Theorem**: Consolidates the universal (`∀`) angle/cosine bounds for
Tammes `N = 17` together with the universal contact-degree bound `≤ 5` for arbitrary separated
spherical codes (without normalization or convex-face assumptions, and without placing `m ≤ 7` in
the `∀` class). -/
theorem tammes17_m5_universal_baseline :
    Real.arccos Danzer17.uD ≤ tammes17 ∧
    tammes17 < Real.arccos (3 / 5) ∧
    Real.pi / 4 < tammes17 ∧
    tammes17 < Real.pi / 3 ∧
    ((3 / 5 : ℝ) < uOpt17 ∧ uOpt17 ≤ Danzer17.uD ∧
      (157 / 250 : ℝ) ≤ Danzer17.uD ∧ Danzer17.uD ≤ 629 / 1000) ∧
    (∀ {n : ℕ} (p : Fin n → UnitSphere) {u : ℝ},
      0 < u → u < 1 → IsSphericalCode p u → ∀ i : Fin n, contactDeg p u i ≤ 5) ∧
    (∀ (p : Fin 17 → UnitSphere) (t : ℝ),
      Real.arccos Danzer17.uD ≤ t → IsSeparated p t →
      ∀ i : Fin 17, contactDeg p (Real.cos t) i ≤ 5) := by
  refine ⟨arccos_uD_le_tammes17, tammes17_lt_arccos_three_fifths, pi_div_four_lt_tammes17,
    tammes17_lt_pi_div_three, uOpt17_bounds,
    @universal_contact_deg_le_five, ?_⟩
  intro p t ht_ge hsep
  have ht_lt_pi2 : t < Real.pi / 2 :=
    isSeparated_lt_pi_div_two_of_seven_le (by decide : 7 ≤ 17) hsep
  have huD_lt1 : Danzer17.uD < 1 := by linarith [uOpt17_bounds.2.2.2]
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.arccos_pos.mpr huD_lt1) ht_ge
  have ht_le_pi : t ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt_pi2⟩
  have hcos_lt1 : Real.cos t < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht_pos.le, ht_le_pi⟩ ht_pos
    simpa using h
  have hcode : IsSphericalCode p (Real.cos t) :=
    (isSeparated_iff_isSphericalCode p ht_pos.le ht_le_pi).mp hsep
  exact universal_contact_deg_le_five p hcos_pos hcos_lt1 hcode

/-! ## Checkpoint C-2: Vertex-Degree Identification and Admissibility Predicate `AdmissibleL17` -/

/-- In any simple active contact combinatorial map `M` whose edge adjacency agrees with
`contactNeighbors p uOpt17`, the combinatorial map degree `M.vertexDeg i` equals the geometric
contact degree `contactDeg p uOpt17 (activeCoreEquiv p i).1`. -/
lemma activeMap_vertexDeg_eq_contactDeg {p : Fin 17 → UnitSphere}
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hedge : ∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1)
    (i : Fin (activeVertices p uOpt17).card) :
    M.vertexDeg i = contactDeg p uOpt17 (activeCoreEquiv p i).1 := by
  classical
  let a : Fin 17 := (activeCoreEquiv p i).1
  let S : Finset D := Finset.univ.filter fun d => M.src d = i
  let T : Finset (Fin 17) := contactNeighbors p uOpt17 a
  change S.card = T.card
  refine Finset.card_bij (fun d _ => (activeCoreEquiv p (M.src (M.inv d))).1) ?_ ?_ ?_
  · intro d hd
    have hsrc : M.src d = i := (Finset.mem_filter.mp hd).2
    exact (hedge i (M.src (M.inv d))).mp ⟨d, hsrc, rfl⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have hsrc₁ : M.src d₁ = i := (Finset.mem_filter.mp hd₁).2
    have hsrc₂ : M.src d₂ = i := (Finset.mem_filter.mp hd₂).2
    have hinv_eq : M.src (M.inv d₁) = M.src (M.inv d₂) :=
      (activeCoreEquiv p).injective (Subtype.ext heq)
    exact M.no_multi_edge d₁ d₂ (hsrc₁.trans hsrc₂.symm) hinv_eq
  · intro b hb
    have ha_mem : a ∈ contactNeighbors p uOpt17 b := contactNeighbors_symm.mp hb
    have hb_act : b ∈ activeVertices p uOpt17 := by
      rw [mem_activeVertices_iff]
      exact Finset.card_pos.mpr ⟨a, ha_mem⟩
    let j : Fin (activeVertices p uOpt17).card := (activeCoreEquiv p).symm ⟨b, hb_act⟩
    have hj_val : (activeCoreEquiv p j).1 = b := by
      simp [j]
    obtain ⟨d, hd_src, hd_inv⟩ := (hedge i j).mpr (hj_val.symm ▸ hb)
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd_src⟩, by rw [hd_inv, hj_val]⟩

/-- **Integrated M5 Admissibility Specification (`L_17`)**:
Captures all proved necessary conditions on a minimum-edge optimal 17-point spherical code `p`,
including configuration-level active/rattler counts and unshiftability, one common 3-connected
Euler-2 strictly convex spherical active contact map `M` with vertex degrees in `[3, 5]`, face
perimeters `< 2π`, and face lengths in `[3, 7]`, and rattler assignment into unique open `6`- or
`7`-gonal faces (with `0` rattlers in `3`-, `4`-, and `5`-gons), under conservative Fallbacks 1–3. -/
def AdmissibleL17 (p : Fin 17 → UnitSphere) : Prop :=
  -- 1. Configuration-level guarantees
  IsOptimal17 p ∧
  (9 ≤ (activeVertices p uOpt17).card ∧ (activeVertices p uOpt17).card ≤ 17) ∧
  (rattlerVertices p uOpt17).card ≤ 8 ∧
  (activeVertices p uOpt17).card + (rattlerVertices p uOpt17).card = 17 ∧
  (∀ i ∈ activeVertices p uOpt17, ¬ IsShiftable p uOpt17 i) ∧
  (∀ i ∈ activeVertices p uOpt17, 3 ≤ contactDeg p uOpt17 i ∧ contactDeg p uOpt17 i ≤ 5) ∧
  -- 2. Single common active contact combinatorial map & 3. Rattler guarantees
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (M : CombMap (Fin (activeVertices p uOpt17).card) D),
    (∀ i j : Fin (activeVertices p uOpt17).card,
      (∃ d : D, M.src d = i ∧ M.src (M.inv d) = j) ↔
        (activeCoreEquiv p j).1 ∈ contactNeighbors p uOpt17 (activeCoreEquiv p i).1) ∧
    (∀ i : Fin (activeVertices p uOpt17).card,
      M.vertexDeg i = contactDeg p uOpt17 (activeCoreEquiv p i).1 ∧
      3 ≤ M.vertexDeg i ∧ M.vertexDeg i ≤ 5) ∧
    M.isConnected ∧
    M.isTwoConnected ∧
    M.isThreeConnected ∧
    M.eulerChar = 2 ∧
    (∀ x y : D, M.facePerm.SameCycle x y → M.src x = M.src y → x = y) ∧
    (∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d)) ∧
    (⋃ d : D, faceClosedSet (activeCorePts p) M d) = Set.univ ∧
    (∀ d₁ d₂ : D, ¬ M.facePerm.SameCycle d₁ d₂ →
      Disjoint (faceOpenSet (activeCorePts p) M d₁) (faceOpenSet (activeCorePts p) M d₂)) ∧
    (∀ d : D,
      (∑ i : Fin (faceLen M d),
        geoDist (faceCyclePoly (activeCorePts p) M d i)
          (faceCyclePoly (activeCorePts p) M d (cycNext i))) < 2 * Real.pi) ∧
    (∀ d : D, 3 ≤ faceLen M d ∧ faceLen M d ≤ 7) ∧
    (∀ r ∈ rattlerVertices p uOpt17,
      ∃ d : D,
        p r ∈ faceOpenSet (activeCorePts p) M d ∧
        (faceLen M d = 6 ∨ faceLen M d = 7) ∧
        ∀ d' : D, p r ∈ faceOpenSet (activeCorePts p) M d' → M.facePerm.SameCycle d d') ∧
    (∀ r ∈ rattlerVertices p uOpt17, ∀ d : D, faceLen M d ≤ 5 →
      p r ∉ faceClosedSet (activeCorePts p) M d)

/-- Every minimum-edge optimal 17-point spherical code satisfies `AdmissibleL17`. -/
theorem admissibleL17_of_minEdgeOptimal17 {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p) :
    AdmissibleL17 p := by
  have hdeg_active :
      ∀ i ∈ activeVertices p uOpt17, 3 ≤ contactDeg p uOpt17 i ∧ contactDeg p uOpt17 i ≤ 5 := by
    intro i hi
    have hu0 : 0 < uOpt17 := by linarith [uOpt17_bounds.1]
    have hu1 : uOpt17 < 1 := by linarith [uOpt17_bounds.2.1, uOpt17_bounds.2.2.2]
    have hcode : IsSphericalCode p uOpt17 := (isOptimal17_iff_isSphericalCode p).mp hp.1
    exact unshiftable_deg_ge_three hu0 hu1 hcode (mem_activeVertices_iff.mp hi)
      (minEdge_optimal17_unshiftable hp i hi)
  obtain ⟨D, hfin, hdec, M, hedge, hconn, h2conn, h3conn, heuler, hconv, hcover, hdisj,
    hperim, hsizes⟩ := exists_activeMap_face_size_bounds hp
  refine ⟨hp.1, minEdge_optimal17_active_card_ge_nine hp, minEdge_optimal17_rattlers_le_eight hp,
    active_card_add_rattlers_card p uOpt17, minEdge_optimal17_unshiftable hp, hdeg_active,
    D, hfin, hdec, M, hedge, ?_, hconn, h2conn, h3conn, heuler,
    vertex_simple_faces_of_strictlyConvex hconv, hconv, hcover, hdisj, hperim, hsizes,
    fun r hr => rattler_mem_unique_six_or_seven_face hp M hedge hconv hcover hdisj hr,
    fun r hr d hle5 => rattler_not_mem_small_face hp M hedge hconv hr d hle5⟩
  intro i
  have hveq := activeMap_vertexDeg_eq_contactDeg M hedge i
  have hcb := hdeg_active (activeCoreEquiv p i).1 (activeCoreEquiv p i).2
  exact ⟨hveq, hveq ▸ hcb.1, hveq ▸ hcb.2⟩

/-! ## Checkpoint C-4: M5 Integrated Completeness Theorem -/

/-- **M5 Integrated Completeness Theorem**: There exists a minimum-edge globally optimal 17-point
spherical code `X_opt : Fin 17 → UnitSphere` satisfying the complete `AdmissibleL17` specification
on a single common active contact combinatorial map `M`. -/
theorem tammes17_m5_integrated_completeness :
    ∃ X_opt : Fin 17 → UnitSphere, IsMinEdgeOptimal17 X_opt ∧ AdmissibleL17 X_opt := by
  obtain ⟨X_opt, hX⟩ := exists_minEdge_optimal17
  exact ⟨X_opt, hX, admissibleL17_of_minEdgeOptimal17 hX⟩

end

end TammesContactGraphs.GlobalOpt
