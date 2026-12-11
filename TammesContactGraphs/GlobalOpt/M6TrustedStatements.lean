import TammesContactGraphs.GlobalOpt.Completeness

/-!
# M6 Trusted Statement Specification (Frozen from `LeanYuisekinLeftToSolve`)

This module defines the exact M5 common-witness predicate, mandatory M6 helper predicates
(Tracks A1–A4, B1, C1a), the pruned admissibility specification `AdmissibleL17Pruned`, and the
exact `Prop` types for all mandatory M6 theorems and integrated completeness theorems.

It contains **zero** proof terms and **zero** placeholders (`sorry`/`admit`).
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## 1. M5 Common-Witness Predicate (Single Common Active Contact Map `M`) -/

/-- All M5 combinatorial-map, geometric-face, perimeter, face-size, and rattler-assignment
guarantees from `AdmissibleL17`, together with `RotPolarOrdered (activeCorePts p) M`,
asserted simultaneously on **one single active contact combinatorial map `M`**. -/
def M5CommonMapWitness (p : Fin 17 → UnitSphere)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D) : Prop :=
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
    p r ∉ faceClosedSet (activeCorePts p) M d) ∧
  RotPolarOrdered (activeCorePts p) M

/-! ## 2. Mandatory M6 Helper Definitions and Predicates (A1–A4, B1, C1a) -/

/-- Two vertices `u` and `w` are adjacent in combinatorial map `M`. -/
def mapAdjacent {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (u w : V) : Prop :=
  ∃ d : D, M.src d = u ∧ M.src (M.inv d) = w

/-- Number of outgoing darts at vertex `v` whose left face has length `k`.
When faces of `M` are vertex-simple (`∀ x y, M.facePerm.SameCycle x y → M.src x = M.src y → x = y`),
this equals the exact number of distinct `k`-gonal faces incident to `v`. -/
def incidentFaceCountOfLen {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (v : V) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun d : D => M.src d = v ∧ faceLen M d = k).card

/-- **A1(i) Helper**: Every vertex `v` of degree `3` in `M` has at most `1` undirected edge
(i.e., at most `2` directed darts) among its `3` neighbors in `M`. -/
def Deg3NeighborAtMostOneEdge {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  ∀ v : V, M.vertexDeg v = 3 →
    (letI := Classical.decPred (fun d : D =>
      mapAdjacent M v (M.src d) ∧ mapAdjacent M v (M.src (M.inv d)))
     (Finset.univ.filter fun d : D =>
      mapAdjacent M v (M.src d) ∧ mapAdjacent M v (M.src (M.inv d))).card) ≤ 2

/-- **A1(ii) Helper**: Every vertex `v` of degree `3` in `M` is incident to at most `1`
triangular (`3`-gon) face. -/
def Deg3AtMostOneTriangle {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  ∀ v : V, M.vertexDeg v = 3 → incidentFaceCountOfLen M v 3 ≤ 1

/-- Spherical interior corner angle at vertex `M.src d` between consecutive outgoing darts `d`
and `M.rot d` of the embedded combinatorial map `(q, M)`. -/
def mapCornerAngle {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (q : V → UnitSphere) (M : CombMap V D) (d : D) : ℝ :=
  sphericalInteriorAngle (q (M.src d)) (q (M.src (M.inv d))) (q (M.src (M.inv (M.rot d))))

/-- **A2 Helper**: At every vertex `v` of `M`, the sum of the incident spherical face corner
angles equals `2 * Real.pi`. -/
def VertexAngleSumEqTwoPi {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (q : V → UnitSphere) (M : CombMap V D) : Prop :=
  ∀ v : V,
    (∑ d ∈ Finset.univ.filter (fun d : D => M.src d = v), mapCornerAngle q M d) = 2 * Real.pi

/-- **A3 Helper**: No `4`-gonal face (spherical rhombus) of `M` has two adjacent vertices
both of degree `5`. -/
def NoAdjacentDeg5InRhombus {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  ∀ d : D, faceLen M d = 4 → ¬ (M.vertexDeg (M.src d) = 5 ∧ M.vertexDeg (M.src (M.inv d)) = 5)

/-- **A4 General Helper**: No vertex `v` of `M` whose incident faces are all `3`-gons and `4`-gons
can satisfy `(#incident 3-faces) + 2 * (#incident 4-faces) ≤ 5`. -/
def NoTriQuadOnlyVertexOfWeightLeFive {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) : Prop :=
  ∀ v : V,
    (∀ d : D, M.src d = v → faceLen M d = 3 ∨ faceLen M d = 4) →
    incidentFaceCountOfLen M v 3 + 2 * incidentFaceCountOfLen M v 4 ≤ 5 →
    False

/-- **A4 Corollary Patterns Helper**: Explicit exclusion of the four local vertex face-size
multisets `(5; 3,3,3,3,3)`, `(4; 3,3,3,3)`, `(4; 3,3,3,4)`, and `(3; 3,4,4)`. -/
def ForbiddenLocalPatternsA4 {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  (∀ v : V, M.vertexDeg v = 5 → incidentFaceCountOfLen M v 3 = 5 → False) ∧
  (∀ v : V, M.vertexDeg v = 4 → incidentFaceCountOfLen M v 3 = 4 → False) ∧
  (∀ v : V, M.vertexDeg v = 4 →
    incidentFaceCountOfLen M v 3 = 3 → incidentFaceCountOfLen M v 4 = 1 → False) ∧
  (∀ v : V, M.vertexDeg v = 3 →
    incidentFaceCountOfLen M v 3 = 1 → incidentFaceCountOfLen M v 4 = 2 → False)

/-- **B1 Helper**: Exact dichotomy at `2 * Real.pi / 7`:
- Upper regime (`2 * Real.pi / 7 ≤ tammes17`): every face of `M` has length `≤ 6`.
- Narrow lower regime (`tammes17 < 2 * Real.pi / 7`): `Real.cos (2 * Real.pi / 7) < uOpt17 ≤ uD`
  (retaining M5 Fallback 1 `m ≤ 7`). -/
def IntervalSplitTwoPiDivSeven {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) : Prop :=
  (2 * Real.pi / 7 ≤ tammes17 → ∀ d : D, faceLen M d ≤ 6) ∧
  (tammes17 < 2 * Real.pi / 7 → Real.cos (2 * Real.pi / 7) < uOpt17 ∧ uOpt17 ≤ Danzer17.uD)

/-- Number of vertices of `M` having exact combinatorial degree `k`. -/
def vertexCountOfDeg {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : V => M.vertexDeg v = k).card

/-- Number of distinct faces (`M.facePerm` cycles) of `M` having exact length `k`. -/
def faceCountOfLen {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) (k : ℕ) : ℕ :=
  letI := Classical.decRel (Equiv.Perm.SameCycle.setoid M.facePerm).r
  letI := Classical.decEq (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm))
  letI : Fintype (Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)) :=
    Quotient.fintype (Equiv.Perm.SameCycle.setoid M.facePerm)
  (Finset.univ.filter fun c : Quotient (Equiv.Perm.SameCycle.setoid M.facePerm) =>
    Quotient.lift (faceLen M) (fun _ _ h => faceLen_eq_of_sameCycle M h) c = k).card

/-- **C1a Helper (Consistency Check / Invariant Audit over `ℤ`)**:
Exact `ℤ` base relations and derived Euler–degree–face identities for any Euler-2 map `M`
with vertex degrees in `[3, 5]` and face lengths in `[3, 7]`. -/
def EulerDegreeFaceIdentitiesInt {V D : Type} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (M : CombMap V D) : Prop :=
  let n : ℤ := (Fintype.card V : ℤ)
  let E : ℤ := (M.edgeCount : ℤ)
  let F : ℤ := (M.faceCount : ℤ)
  let n3 : ℤ := (vertexCountOfDeg M 3 : ℤ)
  let n4 : ℤ := (vertexCountOfDeg M 4 : ℤ)
  let n5 : ℤ := (vertexCountOfDeg M 5 : ℤ)
  let f3 : ℤ := (faceCountOfLen M 3 : ℤ)
  let f4 : ℤ := (faceCountOfLen M 4 : ℤ)
  let f5 : ℤ := (faceCountOfLen M 5 : ℤ)
  let f6 : ℤ := (faceCountOfLen M 6 : ℤ)
  let f7 : ℤ := (faceCountOfLen M 7 : ℤ)
  n = n3 + n4 + n5 ∧
  2 * E = 3 * n3 + 4 * n4 + 5 * n5 ∧
  2 * E = 3 * f3 + 4 * f4 + 5 * f5 + 6 * f6 + 7 * f7 ∧
  F = f3 + f4 + f5 + f6 + f7 ∧
  n - E + F = 2 ∧
  2 * F = 4 + 2 * n - n3 + n5 ∧
  2 * f6 + 3 * f7 + f5 - f3 = n3 - n5 - 8 ∧
  3 * f3 + 2 * f4 + f5 - f7 = 12 + 2 * n4 + 4 * n5

/-! ## 3. Complete Definition of `AdmissibleL17Pruned` -/

/-- **Integrated M6 Pruned Admissibility Specification (`L_17^M6`)**:
Extends `AdmissibleL17` on **one single configuration `p`** and **one single common active
contact combinatorial map `M`** with all mandatory M6 conditions (A1–A4, B1, C1a), while
preserving M5 Fallbacks 1–3 for any unproved optional condition. -/
def AdmissibleL17Pruned (p : Fin 17 → UnitSphere) : Prop :=
  IsOptimal17 p ∧
  (9 ≤ (activeVertices p uOpt17).card ∧ (activeVertices p uOpt17).card ≤ 17) ∧
  (rattlerVertices p uOpt17).card ≤ 8 ∧
  (activeVertices p uOpt17).card + (rattlerVertices p uOpt17).card = 17 ∧
  (∀ i ∈ activeVertices p uOpt17, ¬ IsShiftable p uOpt17 i) ∧
  (∀ i ∈ activeVertices p uOpt17, 3 ≤ contactDeg p uOpt17 i ∧ contactDeg p uOpt17 i ≤ 5) ∧
  ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
    (M : CombMap (Fin (activeVertices p uOpt17).card) D),
    M5CommonMapWitness p M ∧
    Deg3NeighborAtMostOneEdge M ∧
    Deg3AtMostOneTriangle M ∧
    VertexAngleSumEqTwoPi (activeCorePts p) M ∧
    NoAdjacentDeg5InRhombus M ∧
    NoTriQuadOnlyVertexOfWeightLeFive M ∧
    ForbiddenLocalPatternsA4 M ∧
    IntervalSplitTwoPiDivSeven M ∧
    EulerDegreeFaceIdentitiesInt M

/-! ## 4. Locked Theorem Types for Mandatory Tracks A1–A4, B1, C1a -/

/-- A2 companion existence: ONE single active contact map `M` satisfies `M5CommonMapWitness p M`
(including `RotPolarOrdered (activeCorePts p) M`) without altering existing M5 signatures. -/
def Trusted_exists_activeMap_with_rotPolarOrdered : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D)
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M

/-- A1(i): Neighbor-edge bound at every degree-3 active vertex of `M`. -/
def Trusted_admissible_deg3_neighbor_at_most_one_edge : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      Deg3NeighborAtMostOneEdge M

/-- A1(ii): Incident-triangle bound (`≤ 1` incident `3`-face) at every degree-3 active vertex,
derived from A1(i). -/
def Trusted_admissible_deg3_at_most_one_triangle : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      Deg3AtMostOneTriangle M

/-- A2: Exact vertex angle sum `= 2 * Real.pi` around every active vertex of `M`. -/
def Trusted_activeMap_vertex_angle_sum_eq_two_pi : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      VertexAngleSumEqTwoPi (activeCorePts p) M

/-- A3(a): General 4×4 spherical rhombus Gram determinant identity over `ℝ`. -/
def Trusted_spherical_rhombus_gram_eq : Prop :=
  ∀ (a b c e : UnitSphere) (u : ℝ),
    inner ℝ a.1 b.1 = u →
    inner ℝ b.1 c.1 = u →
    inner ℝ c.1 e.1 = u →
    inner ℝ e.1 a.1 = u →
    inner ℝ a.1 c.1 < 1 →
    inner ℝ b.1 e.1 < 1 →
    (1 + inner ℝ a.1 c.1) * (1 + inner ℝ b.1 e.1) = 4 * u ^ 2

/-- A3(b): Universal spherical rhombus interior-angle upper bound `θ ≤ 2 * arccos (u / (1 + u))`. -/
def Trusted_rhombus_corner_angle_le_two_alpha : Prop :=
  ∀ (a b c e : UnitSphere) (u : ℝ),
    (3 / 5 : ℝ) < u → u ≤ 629 / 1000 →
    StrictlyConvexSphPoly ![a, b, c, e] →
    inner ℝ a.1 b.1 = u →
    inner ℝ b.1 c.1 = u →
    inner ℝ c.1 e.1 = u →
    inner ℝ e.1 a.1 = u →
    inner ℝ a.1 c.1 ≤ u →
    inner ℝ b.1 e.1 ≤ u →
    sphericalInteriorAngle a b e ≤ 2 * Real.arccos (u / (1 + u))

/-- A3(c): Pure double-angle lower bound `cos (2π - 4α(u)) > -1 / 9` for `u ∈ (3/5, 629/1000]`. -/
def Trusted_cos_two_pi_sub_four_alpha_gt_neg_one_ninth : Prop :=
  ∀ u : ℝ, (3 / 5 : ℝ) < u → u ≤ 629 / 1000 →
    (-1 / 9 : ℝ) < Real.cos (2 * Real.pi - 4 * Real.arccos (u / (1 + u)))

/-- A3(d): No two adjacent vertices on a `4`-face (spherical rhombus) of `M` both have degree `5`. -/
def Trusted_no_adjacent_deg5_in_rhombus : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      NoAdjacentDeg5InRhombus M

/-- A4(a): Prioritized general weight bound `(#3-faces) + 2 * (#4-faces) ≤ 5 → False`
for any active vertex whose incident faces are all `3`- and `4`-gons. -/
def Trusted_no_tri_quad_only_vertex_of_weight_le_five : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      NoTriQuadOnlyVertexOfWeightLeFive M

/-- A4(b): Explicit exclusion of `(5; 3,3,3,3,3)`, `(4; 3,3,3,3)`, `(4; 3,3,3,4)`, and `(3; 3,4,4)`. -/
def Trusted_forbidden_local_patterns_A4 : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      ForbiddenLocalPatternsA4 M

/-- B1: Exact interval dichotomy at `2 * Real.pi / 7` on the common active contact map `M`. -/
def Trusted_tammes17_interval_split_two_pi_div_seven : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      IntervalSplitTwoPiDivSeven M

/-- C1a: Corrected exact `ℤ` Euler–degree–face identities on `M` (consistency check / audit). -/
def Trusted_activeMap_euler_degree_face_identities : Prop :=
  ∀ {p : Fin 17 → UnitSphere}, IsMinEdgeOptimal17 p →
    ∀ {D : Type} [Fintype D] [DecidableEq D]
      (M : CombMap (Fin (activeVertices p uOpt17).card) D),
      M5CommonMapWitness p M →
      EulerDegreeFaceIdentitiesInt M

/-! ## 5. Locked Theorem Types for the Three Integrated Completeness Theorems -/

/-- Integrated Completeness 1: Every minimum-edge optimal 17-point spherical code satisfies
`AdmissibleL17Pruned`. -/
def Trusted_admissibleL17Pruned_of_minEdgeOptimal17 : Prop :=
  ∀ p : Fin 17 → UnitSphere, IsMinEdgeOptimal17 p → AdmissibleL17Pruned p

/-- Integrated Completeness 2: `AdmissibleL17Pruned` strictly refines M5's `AdmissibleL17`. -/
def Trusted_admissibleL17Pruned_implies_admissibleL17 : Prop :=
  ∀ p : Fin 17 → UnitSphere, AdmissibleL17Pruned p → AdmissibleL17 p

/-- Integrated Completeness 3: Existence of a minimum-edge globally optimal 17-point spherical
code satisfying `AdmissibleL17Pruned` on one common active contact map `M`. -/
def Trusted_tammes17_m6_integrated_completeness : Prop :=
  ∃ p : Fin 17 → UnitSphere, IsMinEdgeOptimal17 p ∧ AdmissibleL17Pruned p

end

end TammesContactGraphs.GlobalOpt
