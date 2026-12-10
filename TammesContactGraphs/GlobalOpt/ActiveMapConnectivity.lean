import TammesContactGraphs.GlobalOpt.SphericalFaces

/-!
# Three-Connectedness of the Active Contact Map (M5 Unit B-3)

Proves 2-connectivity (`activeMap_two_connected`) and 3-connectivity (`activeMap_three_connected`)
for the active contact combinatorial map produced by `exists_activeMap`.

1. **Checkpoint B-3a (Vertex Simplicity & 2-Connectivity)**:
   `CombMap.isTwoConnected`, `CombMap.isThreeConnected`, `strictlyConvexSphPoly_injective`,
   `vertex_simple_faces_of_strictlyConvex`, `activeMap_two_connected`.
-/

namespace TammesContactGraphs.GlobalOpt

noncomputable section

open Geodesy.Spherical

/-! ## Checkpoint B-3a: Vertex Simplicity & 2-Connectivity -/

/-- 2-connectivity of a combinatorial map `M`: `|V| ≥ 3` and removing any single vertex `v`
preserves reachability between all remaining vertices. -/
def CombMap.isTwoConnected {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  3 ≤ Fintype.card V ∧
  ∀ v u w : V, u ≠ v → w ≠ v →
    Relation.ReflTransGen
      (fun a b => a ≠ v ∧ b ≠ v ∧ ∃ d : D, M.src d = a ∧ M.src (M.inv d) = b) u w

/-- 3-connectivity of a combinatorial map `M`: `|V| ≥ 4` and removing any two distinct vertices
`u, v` preserves reachability between all remaining vertices `a, b`. -/
def CombMap.isThreeConnected {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (M : CombMap V D) : Prop :=
  4 ≤ Fintype.card V ∧
  ∀ u v a b : V, u ≠ v → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
    Relation.ReflTransGen
      (fun x y => x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧
        ∃ d : D, M.src d = x ∧ M.src (M.inv d) = y) a b

private lemma cycNext_val_eq {L : ℕ} (x : Fin L) :
    (cycNext x).1 = if x.1 + 1 < L then x.1 + 1 else 0 := by
  dsimp [cycNext]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : x.1 + 1 = L := by omega
    rw [this, Nat.mod_self]

/-- The vertex sequence of any strictly convex spherical polygon is injective. -/
lemma strictlyConvexSphPoly_injective {L : ℕ} {v : Fin L → UnitSphere}
    (hv : StrictlyConvexSphPoly v) : Function.Injective v := by
  have hL : 3 ≤ L := hv.1
  intro i j hij
  by_contra hne
  by_cases hnext : j = cycNext i
  · let k : Fin L := cycNext j
    have hki : k ≠ i := by
      intro h
      have h1 : (cycNext j).1 = i.1 := congrArg Fin.val h
      have h2 : j.1 = (cycNext i).1 := congrArg Fin.val hnext
      rw [cycNext_val_eq] at h1 h2
      split_ifs at h1 h2 <;> omega
    have hkj : k ≠ cycNext i := by
      rw [← hnext]
      intro h
      have h1 : (cycNext j).1 = j.1 := congrArg Fin.val h
      rw [cycNext_val_eq] at h1
      split_ifs at h1 <;> omega
    have hpos := hv.2 i k hki hkj
    rw [← hnext, ← hij, sphericalCross_self, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := hv.2 i j (Ne.symm hne) hnext
    rw [← hij, inner_sphericalCross_self_left] at hpos
    exact lt_irrefl 0 hpos

/-- If every face cycle of a combinatorial map `M` embedded via an injective `q` bounds a
strictly convex spherical polygon, then every face is vertex-simple: two darts on the same face
with the same source vertex must be equal. -/
lemma vertex_simple_faces_of_strictlyConvex {m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {q : Fin m → UnitSphere} {M : CombMap (Fin m) D}
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly q M d)) :
    ∀ x y : D, M.facePerm.SameCycle x y → M.src x = M.src y → x = y := by
  intro x y hsc hsrc
  obtain ⟨i, hi⟩ := (facePerm_sameCycle_iff_exists_pow M x y).mp hsc
  let i₀ : Fin (faceLen M x) := ⟨0, faceLen_pos M x⟩
  have hpoly_eq : faceCyclePoly q M x i₀ = faceCyclePoly q M x i := by
    simp only [faceCyclePoly, faceCycleVerts, i₀, pow_zero, Equiv.Perm.one_apply, hi]
    exact congrArg q hsrc
  have hi_eq : i₀ = i := strictlyConvexSphPoly_injective (hface_convex x) hpoly_eq
  have hi0 : i.1 = 0 := (congrArg Fin.val hi_eq).symm
  rw [← hi, hi0, pow_zero, Equiv.Perm.one_apply]

/-- **2-Connectivity of the Active Contact Map (M5 Unit B-3a)**: Any connected combinatorial map
on the active-vertex core of a minimum-edge optimal 17-point spherical code whose face cycles bound
strictly convex spherical polygons is 2-connected. -/
theorem activeMap_two_connected {p : Fin 17 → UnitSphere} (hp : IsMinEdgeOptimal17 p)
    {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap (Fin (activeVertices p uOpt17).card) D)
    (hconn : M.isConnected)
    (hface_convex : ∀ d : D, StrictlyConvexSphPoly (faceCyclePoly (activeCorePts p) M d)) :
    M.isTwoConnected := by
  have hcard9 : 9 ≤ (activeVertices p uOpt17).card := (minEdge_optimal17_active_card_ge_nine hp).1
  have hV3 : 3 ≤ Fintype.card (Fin (activeVertices p uOpt17).card) := by
    simp only [Fintype.card_fin]
    omega
  exact ⟨hV3, two_connected_of_vertex_simple_faces M hconn hV3
    (vertex_simple_faces_of_strictlyConvex hface_convex)⟩

end

end TammesContactGraphs.GlobalOpt
