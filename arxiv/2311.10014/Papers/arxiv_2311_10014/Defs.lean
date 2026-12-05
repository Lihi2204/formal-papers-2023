/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, Elad Tzalik, "On the Number
   of Shortest Paths in Graphs", arXiv:2311.10014, https://arxiv.org/abs/2311.10014. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Metric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

/-!
# Shared Definitions for Shortest-Path Counting

This module defines the paper-level quantities for `arXiv:2311.10014` (*On the Number of Shortest
Paths in Graphs* by Itai Benjamini and Elad Tzalik) directly on the canonical multigraph
distance and geodesic carriers from `PaperLib.Combinatorics.Graph.Metric` and
`PaperLib.Combinatorics.Graph.Degree`.

## Main declarations

* `Papers.arxiv_2311_10014.shortestPathSet`, `shortestPathCount`: the set and cardinality
  `n_G(x, y)` of geodesic edge-labelled walks between `x` and `y`.
* `Papers.arxiv_2311_10014.walkVertex`, `walkEdge`, `walkTake`, `walkDrop`: indexing of
  vertices and edges along a multigraph walk and prefix/suffix walk decomposition.
* `Papers.arxiv_2311_10014.towardEdgeSet`, `towardDegree`: the sets `N_x(v)` and counts
  `deg_x(v)` of incident edges moving strictly closer to `x`.
* `Papers.arxiv_2311_10014.floorCeilProd`, `theorem1Bound`, `abstractBound`: the balanced
  floor-ceiling product `⌊Δ/2⌋ ⌈Δ/2⌉` and the main upper-bound functions.

## Source correspondence

Source file: `main.tex`:

* Section 0 (`main.tex:81-92`): `shortestPathSet`, `shortestPathCount`, `floorCeilProd`,
  `theorem1Bound`, `abstractBound`, `theorem1Bound_le_abstractBound`.
* Section 1 (`main.tex:104-106`, `131-146`): `walkVertex`, `walkEdge`, `walkTake`, `walkDrop`,
  `towardEdgeSet`, `towardDegree`, `towardEdgeSet_disjoint`,
  `towardDegree_add_towardDegree_le`, `mul_le_floorCeilProd`.
-/

public section

namespace Papers.arxiv_2311_10014

open Graph Set

universe u v u' v'

section ShortestPaths

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'} {x y : α}

/-- The set of geodesic (shortest) edge-labelled walks from `x` to `y` in `G`. -/
def shortestPathSet (G : Graph α β) (x y : α) : Set (G.Walk x y) :=
  {p : G.Walk x y | p.IsGeodesic}

/-- Definitional unfolding of `shortestPathSet`. -/
theorem shortestPathSet_def (G : Graph α β) (x y : α) :
    shortestPathSet G x y = {p : G.Walk x y | p.IsGeodesic} := (rfl)

/-- Membership in `shortestPathSet G x y` is geodesicity. -/
@[simp]
theorem mem_shortestPathSet_iff {G : Graph α β} {x y : α} {p : G.Walk x y} :
    p ∈ shortestPathSet G x y ↔ p.IsGeodesic := Iff.rfl

/-- Under a uniform finite degree bound, there are finitely many shortest walks from `x` to `y`. -/
theorem finite_shortestPathSet (G : Graph α β) (Δ : ℕ)
    (hdeg : ∀ v ∈ V(G), G.eDegree v ≤ (Δ : ℕ∞)) (x y : α) :
    (shortestPathSet G x y).Finite :=
  Graph.Walk.finite_isGeodesic_of_eDegree_le G Δ hdeg x y

/-- The number `n_G(x, y)` of shortest edge-labelled walks from `x` to `y` in `G`. -/
noncomputable def shortestPathCount (G : Graph α β) (x y : α) : ℕ :=
  (shortestPathSet G x y).ncard

/-- Definitional unfolding of `shortestPathCount`. -/
theorem shortestPathCount_def (G : Graph α β) (x y : α) :
    shortestPathCount G x y = (shortestPathSet G x y).ncard := (rfl)

/-- On a locally finite reachable pair, `n_G(x, y) > 0`. -/
theorem shortestPathCount_pos_of_reachable (hr : G.Reachable x y)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) :
    0 < shortestPathCount G x y := by
  rw [shortestPathCount_def, shortestPathSet_def,
    Set.ncard_pos (Graph.Walk.finite_isGeodesic G hfin x y)]
  obtain ⟨p, hp⟩ := hr.exists_isGeodesic
  exact ⟨p, hp⟩

/-- Shortest-path counts are symmetric in the endpoints: `n_G(x, y) = n_G(y, x)`. -/
theorem shortestPathCount_comm (G : Graph α β) (x y : α) :
    shortestPathCount G x y = shortestPathCount G y x := by
  rw [shortestPathCount_def, shortestPathCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.reverse, Graph.Walk.isGeodesic_reverse.mpr hp⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p.reverse, Graph.Walk.isGeodesic_reverse.mpr hp⟩
      left_inv := fun ⟨p, _⟩ ↦ by simp
      right_inv := fun ⟨p, _⟩ ↦ by simp }

private theorem edges_mapWalk_copy (Φ : G.Iso H) {a b a' b' : V(G)} (p : G.Walk a b)
    (ha : (a : α) = a') (hb : (b : α) = b') :
    (Φ.mapWalk (p.copy ha hb)).edges = (Φ.mapWalk p).edges := by
  have ha' : a = a' := Subtype.ext ha
  have hb' : b = b' := Subtype.ext hb
  subst ha' hb'
  rw [Graph.Walk.copy_rfl_rfl]

/-- Multigraph isomorphisms preserve shortest-path counts. -/
theorem shortestPathCount_iso (Φ : G.Iso H) (x y : V(G)) :
    shortestPathCount H (Φ.vertexEquiv x) (Φ.vertexEquiv y) = shortestPathCount G x.1 y.1 := by
  rw [shortestPathCount_def, shortestPathCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  symm
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨Φ.mapWalk p, (Graph.Walk.isGeodesic_iff _).mpr ⟨(Φ.vertexEquiv x).2, by
          rw [Φ.length_mapWalk, Φ.dist_eq, hp.length_eq_dist]⟩⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨(Φ.symm.mapWalk p).copy
            (congrArg Subtype.val (Φ.symm_vertexEquiv_apply_vertexEquiv x))
            (congrArg Subtype.val (Φ.symm_vertexEquiv_apply_vertexEquiv y)),
          (Graph.Walk.isGeodesic_copy _ _ _).mpr ((Graph.Walk.isGeodesic_iff _).mpr
            ⟨(Φ.symm.vertexEquiv (Φ.vertexEquiv x)).2, by
              rw [Φ.symm.length_mapWalk, Φ.symm.dist_eq, hp.length_eq_dist]⟩)⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (Φ.mapWalk_symm_mapWalk p)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (Graph.Walk.ext_edges (by
        rw [edges_mapWalk_copy]
        have h := congrArg Graph.Walk.edges (Φ.mapWalk_mapWalk_symm p)
        rw [Graph.Walk.edges_copy] at h
        exact h)) }

/-- For a simple graph `S`, `shortestPathCount (Graph.ofSimpleGraph S) x y` equals the number of
shortest `S`-walks between `x` and `y`. -/
theorem shortestPathCount_ofSimpleGraph (S : SimpleGraph α) (x y : α) :
    shortestPathCount (Graph.ofSimpleGraph S) x y =
      ({p : S.Walk x y | p.length = S.dist x y}).ncard := by
  rw [shortestPathCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.toSimpleGraph, by
        change p.toSimpleGraph.length = S.dist x y
        rw [Graph.Walk.length_toSimpleGraph, ← Graph.dist_ofSimpleGraph S x y]
        exact hp.length_eq_dist⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p.toGraph, (Graph.Walk.isGeodesic_toGraph_iff p).mpr hp⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (_root_.Graph.Walk.toGraph_toSimpleGraph p)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (_root_.SimpleGraph.Walk.toSimpleGraph_toGraph p) }

end ShortestPaths

section WalkDecomposition

variable {α : Type u} {β : Type v} {G : Graph α β} {x y : α}

/-- The `i`-th vertex `X_i` along a multigraph walk `p : G.Walk x y` (`0 ≤ i ≤ p.length`). -/
def walkVertex (p : G.Walk x y) (i : Fin (p.length + 1)) : α :=
  p.support[i.1]'(by rw [Graph.Walk.length_support]; exact i.2)

/-- The `i`-th edge `E_{i+1}` traversed along a multigraph walk `p : G.Walk x y`. -/
def walkEdge (p : G.Walk x y) (i : Fin p.length) : β :=
  p.edges[i.1]'(by rw [Graph.Walk.length_edges]; exact i.2)

/-- `walkVertex p i` equals `p.support[i.1]`. -/
theorem walkVertex_def (p : G.Walk x y) (i : Fin (p.length + 1)) :
    walkVertex p i = p.support[i.1]'(by rw [Graph.Walk.length_support]; exact i.2) := (rfl)

/-- `walkEdge p i` equals `p.edges[i.1]`. -/
theorem walkEdge_def (p : G.Walk x y) (i : Fin p.length) :
    walkEdge p i = p.edges[i.1]'(by rw [Graph.Walk.length_edges]; exact i.2) := (rfl)

/-- `walkVertex` at index `0` is the start vertex. -/
@[simp]
theorem walkVertex_zero (p : G.Walk x y) : walkVertex p 0 = x := by
  cases p <;> simp [walkVertex_def]

/-- `walkVertex` of `cons` at index `i.succ` is `walkVertex` of the tail at `i`. -/
@[simp]
theorem walkVertex_cons_succ {z : α} (e : β) (h : G.IsLink e x z) (p : G.Walk z y)
    (i : Fin (p.length + 1)) :
    walkVertex (.cons e h p) ((i.cast (by simp)).succ) = walkVertex p i := by
  simp [walkVertex_def]

/-- `walkVertex` at the final index `Fin.last p.length` is the end vertex. -/
@[simp]
theorem walkVertex_last (p : G.Walk x y) : walkVertex p (Fin.last p.length) = y := by
  induction p with
  | nil => simp [walkVertex_def]
  | cons e h p ih => simpa [walkVertex_def] using ih

/-- Every `walkVertex p i` belongs to `p.support`. -/
theorem walkVertex_mem_support (p : G.Walk x y) (i : Fin (p.length + 1)) :
    walkVertex p i ∈ p.support :=
  List.getElem_mem _

/-- Every `walkVertex p i` lies in `V(G)` provided `x ∈ V(G)`. -/
theorem walkVertex_mem_vertexSet (p : G.Walk x y) (hx : x ∈ V(G)) (i : Fin (p.length + 1)) :
    walkVertex p i ∈ V(G) :=
  p.support_subset_vertexSet hx _ (walkVertex_mem_support p i)

/-- `walkEdge` of `cons` at index `0`. -/
@[simp]
theorem walkEdge_cons_zero {z : α} (e : β) (h : G.IsLink e x z) (p : G.Walk z y) :
    walkEdge (.cons e h p) ⟨0, by simp⟩ = e := by
  simp [walkEdge_def]

/-- `walkEdge` of `cons` at `i.succ`. -/
@[simp]
theorem walkEdge_cons_succ {z : α} (e : β) (h : G.IsLink e x z) (p : G.Walk z y)
    (i : Fin p.length) :
    walkEdge (.cons e h p) (i.succ.cast (by simp)) = walkEdge p i := by
  simp [walkEdge_def]

private theorem support_getElem_zero {x y : α} (p : G.Walk x y) :
    p.support[0]'(by rw [Graph.Walk.length_support]; exact Nat.succ_pos _) = x := by
  cases p <;> simp

private theorem isLink_walkEdge_aux :
    ∀ {x y : α} (p : G.Walk x y) (k : ℕ) (hk : k < p.length),
      G.IsLink
        (p.edges[k]'(by rw [Graph.Walk.length_edges]; exact hk))
        (p.support[k]'(by rw [Graph.Walk.length_support]; omega))
        (p.support[k + 1]'(by rw [Graph.Walk.length_support]; omega))
  | _, _, .nil, k, hk => absurd hk (by simp)
  | _, _, .cons e h p, 0, _ => by
    simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons, support_getElem_zero] using h
  | _, _, .cons e h p, k + 1, hk => by
    have hk' : k < p.length := Nat.lt_of_succ_lt_succ (by simpa using hk)
    simpa [Graph.Walk.edges_cons, Graph.Walk.support_cons] using isLink_walkEdge_aux p k hk'

/-- `walkEdge p i` links `walkVertex p i.castSucc` to `walkVertex p i.succ` in `G`. -/
theorem isLink_walkEdge (p : G.Walk x y) (i : Fin p.length) :
    G.IsLink (walkEdge p i) (walkVertex p i.castSucc) (walkVertex p i.succ) := by
  simpa [walkEdge_def, walkVertex_def] using isLink_walkEdge_aux p i.1 i.2

private def walkSplitAux : {x y : α} → G.Walk x y → ℕ →
    Σ v : α, G.Walk x v × G.Walk v y
  | x, _, .nil, _ => ⟨x, .nil, .nil⟩
  | x, _, .cons e h p, 0 => ⟨x, .nil, .cons e h p⟩
  | _, _, .cons e h p, k + 1 =>
    let ⟨v, q, r⟩ := walkSplitAux p k
    ⟨v, .cons e h q, r⟩

private theorem walkSplitAux_append :
    ∀ {x y : α} (p : G.Walk x y) (k : ℕ),
      (walkSplitAux p k).2.1.append (walkSplitAux p k).2.2 = p
  | _, _, .nil, _ => by simp [walkSplitAux]
  | _, _, .cons _ _ _, 0 => by simp [walkSplitAux]
  | _, _, .cons e h p, k + 1 => by
    simp only [walkSplitAux, Graph.Walk.cons_append]
    exact congrArg (Walk.cons e h) (walkSplitAux_append p k)

private theorem walkSplitAux_fst :
    ∀ {x y : α} (p : G.Walk x y) (k : ℕ) (hk : k < p.length + 1),
      (walkSplitAux p k).1 = walkVertex p ⟨k, hk⟩
  | x, _, .nil, _, hk => by simp [walkSplitAux, walkVertex_def]
  | x, _, .cons _ _ _, 0, _ => by simp [walkSplitAux, walkVertex_def]
  | _, _, .cons e h p, k + 1, hk => by
    have hk' : k < p.length + 1 := by simp at hk; omega
    simpa [walkSplitAux, walkVertex_def] using walkSplitAux_fst p k hk'

private theorem walkSplitAux_length_left :
    ∀ {x y : α} (p : G.Walk x y) (k : ℕ),
      k ≤ p.length → (walkSplitAux p k).2.1.length = k
  | _, _, .nil, k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this; simp [walkSplitAux]
  | _, _, .cons _ _ _, 0, _ => by simp [walkSplitAux]
  | _, _, .cons e h p, k + 1, hk => by
    have hk' : k ≤ p.length := by simp at hk; omega
    simp [walkSplitAux, walkSplitAux_length_left p k hk']

private theorem walkSplitAux_length_right :
    ∀ {x y : α} (p : G.Walk x y) (k : ℕ),
      k ≤ p.length → (walkSplitAux p k).2.2.length = p.length - k
  | _, _, .nil, k, hk => by
    have : k = 0 := by simp at hk; omega
    subst this; simp [walkSplitAux]
  | _, _, .cons _ _ _, 0, _ => by simp [walkSplitAux]
  | _, _, .cons e h p, k + 1, hk => by
    have hk' : k ≤ p.length := by simp at hk; omega
    simp [walkSplitAux, walkSplitAux_length_right p k hk']

private theorem walkSplitAux_edge_left :
    ∀ {x y : α} (p : G.Walk x y) (k : ℕ) (hk : k ≤ p.length) (j : ℕ) (hj : j < k),
      (walkSplitAux p k).2.1.edges[j]'(by
          rw [Graph.Walk.length_edges, walkSplitAux_length_left p k hk]; exact hj) =
        p.edges[j]'(by
          rw [Graph.Walk.length_edges]; exact lt_of_lt_of_le hj hk)
  | _, _, .nil, k, hk, j, hj => by
    have : k = 0 := by simp at hk; omega
    subst this; exact absurd hj (Nat.not_lt_zero j)
  | _, _, .cons _ _ _, 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | _, _, .cons e h p, k + 1, hk, 0, _ => by simp [walkSplitAux]
  | _, _, .cons e h p, k + 1, hk, j + 1, hj => by
    have hk' : k ≤ p.length := by simp at hk; omega
    simpa [walkSplitAux] using walkSplitAux_edge_left p k hk' j (Nat.lt_of_succ_lt_succ hj)

private theorem walkSplitAux_edge_right_zero :
    ∀ {x y : α} (p : G.Walk x y) (k : ℕ) (hk : k < p.length),
      (walkSplitAux p k).2.2.edges[0]'(by
          rw [Graph.Walk.length_edges, walkSplitAux_length_right p k hk.le]
          exact Nat.sub_pos_of_lt hk) =
        p.edges[k]'(by rw [Graph.Walk.length_edges]; exact hk)
  | _, _, .nil, k, hk => absurd hk (by simp)
  | _, _, .cons e h p, 0, _ => by simp [walkSplitAux]
  | _, _, .cons e h p, k + 1, hk => by
    have hk' : k < p.length := Nat.lt_of_succ_lt_succ (by simpa using hk)
    simpa [walkSplitAux] using walkSplitAux_edge_right_zero p k hk'

private theorem walk_copy_append_copy {x v w y : α} (q : G.Walk x v) (r : G.Walk v y)
    (hv : v = w) :
    (q.copy rfl hv).append (r.copy hv rfl) = q.append r := by
  subst hv
  simp

/-- Prefix of `p : G.Walk x y` ending at `walkVertex p i`. -/
def walkTake (p : G.Walk x y) (i : Fin (p.length + 1)) : G.Walk x (walkVertex p i) :=
  (walkSplitAux p i.1).2.1.copy rfl (walkSplitAux_fst p i.1 i.2)

/-- Suffix of `p : G.Walk x y` starting at `walkVertex p i`. -/
def walkDrop (p : G.Walk x y) (i : Fin (p.length + 1)) : G.Walk (walkVertex p i) y :=
  (walkSplitAux p i.1).2.2.copy (walkSplitAux_fst p i.1 i.2) rfl

/-- Length of `walkTake p i` is `i.val`. -/
@[simp]
theorem length_walkTake (p : G.Walk x y) (i : Fin (p.length + 1)) :
    (walkTake p i).length = i.1 := by
  rw [walkTake, Graph.Walk.length_copy, walkSplitAux_length_left p i.1 (Nat.le_of_lt_succ i.2)]

/-- Length of `walkDrop p i` is `p.length - i.val`. -/
@[simp]
theorem length_walkDrop (p : G.Walk x y) (i : Fin (p.length + 1)) :
    (walkDrop p i).length = p.length - i.1 := by
  rw [walkDrop, Graph.Walk.length_copy, walkSplitAux_length_right p i.1 (Nat.le_of_lt_succ i.2)]

/-- Concatenating `walkTake p i` and `walkDrop p i` recovers `p`. -/
@[simp]
theorem walkTake_append_walkDrop (p : G.Walk x y) (i : Fin (p.length + 1)) :
    (walkTake p i).append (walkDrop p i) = p := by
  rw [walkTake, walkDrop, walk_copy_append_copy _ _ (walkSplitAux_fst p i.1 i.2),
    walkSplitAux_append]

/-- `walkTake` of a geodesic walk is geodesic. -/
theorem isGeodesic_walkTake {p : G.Walk x y} (hp : p.IsGeodesic) (i : Fin (p.length + 1)) :
    (walkTake p i).IsGeodesic := by
  have hp' : ((walkTake p i).append (walkDrop p i)).IsGeodesic := by
    rwa [walkTake_append_walkDrop]
  exact hp'.append_left

/-- `walkDrop` of a geodesic walk is geodesic. -/
theorem isGeodesic_walkDrop {p : G.Walk x y} (hp : p.IsGeodesic) (i : Fin (p.length + 1)) :
    (walkDrop p i).IsGeodesic := by
  have hp' : ((walkTake p i).append (walkDrop p i)).IsGeodesic := by
    rwa [walkTake_append_walkDrop]
  exact hp'.append_right

/-- Along a geodesic walk, the distance from `x` to `walkVertex p i` is `i.val`. -/
theorem dist_left_walkVertex_of_isGeodesic {p : G.Walk x y} (hp : p.IsGeodesic)
    (i : Fin (p.length + 1)) : G.dist x (walkVertex p i) = i.1 := by
  rw [← (isGeodesic_walkTake hp i).length_eq_dist, length_walkTake]

/-- Along a geodesic walk, the distance from `walkVertex p i` to `y` is `p.length - i.val`. -/
theorem dist_walkVertex_right_of_isGeodesic {p : G.Walk x y} (hp : p.IsGeodesic)
    (i : Fin (p.length + 1)) : G.dist (walkVertex p i) y = p.length - i.1 := by
  rw [← (isGeodesic_walkDrop hp i).length_eq_dist, length_walkDrop]

/-- For a geodesic walk, `G.edist x (walkVertex p i) + G.edist (walkVertex p i) y = G.edist x y`. -/
theorem edist_walkVertex_add_of_isGeodesic {p : G.Walk x y} (hp : p.IsGeodesic)
    (i : Fin (p.length + 1)) :
    G.edist x (walkVertex p i) + G.edist (walkVertex p i) y = G.edist x y := by
  have hp' : ((walkTake p i).append (walkDrop p i)).IsGeodesic := by
    rwa [walkTake_append_walkDrop]
  exact (Graph.Walk.isGeodesic_append_iff.mp hp').2.2

/-- Edges of `walkTake p i` match the initial `i.val` edges of `p`. -/
theorem walkEdge_walkTake (p : G.Walk x y) (i : Fin (p.length + 1))
    (j : Fin (walkTake p i).length) :
    walkEdge (walkTake p i) j =
      walkEdge p ⟨j.1, lt_of_lt_of_le (by simpa using j.2) (Nat.le_of_lt_succ i.2)⟩ := by
  have hj : j.1 < i.1 := by simpa using j.2
  rw [walkEdge_def, walkEdge_def]
  simp only [walkTake, Graph.Walk.edges_copy]
  exact walkSplitAux_edge_left p i.1 (Nat.le_of_lt_succ i.2) j.1 hj

/-- `walkEdge` on `walkDrop p i` at index `0` equals `walkEdge p ⟨k, hk⟩`. -/
theorem walkEdge_walkDrop_zero (p : G.Walk x y) {k : ℕ} (hk : k < p.length) :
    walkEdge (walkDrop p ⟨k, Nat.lt_succ_of_lt hk⟩)
        ⟨0, by rw [length_walkDrop]; exact Nat.sub_pos_of_lt hk⟩ =
      walkEdge p ⟨k, hk⟩ := by
  rw [walkEdge_def, walkEdge_def]
  simp only [walkDrop, Graph.Walk.edges_copy]
  exact walkSplitAux_edge_right_zero p k hk

/-- Two walks `p, q : G.Walk x y` of the same length `t` with identical `walkEdge` sequences are
equal. -/
theorem walk_eq_of_walkEdge_eq {t : ℕ} {p q : G.Walk x y} (hp : p.length = t) (hq : q.length = t)
    (hedge : ∀ i : Fin t, walkEdge p (i.cast hp.symm) = walkEdge q (i.cast hq.symm)) :
    p = q := by
  refine Graph.Walk.ext_edges (List.ext_getElem (by simp [hp, hq]) fun n hn1 hn2 ↦ ?_)
  have hnt : n < t := by rw [Graph.Walk.length_edges, hp] at hn1; exact hn1
  simpa [walkEdge_def] using hedge ⟨n, hnt⟩

/-- Two geodesic walks from `x` to `y` with identical `walkEdge` sequences are equal. -/
theorem isGeodesic_eq_of_walkEdge_eq {p q : G.Walk x y} (hp : p.IsGeodesic) (hq : q.IsGeodesic)
    (hedge : ∀ i : Fin (G.dist x y),
      walkEdge p (i.cast hp.length_eq_dist.symm) = walkEdge q (i.cast hq.length_eq_dist.symm)) :
    p = q :=
  walk_eq_of_walkEdge_eq hp.length_eq_dist hq.length_eq_dist hedge

end WalkDecomposition

section TowardSets

variable {α : Type u} {β : Type v} {G : Graph α β} {x y v : α}

/-- The set `N_x(v)` of edges incident to `v` whose other endpoint is strictly closer to `x`
than `v` in extended graph distance. Loops at `v` are automatically excluded. -/
def towardEdgeSet (G : Graph α β) (x v : α) : Set β :=
  {e : β | ∃ w : α, G.IsLink e v w ∧ G.edist x w < G.edist x v}

/-- Definitional unfolding of `towardEdgeSet`. -/
theorem towardEdgeSet_def (G : Graph α β) (x v : α) :
    towardEdgeSet G x v = {e : β | ∃ w : α, G.IsLink e v w ∧ G.edist x w < G.edist x v} := (rfl)

/-- Membership in `towardEdgeSet`. -/
@[simp]
theorem mem_towardEdgeSet_iff {e : β} :
    e ∈ towardEdgeSet G x v ↔ ∃ w : α, G.IsLink e v w ∧ G.edist x w < G.edist x v := Iff.rfl

/-- The backward degree `deg_x(v) = |N_x(v)|` of `v` toward `x`. -/
noncomputable def towardDegree (G : Graph α β) (x v : α) : ℕ :=
  (towardEdgeSet G x v).ncard

/-- Definitional unfolding of `towardDegree`. -/
theorem towardDegree_def (G : Graph α β) (x v : α) :
    towardDegree G x v = (towardEdgeSet G x v).ncard := (rfl)

/-- Every edge in `N_x(v)` is a non-loop edge incident to `v`. -/
theorem towardEdgeSet_subset_incidenceSet_sdiff_loopSet (G : Graph α β) (x v : α) :
    towardEdgeSet G x v ⊆ G.incidenceSet v \ G.loopSet v := by
  rintro e ⟨w, hvw, hlt⟩
  refine ⟨(G.mem_incidenceSet v e).mpr hvw.inc_left, fun hloop ↦ ?_⟩
  rw [G.mem_loopSet] at hloop
  obtain rfl := hvw.right_unique hloop
  exact lt_irrefl _ hlt

/-- Every edge in `N_x(v)` is incident to `v`. -/
theorem towardEdgeSet_subset_incidenceSet (G : Graph α β) (x v : α) :
    towardEdgeSet G x v ⊆ G.incidenceSet v :=
  (towardEdgeSet_subset_incidenceSet_sdiff_loopSet G x v).trans Set.sdiff_subset

/-- If `v` lies on a shortest path between reachable vertices `x` and `y`, then `N_x(v)` and
`N_y(v)` are disjoint. -/
theorem towardEdgeSet_disjoint (hr : G.Reachable x y)
    (hadd : G.edist x v + G.edist v y = G.edist x y) :
    Disjoint (towardEdgeSet G x v) (towardEdgeSet G y v) := by
  refine Set.disjoint_left.mpr fun e ⟨wx, hx, hltx⟩ ⟨wy, hy, hlty⟩ ↦ ?_
  obtain rfl := hx.right_unique hy
  have hxy_ne : G.edist x y ≠ ⊤ := Graph.edist_ne_top_iff_reachable.mpr hr
  have hxv_ne : G.edist x v ≠ ⊤ := fun h ↦ hxy_ne (by rw [← hadd, h]; simp)
  have hvy_ne : G.edist v y ≠ ⊤ := fun h ↦ hxy_ne (by rw [← hadd, h]; simp)
  have hrxv : G.Reachable x v := Graph.reachable_of_edist_ne_top hxv_ne
  have hrvy : G.Reachable v y := Graph.reachable_of_edist_ne_top hvy_ne
  have hrxw : G.Reachable x wx :=
    Graph.reachable_of_edist_ne_top
      (ne_of_lt (lt_of_lt_of_le hltx (le_of_lt (lt_top_iff_ne_top.mpr hxv_ne))))
  have hrwy : G.Reachable wx y := hrxw.symm.trans hr
  have h1 : G.dist x wx < G.dist x v := by
    rw [← ENat.natCast_lt_natCast, hrxw.coe_dist_eq_edist, hrxv.coe_dist_eq_edist]
    exact hltx
  have h2 : G.dist wx y < G.dist v y := by
    rw [← ENat.natCast_lt_natCast, hrwy.coe_dist_eq_edist, hrvy.coe_dist_eq_edist,
      Graph.edist_comm (x := wx) (y := y), Graph.edist_comm (x := v) (y := y)]
    exact hlty
  have htri : G.dist x y ≤ G.dist x wx + G.dist wx y := hrxw.dist_triangle_left y
  have hdist_add : G.dist x v + G.dist v y = G.dist x y := by
    rw [← ENat.natCast_inj, Nat.cast_add, hrxv.coe_dist_eq_edist, hrvy.coe_dist_eq_edist,
      hr.coe_dist_eq_edist]
    exact hadd
  omega

/-- If `v` lies on a shortest `x`-`y` path and has finite incidence set, then
`deg_x(v) + deg_y(v) ≤ G.degree v`. -/
theorem towardDegree_add_towardDegree_le (hr : G.Reachable x y)
    (hadd : G.edist x v + G.edist v y = G.edist x y)
    (hfin : (G.incidenceSet v).Finite) :
    towardDegree G x v + towardDegree G y v ≤ G.degree v := by
  have hdisj := towardEdgeSet_disjoint hr hadd
  have hsub1 := towardEdgeSet_subset_incidenceSet_sdiff_loopSet G x v
  have hsub2 := towardEdgeSet_subset_incidenceSet_sdiff_loopSet G y v
  have hfin1 : (towardEdgeSet G x v).Finite :=
    hfin.subset (hsub1.trans Set.sdiff_subset)
  have hfin2 : (towardEdgeSet G y v).Finite :=
    hfin.subset (hsub2.trans Set.sdiff_subset)
  have hfinDiff : (G.incidenceSet v \ G.loopSet v).Finite :=
    hfin.subset Set.sdiff_subset
  have hcardUnion :
      towardDegree G x v + towardDegree G y v ≤
        (G.incidenceSet v \ G.loopSet v).ncard := by
    rw [towardDegree_def, towardDegree_def, ← Set.ncard_union_eq hdisj hfin1 hfin2]
    exact Set.ncard_le_ncard (Set.union_subset hsub1 hsub2) hfinDiff
  have hedeg :
      ((G.incidenceSet v \ G.loopSet v).ncard : ℕ∞) ≤ G.eDegree v := by
    rw [Graph.eDegree_eq_encard_sdiff_add_two_mul, Set.ncard_def,
      hfinDiff.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    exact le_self_add
  rw [← Graph.cast_degree_eq hfin] at hedeg
  exact hcardUnion.trans (ENat.natCast_le_natCast.mp hedeg)

/-- Every edge `E_i` along a geodesic walk `p : G.Walk x y` lies in `N_x(X_{i+1})`. -/
theorem walkEdge_mem_towardEdgeSet_left_of_isGeodesic {p : G.Walk x y} (hp : p.IsGeodesic)
    (i : Fin p.length) :
    walkEdge p i ∈ towardEdgeSet G x (walkVertex p i.succ) := by
  refine ⟨walkVertex p i.castSucc, (isLink_walkEdge p i).symm, ?_⟩
  have hrx : G.Reachable x (walkVertex p i.castSucc) :=
    (isGeodesic_walkTake hp i.castSucc).reachable
  have hry : G.Reachable x (walkVertex p i.succ) :=
    (isGeodesic_walkTake hp i.succ).reachable
  rw [← hrx.coe_dist_eq_edist, ← hry.coe_dist_eq_edist,
    dist_left_walkVertex_of_isGeodesic hp i.castSucc,
    dist_left_walkVertex_of_isGeodesic hp i.succ]
  exact ENat.natCast_lt_natCast.mpr (by simp)

/-- Every edge `E_i` along a geodesic walk `p : G.Walk x y` lies in `N_y(X_i)`. -/
theorem walkEdge_mem_towardEdgeSet_right_of_isGeodesic {p : G.Walk x y} (hp : p.IsGeodesic)
    (i : Fin p.length) :
    walkEdge p i ∈ towardEdgeSet G y (walkVertex p i.castSucc) := by
  refine ⟨walkVertex p i.succ, isLink_walkEdge p i, ?_⟩
  have h1 : G.Reachable (walkVertex p i.succ) y :=
    (isGeodesic_walkDrop hp i.succ).reachable
  have h2 : G.Reachable (walkVertex p i.castSucc) y :=
    (isGeodesic_walkDrop hp i.castSucc).reachable
  rw [Graph.edist_comm (x := y), Graph.edist_comm (x := y),
    ← h1.coe_dist_eq_edist, ← h2.coe_dist_eq_edist,
    dist_walkVertex_right_of_isGeodesic hp i.succ,
    dist_walkVertex_right_of_isGeodesic hp i.castSucc]
  exact ENat.natCast_lt_natCast.mpr (Nat.sub_lt_sub_left i.2 (Nat.lt_succ_self i.1))

end TowardSets

section BoundArithmetic

/-- The balanced product `⌊Δ / 2⌋ * ⌈Δ / 2⌉` appearing in Theorem 1. -/
def floorCeilProd (Δ : ℕ) : ℕ :=
  (Δ / 2) * ((Δ + 1) / 2)

/-- Definitional unfolding of `floorCeilProd`. -/
theorem floorCeilProd_def (Δ : ℕ) : floorCeilProd Δ = (Δ / 2) * ((Δ + 1) / 2) := (rfl)

/-- For `Δ = 2 * k`, `floorCeilProd (2 * k) = k * k`. -/
@[simp]
theorem floorCeilProd_two_mul (k : ℕ) : floorCeilProd (2 * k) = k * k := by
  rw [floorCeilProd_def]
  have h1 : 2 * k / 2 = k := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]

/-- For `Δ = 2 * k + 1`, `floorCeilProd (2 * k + 1) = k * (k + 1)`. -/
@[simp]
theorem floorCeilProd_two_mul_add_one (k : ℕ) : floorCeilProd (2 * k + 1) = k * (k + 1) := by
  rw [floorCeilProd_def]
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1, h2]

/-- Cast equality `(floorCeilProd Δ : ℝ) = ⌊(Δ : ℝ) / 2⌋ * ⌈(Δ : ℝ) / 2⌉`. -/
theorem cast_floorCeilProd_eq_floor_mul_ceil (Δ : ℕ) :
    (floorCeilProd Δ : ℝ) = (⌊(Δ : ℝ) / 2⌋ : ℝ) * (⌈(Δ : ℝ) / 2⌉ : ℝ) := by
  rw [floorCeilProd_def]
  rcases Nat.even_or_odd Δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : (k + k : ℕ) / 2 = k := by omega
    have hk1 : (k + k + 1 : ℕ) / 2 = k := by omega
    have hreal : ((k + k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hk, hk1, hreal, Int.floor_natCast, Int.ceil_natCast]
    push_cast
    rfl
  · have hk : (2 * k + 1) / 2 = k := by omega
    have hk1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hfl : ⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hce : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉ = ((k + 1 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hk, hk1, hfl, hce]
    push_cast
    rfl

/-- AM-GM bound on integers: if `a + b ≤ Δ`, then `a * b ≤ floorCeilProd Δ`. -/
theorem mul_le_floorCeilProd {a b Δ : ℕ} (h : a + b ≤ Δ) : a * b ≤ floorCeilProd Δ := by
  rw [floorCeilProd_def]
  rcases Nat.even_or_odd Δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    rw [h1, h2]
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith [show (0 : ℤ) ≤ ((a : ℤ) - (b : ℤ) + 1) * ((a : ℤ) - (b : ℤ) - 1) + 1 by
      have hev : ∀ z : ℤ, 0 ≤ (z + 1) * (z - 1) + 1 := fun z ↦ by
        nlinarith [sq_nonneg z]
      exact hev ((a : ℤ) - (b : ℤ))]

/-- `floorCeilProd Δ ≤ (Δ / 2)^2` in `ℝ`. -/
theorem floorCeilProd_le_sq_half (Δ : ℕ) :
    (floorCeilProd Δ : ℝ) ≤ ((Δ : ℝ) / 2) ^ 2 := by
  rw [floorCeilProd_def]
  rcases Nat.even_or_odd Δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k) / 2 = k := by omega
    have h2 : (k + k + 1) / 2 = k := by omega
    rw [h1, h2]
    push_cast
    ring_nf
    rfl
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    push_cast
    linarith

/-- Theorem 1 upper bound `Δ * (⌊Δ/2⌋ ⌈Δ/2⌉)^((t - 1) / 2)`. -/
noncomputable def theorem1Bound (Δ t : ℕ) : ℝ :=
  (Δ : ℝ) * (floorCeilProd Δ : ℝ) ^ (((t : ℝ) - 1) / 2)

/-- Definitional unfolding of `theorem1Bound`. -/
theorem theorem1Bound_def (Δ t : ℕ) :
    theorem1Bound Δ t = (Δ : ℝ) * (floorCeilProd Δ : ℝ) ^ (((t : ℝ) - 1) / 2) := (rfl)

/-- Abstract upper bound `2 * (Δ / 2)^t`. -/
noncomputable def abstractBound (Δ t : ℕ) : ℝ :=
  2 * ((Δ : ℝ) / 2) ^ t

/-- Definitional unfolding of `abstractBound`. -/
theorem abstractBound_def (Δ t : ℕ) :
    abstractBound Δ t = 2 * ((Δ : ℝ) / 2) ^ t := (rfl)

/-- For all `Δ` and `1 ≤ t`, `theorem1Bound Δ t ≤ abstractBound Δ t`. -/
theorem theorem1Bound_le_abstractBound {Δ t : ℕ} (ht : 1 ≤ t) :
    theorem1Bound Δ t ≤ abstractBound Δ t := by
  rw [theorem1Bound_def, abstractBound_def]
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · cases t with
    | zero => omega
    | succ m => simp [floorCeilProd_def]
  · have hΔr : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
    have ht1 : (0 : ℝ) ≤ ((t : ℝ) - 1) / 2 := by
      have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
      linarith
    have hbase : (floorCeilProd Δ : ℝ) ^ (((t : ℝ) - 1) / 2) ≤
        (((Δ : ℝ) / 2) ^ 2) ^ (((t : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (floorCeilProd_le_sq_half Δ) ht1
    have hrhs : (((Δ : ℝ) / 2) ^ 2) ^ (((t : ℝ) - 1) / 2) =
        ((Δ : ℝ) / 2) ^ (t - 1) := by
      rw [← Real.rpow_natCast ((Δ : ℝ) / 2) 2, ← Real.rpow_mul (by positivity)]
      have hexp : ((2 : ℕ) : ℝ) * (((t : ℝ) - 1) / 2) = ((t - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub ht]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast ((Δ : ℝ) / 2) (t - 1)]
    rw [hrhs] at hbase
    calc (Δ : ℝ) * (floorCeilProd Δ : ℝ) ^ (((t : ℝ) - 1) / 2)
        ≤ (Δ : ℝ) * ((Δ : ℝ) / 2) ^ (t - 1) := mul_le_mul_of_nonneg_left hbase hΔr.le
      _ = 2 * (((Δ : ℝ) / 2) * ((Δ : ℝ) / 2) ^ (t - 1)) := by ring
      _ = 2 * ((Δ : ℝ) / 2) ^ t := by
        cases t with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel, pow_succ']

end BoundArithmetic

end Papers.arxiv_2311_10014
