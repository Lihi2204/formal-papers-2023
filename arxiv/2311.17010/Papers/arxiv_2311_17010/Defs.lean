module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2

/-!
# Core Definitions for Node Connectivity Augmentation of Highly Connected Graphs

Core graph-theoretic and optimization definitions for Galvez, Hyatt-Denesik, Jabal Ameli, and
Sanita, *Node Connectivity Augmentation of Highly Connected Graphs* (`arXiv:2311.17010`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2311_17010.NodeConnAugInstance`: an instance of `(n - d)`-Node-Connectivity
  Augmentation on `SimpleGraph (Fin n)` using `SimpleGraph.IsVertexConnected`.
* `Papers.arxiv_2311_17010.IsObstruction`, `ObstructionCoverInstance`,
  `IsFeasibleObstructionCover`: the `d`-Obstruction Covering reformulation in the complement graph
  (`Definition~\ref{def:dobstruction}`, `main.tex:159`).
* `Papers.arxiv_2311_17010.NEdgeCoverInstance`, `IsNEdgeCover`: the Minimum `N`-Edge Cover
  problem (`main.tex:192-201`).
* `Papers.arxiv_2311_17010.IsSquare`, `IsLadder`, `IsHexagon`, `IsLonely`, `ChainComponent`,
  `ChainDecomposition`: node-disjoint ladders, hexagons, and lonely nodes for `4`-Obstruction
  Covering instances (`Theorem~\ref{thm:ChainDecomposition}`, `main.tex:180,203`).
-/

public section

namespace Papers.arxiv_2311_17010

open Finset

/-! ### `(n - d)`-Node-Connectivity Augmentation -/

/-- An instance of the weighted `(n - d)`-Node-Connectivity Augmentation problem on `n` vertices:
an `(n - d)`-vertex-connected base graph `base`, a finite set of candidate non-edge `links`, and
nonnegative integer link costs `cost`. -/
@[ext]
structure NodeConnAugInstance (d : ℕ) where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Standing size assumption `d ≤ n`. -/
  hd : d ≤ n
  /-- Base `(n - d)`-vertex-connected simple graph. -/
  base : SimpleGraph (Fin n)
  /-- The base graph is `(n - d)`-vertex-connected. -/
  base_connected : base.IsVertexConnected (n - d)
  /-- Candidate links available to add (edges absent from `base`). -/
  links : Finset (Sym2 (Fin n))
  /-- Every candidate link is an edge of the complement `baseᶜ`. -/
  links_subset_compl : ∀ e ∈ links, e ∈ baseᶜ.edgeSet
  /-- Nonnegative integer cost assigned to each candidate link. -/
  cost : Sym2 (Fin n) → ℕ

/-- The graph obtained from `inst.base` by adding the link subset `F`. -/
@[expose] def augGraph {d : ℕ} (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) : SimpleGraph (Fin inst.n) :=
  inst.base ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin inst.n)))

/-- A link subset `F` is feasible for `(n - d)`-Node-Connectivity Augmentation if `F ⊆ inst.links`
and adding `F` makes `inst.base` `(n - d + 1)`-vertex-connected. -/
def IsFeasibleAug {d : ℕ} (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) : Prop :=
  F ⊆ inst.links ∧ (augGraph inst F).IsVertexConnected (inst.n - d + 1)

/-- Total cost of a link subset `F` in a node-connectivity augmentation instance. -/
@[expose] def augCost {d : ℕ} (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) : ℕ :=
  ∑ e ∈ F, inst.cost e

theorem augGraph_eq_sup {d : ℕ} (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) :
    augGraph inst F = inst.base ⊔ SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin inst.n))) :=
  rfl

theorem augCost_eq_sum {d : ℕ} (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) :
    augCost inst F = ∑ e ∈ F, inst.cost e :=
  rfl

theorem isFeasibleAug_iff {d : ℕ} (inst : NodeConnAugInstance d)
    (F : Finset (Sym2 (Fin inst.n))) :
    IsFeasibleAug inst F ↔
      F ⊆ inst.links ∧ (augGraph inst F).IsVertexConnected (inst.n - d + 1) :=
  Iff.rfl

theorem augCost_mono {d : ℕ} (inst : NodeConnAugInstance d)
    {F₁ F₂ : Finset (Sym2 (Fin inst.n))} (h : F₁ ⊆ F₂) :
    augCost inst F₁ ≤ augCost inst F₂ :=
  Finset.sum_le_sum_of_subset h

/-! ### `d`-Obstruction Covering -/

/-- A `d`-obstruction in a simple graph `G` is a complete bipartite subgraph `K_{A, B}` with
nonempty disjoint parts `A, B` of total size `A.card + B.card = d`. -/
@[expose] def IsObstruction {V : Type*} (G : SimpleGraph V) (d : ℕ) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A.card + B.card = d ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- A link subset `F` covers the obstruction `(A, B)` if `F` contains an edge between `A` and
`B`. -/
@[expose] def IsObstructionCovered {V : Type*} (F : Finset (Sym2 V)) (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, s(a, b) ∈ F

theorem isObstruction_iff {V : Type*} (G : SimpleGraph V) (d : ℕ) (A B : Finset V) :
    IsObstruction G d A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A.card + B.card = d ∧
        ∀ a ∈ A, ∀ b ∈ B, G.Adj a b :=
  Iff.rfl

theorem isObstructionCovered_iff {V : Type*} (F : Finset (Sym2 V)) (A B : Finset V) :
    IsObstructionCovered F A B ↔ ∃ a ∈ A, ∃ b ∈ B, s(a, b) ∈ F :=
  Iff.rfl

theorem IsObstruction.symm {V : Type*} {G : SimpleGraph V} {d : ℕ} {A B : Finset V}
    (h : IsObstruction G d A B) : IsObstruction G d B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Nat.add_comm]; exact h.2.2.2.1,
    fun b hb a ha => (h.2.2.2.2 a ha b hb).symm⟩

theorem IsObstructionCovered.symm {V : Type*} {F : Finset (Sym2 V)} {A B : Finset V}
    (h : IsObstructionCovered F A B) : IsObstructionCovered F B A := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨b, hb, a, ha, by rwa [Sym2.eq_swap]⟩

theorem IsObstructionCovered.mono {V : Type*} {F₁ F₂ : Finset (Sym2 V)} {A B : Finset V}
    (hsub : F₁ ⊆ F₂) (h : IsObstructionCovered F₁ A B) : IsObstructionCovered F₂ A B := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨a, ha, b, hb, hsub hab⟩

/-- An instance `(G, d, L, c)` of the `d`-Obstruction Covering problem: a graph `G` with no
`(d + 1)`-obstruction, a set of available links `links ⊆ E(G)`, and nonnegative integer costs
`cost`. -/
@[ext]
structure ObstructionCoverInstance (d : ℕ) where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Standing size assumption `d ≤ n`. -/
  hd : d ≤ n
  /-- Underlying simple graph `G` (the complement of the base graph). -/
  graph : SimpleGraph (Fin n)
  /-- `G` has no `(d + 1)`-obstruction. -/
  no_larger_obstruction : ∀ A B : Finset (Fin n), ¬ IsObstruction graph (d + 1) A B
  /-- Available link edges `L ⊆ E(G)`. -/
  links : Finset (Sym2 (Fin n))
  /-- Every available link is an edge of `G`. -/
  links_subset_edges : ∀ e ∈ links, e ∈ graph.edgeSet
  /-- Nonnegative integer cost of each link. -/
  cost : Sym2 (Fin n) → ℕ

/-- A link subset `F` is feasible for `d`-Obstruction Covering if `F ⊆ inst.links` and `F`
covers every `d`-obstruction in `inst.graph`. -/
def IsFeasibleObstructionCover {d : ℕ} (inst : ObstructionCoverInstance d)
    (F : Finset (Sym2 (Fin inst.n))) : Prop :=
  F ⊆ inst.links ∧ ∀ A B : Finset (Fin inst.n),
    IsObstruction inst.graph d A B → IsObstructionCovered F A B

/-- Total cost of a link subset `F` in an obstruction covering instance. -/
@[expose] def coverCost {d : ℕ} (inst : ObstructionCoverInstance d)
    (F : Finset (Sym2 (Fin inst.n))) : ℕ :=
  ∑ e ∈ F, inst.cost e

theorem isFeasibleObstructionCover_iff {d : ℕ} (inst : ObstructionCoverInstance d)
    (F : Finset (Sym2 (Fin inst.n))) :
    IsFeasibleObstructionCover inst F ↔
      F ⊆ inst.links ∧ ∀ A B : Finset (Fin inst.n),
        IsObstruction inst.graph d A B → IsObstructionCovered F A B :=
  Iff.rfl

theorem coverCost_eq_sum {d : ℕ} (inst : ObstructionCoverInstance d)
    (F : Finset (Sym2 (Fin inst.n))) :
    coverCost inst F = ∑ e ∈ F, inst.cost e :=
  rfl

theorem coverCost_mono {d : ℕ} (inst : ObstructionCoverInstance d)
    {F₁ F₂ : Finset (Sym2 (Fin inst.n))} (h : F₁ ⊆ F₂) :
    coverCost inst F₁ ≤ coverCost inst F₂ :=
  Finset.sum_le_sum_of_subset h

/-! ### Minimum `N`-Edge Cover -/

/-- An instance of the Minimum `N`-Edge Cover problem (`main.tex:192-201`): a simple graph `G`
on `Fin n`, a subset `req ⊆ Fin n` of required vertices, and an integer edge cost function. -/
@[ext]
structure NEdgeCoverInstance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Underlying simple graph `G`. -/
  graph : SimpleGraph (Fin n)
  /-- Required vertex subset `N ⊆ V(G)`. -/
  req : Finset (Fin n)
  /-- Integer cost assigned to each edge. -/
  cost : Sym2 (Fin n) → ℤ

/-- An edge subset `E'` is an `N`-edge cover of `inst` if every edge of `E'` belongs to `inst.graph`
and every vertex of `inst.req` is incident to at least one edge in `E'`. -/
def IsNEdgeCover (inst : NEdgeCoverInstance) (F : Finset (Sym2 (Fin inst.n))) : Prop :=
  (∀ e ∈ F, e ∈ inst.graph.edgeSet) ∧ ∀ v ∈ inst.req, ∃ e ∈ F, v ∈ e

/-- Total integer cost of an edge subset `F` in an `N`-edge cover instance. -/
@[expose] def nEdgeCoverCost (inst : NEdgeCoverInstance)
    (F : Finset (Sym2 (Fin inst.n))) : ℤ :=
  ∑ e ∈ F, inst.cost e

theorem nEdgeCoverCost_eq_sum (inst : NEdgeCoverInstance)
    (F : Finset (Sym2 (Fin inst.n))) :
    nEdgeCoverCost inst F = ∑ e ∈ F, inst.cost e :=
  rfl

theorem isNEdgeCover_iff (inst : NEdgeCoverInstance) (F : Finset (Sym2 (Fin inst.n))) :
    IsNEdgeCover inst F ↔
      (∀ e ∈ F, e ∈ inst.graph.edgeSet) ∧ ∀ v ∈ inst.req, ∃ e ∈ F, v ∈ e :=
  Iff.rfl

/-! ### Squares, Ladders, Hexagons, Corners, and Chain Decomposition -/

/-- Four distinct vertices `a, b, c, d` form a square (`4`-cycle `a - b - c - d - a`) in `G`. -/
@[expose] def IsSquare {V : Type*} (G : SimpleGraph V) (a b c d : V) : Prop :=
  [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

theorem isSquare_iff {V : Type*} (G : SimpleGraph V) (a b c d : V) :
    IsSquare G a b c d ↔
      [a, b, c, d].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a :=
  Iff.rfl

/-- A vertex `v` is lonely in `G` if it does not belong to any square (`4`-cycle) of `G`. -/
@[expose] def IsLonely {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b c d : V, IsSquare G a b c d → v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d

/-- A vertex subset `S` with consistent labelling `(u, v)` is a ladder in `G`: `r = u.length ≥ 2`,
`u ++ v` lists the `2r` distinct vertices of `S`, and each consecutive rung pair
`(u[i], v[i], v[i+1], u[i+1])` forms a square in `G`. -/
@[expose] def IsLadder {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : List V) : Prop :=
  2 ≤ u.length ∧ v.length = u.length ∧ (u ++ v).Nodup ∧
    (∀ x : V, x ∈ S ↔ x ∈ u ++ v) ∧
    ∀ (i : ℕ) (hi : i + 1 < u.length) (hvi : i + 1 < v.length),
      IsSquare G (u[i]'(by omega)) (v[i]'(by omega))
        (v[i + 1]'hvi) (u[i + 1]'hi)

theorem isLadder_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) (u v : List V) :
    IsLadder G S u v ↔
      2 ≤ u.length ∧ v.length = u.length ∧ (u ++ v).Nodup ∧
        (∀ x : V, x ∈ S ↔ x ∈ u ++ v) ∧
        ∀ (i : ℕ) (hi : i + 1 < u.length) (hvi : i + 1 < v.length),
          IsSquare G (u[i]'(by omega)) (v[i]'(by omega)) (v[i + 1]'hvi) (u[i + 1]'hi) :=
  Iff.rfl

/-- A vertex subset `S` of size `7` is a hexagon in `G` (`Q₃ - v` spanning subgraph) with center
`z`, inner claw leaves `a₁, a₂, a₃`, and three outer corners `b₁₂, b₂₃, b₃₁`. -/
@[expose] def IsHexagon {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V) : Prop :=
  [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁].Nodup ∧
    (∀ x : V, x ∈ S ↔ x ∈ [z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁]) ∧
    G.Adj z a₁ ∧ G.Adj z a₂ ∧ G.Adj z a₃ ∧
    G.Adj a₁ b₁₂ ∧ G.Adj a₂ b₁₂ ∧
    G.Adj a₂ b₂₃ ∧ G.Adj a₃ b₂₃ ∧
    G.Adj a₃ b₃₁ ∧ G.Adj a₁ b₃₁

/-- The corners of a vertex subset `S` in `G`: vertices in `S` adjacent to at least one vertex
outside `S` (`main.tex:204`). -/
def corners {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  S.filter fun u => ∃ v : V, v ∉ S ∧ G.Adj u v

theorem mem_corners_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {u : V} :
    u ∈ corners G S ↔ u ∈ S ∧ ∃ v : V, v ∉ S ∧ G.Adj u v := by
  simp [corners]

/-- The cut `δ_G(S)` of edges of `G` with one endpoint in `S` and one endpoint outside `S`. -/
def cutEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => (∃ u ∈ S, u ∈ e) ∧ (∃ v : V, v ∉ S ∧ v ∈ e)

theorem mem_cutEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G S ↔ e ∈ G.edgeSet ∧ (∃ u ∈ S, u ∈ e) ∧ (∃ v : V, v ∉ S ∧ v ∈ e) := by
  simp [cutEdges]

/-- The degree `|δ_G(S)|` of a subgraph induced by `S` in `G`. -/
@[expose] def componentDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (cutEdges G S).card

theorem componentDegree_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    componentDegree G S = (cutEdges G S).card :=
  rfl

/-- A single ladder or hexagon component in the chain decomposition of a `4`-Obstruction Covering
graph (`Theorem~\ref{thm:ChainDecomposition}`). -/
inductive ChainComponent (V : Type*) where
  /-- A ladder component with vertex set `verts` and consistent labelling `(u, v)`. -/
  | ladder (verts : Finset V) (u v : List V)
  /-- A hexagon component with vertex set `verts` and witnessing 7-tuple. -/
  | hexagon (verts : Finset V) (z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V)

/-- Underlying vertex set of a `ChainComponent`. -/
@[expose] def ChainComponent.verts {V : Type*} : ChainComponent V → Finset V
  | .ladder S _ _ => S
  | .hexagon S _ _ _ _ _ _ _ => S

@[simp] theorem ChainComponent.verts_ladder {V : Type*} (S : Finset V) (u v : List V) :
    (ChainComponent.ladder S u v).verts = S := rfl

@[simp] theorem ChainComponent.verts_hexagon {V : Type*} (S : Finset V)
    (z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V) :
    (ChainComponent.hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁).verts = S := rfl

/-- Validity predicate for a single `ChainComponent` in `G`. -/
@[expose] def ChainComponent.IsValid {V : Type*} (G : SimpleGraph V) : ChainComponent V → Prop
  | .ladder S u v => IsLadder G S u v
  | .hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ => IsHexagon G S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁

theorem ChainComponent.isValid_ladder_iff {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (u v : List V) :
    (ChainComponent.ladder S u v).IsValid G ↔ IsLadder G S u v :=
  Iff.rfl

theorem ChainComponent.isValid_hexagon_iff {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : V) :
    (ChainComponent.hexagon S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁).IsValid G ↔
      IsHexagon G S z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ :=
  Iff.rfl

/-- A chain decomposition (`Theorem~\ref{thm:ChainDecomposition}`) of a simple graph `G` into
pairwise vertex-disjoint ladders and hexagons `components` and lonely nodes `lonely`, containing
every square of `G`. -/
structure ChainDecomposition (V : Type*) (G : SimpleGraph V) where
  /-- The list of node-disjoint ladders and hexagons `G₁, …, G_k`. -/
  components : List (ChainComponent V)
  /-- The set `R` of lonely nodes not belonging to any square. -/
  lonely : Finset V
  /-- Each component is a valid ladder or hexagon in `G`. -/
  valid : ∀ c ∈ components, c.IsValid G
  /-- Components are pairwise vertex-disjoint. -/
  pairwise_disjoint : components.Pairwise fun c₁ c₂ => Disjoint c₁.verts c₂.verts
  /-- Lonely nodes are disjoint from every component. -/
  lonely_disjoint : ∀ c ∈ components, Disjoint lonely c.verts
  /-- Every vertex belongs to either `lonely` or one of the components. -/
  covers_verts : ∀ v : V, v ∈ lonely ∨ ∃ c ∈ components, v ∈ c.verts
  /-- Every vertex in `lonely` is indeed lonely (in no square of `G`). -/
  lonely_spec : ∀ v ∈ lonely, IsLonely G v
  /-- Every square of `G` is completely contained in some component. -/
  squares_contained : ∀ a b c d : V, IsSquare G a b c d →
    ∃ comp ∈ components, a ∈ comp.verts ∧ b ∈ comp.verts ∧ c ∈ comp.verts ∧ d ∈ comp.verts

end Papers.arxiv_2311_17010
