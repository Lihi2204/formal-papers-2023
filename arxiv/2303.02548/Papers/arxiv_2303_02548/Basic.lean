module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Carlos
   Vilchis-Alfaro, "Dynamic cycles in edge-colored multigraphs", arXiv:2303.02548,
   https://arxiv.org/abs/2303.02548, DOI: https://doi.org/10.1007/s00373-024-02868-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Dynamic $H$-Walks, Auxiliary Graphs, and Dynamic Degree

Core definitions and API for dynamic $H$-walks, $H$-walks, the auxiliary graph $G_u$, complete
$k$-partite graphs, dynamic edge sets $E_{uv}$, dynamic degree $\delta_{\mathrm{dym}}(u)$,
the dynamic graph $G_{\mathrm{dym}}$, Observation 1, and color degrees $\delta_i(x)$ on
`Graph V E` colored by `LoopedGraph C`.

## Main declarations

* `DynamicWalk`: multigraph walk permitting multiple parallel edges per vertex step.
* `DynamicWalk.IsDynamicHWalk`, `DynamicWalk.IsClosedDynamicHWalk`,
  `DynamicWalk.IsDynamicHTrail`, `DynamicWalk.IsDynamicHPath`, `DynamicWalk.IsDynamicHCycle`:
  dynamic $H$-walks, closed dynamic $H$-walks, trails, paths, and cycles, with change counts.
* `isHWalk`, `isClosedHWalk`, `isHTrail`, `isHPath`, `isHCycle`: $0$-change $H$-walks on
  `Graph.Walk`.
* `auxGraph`, `IsCompleteKPartite`: auxiliary graph $G_u$ on edges incident to $u$ and complete
  $k$-partite characterization.
* `IsDynamicEdgeSet`, `dynamicNeighbors`, `dynamicDegree`, `dynamicGraph`: verbatim
  $N_H$-incomparability dynamic edge set, dynamic degree, and dynamic simple graph on `V(G)`.
* `IsAdjDynamicEdgeSet`, `adjDynamicNeighbors`, `adjDynamicDegree`, `adjDynamicGraph`:
  adjacent-color dynamic edge sets, degrees, and dynamic graph, coinciding with the verbatim
  definitions when $H$ is loopless complete multipartite.
* `obs1_adjDynamic`, `obs1_of_loopless_completeMultipartite`: repaired Observation 1.
* `colorNeighbors`, `colorDegree`: $i$-th color neighborhood and color degree $\delta_i(x)$.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2303_02548

/-- An undirected graph on `V` permitting self-loops, represented as a symmetric `Digraph`. -/
@[ext]
structure LoopedGraph (V : Type*) extends Digraph V where
  /-- Symmetry of the adjacency relation. -/
  symm : Std.Symm Adj

namespace LoopedGraph

/-- Symmetry of adjacency in a `LoopedGraph`. -/
theorem adj_symm {V : Type*} (H : LoopedGraph V) {x y : V} (h : H.Adj x y) : H.Adj y x :=
  H.symm.symm x y h

/-- The set of vertices of `H` carrying a self-loop. -/
@[expose]
def loopSet {V : Type*} (H : LoopedGraph V) : Set V := {x | H.Adj x x}

/-- Membership in `H.loopSet` is equivalent to `H.Adj x x`. -/
@[simp]
theorem mem_loopSet {V : Type*} (H : LoopedGraph V) (x : V) : x ∈ H.loopSet ↔ H.Adj x x :=
  Iff.rfl

/-- Underlying loopless `SimpleGraph` obtained by deleting all self-loops of `H`. -/
@[expose]
def toSimpleGraph {V : Type*} (H : LoopedGraph V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ≠ y
  symm := ⟨fun _ _ h ↦ ⟨H.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency in `H.toSimpleGraph` is non-loop adjacency in `H`. -/
@[simp]
theorem toSimpleGraph_adj {V : Type*} (H : LoopedGraph V) (x y : V) :
    H.toSimpleGraph.Adj x y ↔ H.Adj x y ∧ x ≠ y := Iff.rfl

end LoopedGraph

/-- View a `SimpleGraph` as a loopless `LoopedGraph`. -/
@[expose]
def toLoopedGraph {V : Type*} (G : SimpleGraph V) : LoopedGraph V where
  Adj := G.Adj
  symm := G.symm

/-- Adjacency in `toLoopedGraph G` coincides with adjacency in `G`. -/
@[simp]
theorem toLoopedGraph_adj {V : Type*} (G : SimpleGraph V) (x y : V) :
    (toLoopedGraph G).Adj x y ↔ G.Adj x y := Iff.rfl

/-- `toLoopedGraph G` has no self-loops. -/
@[simp]
theorem loopSet_toLoopedGraph {V : Type*} (G : SimpleGraph V) :
    (toLoopedGraph G).loopSet = ∅ := by
  ext x
  simp only [LoopedGraph.mem_loopSet, toLoopedGraph_adj, Set.mem_empty_iff_false, iff_false]
  exact G.loopless.irrefl x

/-- Converting `toLoopedGraph G` back to a `SimpleGraph` recovers `G`. -/
@[simp]
theorem toSimpleGraph_toLoopedGraph {V : Type*} (G : SimpleGraph V) :
    (toLoopedGraph G).toSimpleGraph = G := by
  ext x y
  simp only [LoopedGraph.toSimpleGraph_adj, toLoopedGraph_adj, and_iff_left_iff_imp]
  exact G.ne_of_adj

section DynamicWalks

variable {V E C : Type*} {G : Graph V E}

/-- A multigraph walk permitting a nonempty block of parallel edges between consecutive vertices,
representing `W = (v₀, e₀¹, ..., e₀^{k₀}, v₁, ..., vₙ)` from Section 2 of the paper. -/
inductive DynamicWalk (G : Graph V E) : V → V → Type _
  | nil {u : V} : DynamicWalk G u u
  | cons {u w z : V} (es : List E) (hne : es ≠ [])
      (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
      DynamicWalk G u z

namespace DynamicWalk

variable {u v w z : V}

/-- Number of vertex transitions `l(W) = n` in a `DynamicWalk`. -/
@[expose]
def length : ∀ {u v : V}, DynamicWalk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ _ _ rest => rest.length + 1

/-- List of vertices visited by a `DynamicWalk`, including both endpoints. -/
@[expose]
def support : ∀ {u v : V}, DynamicWalk G u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ _ _ rest => u :: rest.support

/-- List of all edges traversed by a `DynamicWalk`, in order. -/
@[expose]
def edges : ∀ {u v : V}, DynamicWalk G u v → List E
  | _, _, .nil => []
  | _, _, .cons es _ _ rest => es ++ rest.edges

/-- Every edge in `W.edges` belongs to `E(G)`. -/
theorem edges_subset_edgeSet : ∀ {u v : V} (W : DynamicWalk G u v) ⦃e : E⦄,
    e ∈ W.edges → e ∈ E(G)
  | _, _, .nil, _, h => by simp [edges] at h
  | _, _, .cons es _ hlink rest, e, he => by
    simp only [edges, List.mem_append] at he
    rcases he with hes | hrest
    · exact (hlink e hes).edge_mem
    · exact edges_subset_edgeSet rest hrest

/-- List of traversed edges bundled as elements of `E(G)`. -/
@[expose]
def edgesAttach : ∀ {u v : V}, DynamicWalk G u v → List E(G)
  | _, _, .nil => []
  | _, _, .cons es _ hlink rest =>
    (es.attachWith (· ∈ E(G)) fun _ he ↦ (hlink _ he).edge_mem) ++ rest.edgesAttach

/-- Unattaching `W.edgesAttach` recovers `W.edges`. -/
@[simp]
theorem edgesAttach_unattach {u v : V} (W : DynamicWalk G u v) :
    W.edgesAttach.unattach = W.edges := by
  induction W with
  | nil => rfl
  | cons es hne hlink rest ih =>
    simp [edgesAttach, edges, ih, List.unattach_append]

/-- Total number of parallel-edge lane changes `∑ (kᵢ - 1)` along `W`. -/
@[expose]
def changes : ∀ {u v : V}, DynamicWalk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons es _ _ rest => (es.length - 1) + rest.changes

/-- First actual edge traversed by `W`, or `none` if `W` is `nil`. -/
@[expose]
def firstEdge? {u v : V} (W : DynamicWalk G u v) : Option E(G) := W.edgesAttach.head?

/-- Last actual edge traversed by `W`, or `none` if `W` is `nil`. -/
@[expose]
def lastEdge? {u v : V} (W : DynamicWalk G u v) : Option E(G) := W.edgesAttach.getLast?

@[simp]
theorem length_nil : (nil : DynamicWalk G u u).length = 0 := rfl

@[simp]
theorem length_cons (es : List E) (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    (cons es hne hlink rest).length = rest.length + 1 := rfl

@[simp]
theorem support_nil : (nil : DynamicWalk G u u).support = [u] := rfl

@[simp]
theorem support_cons (es : List E) (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    (cons es hne hlink rest).support = u :: rest.support := rfl

@[simp]
theorem edges_nil : (nil : DynamicWalk G u u).edges = [] := rfl

@[simp]
theorem edges_cons (es : List E) (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    (cons es hne hlink rest).edges = es ++ rest.edges := rfl

@[simp]
theorem edgesAttach_nil : (nil : DynamicWalk G u u).edgesAttach = [] := rfl

@[simp]
theorem edgesAttach_cons (es : List E) (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    (cons es hne hlink rest).edgesAttach =
      (es.attachWith (· ∈ E(G)) fun _ he ↦ (hlink _ he).edge_mem) ++ rest.edgesAttach := rfl

@[simp]
theorem changes_nil : (nil : DynamicWalk G u u).changes = 0 := rfl

@[simp]
theorem changes_cons (es : List E) (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    (cons es hne hlink rest).changes = (es.length - 1) + rest.changes := rfl

@[simp]
theorem firstEdge?_nil : (nil : DynamicWalk G u u).firstEdge? = none := rfl

@[simp]
theorem lastEdge?_nil : (nil : DynamicWalk G u u).lastEdge? = none := rfl

/-- Predicate characterizing zero-length `DynamicWalk`s across arbitrary endpoints. -/
inductive Nil : ∀ {u v : V}, DynamicWalk G u v → Prop
  | nil {u : V} : Nil (.nil : DynamicWalk G u u)

@[simp]
theorem nil_nil : (nil : DynamicWalk G u u).Nil := .nil

@[simp]
theorem not_nil_cons (es : List E) (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    ¬ (cons es hne hlink rest).Nil := fun h ↦ by cases h

theorem Nil.eq_nil {u : V} {W : DynamicWalk G u u} (h : W.Nil) : W = .nil := by
  cases h; rfl

theorem not_nil_iff_length_pos {u v : V} (W : DynamicWalk G u v) : ¬ W.Nil ↔ 0 < W.length := by
  cases W <;> simp

@[simp]
theorem edgesAttach_eq_nil_iff {u v : V} (W : DynamicWalk G u v) :
    W.edgesAttach = [] ↔ W.Nil := by
  cases W with
  | nil => simp
  | cons es hne hlink rest =>
    cases es with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp [edgesAttach]

theorem edgesAttach_ne_nil_iff {u v : V} (W : DynamicWalk G u v) :
    W.edgesAttach ≠ [] ↔ ¬ W.Nil :=
  W.edgesAttach_eq_nil_iff.not

@[simp]
theorem firstEdge?_isSome_iff_not_nil {u v : V} (W : DynamicWalk G u v) :
    W.firstEdge?.isSome ↔ ¬ W.Nil := by
  rw [firstEdge?, Option.isSome_iff_ne_none, ne_eq, List.head?_eq_none_iff,
    edgesAttach_eq_nil_iff]

@[simp]
theorem lastEdge?_isSome_iff_not_nil {u v : V} (W : DynamicWalk G u v) :
    W.lastEdge?.isSome ↔ ¬ W.Nil := by
  rw [lastEdge?, Option.isSome_iff_ne_none, ne_eq, List.getLast?_eq_none_iff,
    edgesAttach_eq_nil_iff]

theorem firstEdge?_cons_eq {es : List E} (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    (cons es hne hlink rest).firstEdge? =
      some ⟨es.head hne, (hlink _ (List.head_mem hne)).edge_mem⟩ := by
  cases es with
  | nil => exact (hne rfl).elim
  | cons e es' => simp [firstEdge?, edgesAttach]

/-- Convert a standard `Graph.Walk G u v` into a `0`-change `DynamicWalk G u v`. -/
@[expose]
def ofWalk : ∀ {u v : V}, G.Walk u v → DynamicWalk G u v
  | _, _, .nil => .nil
  | _, _, .cons e h p => .cons [e] (List.cons_ne_nil _ _) (fun _ he ↦ by
    simp only [List.mem_singleton] at he; exact he ▸ h) (ofWalk p)

@[simp]
theorem length_ofWalk {u v : V} (p : G.Walk u v) : (ofWalk p).length = p.length := by
  induction p <;> simp [ofWalk, *]

@[simp]
theorem support_ofWalk {u v : V} (p : G.Walk u v) : (ofWalk p).support = p.support := by
  induction p <;> simp [ofWalk, *]

@[simp]
theorem edges_ofWalk {u v : V} (p : G.Walk u v) : (ofWalk p).edges = p.edges := by
  induction p <;> simp [ofWalk, *]

@[simp]
theorem edgesAttach_ofWalk {u v : V} (p : G.Walk u v) :
    (ofWalk p).edgesAttach = p.edgesAttach := by
  induction p with
  | nil => simp [ofWalk]
  | cons e h p ih => simp [ofWalk, ih]

@[simp]
theorem changes_ofWalk {u v : V} (p : G.Walk u v) : (ofWalk p).changes = 0 := by
  induction p <;> simp [ofWalk, *]

@[simp]
theorem ofWalk_nil_iff {u v : V} (p : G.Walk u v) :
    (ofWalk p).Nil ↔ p.Nil := by
  cases p <;> simp [ofWalk]

/-- Every vertex in `W.support` belongs to `V(G)` whenever `¬ W.Nil`. -/
theorem support_subset_vertexSet_of_not_nil {u v : V} (W : DynamicWalk G u v)
    (hne : ¬ W.Nil) : ∀ x ∈ W.support, x ∈ V(G) := by
  induction W with
  | nil => exact (hne .nil).elim
  | @cons a b c es hes hlink rest ih =>
    intro x hx
    cases es with
    | nil => exact (hes rfl).elim
    | cons e _ =>
      have hab : G.IsLink e a b := hlink e List.mem_cons_self
      simp only [support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx_rest
      · exact hab.left_mem
      · cases rest with
        | nil =>
          simp only [support_nil, List.mem_singleton] at hx_rest
          exact hx_rest ▸ hab.right_mem
        | cons _ _ _ _ => exact ih (not_nil_cons _ _ _ _) x hx_rest

/-- A `DynamicWalk` is a *dynamic $H$-walk* if at every intermediate vertex `vᵢ₊₁`
(`0 ≤ i ≤ n - 2`), the color of the last edge entering `vᵢ₊₁` and the color of the first edge
leaving `vᵢ₊₁` are adjacent in `H`. -/
@[expose]
def IsDynamicHWalk (H : LoopedGraph C) (c : E(G) → C) :
    ∀ {u v : V}, DynamicWalk G u v → Prop
  | _, _, .nil => True
  | _, _, .cons es hne hlink rest =>
    rest.IsDynamicHWalk H c ∧
      ∀ e ∈ rest.firstEdge?,
        H.Adj (c ⟨es.getLast hne, (hlink _ (List.getLast_mem hne)).edge_mem⟩) (c e)

@[simp]
theorem isDynamicHWalk_nil (H : LoopedGraph C) (c : E(G) → C) :
    (nil : DynamicWalk G u u).IsDynamicHWalk H c := trivial

@[simp]
theorem isDynamicHWalk_cons (H : LoopedGraph C) (c : E(G) → C) (es : List E)
    (hne : es ≠ []) (hlink : ∀ e ∈ es, G.IsLink e u w) (rest : DynamicWalk G w z) :
    (cons es hne hlink rest).IsDynamicHWalk H c ↔
      rest.IsDynamicHWalk H c ∧
        ∀ e ∈ rest.firstEdge?,
          H.Adj (c ⟨es.getLast hne, (hlink _ (List.getLast_mem hne)).edge_mem⟩) (c e) :=
  Iff.rfl

/-- Concatenate two `DynamicWalk`s. -/
@[expose]
def append : ∀ {u v w : V}, DynamicWalk G u v → DynamicWalk G v w → DynamicWalk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons es hne hlink rest, q => .cons es hne hlink (rest.append q)

@[simp]
theorem start_mem_support {u v : V} (W : DynamicWalk G u v) : u ∈ W.support := by
  cases W <;> simp

@[simp]
theorem end_mem_support {u v : V} (W : DynamicWalk G u v) : v ∈ W.support := by
  induction W with
  | nil => simp
  | cons _ _ _ _ ih => simp [ih]

@[simp]
theorem support_ne_nil {u v : V} (W : DynamicWalk G u v) : W.support ≠ [] := by
  cases W <;> simp

@[simp]
theorem length_support {u v : V} (W : DynamicWalk G u v) : W.support.length = W.length + 1 := by
  induction W with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih, Nat.add_assoc]

@[simp]
theorem support_append (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).support = W₁.support ++ W₂.support.tail := by
  induction W₁ with
  | nil => cases W₂ <;> simp [append]
  | cons _ _ _ _ ih => simp [append, ih]

@[simp]
theorem length_append (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).length = W₁.length + W₂.length := by
  induction W₁ with
  | nil => simp [append]
  | cons _ _ _ _ ih => simp [append, ih]; omega

@[simp]
theorem edges_append (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).edges = W₁.edges ++ W₂.edges := by
  induction W₁ with
  | nil => rfl
  | cons _ _ _ _ ih => simp [append, ih, List.append_assoc]

@[simp]
theorem edgesAttach_append (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).edgesAttach = W₁.edgesAttach ++ W₂.edgesAttach := by
  induction W₁ with
  | nil => rfl
  | cons _ _ _ _ ih => simp [append, edgesAttach, ih, List.append_assoc]

@[simp]
theorem changes_append (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).changes = W₁.changes + W₂.changes := by
  induction W₁ with
  | nil => simp [append]
  | cons _ _ _ _ ih => simp [append, ih]; omega

@[simp]
theorem firstEdge?_append (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).firstEdge? = W₁.firstEdge?.or W₂.firstEdge? := by
  simp only [firstEdge?, edgesAttach_append, List.head?_append]

@[simp]
theorem lastEdge?_append (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).lastEdge? = W₂.lastEdge?.or W₁.lastEdge? := by
  simp only [lastEdge?, edgesAttach_append, List.getLast?_append]

@[simp]
theorem ofWalk_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    ofWalk (p.append q) = (ofWalk p).append (ofWalk q) := by
  induction p with
  | nil => simp [ofWalk, append]
  | cons e h p ih => simp [ofWalk, append, ih]

private lemma getLast?_attachWith {α : Type*} (l : List α) (hne : l ≠ [])
    {p : α → Prop} (hp : ∀ x ∈ l, p x) :
    (l.attachWith p hp).getLast? = some ⟨l.getLast hne, hp _ (List.getLast_mem hne)⟩ := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simpa using ih (List.cons_ne_nil _ _) (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))

theorem lastEdge?_cons_nil {es : List E} (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) :
    (cons es hne hlink .nil).lastEdge? =
      some ⟨es.getLast hne, (hlink _ (List.getLast_mem hne)).edge_mem⟩ := by
  rw [lastEdge?, edgesAttach_cons, edgesAttach_nil, List.append_nil]
  exact getLast?_attachWith es hne _

theorem lastEdge?_cons_of_not_nil {es : List E} (hne : es ≠ [])
    (hlink : ∀ e ∈ es, G.IsLink e u w) {rest : DynamicWalk G w z} (hrest : ¬ rest.Nil) :
    (cons es hne hlink rest).lastEdge? = rest.lastEdge? := by
  rw [lastEdge?, edgesAttach_cons,
    List.getLast?_append_of_ne_nil _ ((edgesAttach_ne_nil_iff _).mpr hrest)]
  rfl

/-- Concatenating two dynamic $H$-walks produces a dynamic $H$-walk when the last edge of the first
and the first edge of the second have $H$-adjacent colors. -/
theorem isDynamicHWalk_append {H : LoopedGraph C} {c : E(G) → C}
    (W₁ : DynamicWalk G u v) (W₂ : DynamicWalk G v w) :
    (W₁.append W₂).IsDynamicHWalk H c ↔
      W₁.IsDynamicHWalk H c ∧ W₂.IsDynamicHWalk H c ∧
        (∀ a ∈ W₁.lastEdge?, ∀ b ∈ W₂.firstEdge?, H.Adj (c a) (c b)) := by
  induction W₁ with
  | nil => simp [append]
  | cons es hne hlink rest ih =>
    simp only [append, isDynamicHWalk_cons, ih, firstEdge?_append]
    cases rest with
    | nil =>
      simp only [isDynamicHWalk_nil, firstEdge?_nil, lastEdge?_cons_nil,
        Option.mem_def, Option.some.injEq, forall_eq', true_and]
      tauto
    | cons es' hne' hlink' rest' =>
      have hne_r : ¬ (cons es' hne' hlink' rest').Nil := not_nil_cons _ _ _ _
      obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp
        ((firstEdge?_isSome_iff_not_nil _).mpr hne_r)
      obtain ⟨e₁, he₁⟩ := Option.isSome_iff_exists.mp
        ((lastEdge?_isSome_iff_not_nil _).mpr hne_r)
      have hlast_eq : (cons es hne hlink (cons es' hne' hlink' rest')).lastEdge? = some e₁ :=
        (lastEdge?_cons_of_not_nil hne hlink hne_r).trans he₁
      rw [he₀, he₁, hlast_eq]
      simp only [Option.some_or, Option.mem_def, Option.some.injEq, forall_eq']
      tauto

/-- A closed dynamic $H$-walk (from `u` to `u`, nonempty, with wrap-around $H$-adjacency between
last and first edges). -/
@[expose]
def IsClosedDynamicHWalk (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u u) : Prop :=
  W ≠ .nil ∧ W.IsDynamicHWalk H c ∧
    ∀ a ∈ W.lastEdge?, ∀ b ∈ W.firstEdge?, H.Adj (c a) (c b)

/-- Definitional expansion of `DynamicWalk.IsClosedDynamicHWalk`. -/
theorem isClosedDynamicHWalk_def (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u u) :
    W.IsClosedDynamicHWalk H c ↔
      W ≠ .nil ∧ W.IsDynamicHWalk H c ∧
        ∀ a ∈ W.lastEdge?, ∀ b ∈ W.firstEdge?, H.Adj (c a) (c b) := Iff.rfl

/-- A dynamic $H$-trail is a dynamic $H$-walk that repeats no edges. -/
@[expose]
def IsDynamicHTrail (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u v) : Prop :=
  W.edges.Nodup ∧ W.IsDynamicHWalk H c

/-- Definitional expansion of `DynamicWalk.IsDynamicHTrail`. -/
theorem isDynamicHTrail_def (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u v) :
    W.IsDynamicHTrail H c ↔ W.edges.Nodup ∧ W.IsDynamicHWalk H c := Iff.rfl

/-- A dynamic $H$-path is a dynamic $H$-walk that repeats no vertices (and no edges within a
parallel step). -/
@[expose]
def IsDynamicHPath (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u v) : Prop :=
  W.support.Nodup ∧ W.edges.Nodup ∧ W.IsDynamicHWalk H c

/-- Definitional expansion of `DynamicWalk.IsDynamicHPath`. -/
theorem isDynamicHPath_def (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u v) :
    W.IsDynamicHPath H c ↔ W.support.Nodup ∧ W.edges.Nodup ∧ W.IsDynamicHWalk H c := Iff.rfl

/-- A dynamic $H$-cycle is a closed dynamic $H$-walk that repeats no edges and repeats no vertices
except its base vertex. -/
@[expose]
def IsDynamicHCycle (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u u) : Prop :=
  W.IsClosedDynamicHWalk H c ∧ W.edges.Nodup ∧ W.support.tail.Nodup

/-- Definitional expansion of `DynamicWalk.IsDynamicHCycle`. -/
theorem isDynamicHCycle_def (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u u) :
    W.IsDynamicHCycle H c ↔
      W.IsClosedDynamicHWalk H c ∧ W.edges.Nodup ∧ W.support.tail.Nodup := Iff.rfl

/-- A `DynamicWalk` is *spanning* in `G` if its vertex support contains all vertices of `G`. -/
@[expose]
def IsSpanning (W : DynamicWalk G u v) : Prop := ∀ x ∈ V(G), x ∈ W.support

/-- Definitional expansion of `DynamicWalk.IsSpanning`. -/
theorem isSpanning_def (W : DynamicWalk G u v) :
    W.IsSpanning ↔ ∀ x ∈ V(G), x ∈ W.support := Iff.rfl

/-- A `DynamicWalk` is an $H$-walk iff it is a dynamic $H$-walk with zero changes. -/
@[expose]
def IsHWalk (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u v) : Prop :=
  W.IsDynamicHWalk H c ∧ W.changes = 0

/-- Definitional expansion of `DynamicWalk.IsHWalk`. -/
theorem isHWalk_def (H : LoopedGraph C) (c : E(G) → C) (W : DynamicWalk G u v) :
    W.IsHWalk H c ↔ W.IsDynamicHWalk H c ∧ W.changes = 0 := Iff.rfl

end DynamicWalk

end DynamicWalks

section GraphWalkHWalk

variable {V E C : Type*} {G : Graph V E}

/-- A multigraph walk `p : G.Walk u v` is an *$H$-walk* under `c : E(G) → C` if consecutive
traversed edges have $H$-adjacent colors. -/
@[expose]
def isHWalk {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) : Prop :=
  (p.edgesAttach.map c).IsChain H.Adj

/-- Definitional expansion of `isHWalk`. -/
theorem isHWalk_def {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) :
    isHWalk p H c = (p.edgesAttach.map c).IsChain H.Adj := rfl

@[simp]
theorem isHWalk_nil {u : V} (H : LoopedGraph C) (c : E(G) → C) :
    isHWalk (Graph.Walk.nil : G.Walk u u) H c := by
  simp [isHWalk]

@[simp]
theorem isHWalk_cons {u w v : V} (e : E) (h : G.IsLink e u w) (p : G.Walk w v)
    (H : LoopedGraph C) (c : E(G) → C) :
    isHWalk (.cons e h p) H c ↔
      (∀ f ∈ p.edgesAttach.head?, H.Adj (c ⟨e, h.edge_mem⟩) (c f)) ∧ isHWalk p H c := by
  rw [isHWalk, Graph.Walk.edgesAttach_cons, List.map_cons, List.isChain_cons]
  have hhead : (p.edgesAttach.map c).head? = p.edgesAttach.head?.map c := List.head?_map
  rw [hhead]
  simp only [Option.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

/-- Concatenating two $H$-walks produces an $H$-walk iff the colors of the meeting edges are
adjacent in `H`. -/
theorem isHWalk_append {u w v : V} (p : G.Walk u w) (q : G.Walk w v)
    (H : LoopedGraph C) (c : E(G) → C) :
    isHWalk (p.append q) H c ↔
      isHWalk p H c ∧ isHWalk q H c ∧
        (∀ a ∈ p.edgesAttach.getLast?, ∀ b ∈ q.edgesAttach.head?, H.Adj (c a) (c b)) := by
  have hatt : (p.append q).edgesAttach = p.edgesAttach ++ q.edgesAttach := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    simp [List.map_append]
  rw [isHWalk, isHWalk, isHWalk, hatt, List.map_append, List.isChain_append, List.getLast?_map,
    List.head?_map]
  simp only [Option.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Reversing an $H$-walk preserves being an $H$-walk. -/
@[simp]
theorem isHWalk_reverse {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) :
    isHWalk p.reverse H c ↔ isHWalk p H c := by
  have hatt : p.reverse.edgesAttach = p.edgesAttach.reverse := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    simp
  rw [isHWalk, isHWalk, hatt, List.map_reverse, List.isChain_reverse]
  constructor
  · intro h; exact h.imp fun _ _ hab ↦ H.adj_symm hab
  · intro h; exact h.imp fun _ _ hab ↦ H.adj_symm hab

/-- Converting `p : G.Walk u v` to `DynamicWalk.ofWalk p` matches `isHWalk` and `IsDynamicHWalk`. -/
theorem isDynamicHWalk_ofWalk_iff {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) :
    (DynamicWalk.ofWalk p).IsDynamicHWalk H c ↔ isHWalk p H c := by
  induction p with
  | nil => simp [DynamicWalk.ofWalk]
  | cons e h p ih =>
    simp only [DynamicWalk.ofWalk, DynamicWalk.isDynamicHWalk_cons, isHWalk_cons,
      DynamicWalk.firstEdge?, DynamicWalk.edgesAttach_ofWalk]
    rw [ih, and_comm]
    rfl

/-- A nonempty closed `Graph.Walk` whose edges form a cyclic $H$-chain is a closed $H$-walk. -/
@[expose]
def isClosedHWalk {u : V} (p : G.Walk u u) (H : LoopedGraph C) (c : E(G) → C) : Prop :=
  p ≠ .nil ∧ isHWalk p H c ∧
    ∀ a ∈ p.edgesAttach.getLast?, ∀ b ∈ p.edgesAttach.head?, H.Adj (c a) (c b)

/-- Definitional expansion of `isClosedHWalk`. -/
theorem isClosedHWalk_def {u : V} (p : G.Walk u u) (H : LoopedGraph C) (c : E(G) → C) :
    isClosedHWalk p H c ↔
      p ≠ .nil ∧ isHWalk p H c ∧
        ∀ a ∈ p.edgesAttach.getLast?, ∀ b ∈ p.edgesAttach.head?, H.Adj (c a) (c b) := Iff.rfl

/-- A multigraph walk is an *$H$-trail* if it is both a trail and an $H$-walk. -/
@[expose]
def isHTrail {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) : Prop :=
  p.IsTrail ∧ isHWalk p H c

/-- Definitional expansion of `isHTrail`. -/
theorem isHTrail_def {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) :
    isHTrail p H c ↔ p.IsTrail ∧ isHWalk p H c := Iff.rfl

/-- A multigraph walk is an *$H$-path* if it is both a path and an $H$-walk. -/
@[expose]
def isHPath {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) : Prop :=
  p.IsPath ∧ isHWalk p H c

/-- Definitional expansion of `isHPath`. -/
theorem isHPath_def {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) :
    isHPath p H c ↔ p.IsPath ∧ isHWalk p H c := Iff.rfl

/-- Reversing an $H$-path yields an $H$-path. -/
@[simp]
theorem isHPath_reverse {u v : V} (p : G.Walk u v) (H : LoopedGraph C) (c : E(G) → C) :
    isHPath p.reverse H c ↔ isHPath p H c := by
  simp [isHPath_def]

/-- A closed multigraph walk is an *$H$-cycle* if it is a cycle and a closed $H$-walk. -/
@[expose]
def isHCycle {u : V} (p : G.Walk u u) (H : LoopedGraph C) (c : E(G) → C) : Prop :=
  p.IsCycle ∧ isClosedHWalk p H c

/-- Definitional expansion of `isHCycle`. -/
theorem isHCycle_def {u : V} (p : G.Walk u u) (H : LoopedGraph C) (c : E(G) → C) :
    isHCycle p H c ↔ p.IsCycle ∧ isClosedHWalk p H c := Iff.rfl

/-- Every `Graph.Walk` $H$-path yields a `DynamicWalk` dynamic $H$-path with `0` changes. -/
theorem isHPath_to_dynamic {u v : V} {p : G.Walk u v} {H : LoopedGraph C} {c : E(G) → C}
    (hp : isHPath p H c) :
    (DynamicWalk.ofWalk p).IsDynamicHPath H c ∧ (DynamicWalk.ofWalk p).changes = 0 :=
  ⟨⟨by simpa using hp.1.support_nodup, by simpa using ((Graph.Walk.isTrail_def p).mp hp.1.isTrail),
      (isDynamicHWalk_ofWalk_iff p H c).mpr hp.2⟩,
    DynamicWalk.changes_ofWalk p⟩

/-- Every `Graph.Walk` $H$-cycle yields a `DynamicWalk` dynamic $H$-cycle with `0` changes. -/
theorem isHCycle_to_dynamic {u : V} {p : G.Walk u u} {H : LoopedGraph C} {c : E(G) → C}
    (hp : isHCycle p H c) :
    (DynamicWalk.ofWalk p).IsDynamicHCycle H c ∧ (DynamicWalk.ofWalk p).changes = 0 := by
  refine ⟨⟨⟨fun h ↦ hp.1.ne_nil (((DynamicWalk.ofWalk_nil_iff p).mp (h ▸ .nil)).eq_nil),
    (isDynamicHWalk_ofWalk_iff p H c).mpr hp.2.2.1, ?_⟩,
    by simpa using ((Graph.Walk.isTrail_def p).mp hp.1.isTrail),
    by simpa using hp.1.support_tail_nodup⟩, DynamicWalk.changes_ofWalk p⟩
  intro a ha b hb
  rw [DynamicWalk.lastEdge?, DynamicWalk.edgesAttach_ofWalk] at ha
  rw [DynamicWalk.firstEdge?, DynamicWalk.edgesAttach_ofWalk] at hb
  exact hp.2.2.2 a ha b hb

/-- A `Graph.Walk` $H$-trail yielding a `DynamicWalk` dynamic $H$-trail with `0` changes. -/
theorem isHTrail_to_dynamic {u v : V} {p : G.Walk u v} {H : LoopedGraph C} {c : E(G) → C}
    (hp : isHTrail p H c) :
    (DynamicWalk.ofWalk p).IsDynamicHTrail H c ∧ (DynamicWalk.ofWalk p).changes = 0 :=
  ⟨⟨by simpa using ((Graph.Walk.isTrail_def p).mp hp.1),
      (isDynamicHWalk_ofWalk_iff p H c).mpr hp.2⟩,
    DynamicWalk.changes_ofWalk p⟩

/-- A closed `Graph.Walk` $H$-trail yields a closed `DynamicWalk` dynamic $H$-trail with `0`
changes. -/
theorem isClosedHWalk_to_dynamic {u : V} {p : G.Walk u u} {H : LoopedGraph C} {c : E(G) → C}
    (hp : isClosedHWalk p H c) :
    (DynamicWalk.ofWalk p).IsClosedDynamicHWalk H c ∧ (DynamicWalk.ofWalk p).changes = 0 := by
  refine ⟨⟨fun h ↦ hp.1 (((DynamicWalk.ofWalk_nil_iff p).mp (h ▸ .nil)).eq_nil),
    (isDynamicHWalk_ofWalk_iff p H c).mpr hp.2.1, ?_⟩, DynamicWalk.changes_ofWalk p⟩
  intro a ha b hb
  rw [DynamicWalk.lastEdge?, DynamicWalk.edgesAttach_ofWalk] at ha
  rw [DynamicWalk.firstEdge?, DynamicWalk.edgesAttach_ofWalk] at hb
  exact hp.2.2 a ha b hb

end GraphWalkHWalk

section AuxiliaryGraphAndDynamicEdgeSet

variable {V E C : Type*} {G : Graph V E}

/-- The simple graph `G_u` (`auxGraph G H c u`) on edges incident to `u`, joining distinct edges
`a` and `b` iff `H.Adj (c a) (c b)` (`main.tex` Section 3). -/
@[expose]
def auxGraph (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u : V) :
    SimpleGraph {e : E(G) // G.Inc e.1 u} where
  Adj a b := a ≠ b ∧ H.Adj (c a.1) (c b.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, H.adj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem auxGraph_adj (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u : V)
    (a b : {e : E(G) // G.Inc e.1 u}) :
    (auxGraph G H c u).Adj a b ↔ a ≠ b ∧ H.Adj (c a.1) (c b.1) := Iff.rfl

/-- A simple graph `S` is *complete `k`-partite* if its vertices partition onto `Fin k` with
nonempty parts such that two vertices are adjacent iff they lie in different parts. -/
@[expose]
def IsCompleteKPartite {W : Type*} (S : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ P : W → Fin k, Function.Surjective P ∧ ∀ a b : W, S.Adj a b ↔ P a ≠ P b

/-- Definitional expansion of `IsCompleteKPartite`. -/
theorem isCompleteKPartite_def {W : Type*} (S : SimpleGraph W) (k : ℕ) :
    IsCompleteKPartite S k ↔
      ∃ P : W → Fin k, Function.Surjective P ∧ ∀ a b : W, S.Adj a b ↔ P a ≠ P b := Iff.rfl

/-- Every complete `k`-partite graph is `SimpleGraph.IsCompleteMultipartite`. -/
theorem IsCompleteKPartite.isCompleteMultipartite {W : Type*} {S : SimpleGraph W} {k : ℕ}
    (h : IsCompleteKPartite S k) : S.IsCompleteMultipartite := by
  obtain ⟨P, _, hP⟩ := h
  refine ⟨fun a b c hab hbc hac ↦ ?_⟩
  rw [hP] at hab hbc hac
  push Not at hab hbc
  exact hac (hab.trans hbc)

/-- In a complete multipartite simple graph, any vertex is adjacent to at least one endpoint of any
edge. -/
theorem isCompleteMultipartite_adj_or_adj {W : Type*} {S : SimpleGraph W}
    (hS : S.IsCompleteMultipartite) {a b : W} (hab : S.Adj a b) (e : W) :
    S.Adj e a ∨ S.Adj e b := by
  by_contra hnot
  push Not at hnot
  exact (hS.trans a e b (fun h ↦ hnot.1 h.symm) hnot.2) hab

/-- For a finite graph `S`, `IsCompleteKPartite S k` agrees with having an isomorphism to
`completeMultipartiteGraph (fun i : Fin k ↦ Fin (p i))` with `k` nonempty parts. -/
theorem isCompleteKPartite_iff_exists_iso_completeMultipartiteGraph {W : Type*} [Finite W]
    (S : SimpleGraph W) (k : ℕ) :
    IsCompleteKPartite S k ↔
      ∃ p : Fin k → ℕ, (∀ i, 1 ≤ p i) ∧
        Nonempty (S ≃g SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (p i))) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  constructor
  · rintro ⟨P, hsurj, hP⟩
    let p : Fin k → ℕ := fun i ↦ Fintype.card {w : W // P w = i}
    have hp : ∀ i, 1 ≤ p i := fun i ↦ by
      obtain ⟨w, hw⟩ := hsurj i
      have : Nonempty {w : W // P w = i} := ⟨⟨w, hw⟩⟩
      exact Fintype.card_pos
    let ePart : ∀ i : Fin k, {w : W // P w = i} ≃ Fin (p i) := fun i ↦ Fintype.equivFin _
    refine ⟨p, hp, ⟨{
      toFun := fun w ↦ ⟨P w, ePart (P w) ⟨w, rfl⟩⟩
      invFun := fun ⟨i, j⟩ ↦ ((ePart i).symm j).1
      left_inv := fun w ↦ by simp
      right_inv := fun ⟨i, j⟩ ↦ by
        have h1 : P ((ePart i).symm j).1 = i := ((ePart i).symm j).2
        refine Sigma.ext h1 ?_
        have hgen : ∀ (i' : Fin k) (hi : i' = i) (y' : {w : W // P w = i'}),
            y'.1 = ((ePart i).symm j).1 → HEq (ePart i' y') j := by
          rintro _ rfl y' hy
          rw [Subtype.ext hy, Equiv.apply_symm_apply]
        exact hgen _ h1 _ rfl
      map_rel_iff' := fun {a b} ↦ by
        change (SimpleGraph.completeMultipartiteGraph
          (fun i : Fin k ↦ Fin (p i))).Adj
          ⟨P a, ePart (P a) ⟨a, rfl⟩⟩ ⟨P b, ePart (P b) ⟨b, rfl⟩⟩ ↔ S.Adj a b
        exact (hP a b).symm }⟩⟩
  · rintro ⟨p, hp, ⟨e⟩⟩
    refine ⟨fun w ↦ (e w).1, fun i ↦ ?_, fun a b ↦ ?_⟩
    · obtain ⟨w, hw⟩ := e.surjective ⟨i, ⟨0, hp i⟩⟩
      exact ⟨w, congrArg Sigma.fst hw⟩
    · exact e.map_rel_iff.symm

/-- Neighborhood `N_H(x)` of a vertex `x : C` in a `LoopedGraph C`. -/
@[expose]
def loopedNeighborSet (H : LoopedGraph C) (x : C) : Set C := {y : C | H.Adj x y}

@[simp]
theorem mem_loopedNeighborSet (H : LoopedGraph C) (x y : C) :
    y ∈ loopedNeighborSet H x ↔ H.Adj x y := Iff.rfl

/-- Verbatim paper definition (`main.tex` Section 3): `E_{uv}` is a *dynamic edge set* iff there
exist `e, f ∈ E_{uv}` whose `H`-neighborhoods `N_H(c(e))` and `N_H(c(f))` are distinct and
incomparable (`¬ (N_H(c(e)) ⊆ N_H(c(f)))` and `¬ (N_H(c(f)) ⊆ N_H(c(e)))`). -/
@[expose]
def IsDynamicEdgeSet (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C)
    (u v : V) : Prop :=
  ∃ e f : E(G), G.IsLink e.1 u v ∧ G.IsLink f.1 u v ∧
    let Ne := loopedNeighborSet H (c e)
    let Nf := loopedNeighborSet H (c f)
    Ne ≠ Nf ∧ ¬ (Ne ⊆ Nf) ∧ ¬ (Nf ⊆ Ne)

/-- Definitional expansion of `IsDynamicEdgeSet`. -/
theorem isDynamicEdgeSet_def (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C)
    (u v : V) :
    IsDynamicEdgeSet G H c u v ↔
      ∃ e f : E(G), G.IsLink e.1 u v ∧ G.IsLink f.1 u v ∧
        let Ne := loopedNeighborSet H (c e)
        let Nf := loopedNeighborSet H (c f)
        Ne ≠ Nf ∧ ¬ (Ne ⊆ Nf) ∧ ¬ (Nf ⊆ Ne) := Iff.rfl

/-- Repaired *adjacent-dynamic edge set* predicate: `E_{uv}` contains two distinct edges `e ≠ f`
whose colors are adjacent in `H`. -/
@[expose]
def IsAdjDynamicEdgeSet (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C)
    (u v : V) : Prop :=
  ∃ e f : E(G), e ≠ f ∧ G.IsLink e.1 u v ∧ G.IsLink f.1 u v ∧ H.Adj (c e) (c f)

/-- Definitional expansion of `IsAdjDynamicEdgeSet`. -/
theorem isAdjDynamicEdgeSet_def (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C)
    (u v : V) :
    IsAdjDynamicEdgeSet G H c u v ↔
      ∃ e f : E(G), e ≠ f ∧ G.IsLink e.1 u v ∧ G.IsLink f.1 u v ∧ H.Adj (c e) (c f) := Iff.rfl

theorem IsDynamicEdgeSet.symm {H : LoopedGraph C} {c : E(G) → C} {u v : V}
    (h : IsDynamicEdgeSet G H c u v) : IsDynamicEdgeSet G H c v u := by
  obtain ⟨e, f, he, hf, hN⟩ := h
  exact ⟨e, f, he.symm, hf.symm, hN⟩

theorem isDynamicEdgeSet_comm (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u v : V) :
    IsDynamicEdgeSet G H c u v ↔ IsDynamicEdgeSet G H c v u :=
  ⟨IsDynamicEdgeSet.symm, IsDynamicEdgeSet.symm⟩

theorem IsAdjDynamicEdgeSet.symm {H : LoopedGraph C} {c : E(G) → C} {u v : V}
    (h : IsAdjDynamicEdgeSet G H c u v) : IsAdjDynamicEdgeSet G H c v u := by
  obtain ⟨e, f, hne, he, hf, hadj⟩ := h
  exact ⟨e, f, hne, he.symm, hf.symm, hadj⟩

theorem isAdjDynamicEdgeSet_comm (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u v : V) :
    IsAdjDynamicEdgeSet G H c u v ↔ IsAdjDynamicEdgeSet G H c v u :=
  ⟨IsAdjDynamicEdgeSet.symm, IsAdjDynamicEdgeSet.symm⟩

theorem isDynamicEdgeSet_not_self [G.Loopless] (H : LoopedGraph C) (c : E(G) → C) (u : V) :
    ¬ IsDynamicEdgeSet G H c u u := by
  rintro ⟨e, -, he, -⟩
  exact G.not_isLoopAt e.1 u he

theorem isAdjDynamicEdgeSet_not_self [G.Loopless] (H : LoopedGraph C) (c : E(G) → C) (u : V) :
    ¬ IsAdjDynamicEdgeSet G H c u u := by
  rintro ⟨e, -, -, he, -⟩
  exact G.not_isLoopAt e.1 u he

/-- When `H` is loopless and complete multipartite, `IsDynamicEdgeSet` and `IsAdjDynamicEdgeSet`
coincide identically. -/
theorem isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite
    (H : LoopedGraph C) (hloop : H.loopSet = ∅) (hcm : H.toSimpleGraph.IsCompleteMultipartite)
    (c : E(G) → C) (u v : V) :
    IsDynamicEdgeSet G H c u v ↔ IsAdjDynamicEdgeSet G H c u v := by
  have hirr : ∀ x : C, ¬ H.Adj x x := fun x hx ↦ by
    have hx' : x ∈ H.loopSet := hx
    rw [hloop] at hx'
    exact hx'
  constructor
  · rintro ⟨e, f, he, hf, hne, hsub1, -⟩
    have hce_ne : c e ≠ c f := fun h ↦ hne (by rw [h])
    have he_ne : e ≠ f := fun h ↦ hce_ne (congrArg c h)
    refine ⟨e, f, he_ne, he, hf, ?_⟩
    by_contra hnot
    obtain ⟨w, hw_e, hw_f⟩ := Set.not_subset.mp hsub1
    have hwe : w ≠ c e := fun h ↦ hirr _ (h ▸ hw_e)
    have h1 : ¬ H.toSimpleGraph.Adj (c e) (c f) := fun h ↦ hnot h.1
    have h2 : ¬ H.toSimpleGraph.Adj (c f) w := fun h ↦ hw_f h.1
    exact absurd ⟨hw_e, hwe.symm⟩ (hcm.trans (c e) (c f) w h1 h2)
  · rintro ⟨e, f, -, he, hf, hadj⟩
    refine ⟨e, f, he, hf, ?_, ?_, ?_⟩
    · intro heq
      have hf_in : c f ∈ loopedNeighborSet H (c e) := hadj
      rw [heq] at hf_in
      exact hirr (c f) hf_in
    · intro hsub
      exact hirr (c f) (hsub hadj)
    · intro hsub
      exact hirr (c e) (hsub (H.adj_symm hadj))

/-- Dynamic neighbors of `u` under the verbatim `IsDynamicEdgeSet` predicate. -/
@[expose]
def dynamicNeighbors (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u : V) : Set V :=
  {v : V | IsDynamicEdgeSet G H c u v}

/-- Dynamic degree `δ_{dym}(u)` under the verbatim `IsDynamicEdgeSet` predicate. -/
@[expose]
noncomputable def dynamicDegree (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u : V) : ℕ :=
  (dynamicNeighbors G H c u).ncard

/-- Definitional expansion of `dynamicDegree`. -/
theorem dynamicDegree_def (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u : V) :
    dynamicDegree G H c u = (dynamicNeighbors G H c u).ncard := rfl

/-- Dynamic simple graph `G_{dym}` on `V(G)` under the verbatim `IsDynamicEdgeSet` predicate. -/
@[expose]
def dynamicGraph (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) : SimpleGraph V(G) where
  Adj u v := u ≠ v ∧ IsDynamicEdgeSet G H c u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Dynamic neighbors of `u` under `IsAdjDynamicEdgeSet`. -/
@[expose]
def adjDynamicNeighbors (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u : V) : Set V :=
  {v : V | IsAdjDynamicEdgeSet G H c u v}

/-- Adjacent-dynamic degree `δ_{dym}^*(u)` under `IsAdjDynamicEdgeSet`. -/
@[expose]
noncomputable def adjDynamicDegree (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C)
    (u : V) : ℕ :=
  (adjDynamicNeighbors G H c u).ncard

/-- Definitional expansion of `adjDynamicDegree`. -/
theorem adjDynamicDegree_def (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u : V) :
    adjDynamicDegree G H c u = (adjDynamicNeighbors G H c u).ncard := rfl

/-- Adjacent-dynamic simple graph `G_{dym}^*` on `V(G)` under `IsAdjDynamicEdgeSet`. -/
@[expose]
def adjDynamicGraph (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) : SimpleGraph V(G) where
  Adj u v := u ≠ v ∧ IsAdjDynamicEdgeSet G H c u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem mem_dynamicNeighbors (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u v : V) :
    v ∈ dynamicNeighbors G H c u ↔ IsDynamicEdgeSet G H c u v := Iff.rfl

@[simp]
theorem mem_adjDynamicNeighbors (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u v : V) :
    v ∈ adjDynamicNeighbors G H c u ↔ IsAdjDynamicEdgeSet G H c u v := Iff.rfl

@[simp]
theorem dynamicGraph_adj (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u v : V(G)) :
    (dynamicGraph G H c).Adj u v ↔ u ≠ v ∧ IsDynamicEdgeSet G H c u.1 v.1 := Iff.rfl

@[simp]
theorem adjDynamicGraph_adj (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C) (u v : V(G)) :
    (adjDynamicGraph G H c).Adj u v ↔ u ≠ v ∧ IsAdjDynamicEdgeSet G H c u.1 v.1 := Iff.rfl

/-- Every dynamic neighbor of `u` belongs to `V(G)`. -/
theorem dynamicNeighbors_subset_vertexSet (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C)
    (u : V) : dynamicNeighbors G H c u ⊆ V(G) := by
  rintro v ⟨e, -, he, -⟩
  exact he.right_mem

/-- Every adjacent-dynamic neighbor of `u` belongs to `V(G)`. -/
theorem adjDynamicNeighbors_subset_vertexSet (G : Graph V E) (H : LoopedGraph C) (c : E(G) → C)
    (u : V) : adjDynamicNeighbors G H c u ⊆ V(G) := by
  rintro v ⟨e, -, -, he, -⟩
  exact he.right_mem

/-- Given an incoming edge `e` at `u` and an adjacent-dynamic pair `{u, v}` where `auxGraph` at
`u` is complete multipartite, there is an edge `f` linking `u` to `v` with `f ≠ e` and
`H.Adj (c e) (c f)`. -/
theorem exists_adj_edge_of_isAdjDynamicEdgeSet {H : LoopedGraph C} {c : E(G) → C} {u v : V}
    (hcm : (auxGraph G H c u).IsCompleteMultipartite)
    (huv : IsAdjDynamicEdgeSet G H c u v) (e : E(G)) (he : G.Inc e.1 u) :
    ∃ f : E(G), G.IsLink f.1 u v ∧ e ≠ f ∧ H.Adj (c e) (c f) := by
  obtain ⟨f₁, f₂, hne, hf₁, hf₂, hadj⟩ := huv
  have hadj_aux : (auxGraph G H c u).Adj ⟨f₁, hf₁.inc_left⟩ ⟨f₂, hf₂.inc_left⟩ :=
    ⟨fun h ↦ hne (congrArg Subtype.val h), hadj⟩
  rcases isCompleteMultipartite_adj_or_adj hcm hadj_aux ⟨e, he⟩ with h1 | h2
  · exact ⟨f₁, hf₁, fun h ↦ h1.1 (Subtype.ext h), h1.2⟩
  · exact ⟨f₂, hf₂, fun h ↦ h2.1 (Subtype.ext h), h2.2⟩

/-- If `x` has at least `2` adjacent-dynamic neighbors and `G_x` (`auxGraph G H c x`) is complete
`k`-partite (`3 ≤ k`), then there exist distinct vertices `vₓ ≠ yₓ` (with `vₓ ≠ x` and `yₓ ≠ x`),
`eₓ, fₓ ∈ E_{x vₓ}`, and `gₓ ∈ E_{x yₓ}` lying in three pairwise distinct parts of `G_x`. -/
theorem exists_three_parts_of_two_adjDynamicNeighbors [G.Loopless] {H : LoopedGraph C}
    {c : E(G) → C} {x : V} {k : ℕ} (hk : 3 ≤ k)
    (hpart : IsCompleteKPartite (auxGraph G H c x) k)
    (hdeg : 2 ≤ adjDynamicDegree G H c x) :
    ∃ (v_x y_x : V) (e_x f_x g_x : E(G)),
      v_x ≠ x ∧ y_x ≠ x ∧ v_x ≠ y_x ∧
      G.IsLink e_x.1 x v_x ∧ G.IsLink f_x.1 x v_x ∧ G.IsLink g_x.1 x y_x ∧
      e_x ≠ f_x ∧ H.Adj (c e_x) (c f_x) ∧ H.Adj (c e_x) (c g_x) ∧ H.Adj (c f_x) (c g_x) := by
  obtain ⟨P, hsurj, hP⟩ := hpart
  have hne_dyn : (adjDynamicNeighbors G H c x).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    rw [adjDynamicDegree, hem, Set.ncard_empty] at hdeg
    omega
  obtain ⟨v₁, hv₁⟩ := hne_dyn
  obtain ⟨a₁, b₁, hab_ne, ha₁, hb₁, hab_adj⟩ := hv₁
  have hPab : P ⟨a₁, ha₁.inc_left⟩ ≠ P ⟨b₁, hb₁.inc_left⟩ :=
    (hP _ _).mp ⟨fun h ↦ hab_ne (congrArg Subtype.val h), hab_adj⟩
  have hex_third : ∃ i : Fin k, i ≠ P ⟨a₁, ha₁.inc_left⟩ ∧ i ≠ P ⟨b₁, hb₁.inc_left⟩ := by
    classical
    let S : Finset (Fin k) := {P ⟨a₁, ha₁.inc_left⟩, P ⟨b₁, hb₁.inc_left⟩}
    have hS : S.card < (Finset.univ : Finset (Fin k)).card := by
      have : S.card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, -, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
    exact ⟨i, fun h ↦ hiS (by simp [S, h]), fun h ↦ hiS (by simp [S, h])⟩
  obtain ⟨i₃, hi₃a, hi₃b⟩ := hex_third
  obtain ⟨⟨c₀, hc₀⟩, hc₀P⟩ := hsurj i₃
  obtain ⟨y₀, hy₀⟩ := hc₀
  have hc₀' : G.Inc c₀.1 x := ⟨y₀, hy₀⟩
  by_cases hy₁ : y₀ = v₁
  · have hy₀' : G.IsLink c₀.1 x v₁ := hy₁ ▸ hy₀
    have hex_v₂ : ∃ v₂ ∈ adjDynamicNeighbors G H c x, v₂ ≠ v₁ := by
      by_contra hnot
      push Not at hnot
      have hsub : adjDynamicNeighbors G H c x ⊆ {v₁} := fun w hw ↦ hnot w hw
      have hle := Set.ncard_le_ncard hsub (Set.finite_singleton v₁)
      rw [Set.ncard_singleton] at hle
      rw [adjDynamicDegree_def] at hdeg
      omega
    obtain ⟨v₂, ⟨g, -, -, hg, -⟩, hv₂_ne⟩ := hex_v₂
    have haP : P ⟨a₁, ha₁.inc_left⟩ ≠ P ⟨c₀, hc₀'⟩ := by rw [hc₀P]; exact hi₃a.symm
    have hbP : P ⟨b₁, hb₁.inc_left⟩ ≠ P ⟨c₀, hc₀'⟩ := by rw [hc₀P]; exact hi₃b.symm
    let Pg := P ⟨g, hg.inc_left⟩
    have hpick : ∃ e f : E(G), e ≠ f ∧ G.IsLink e.1 x v₁ ∧ G.IsLink f.1 x v₁ ∧
        H.Adj (c e) (c f) ∧ H.Adj (c e) (c g) ∧ H.Adj (c f) (c g) := by
      by_cases hga : Pg = P ⟨a₁, ha₁.inc_left⟩
      · have hbc_adj : (auxGraph G H c x).Adj ⟨b₁, hb₁.inc_left⟩ ⟨c₀, hc₀'⟩ := (hP _ _).mpr hbP
        have hbg_adj : (auxGraph G H c x).Adj ⟨b₁, hb₁.inc_left⟩ ⟨g, hg.inc_left⟩ :=
          (hP _ _).mpr (fun h ↦ hPab (h.trans hga).symm)
        have hcg_adj : (auxGraph G H c x).Adj ⟨c₀, hc₀'⟩ ⟨g, hg.inc_left⟩ :=
          (hP _ _).mpr (fun h ↦ haP (hga.symm.trans h.symm))
        exact ⟨b₁, c₀, fun h ↦ hbc_adj.1 (Subtype.ext h), hb₁, hy₀', hbc_adj.2, hbg_adj.2,
          hcg_adj.2⟩
      · by_cases hgb : Pg = P ⟨b₁, hb₁.inc_left⟩
        · have hac_adj : (auxGraph G H c x).Adj ⟨a₁, ha₁.inc_left⟩ ⟨c₀, hc₀'⟩ :=
            (hP _ _).mpr haP
          have hag_adj : (auxGraph G H c x).Adj ⟨a₁, ha₁.inc_left⟩ ⟨g, hg.inc_left⟩ :=
            (hP _ _).mpr (fun h ↦ hPab (h.trans hgb))
          have hcg_adj : (auxGraph G H c x).Adj ⟨c₀, hc₀'⟩ ⟨g, hg.inc_left⟩ :=
            (hP _ _).mpr (fun h ↦ hbP (hgb.symm.trans h.symm))
          exact ⟨a₁, c₀, fun h ↦ hac_adj.1 (Subtype.ext h), ha₁, hy₀', hac_adj.2, hag_adj.2,
            hcg_adj.2⟩
        · have hab_aux : (auxGraph G H c x).Adj ⟨a₁, ha₁.inc_left⟩ ⟨b₁, hb₁.inc_left⟩ :=
            (hP _ _).mpr hPab
          have hag_aux : (auxGraph G H c x).Adj ⟨a₁, ha₁.inc_left⟩ ⟨g, hg.inc_left⟩ :=
            (hP _ _).mpr (fun h ↦ hga h.symm)
          have hbg_aux : (auxGraph G H c x).Adj ⟨b₁, hb₁.inc_left⟩ ⟨g, hg.inc_left⟩ :=
            (hP _ _).mpr (fun h ↦ hgb h.symm)
          exact ⟨a₁, b₁, hab_ne, ha₁, hb₁, hab_aux.2, hag_aux.2, hbg_aux.2⟩
    obtain ⟨e_x, f_x, hene, hex, hfx, hef, heg, hfg⟩ := hpick
    exact ⟨v₁, v₂, e_x, f_x, g, hex.ne.symm, hg.ne.symm, hv₂_ne.symm,
      hex, hfx, hg, hene, hef, heg, hfg⟩
  · have hac : (auxGraph G H c x).Adj ⟨a₁, ha₁.inc_left⟩ ⟨c₀, hc₀'⟩ :=
      (hP _ _).mpr (by rw [hc₀P]; exact hi₃a.symm)
    have hbc : (auxGraph G H c x).Adj ⟨b₁, hb₁.inc_left⟩ ⟨c₀, hc₀'⟩ :=
      (hP _ _).mpr (by rw [hc₀P]; exact hi₃b.symm)
    exact ⟨v₁, y₀, a₁, b₁, c₀, ha₁.ne.symm, hy₀.ne.symm, fun h ↦ hy₁ h.symm,
      ha₁, hb₁, hy₀, hab_ne, hab_adj, hac.2, hbc.2⟩

/-- In a loopless finite graph, the vertex degree in `dynamicGraph G H c` equals
`dynamicDegree G H c u.1`. -/
theorem degree_dynamicGraph (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (c : E(G) → C)
    (u : V(G)) [DecidableRel (dynamicGraph G H c).Adj] [Fintype V(G)] :
    (dynamicGraph G H c).degree u = dynamicDegree G H c u.1 := by
  rw [← SimpleGraph.ncard_neighborSet, dynamicDegree]
  symm
  refine Set.ncard_congr (fun v hv ↦ ⟨v, dynamicNeighbors_subset_vertexSet G H c u.1 hv⟩)
    (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
  · rw [SimpleGraph.mem_neighborSet, dynamicGraph_adj]
    exact ⟨fun h ↦ isDynamicEdgeSet_not_self H c u.1 (Subtype.ext_iff.mp h ▸ hv), hv⟩
  · rw [SimpleGraph.mem_neighborSet, dynamicGraph_adj] at hw
    exact ⟨w.1, hw.2, Subtype.eta w _⟩

/-- In a loopless finite graph, the vertex degree in `adjDynamicGraph G H c` equals
`adjDynamicDegree G H c u.1`. -/
theorem degree_adjDynamicGraph (G : Graph V E) [G.Loopless] (H : LoopedGraph C) (c : E(G) → C)
    (u : V(G)) [DecidableRel (adjDynamicGraph G H c).Adj] [Fintype V(G)] :
    (adjDynamicGraph G H c).degree u = adjDynamicDegree G H c u.1 := by
  rw [← SimpleGraph.ncard_neighborSet, adjDynamicDegree]
  symm
  refine Set.ncard_congr (fun v hv ↦ ⟨v, adjDynamicNeighbors_subset_vertexSet G H c u.1 hv⟩)
    (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
  · rw [SimpleGraph.mem_neighborSet, adjDynamicGraph_adj]
    exact ⟨fun h ↦ isAdjDynamicEdgeSet_not_self H c u.1 (Subtype.ext_iff.mp h ▸ hv), hv⟩
  · rw [SimpleGraph.mem_neighborSet, adjDynamicGraph_adj] at hw
    exact ⟨w.1, hw.2, Subtype.eta w _⟩

/-- When `H` is loopless complete multipartite, `dynamicDegree` equals `adjDynamicDegree`. -/
theorem dynamicDegree_eq_adjDynamicDegree (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C) (u : V) :
    dynamicDegree G H c u = adjDynamicDegree G H c u := by
  simp only [dynamicDegree, adjDynamicDegree]
  congr 1
  ext v
  exact isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite H hloop hcm c u v

/-- When `H` is loopless complete multipartite, `dynamicGraph` equals `adjDynamicGraph`. -/
theorem dynamicGraph_eq_adjDynamicGraph (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C) :
    dynamicGraph G H c = adjDynamicGraph G H c := by
  ext u v
  simp only [dynamicGraph_adj, adjDynamicGraph_adj,
    isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite H hloop hcm c u.1 v.1]

/-- **Repaired Observation 1 (`obs1_adjDynamic`)**: when `G_u` (`auxGraph G H c u`) is complete
`k`-partite, `IsAdjDynamicEdgeSet G H c u v` holds iff `E_{uv}` contains two edges lying in
different parts of the partition of `V(G_u)`. -/
theorem obs1_adjDynamic (H : LoopedGraph C) (c : E(G) → C) (u v : V) {k : ℕ}
    (P : {e : E(G) // G.Inc e.1 u} → Fin k)
    (hP : ∀ a b, (auxGraph G H c u).Adj a b ↔ P a ≠ P b) :
    IsAdjDynamicEdgeSet G H c u v ↔
      ∃ (e f : E(G)) (he : G.IsLink e.1 u v) (hf : G.IsLink f.1 u v),
        P ⟨e, he.inc_left⟩ ≠ P ⟨f, hf.inc_left⟩ := by
  constructor
  · rintro ⟨e, f, hne, he, hf, hadj⟩
    refine ⟨e, f, he, hf, (hP ⟨e, he.inc_left⟩ ⟨f, hf.inc_left⟩).mp ?_⟩
    exact ⟨fun h ↦ hne (congrArg Subtype.val h), hadj⟩
  · rintro ⟨e, f, he, hf, hpart⟩
    have hadj := (hP ⟨e, he.inc_left⟩ ⟨f, hf.inc_left⟩).mpr hpart
    exact ⟨e, f, fun h ↦ hadj.1 (Subtype.ext h), he, hf, hadj.2⟩

/-- **Verbatim Observation 1 under loopless complete-multipartite `H`**: when `H` is loopless and
complete multipartite and `G_u` is complete `k`-partite, `IsDynamicEdgeSet G H c u v` holds iff
`E_{uv}` contains two edges in different parts of `V(G_u)`. -/
theorem obs1_of_loopless_completeMultipartite (H : LoopedGraph C) (hloop : H.loopSet = ∅)
    (hcm : H.toSimpleGraph.IsCompleteMultipartite) (c : E(G) → C) (u v : V) {k : ℕ}
    (P : {e : E(G) // G.Inc e.1 u} → Fin k)
    (hP : ∀ a b, (auxGraph G H c u).Adj a b ↔ P a ≠ P b) :
    IsDynamicEdgeSet G H c u v ↔
      ∃ (e f : E(G)) (he : G.IsLink e.1 u v) (hf : G.IsLink f.1 u v),
        P ⟨e, he.inc_left⟩ ≠ P ⟨f, hf.inc_left⟩ :=
  (isDynamicEdgeSet_iff_isAdjDynamicEdgeSet_of_loopless_completeMultipartite
    H hloop hcm c u v).trans (obs1_adjDynamic H c u v P hP)

/-- Color neighborhood `N_i^G(x)` of vertices joined to `x` by an edge of color `i`. -/
@[expose]
def colorNeighbors (G : Graph V E) (c : E(G) → C) (i : C) (x : V) : Set V :=
  {y : V | ∃ e : E(G), G.IsLink e.1 x y ∧ c e = i}

/-- Definitional expansion of `colorNeighbors`. -/
theorem colorNeighbors_def (G : Graph V E) (c : E(G) → C) (i : C) (x : V) :
    colorNeighbors G c i x = {y : V | ∃ e : E(G), G.IsLink e.1 x y ∧ c e = i} := rfl

/-- Color degree `δ_i^G(x) = |N_i^G(x)|`. -/
@[expose]
noncomputable def colorDegree (G : Graph V E) (c : E(G) → C) (i : C) (x : V) : ℕ :=
  (colorNeighbors G c i x).ncard

/-- Definitional expansion of `colorDegree`. -/
theorem colorDegree_def (G : Graph V E) (c : E(G) → C) (i : C) (x : V) :
    colorDegree G c i x = (colorNeighbors G c i x).ncard := rfl

@[simp]
theorem mem_colorNeighbors (G : Graph V E) (c : E(G) → C) (i : C) (x y : V) :
    y ∈ colorNeighbors G c i x ↔ ∃ e : E(G), G.IsLink e.1 x y ∧ c e = i := Iff.rfl

theorem colorNeighbors_subset_vertexSet (G : Graph V E) (c : E(G) → C) (i : C) (x : V) :
    colorNeighbors G c i x ⊆ V(G) := by
  rintro y ⟨e, he, -⟩
  exact he.right_mem

end AuxiliaryGraphAndDynamicEdgeSet

end Papers.arxiv_2303_02548
