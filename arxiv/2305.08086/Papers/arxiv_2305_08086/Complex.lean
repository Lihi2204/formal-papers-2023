module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Pritam Chandra Pramanik, "A
   note on an application of discrete Morse theoretic techniques on the complex of disconnected
   graphs", arXiv:2305.08086, https://arxiv.org/abs/2305.08086, DOI:
   https://doi.org/10.1016/j.exco.2025.100174. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-!
# Complex of Disconnected Labelled Graphs and Connected-Component Counting

Formalizes the preliminary graph-theoretic and simplicial-complex definitions from Section 2 of
Mondal and Pramanik (`arXiv:2305.08086`): non-diagonal undirected edges `GraphEdge n` on vertex
set `Fin n` (modeling `{1, ..., n}` with `0`-indexed labels `0, ..., n - 1`), the correspondence
between edge sets `Finset (GraphEdge n)` and simple labelled graphs `SimpleGraph (Fin n)`, the
complex $\mathcal{N}_n$ of nonempty disconnected labelled graphs (`disconnectedGraphComplex` and
`disconnectedGraphSimplicialComplex`), and the connected-component count `numComponents` under
single-edge insertion and deletion.

## Main declarations

- `Papers.arxiv_2305_08086.GraphEdge`, `Papers.arxiv_2305_08086.edgeMk`:
  undirected edges on `Fin n` and constructor for distinct vertices `u ≠ v`.
- `Papers.arxiv_2305_08086.graphOfEdges`, `Papers.arxiv_2305_08086.edgesOfGraph`,
  `Papers.arxiv_2305_08086.graphOfEdgesEquiv`:
  canonical order-preserving bijection between `Finset (GraphEdge n)` and `SimpleGraph (Fin n)`,
  with `graphOfEdges_insert` ($G + (i, j)$) and `graphOfEdges_erase` ($G - (i, j)$).
- `Papers.arxiv_2305_08086.disconnectedGraphComplex`,
  `Papers.arxiv_2305_08086.disconnectedGraphSimplicialComplex`:
  the pre-simplicial and abstract simplicial complex $\mathcal{N}_n$ of nonempty disconnected
  simple labelled graphs of order $n$.
- `Papers.arxiv_2305_08086.numComponents`:
  number of connected components `Nat.card G.ConnectedComponent` and its exact behavior under
  single-edge insertion (`numComponents_sup_edge_of_reachable`,
  `numComponents_sup_edge_of_not_reachable`, `connected_sup_edge_iff`) and deletion
  (`numComponents_deleteEdges_of_reachable`, `numComponents_deleteEdges_of_not_reachable`).

## Source correspondence

- `main.tex`, Section 2 (L96--103): labelled graphs on
  $\{1, \ldots, n\}$, edge sets $E(G)$, $G - (i, j)$, $G + (i, j)$, and the abstract simplicial
  complex $\mathcal{N}_n$ of disconnected graphs.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08086

open Finset SimpleGraph

/-! ### 1. Non-diagonal graph edges and edge-set / graph correspondence -/

/-- The type of undirected simple-graph edges on vertex set `Fin n`, i.e., non-diagonal unordered
pairs in `Sym2 (Fin n)`. -/
abbrev GraphEdge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Construct an undirected edge `GraphEdge n` joining distinct vertices `u ≠ v` in `Fin n`. -/
def edgeMk {n : ℕ} (u v : Fin n) (h : u ≠ v) : GraphEdge n :=
  ⟨s(u, v), by simpa using h⟩

@[simp, grind =]
theorem edgeMk_val {n : ℕ} (u v : Fin n) (h : u ≠ v) : (edgeMk u v h).1 = s(u, v) := by
  rfl

/-- Symmetry of undirected edges: `(u, v) = (v, u)`. -/
theorem edgeMk_comm {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    edgeMk u v h = edgeMk v u h.symm := by
  exact Subtype.ext Sym2.eq_swap

@[simp, grind =]
theorem edgeMk_eq_iff {n : ℕ} {u v a b : Fin n} (huv : u ≠ v) (hab : a ≠ b) :
    edgeMk u v huv = edgeMk a b hab ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rw [Subtype.ext_iff, edgeMk_val, edgeMk_val, Sym2.eq_iff]

/-- The simple labelled graph on `Fin n` determined by its finite edge set `E`. -/
def graphOfEdges {n : ℕ} (E : Finset (GraphEdge n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, edgeMk u v h ∈ E
  symm := ⟨fun u v ⟨h, hm⟩ ↦ ⟨h.symm, by rwa [← edgeMk_comm u v h]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

@[simp, grind =]
theorem graphOfEdges_adj {n : ℕ} (E : Finset (GraphEdge n)) {u v : Fin n} :
    (graphOfEdges E).Adj u v ↔ ∃ h : u ≠ v, edgeMk u v h ∈ E := by
  rfl

/-- Decidable adjacency on `graphOfEdges E`. -/
instance instDecidableRelGraphOfEdges {n : ℕ} (E : Finset (GraphEdge n)) :
    DecidableRel (graphOfEdges E).Adj := fun u v ↦
  if h : u = v then
    isFalse (fun hadj ↦ ((graphOfEdges_adj E).mp hadj).1 h)
  else
    decidable_of_iff (edgeMk u v h ∈ E)
      ⟨fun hm ↦ (graphOfEdges_adj E).mpr ⟨h, hm⟩,
        fun hadj ↦ ((graphOfEdges_adj E).mp hadj).2⟩

theorem graphOfEdges_adj_of_ne {n : ℕ} (E : Finset (GraphEdge n)) {u v : Fin n} (h : u ≠ v) :
    (graphOfEdges E).Adj u v ↔ edgeMk u v h ∈ E := by
  rw [graphOfEdges_adj]
  exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨h, hm⟩⟩

@[simp, grind =]
theorem mem_edgeSet_graphOfEdges {n : ℕ} (E : Finset (GraphEdge n)) (e : GraphEdge n) :
    e.1 ∈ (graphOfEdges E).edgeSet ↔ e ∈ E := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he
    simp [mem_edgeSet, edgeMk, huv]

/-- The finite edge set $E(G)$ of a simple labelled graph `G` on `Fin n`. -/
def edgesOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (GraphEdge n) :=
  Finset.univ.filter (fun e : GraphEdge n ↦ e.1 ∈ G.edgeSet)

/-- Definitional equation for `edgesOfGraph`. -/
theorem edgesOfGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    edgesOfGraph G = Finset.univ.filter (fun e : GraphEdge n ↦ e.1 ∈ G.edgeSet) := by
  rfl

@[simp, grind =]
theorem mem_edgesOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : GraphEdge n) : e ∈ edgesOfGraph G ↔ e.1 ∈ G.edgeSet := by
  simp [edgesOfGraph]

theorem edgeMk_mem_edgesOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (h : u ≠ v) : edgeMk u v h ∈ edgesOfGraph G ↔ G.Adj u v := by
  simp [mem_edgesOfGraph, mem_edgeSet]

@[simp, grind =]
theorem graphOfEdges_edgesOfGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOfEdges (edgesOfGraph G) = G := by
  ext u v
  simp only [graphOfEdges_adj, edgeMk_mem_edgesOfGraph]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne, h⟩⟩

@[simp, grind =]
theorem edgesOfGraph_graphOfEdges {n : ℕ} (E : Finset (GraphEdge n)) :
    edgesOfGraph (graphOfEdges E) = E := by
  ext e
  simp

/-- Canonical equivalence between finite edge sets `Finset (GraphEdge n)` and simple labelled
graphs `SimpleGraph (Fin n)`. -/
noncomputable def graphOfEdgesEquiv (n : ℕ) :
    Finset (GraphEdge n) ≃ SimpleGraph (Fin n) where
  toFun := graphOfEdges
  invFun G := by
    classical
    exact edgesOfGraph G
  left_inv E := by
    classical
    ext e
    simp
  right_inv G := by
    classical
    exact graphOfEdges_edgesOfGraph G

@[simp]
theorem graphOfEdgesEquiv_apply {n : ℕ} (E : Finset (GraphEdge n)) :
    graphOfEdgesEquiv n E = graphOfEdges E := by
  rfl

/-- `graphOfEdges` is injective: two labelled graphs on `{1, ..., n}` agree iff their edge sets
agree. -/
theorem graphOfEdges_injective (n : ℕ) :
    Function.Injective (graphOfEdges (n := n)) :=
  (graphOfEdgesEquiv n).injective

@[simp, grind =]
theorem graphOfEdges_le_iff {n : ℕ} {E₁ E₂ : Finset (GraphEdge n)} :
    graphOfEdges E₁ ≤ graphOfEdges E₂ ↔ E₁ ⊆ E₂ := by
  constructor
  · intro h e he
    have := edgeSet_mono h ((mem_edgeSet_graphOfEdges E₁ e).mpr he)
    exact (mem_edgeSet_graphOfEdges E₂ e).mp this
  · intro h u v ⟨hne, hm⟩
    exact ⟨hne, h hm⟩

/-- `graphOfEdges` is monotone with respect to subset inclusion. -/
theorem graphOfEdges_mono {n : ℕ} {E₁ E₂ : Finset (GraphEdge n)} (h : E₁ ⊆ E₂) :
    graphOfEdges E₁ ≤ graphOfEdges E₂ :=
  graphOfEdges_le_iff.mpr h

@[simp, grind =]
theorem graphOfEdges_empty (n : ℕ) : graphOfEdges (∅ : Finset (GraphEdge n)) = ⊥ := by
  ext u v
  simp

@[simp, grind =]
theorem edgesOfGraph_bot (n : ℕ) : edgesOfGraph (⊥ : SimpleGraph (Fin n)) = ∅ := by
  ext e
  simp

theorem graphOfEdges_insert_adj {n : ℕ} (E : Finset (GraphEdge n)) (e : GraphEdge n)
    {u v : Fin n} :
    (graphOfEdges (insert e E)).Adj u v ↔
      (graphOfEdges E).Adj u v ∨ (u ≠ v ∧ s(u, v) = e.1) := by
  simp only [graphOfEdges_adj, Finset.mem_insert]
  constructor
  · rintro ⟨hne, heq | hmem⟩
    · exact Or.inr ⟨hne, by simpa [Subtype.ext_iff] using heq⟩
    · exact Or.inl ⟨hne, hmem⟩
  · rintro (⟨hne, hmem⟩ | ⟨hne, heq⟩)
    · exact ⟨hne, Or.inr hmem⟩
    · exact ⟨hne, Or.inl (Subtype.ext heq)⟩

/-- Edge-addition identity $G + (u, v)$: inserting `edgeMk u v h` into `E` takes the supremum
`graphOfEdges E ⊔ edge u v`. -/
theorem graphOfEdges_insert {n : ℕ} (E : Finset (GraphEdge n)) {u v : Fin n} (h : u ≠ v) :
    graphOfEdges (insert (edgeMk u v h) E) = graphOfEdges E ⊔ edge u v := by
  ext a b
  rw [graphOfEdges_insert_adj, sup_adj, adj_edge]
  simp only [edgeMk_val, eq_comm (a := s(u, v))]
  tauto

theorem graphOfEdges_erase_adj {n : ℕ} (E : Finset (GraphEdge n)) (e : GraphEdge n)
    {u v : Fin n} :
    (graphOfEdges (E.erase e)).Adj u v ↔ (graphOfEdges E).Adj u v ∧ s(u, v) ≠ e.1 := by
  simp only [graphOfEdges_adj, Finset.mem_erase]
  constructor
  · rintro ⟨hne, hne', hmem⟩
    exact ⟨⟨hne, hmem⟩, fun heq ↦ hne' (Subtype.ext heq)⟩
  · rintro ⟨⟨hne, hmem⟩, hne'⟩
    exact ⟨hne, fun heq ↦ hne' (congrArg Subtype.val heq), hmem⟩

/-- Edge-deletion identity $G - e$: erasing `e` from `E` deletes `{e.1}` from `graphOfEdges E`. -/
theorem graphOfEdges_erase {n : ℕ} (E : Finset (GraphEdge n)) (e : GraphEdge n) :
    graphOfEdges (E.erase e) = (graphOfEdges E).deleteEdges {e.1} := by
  ext u v
  rw [graphOfEdges_erase_adj, deleteEdges_adj, Set.mem_singleton_iff]

/-- The cardinality of `edgesOfGraph G` equals `#G.edgeFinset`. -/
theorem card_edgesOfGraph_eq_card_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (edgesOfGraph G).card = G.edgeFinset.card := by
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    simpa [mem_edgeFinset] using (mem_edgesOfGraph G e).mp he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro s hs
    have hs' : s ∈ G.edgeSet := (mem_edgeFinset).mp hs
    exact ⟨⟨s, G.not_isDiag_of_mem_edgeSet hs'⟩, (mem_edgesOfGraph G _).mpr hs', rfl⟩

/-! ### 2. The complex $\mathcal{N}_n$ of disconnected labelled graphs -/

/-- The pre-simplicial complex $\mathcal{N}_n$ of nonempty disconnected simple labelled graphs on
`Fin n`, with vertex set `GraphEdge n`. -/
def disconnectedGraphComplex (n : ℕ) :
    PreAbstractSimplicialComplex (GraphEdge n) where
  faces := {E : Finset (GraphEdge n) | E.Nonempty ∧ ¬ (graphOfEdges E).Connected}
  isRelLowerSet_faces := by
    intro E ⟨hEne, hEdisc⟩
    refine ⟨hEne, fun F hFE hFne ↦ ⟨hFne, fun hFconn ↦ hEdisc ?_⟩⟩
    exact hFconn.mono (graphOfEdges_mono hFE)

@[simp, grind =]
theorem mem_disconnectedGraphComplex_iff {n : ℕ} {E : Finset (GraphEdge n)} :
    E ∈ disconnectedGraphComplex n ↔ E.Nonempty ∧ ¬ (graphOfEdges E).Connected := by
  rfl

/-- The face set of `disconnectedGraphComplex n` is finite. -/
theorem disconnectedGraphComplex_faces_finite (n : ℕ) :
    (disconnectedGraphComplex n).faces.Finite := by
  exact Set.toFinite _

/-- On `n ≥ 3` vertices, every single-edge graph is disconnected, so `{e}` is a `0`-simplex of
`disconnectedGraphComplex n`. -/
theorem singleton_mem_disconnectedGraphComplex {n : ℕ} (hn : 3 ≤ n) (e : GraphEdge n) :
    {e} ∈ disconnectedGraphComplex n := by
  refine ⟨Finset.singleton_nonempty e, fun hconn ↦ ?_⟩
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hex : ∃ w : Fin n, w ≠ u ∧ w ≠ v := by
      by_contra h
      push Not at h
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {u, v} := by
        intro w _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr (h w hwu)
      have hle := Finset.card_le_card hsub
      have hcard : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨w, hwu, hwv⟩ := hex
    obtain ⟨p⟩ := hconn u w
    have hne : u ≠ w := hwu.symm
    have hadjW : (graphOfEdges {⟨s(u, v), he⟩}).Adj p.penultimate w :=
      p.adj_penultimate (Walk.not_nil_of_ne hne)
    obtain ⟨_, hmemW⟩ := hadjW
    rw [Finset.mem_singleton, Subtype.ext_iff, edgeMk_val, Sym2.eq_iff] at hmemW
    rcases hmemW with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hwv rfl
    · exact hwu rfl

/-- For `n ≥ 3`, the abstract simplicial complex $\mathcal{N}_n$ of nonempty disconnected simple
labelled graphs on `Fin n`. -/
def disconnectedGraphSimplicialComplex (n : ℕ) (hn : 3 ≤ n) :
    AbstractSimplicialComplex (GraphEdge n) where
  toPreAbstractSimplicialComplex := disconnectedGraphComplex n
  singleton_mem := singleton_mem_disconnectedGraphComplex hn

@[simp, grind =]
theorem disconnectedGraphSimplicialComplex_toPre (n : ℕ) (hn : 3 ≤ n) :
    (disconnectedGraphSimplicialComplex n hn).toPreAbstractSimplicialComplex =
      disconnectedGraphComplex n := by
  rfl

@[simp, grind =]
theorem mem_disconnectedGraphSimplicialComplex_iff {n : ℕ} (hn : 3 ≤ n)
    {E : Finset (GraphEdge n)} :
    E ∈ disconnectedGraphSimplicialComplex n hn ↔
      E.Nonempty ∧ ¬ (graphOfEdges E).Connected := by
  rfl

/-- The face set of `disconnectedGraphSimplicialComplex n hn` is finite. -/
theorem disconnectedGraphSimplicialComplex_faces_finite {n : ℕ} (hn : 3 ≤ n) :
    (disconnectedGraphSimplicialComplex n hn).faces.Finite := by
  exact Set.toFinite _

/-- On `2` vertices there is no nonempty disconnected simple graph, so
`disconnectedGraphComplex 2 = ⊥`. -/
theorem disconnectedGraphComplex_two : disconnectedGraphComplex 2 = ⊥ := by
  ext E
  change (E.Nonempty ∧ ¬ (graphOfEdges E).Connected) ↔ False
  simp only [iff_false, not_and, not_not]
  intro hEne
  obtain ⟨⟨e, he⟩, heE⟩ := hEne
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using he
    have hadj : (graphOfEdges E).Adj u v := ⟨huv, heE⟩
    refine Connected.mk fun a b ↦ ?_
    have hcov : ∀ x : Fin 2, x = u ∨ x = v := fun x ↦ by omega
    rcases hcov a with rfl | rfl <;> rcases hcov b with rfl | rfl
    · exact Reachable.rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact Reachable.rfl

/-! ### 3. Connected-component counting under single-edge insertion and deletion -/

/-- The number of connected components of a simple graph `G`. -/
noncomputable def numComponents {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.ConnectedComponent

/-- Definitional equation for `numComponents`. -/
theorem numComponents_def {V : Type*} (G : SimpleGraph V) :
    numComponents G = Nat.card G.ConnectedComponent := by
  rfl

/-- A graph is connected if and only if it has exactly one connected component. -/
theorem connected_iff_numComponents_eq_one {V : Type*} (G : SimpleGraph V) :
    G.Connected ↔ numComponents G = 1 := by
  exact G.card_connectedComponent_eq_one_iff.symm

/-- On a finite nonempty vertex type, `numComponents G` is at least `1`. -/
theorem one_le_numComponents {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ numComponents G := by
  rw [numComponents]
  exact Nat.card_pos

/-- On a finite nonempty vertex type, a graph is disconnected if and only if it has at least two
connected components. -/
theorem not_connected_iff_two_le_numComponents {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : ¬ G.Connected ↔ 2 ≤ numComponents G := by
  rw [connected_iff_numComponents_eq_one]
  have hpos := one_le_numComponents G
  omega

/-- Adding an edge `(u, v)` to `G` when `u` and `v` are already reachable in `G` does not change
reachability between any pair of vertices. -/
theorem reachable_sup_edge_of_reachable {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (huv : G.Reachable u v) : (G ⊔ edge u v).Reachable a b ↔ G.Reachable a b := by
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ h.mono le_sup_left⟩
  induction p with
  | nil => exact Reachable.rfl
  | @cons x y z hxy q ih =>
    have hreach : G.Reachable x y := by
      rw [sup_adj] at hxy
      rcases hxy with hG | hedge
      · exact hG.reachable
      · rw [edge_adj] at hedge
        rcases hedge with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · exact huv
        · exact huv.symm
    exact hreach.trans (ih ⟨q⟩)

/-- Adding an edge `(u, v)` between already-reachable vertices preserves `numComponents`. -/
theorem numComponents_sup_edge_of_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Reachable u v) : numComponents (G ⊔ edge u v) = numComponents G := by
  let f : G.ConnectedComponent → (G ⊔ edge u v).ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE le_sup_left)
  have hf : Function.Bijective f := by
    refine ⟨?_, ConnectedComponent.surjective_map_ofLE le_sup_left⟩
    intro c₁ c₂
    refine ConnectedComponent.ind₂ (fun a b h ↦ ?_) c₁ c₂
    simp only [f, ConnectedComponent.map_mk, ConnectedComponent.eq] at h ⊢
    exact (reachable_sup_edge_of_reachable huv).mp h
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

/-- Exact characterization of reachability in `G ⊔ edge u v`: two vertices become reachable if and
only if they were already reachable in `G`, or one reaches `u` and the other reaches `v`. -/
theorem reachable_sup_edge_iff {V : Type*} {G : SimpleGraph V} {u v a b : V} :
    (G ⊔ edge u v).Reachable a b ↔
      G.Reachable a b ∨ (G.Reachable a u ∧ G.Reachable v b) ∨
        (G.Reachable a v ∧ G.Reachable u b) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl Reachable.rfl
    | @cons x y z hxy _ ih =>
      rw [sup_adj] at hxy
      rcases hxy with hG | hedge
      · rcases ih with hyz | ⟨hyu, hvz⟩ | ⟨hyv, huz⟩
        · exact Or.inl (hG.reachable.trans hyz)
        · exact Or.inr (Or.inl ⟨hG.reachable.trans hyu, hvz⟩)
        · exact Or.inr (Or.inr ⟨hG.reachable.trans hyv, huz⟩)
      · rw [edge_adj] at hedge
        rcases hedge with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
        · rcases ih with hvz | ⟨_, hvz⟩ | ⟨_, huz⟩
          · exact Or.inr (Or.inl ⟨Reachable.rfl, hvz⟩)
          · exact Or.inr (Or.inl ⟨Reachable.rfl, hvz⟩)
          · exact Or.inl huz
        · rcases ih with huz | ⟨_, hvz⟩ | ⟨_, huz⟩
          · exact Or.inr (Or.inr ⟨Reachable.rfl, huz⟩)
          · exact Or.inl hvz
          · exact Or.inr (Or.inr ⟨Reachable.rfl, huz⟩)
  · rintro (hab | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
    · exact hab.mono le_sup_left
    · by_cases huv : u = v
      · subst huv
        exact (hau.trans hvb).mono le_sup_left
      · have hedge : (G ⊔ edge u v).Adj u v := by
          rw [sup_adj, edge_adj]
          exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
        exact ((hau.mono le_sup_left).trans hedge.reachable).trans (hvb.mono le_sup_left)
    · by_cases huv : u = v
      · subst huv
        exact (hav.trans hub).mono le_sup_left
      · have hedge : (G ⊔ edge u v).Adj v u := by
          rw [sup_adj, edge_adj]
          exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm huv⟩
        exact ((hav.mono le_sup_left).trans hedge.reachable).trans (hub.mono le_sup_left)

/-- Adding an edge `(u, v)` between vertices in different components merges their two components
and decreases `numComponents` by `1`. -/
theorem numComponents_sup_edge_of_not_reachable {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : ¬ G.Reachable u v) :
    numComponents (G ⊔ edge u v) + 1 = numComponents G := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (G ⊔ edge u v).ConnectedComponent := Fintype.ofFinite _
  let f : G.ConnectedComponent → (G ⊔ edge u v).ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE le_sup_left)
  let cv : G.ConnectedComponent := G.connectedComponentMk v
  let cu : G.ConnectedComponent := G.connectedComponentMk u
  have hne : cu ≠ cv := fun h ↦ huv (ConnectedComponent.eq.mp h)
  have hfuv : f cu = f cv := by
    simp only [f, cu, cv, ConnectedComponent.map_mk, ConnectedComponent.eq]
    exact reachable_sup_edge_iff.mpr (Or.inr (Or.inl ⟨Reachable.rfl, Reachable.rfl⟩))
  have hbij : Function.Bijective (fun c : {c : G.ConnectedComponent // c ≠ cv} ↦ f c.1) := by
    constructor
    · rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h
      apply Subtype.ext
      refine ConnectedComponent.ind₂ (fun a b hc₁' hc₂' h' ↦ ?_) c₁ c₂ hc₁ hc₂ h
      simp only [f, ConnectedComponent.map_mk, ConnectedComponent.eq,
        reachable_sup_edge_iff] at h'
      rcases h' with hab | ⟨hau, hvb⟩ | ⟨hav, hub⟩
      · exact ConnectedComponent.sound hab
      · exact absurd (ConnectedComponent.sound hvb.symm) hc₂'
      · exact absurd (ConnectedComponent.sound hav) hc₁'
    · intro d
      obtain ⟨c, rfl⟩ := ConnectedComponent.surjective_map_ofLE le_sup_left d
      by_cases hcv : c = cv
      · subst hcv
        exact ⟨⟨cu, hne⟩, hfuv⟩
      · exact ⟨⟨c, hcv⟩, rfl⟩
  have hcard : Fintype.card {c : G.ConnectedComponent // c ≠ cv} =
      Fintype.card (G ⊔ edge u v).ConnectedComponent :=
    Fintype.card_of_bijective hbij
  have hsub : Fintype.card {c : G.ConnectedComponent // c ≠ cv} + 1 =
      Fintype.card G.ConnectedComponent := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card G.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩
    omega
  rw [numComponents, numComponents, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Deleting a single edge `(u, v)` leaves `numComponents` unchanged when `u` and `v` remain
reachable in `G.deleteEdges {s(u, v)}`. -/
theorem numComponents_deleteEdges_of_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : (G.deleteEdges {s(u, v)}).Reachable u v) :
    numComponents (G.deleteEdges {s(u, v)}) = numComponents G := by
  by_cases hadj : G.Adj u v
  · have hsup : G.deleteEdges {s(u, v)} ⊔ edge u v = G := by
      ext a b
      rw [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, adj_edge]
      constructor
      · rintro (⟨h, _⟩ | ⟨heq, _⟩)
        · exact h
        · rw [← mem_edgeSet, ← heq, mem_edgeSet]; exact hadj
      · intro h
        by_cases heq : s(a, b) = s(u, v)
        · exact Or.inr ⟨heq.symm, h.ne⟩
        · exact Or.inl ⟨h, heq⟩
    have hnum := numComponents_sup_edge_of_reachable huv
    rw [hsup] at hnum
    exact hnum.symm
  · have hdel : G.deleteEdges {s(u, v)} = G := by
      rw [deleteEdges_eq_self, Set.disjoint_singleton_right, mem_edgeSet]
      exact hadj
    rw [hdel]

/-- Deleting a single edge `(u, v)` of `G` whose endpoints become unreachable in
`G.deleteEdges {s(u, v)}` increases `numComponents` by `1`. -/
theorem numComponents_deleteEdges_of_not_reachable {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) (huv : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    numComponents G + 1 = numComponents (G.deleteEdges {s(u, v)}) := by
  have hsup : G.deleteEdges {s(u, v)} ⊔ edge u v = G := by
    ext a b
    rw [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, adj_edge]
    constructor
    · rintro (⟨h, _⟩ | ⟨heq, _⟩)
      · exact h
      · rw [← mem_edgeSet, ← heq, mem_edgeSet]; exact hadj
    · intro h
      by_cases heq : s(a, b) = s(u, v)
      · exact Or.inr ⟨heq.symm, h.ne⟩
      · exact Or.inl ⟨h, heq⟩
  have h := numComponents_sup_edge_of_not_reachable (G := G.deleteEdges {s(u, v)}) huv
  rwa [hsup] at h

/-- Deleting a single edge never decreases the number of connected components. -/
theorem numComponents_le_numComponents_deleteEdges {V : Type*} [Finite V] (G : SimpleGraph V)
    (u v : V) : numComponents G ≤ numComponents (G.deleteEdges {s(u, v)}) := by
  by_cases hadj : G.Adj u v
  · by_cases hreach : (G.deleteEdges {s(u, v)}).Reachable u v
    · rw [numComponents_deleteEdges_of_reachable hreach]
    · have := numComponents_deleteEdges_of_not_reachable hadj hreach
      omega
  · have hdel : G.deleteEdges {s(u, v)} = G := by
      rw [deleteEdges_eq_self, Set.disjoint_singleton_right, mem_edgeSet]
      exact hadj
    rw [hdel]

/-- Deleting a single edge increases the number of connected components by at most `1`. -/
theorem numComponents_deleteEdges_le_add_one {V : Type*} [Finite V] (G : SimpleGraph V)
    (u v : V) : numComponents (G.deleteEdges {s(u, v)}) ≤ numComponents G + 1 := by
  by_cases hadj : G.Adj u v
  · by_cases hreach : (G.deleteEdges {s(u, v)}).Reachable u v
    · rw [numComponents_deleteEdges_of_reachable hreach]
      omega
    · have := numComponents_deleteEdges_of_not_reachable hadj hreach
      omega
  · have hdel : G.deleteEdges {s(u, v)} = G := by
      rw [deleteEdges_eq_self, Set.disjoint_singleton_right, mem_edgeSet]
      exact hadj
    rw [hdel]
    omega

/-- Adding a single edge `(u, v)` to a disconnected graph `G` yields a connected graph if and only
if `G` has two connected components and `u` and `v` lie in different components. -/
theorem connected_sup_edge_iff {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : ¬ G.Connected) (u v : V) :
    (G ⊔ edge u v).Connected ↔ numComponents G = 2 ∧ ¬ G.Reachable u v := by
  rw [connected_iff_numComponents_eq_one]
  by_cases huv : G.Reachable u v
  · rw [numComponents_sup_edge_of_reachable huv]
    have hge : 2 ≤ numComponents G := (not_connected_iff_two_le_numComponents G).mp hG
    simp [huv, show numComponents G ≠ 1 by omega]
  · have h := numComponents_sup_edge_of_not_reachable huv
    simp only [huv, not_false_eq_true, and_true]
    omega

end Papers.arxiv_2305_08086
