module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2310_00350.Basic

import Mathlib.Data.List.Sort

/-!
# One-Pass Union-Find State, Transitions, and Sorted Edge Lists

This module defines the data structures, single-edge transition, full run, and sorted edge-list
specification for Section 4 (`Algorithm`, `main.tex` lines 156–265) of Bobrowski–Skraba,
*Cluster-Persistence for Weighted Graphs* (`arXiv:2310.00350v1`).

## Main declarations

- `Papers.arxiv_2310_00350.OnePassState`: state of the one-pass union-find algorithm
  (`mst`, `tau`, `root`, `dgm`, `tauUpdates`), together with `component`, `size`,
  `mstEdgeFinset`, `init`, and `initZero`.
- `Papers.arxiv_2310_00350.onePassStep`, `Papers.arxiv_2310_00350.onePassRun`,
  `Papers.arxiv_2310_00350.onePassRunZeroInit`: single-edge step and full runs under the
  repaired threshold condition `SIZE(u) + SIZE(v) ≥ k` (`main.tex:196, 251`).
- `Papers.arxiv_2310_00350.IsSortedEdgeList`, `Papers.arxiv_2310_00350.exists_isSortedEdgeList`,
  `Papers.arxiv_2310_00350.edgeListGraph`: nondecreasing edge-list specification and the
  simple graph reconstructed from a prefix of edges.

## Source correspondence

- `main.tex` Section 4 (`sec:alg`, lines 156–265, Algorithm 1).

## Formalization Notes

- `main.tex` line 223 (`Algorithm 1`, line 8): prints `SIZE(u) + SIZE(v) > k` instead of
  `SIZE(u) + SIZE(v) ≥ k` (contradicting lines 196 and 251). `onePassStep` implements the
  repaired `≥ k` condition; the literal `> k` variant is refuted in
  `Papers.arxiv_2310_00350.Algorithm.Counterexample`.
-/

public section

namespace Papers.arxiv_2310_00350

open SimpleGraph NNReal

universe u

section Definitions

variable {V : Type u}

/-- State of the Section 4 one-pass union-find algorithm on vertex set `V`. -/
structure OnePassState (V : Type u) where
  /-- Current spanning forest built by accepted merge edges (`MST`). -/
  mst : SimpleGraph V
  /-- Current vertex filtration values (`⊤` denotes undefined, per Section 4 line 161). -/
  tau : V → WithTop ℝ≥0
  /-- Current canonical component representative (`ROOT`). -/
  root : V → V
  /-- Accumulated persistence diagram pairs `(birth, death)`. -/
  dgm : Multiset (ℝ≥0 × ℝ≥0)
  /-- Number of vertex `τ`-updates performed so far (for the `O(|V|)` bound). -/
  tauUpdates : ℕ

/-- The union-find connected component `COMPONENT(v)` determined by `s.root`. -/
def OnePassState.component [Fintype V] [DecidableEq V] (s : OnePassState V) (v : V) : Finset V :=
  Finset.univ.filter fun x ↦ s.root x = s.root v

/-- Membership characterization for `OnePassState.component`. -/
@[simp]
theorem OnePassState.mem_component [Fintype V] [DecidableEq V] (s : OnePassState V) (v x : V) :
    x ∈ s.component v ↔ s.root x = s.root v := by
  simp [OnePassState.component]

/-- Every vertex belongs to its own union-find component. -/
theorem OnePassState.self_mem_component [Fintype V] [DecidableEq V] (s : OnePassState V) (v : V) :
    v ∈ s.component v := by
  simp

/-- Every union-find component is nonempty. -/
theorem OnePassState.component_nonempty [Fintype V] [DecidableEq V] (s : OnePassState V) (v : V) :
    (s.component v).Nonempty :=
  ⟨v, s.self_mem_component v⟩

/-- The cardinality `SIZE(v)` of the union-find component containing `v`. -/
def OnePassState.size [Fintype V] [DecidableEq V] (s : OnePassState V) (v : V) : ℕ :=
  (s.component v).card

/-- Definitional equality for `OnePassState.size`. -/
theorem OnePassState.size_def [Fintype V] [DecidableEq V] (s : OnePassState V) (v : V) :
    s.size v = (s.component v).card := by
  rfl

/-- The finite edge set of `s.mst`. -/
noncomputable def OnePassState.mstEdgeFinset [Fintype V] (s : OnePassState V) :
    Finset (Sym2 V) := by
  classical
  exact s.mst.edgeFinset

/-- Coercion of `s.mstEdgeFinset` to `Set (Sym2 V)` equals `s.mst.edgeSet`. -/
@[simp]
theorem OnePassState.coe_mstEdgeFinset [Fintype V] (s : OnePassState V) :
    (s.mstEdgeFinset : Set (Sym2 V)) = s.mst.edgeSet := by
  classical
  simp [OnePassState.mstEdgeFinset]

/-- Reconstructing `s.mst` from `s.mstEdgeFinset`. -/
theorem OnePassState.fromEdgeSet_mstEdgeFinset [Fintype V] (s : OnePassState V) :
    SimpleGraph.fromEdgeSet (s.mstEdgeFinset : Set (Sym2 V)) = s.mst := by
  rw [s.coe_mstEdgeFinset, SimpleGraph.fromEdgeSet_edgeSet]

/-- Initial one-pass state for `k ≥ 2`: empty forest, all vertex filtration values undefined (`⊤`),
each vertex its own root, empty diagram, zero `τ`-updates. -/
def OnePassState.init (V : Type u) : OnePassState V where
  mst := ⊥
  tau := fun _ ↦ ⊤
  root := id
  dgm := 0
  tauUpdates := 0

/-- Constructor expansion of `OnePassState.init`. -/
theorem OnePassState.init_eq (V : Type u) :
    OnePassState.init V = ⟨⊥, fun _ ↦ ⊤, id, 0, 0⟩ := by
  rfl

/-- Initial spanning forest of `OnePassState.init`. -/
@[simp]
theorem OnePassState.init_mst (V : Type u) : (OnePassState.init V).mst = ⊥ := by
  rfl

/-- Initial vertex filtration of `OnePassState.init`. -/
@[simp]
theorem OnePassState.init_tau (V : Type u) (v : V) : (OnePassState.init V).tau v = ⊤ := by
  rfl

/-- Initial root map of `OnePassState.init`. -/
@[simp]
theorem OnePassState.init_root (V : Type u) (v : V) : (OnePassState.init V).root v = v := by
  rfl

/-- Initial persistence diagram of `OnePassState.init`. -/
@[simp]
theorem OnePassState.init_dgm (V : Type u) : (OnePassState.init V).dgm = 0 := by
  rfl

/-- Initial update count of `OnePassState.init`. -/
@[simp]
theorem OnePassState.init_tauUpdates (V : Type u) : (OnePassState.init V).tauUpdates = 0 := by
  rfl

/-- Initial one-pass state with `τ(v) = 0` for all `v` (used for `k = 1`, `main.tex:187–188`). -/
def OnePassState.initZero (V : Type u) : OnePassState V where
  mst := ⊥
  tau := fun _ ↦ (0 : WithTop ℝ≥0)
  root := id
  dgm := 0
  tauUpdates := 0

/-- Constructor expansion of `OnePassState.initZero`. -/
theorem OnePassState.initZero_eq (V : Type u) :
    OnePassState.initZero V = ⟨⊥, fun _ ↦ (0 : WithTop ℝ≥0), id, 0, 0⟩ := by
  rfl

/-- Initial spanning forest of `OnePassState.initZero`. -/
@[simp]
theorem OnePassState.initZero_mst (V : Type u) : (OnePassState.initZero V).mst = ⊥ := by
  rfl

/-- Initial vertex filtration of `OnePassState.initZero`. -/
@[simp]
theorem OnePassState.initZero_tau (V : Type u) (v : V) :
    (OnePassState.initZero V).tau v = (0 : WithTop ℝ≥0) := by
  rfl

/-- Initial root map of `OnePassState.initZero`. -/
@[simp]
theorem OnePassState.initZero_root (V : Type u) (v : V) :
    (OnePassState.initZero V).root v = v := by
  rfl

/-- Initial persistence diagram of `OnePassState.initZero`. -/
@[simp]
theorem OnePassState.initZero_dgm (V : Type u) : (OnePassState.initZero V).dgm = 0 := by
  rfl

/-- Initial update count of `OnePassState.initZero`. -/
@[simp]
theorem OnePassState.initZero_tauUpdates (V : Type u) :
    (OnePassState.initZero V).tauUpdates = 0 := by
  rfl

/-- Single edge step of Algorithm 1 with the repaired threshold condition
`SIZE(u) + SIZE(v) ≥ k` (`main.tex:196, 251`). -/
noncomputable def onePassStep [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) : OnePassState V :=
  let u := e.1
  let v := e.2
  let w := W s(u, v)
  if s.root u = s.root v then s
  else
    let Cu := s.component u
    let Cv := s.component v
    let mst' := s.mst ⊔ SimpleGraph.edge u v
    let tau' : V → WithTop ℝ≥0 :=
      if k ≤ Cu.card + Cv.card then
        fun x ↦
          if (Cu.card < k ∧ x ∈ Cu) ∨ (Cv.card < k ∧ x ∈ Cv) then (w : WithTop ℝ≥0)
          else s.tau x
      else s.tau
    let upd : ℕ :=
      if k ≤ Cu.card + Cv.card then
        (if Cu.card < k then Cu.card else 0) + (if Cv.card < k then Cv.card else 0)
      else 0
    let dgm' : Multiset (ℝ≥0 × ℝ≥0) :=
      if k ≤ Cu.card + Cv.card ∧ k ≤ Cu.card ∧ k ≤ Cv.card then
        (max ((s.tau (s.root u)).untopD 0) ((s.tau (s.root v)).untopD 0), w) ::ₘ s.dgm
      else s.dgm
    let newRoot : V :=
      if filtrationVertexKey tau' (s.root u) ≤ filtrationVertexKey tau' (s.root v) then
        s.root u
      else s.root v
    let root' : V → V := fun x ↦ if x ∈ Cu ∨ x ∈ Cv then newRoot else s.root x
    ⟨mst', tau', root', dgm', s.tauUpdates + upd⟩

/-- If both endpoints of `e` already share a root, `onePassStep` leaves the state unchanged. -/
theorem onePassStep_of_root_eq [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) (heq : s.root e.1 = s.root e.2) :
    onePassStep W k s e = s := by
  simp [onePassStep, heq]

/-- Spanning-forest update of `onePassStep` across distinct components. -/
theorem onePassStep_mst_of_root_ne [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) (hne : s.root e.1 ≠ s.root e.2) :
    (onePassStep W k s e).mst = s.mst ⊔ SimpleGraph.edge e.1 e.2 := by
  simp [onePassStep, hne]

/-- Vertex-filtration update of `onePassStep` across distinct components. -/
theorem onePassStep_tau_of_root_ne [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) (hne : s.root e.1 ≠ s.root e.2) (x : V) :
    (onePassStep W k s e).tau x =
      if k ≤ (s.component e.1).card + (s.component e.2).card then
        if ((s.component e.1).card < k ∧ x ∈ s.component e.1) ∨
            ((s.component e.2).card < k ∧ x ∈ s.component e.2) then
          (W s(e.1, e.2) : WithTop ℝ≥0)
        else s.tau x
      else s.tau x := by
  by_cases hsum : k ≤ (s.component e.1).card + (s.component e.2).card <;>
    simp only [onePassStep, hne, hsum, ↓reduceIte]

/-- Root-map update of `onePassStep` across distinct components. -/
theorem onePassStep_root_of_root_ne [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) (hne : s.root e.1 ≠ s.root e.2) (x : V) :
    (onePassStep W k s e).root x =
      if x ∈ s.component e.1 ∨ x ∈ s.component e.2 then
        if filtrationVertexKey (onePassStep W k s e).tau (s.root e.1) ≤
            filtrationVertexKey (onePassStep W k s e).tau (s.root e.2) then
          s.root e.1
        else s.root e.2
      else s.root x := by
  simp [onePassStep, hne]

/-- Persistence-diagram update of `onePassStep` across distinct components. -/
theorem onePassStep_dgm_of_root_ne [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) (hne : s.root e.1 ≠ s.root e.2) :
    (onePassStep W k s e).dgm =
      if k ≤ (s.component e.1).card + (s.component e.2).card ∧
          k ≤ (s.component e.1).card ∧ k ≤ (s.component e.2).card then
        (max ((s.tau (s.root e.1)).untopD 0) ((s.tau (s.root e.2)).untopD 0),
          W s(e.1, e.2)) ::ₘ s.dgm
      else s.dgm := by
  simp [onePassStep, hne]

/-- Update-count transition of `onePassStep` across distinct components. -/
theorem onePassStep_tauUpdates_of_root_ne [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (s : OnePassState V) (e : V × V) (hne : s.root e.1 ≠ s.root e.2) :
    (onePassStep W k s e).tauUpdates =
      s.tauUpdates +
        if k ≤ (s.component e.1).card + (s.component e.2).card then
          (if (s.component e.1).card < k then (s.component e.1).card else 0) +
          (if (s.component e.2).card < k then (s.component e.2).card else 0)
        else 0 := by
  simp [onePassStep, hne]

/-- Full run of the repaired one-pass algorithm starting from `OnePassState.init V`. -/
noncomputable def onePassRun [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (edges : List (V × V)) : OnePassState V :=
  edges.foldl (onePassStep W k) (OnePassState.init V)

/-- Definitional equality for `onePassRun`. -/
theorem onePassRun_def [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (edges : List (V × V)) :
    onePassRun W k edges = edges.foldl (onePassStep W k) (OnePassState.init V) := by
  rfl

/-- Full run of the one-pass algorithm starting from `OnePassState.initZero V` (for `k = 1`). -/
noncomputable def onePassRunZeroInit [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (edges : List (V × V)) : OnePassState V :=
  edges.foldl (onePassStep W k) (OnePassState.initZero V)

/-- Definitional equality for `onePassRunZeroInit`. -/
theorem onePassRunZeroInit_def [Fintype V] [LinearOrder V] (W : Sym2 V → ℝ≥0) (k : ℕ)
    (edges : List (V × V)) :
    onePassRunZeroInit W k edges = edges.foldl (onePassStep W k) (OnePassState.initZero V) := by
  rfl

/-- Predicate stating that `edges : List (V × V)` covers all edges of `G` in nondecreasing order
of edge weight `W`. -/
def IsSortedEdgeList (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (edges : List (V × V)) : Prop :=
  (∀ e ∈ edges, G.Adj e.1 e.2) ∧
  (∀ u v, G.Adj u v → (u, v) ∈ edges ∨ (v, u) ∈ edges) ∧
  edges.Pairwise (fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2))

/-- Definitional equality for `IsSortedEdgeList`. -/
theorem isSortedEdgeList_def (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) (edges : List (V × V)) :
    IsSortedEdgeList G W edges =
      ((∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (∀ u v, G.Adj u v → (u, v) ∈ edges ∨ (v, u) ∈ edges) ∧
      edges.Pairwise (fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2))) := by
  rfl

/-- Equivalence characterization for `IsSortedEdgeList`. -/
theorem isSortedEdgeList_iff {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {edges : List (V × V)} :
    IsSortedEdgeList G W edges ↔
      (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (∀ u v, G.Adj u v → (u, v) ∈ edges ∨ (v, u) ∈ edges) ∧
      edges.Pairwise (fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) := by
  rfl

/-- Every pair in a sorted edge list for `G` is an edge of `G`. -/
theorem IsSortedEdgeList.adj {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (h : IsSortedEdgeList G W edges) {e : V × V} (he : e ∈ edges) : G.Adj e.1 e.2 := by
  exact h.1 e he

/-- Every edge of `G` appears in at least one orientation in a sorted edge list for `G`. -/
theorem IsSortedEdgeList.mem_of_adj {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (h : IsSortedEdgeList G W edges) {u v : V} (huv : G.Adj u v) :
    (u, v) ∈ edges ∨ (v, u) ∈ edges := by
  exact h.2.1 u v huv

/-- A sorted edge list is pairwise nondecreasing in `W`. -/
theorem IsSortedEdgeList.pairwise {G : SimpleGraph V} {W : Sym2 V → ℝ≥0} {edges : List (V × V)}
    (h : IsSortedEdgeList G W edges) :
    edges.Pairwise (fun e₁ e₂ ↦ W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2)) := by
  exact h.2.2

/-- Every finite weighted graph admits a sorted edge list covering its edge set. -/
theorem exists_isSortedEdgeList [Finite V] (G : SimpleGraph V) (W : Sym2 V → ℝ≥0) :
    ∃ edges : List (V × V), IsSortedEdgeList G W edges := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let L₀ : List (V × V) := (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2).toList
  let le : V × V → V × V → Bool := fun e₁ e₂ ↦ decide (W s(e₁.1, e₁.2) ≤ W s(e₂.1, e₂.2))
  refine ⟨L₀.mergeSort le, ?_, ?_, ?_⟩
  · intro e he
    have hmem : e ∈ L₀ := (List.mergeSort_perm L₀ le).mem_iff.mp he
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
  · intro u v huv
    left
    refine (List.mergeSort_perm L₀ le).mem_iff.mpr ?_
    exact Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  · have hpair : (L₀.mergeSort le).Pairwise (fun a b ↦ le a b = true) :=
      List.pairwise_mergeSort
        (fun a b c hab hbc ↦ by
          simp only [le, decide_eq_true_eq] at hab hbc ⊢
          exact hab.trans hbc)
        (fun a b ↦ by
          simp only [le, Bool.or_eq_true, decide_eq_true_eq]
          exact le_total _ _)
        L₀
    exact hpair.imp (by simp [le])

/-- The simple graph formed by the undirected edges appearing in a list `edges : List (V × V)`. -/
def edgeListGraph (edges : List (V × V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ p ∈ edges, e = s(p.1, p.2)}

/-- Adjacency characterization for `edgeListGraph`. -/
@[simp]
theorem edgeListGraph_adj (edges : List (V × V)) (x y : V) :
    (edgeListGraph edges).Adj x y ↔ (∃ p ∈ edges, s(x, y) = s(p.1, p.2)) ∧ x ≠ y := by
  simp [edgeListGraph, SimpleGraph.fromEdgeSet_adj]

/-- Empty edge list yields the empty graph `⊥`. -/
@[simp]
theorem edgeListGraph_nil : edgeListGraph ([] : List (V × V)) = ⊥ := by
  ext x y
  simp

/-- Appending a single edge `e` adjoins `SimpleGraph.edge e.1 e.2` to `edgeListGraph`. -/
theorem edgeListGraph_append_singleton (pref : List (V × V)) (e : V × V) :
    edgeListGraph (pref ++ [e]) = edgeListGraph pref ⊔ SimpleGraph.edge e.1 e.2 := by
  ext x y
  simp only [edgeListGraph_adj, List.mem_append, List.mem_singleton, SimpleGraph.sup_adj,
    SimpleGraph.edge_adj]
  constructor
  · rintro ⟨⟨p, hp | rfl, heq⟩, hne⟩
    · exact Or.inl ⟨⟨p, hp, heq⟩, hne⟩
    · right
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩, hne⟩
  · rintro (⟨⟨p, hp, heq⟩, hne⟩ | ⟨huv, hne⟩)
    · exact ⟨⟨p, Or.inl hp, heq⟩, hne⟩
    · refine ⟨⟨e, Or.inr rfl, ?_⟩, hne⟩
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap

/-- A sorted edge list covering `G` reconstructs `G` via `edgeListGraph`. -/
theorem edgeListGraph_eq_of_isSortedEdgeList {G : SimpleGraph V} {W : Sym2 V → ℝ≥0}
    {edges : List (V × V)} (h : IsSortedEdgeList G W edges) :
    edgeListGraph edges = G := by
  ext x y
  simp only [edgeListGraph_adj]
  constructor
  · rintro ⟨⟨p, hp, heq⟩, _⟩
    have hpG : G.Adj p.1 p.2 := h.1 p hp
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpG
    · exact hpG.symm
  · intro hxy
    refine ⟨?_, G.ne_of_adj hxy⟩
    rcases h.2.1 x y hxy with hmem | hmem
    · exact ⟨(x, y), hmem, rfl⟩
    · exact ⟨(y, x), hmem, Sym2.eq_swap⟩

end Definitions

end Papers.arxiv_2310_00350
