module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannick Borowitz, Ernestine Großmann,
   Christian Schulz, "Engineering Fully Dynamic $\Delta$-Orientation Algorithms",
   arXiv:2301.06968, https://arxiv.org/abs/2301.06968. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Graph.Orientation.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Indegree
public import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Orientation.Hakimi
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Core Definitions for Fully Dynamic $\Delta$-Orientation Algorithms

This module formalizes the foundational graph-theoretic definitions and static structural results
from Sections 1, 2.1, 3, and 3.3 of Jannick Borowitz, Ernestine Großmann, and Christian Schulz,
*Engineering Fully Dynamic $\Delta$-Orientation Algorithms* (`arXiv:2301.06968`).

## Main definitions

- `IsOrientationOf`: a digraph `D : Digraph V` orienting every edge of `G : SimpleGraph V` in
  exactly one direction, bridged to TauCeti's `Graph.Orientation (Graph.ofSimpleGraph G)`.
- `outDegree`, `maxOutDegree`, `IsCOrientation`, `minMaxOutDegree`: vertex out-degree, maximum
  out-degree $\Delta$, $c$-orientations, and optimal static $\Delta$-orientation value.
- `addEdge`, `deleteEdge`, `EdgeUpdate`, `applyUpdate`, `IsEditStep`, `IsEditSequence`,
  `IsOrientationSequence`, `IsCOrientationSequence`: dynamic edit-sequences and orientation
  sequences (Section 2.1).
- `IsForestPartition`, `arboricity`, `HasBoundedArboricity`: forest edge partitions and graph
  arboricity $\alpha(G)$ (Sections 1 and 2.1).
- `flipEdge`, `IsSimpleDirectedPath`, `flipPath`, `potentialSq`: single-edge and directed-path
  flipping operations and the quadratic out-degree potential (Sections 2.1 and 3.2.1).

## Main results

- `isOrientationOf_iff_exists_graphOrientation`: equivalence between `IsOrientationOf D G` and
  TauCeti's `Graph.Orientation (Graph.ofSimpleGraph G)`, preserving vertex out-degrees.
- `IsOrientationOf.adj_iff`, `adjacentQuery_eq_true_iff`: correctness of $O(\Delta)$ adjacency
  queries (Section 1, Algorithm 1 `Adjacent`).
- `exists_oneOrientation_of_isAcyclic`, `exists_cOrientation_of_isForestPartition`,
  `exists_arboricityOrientation`: static existence of an $\alpha(G)$-orientation via forest
  decomposition (Section 1).
- `cycleGraph_three_minMaxOutDegree_eq_one`, `cycleGraph_three_arboricity_eq_two`,
  `cycleGraph_three_minMaxOutDegree_lt_arboricity`: $C_3$ admits a $1$-orientation while having
  arboricity $2$ (Section 3).
- `one_le_maxOutDegree_of_adj`, `minMaxOutDegree_eq_one_of_oneOrientation`,
  `maxOutDegree_insertArc_eq_of_lt`: soundness of the two pruning rules in Section 3.3.
- `IsOrientationOf.flipPath`, `outDegree_flipPath_start`, `outDegree_flipPath_end`,
  `outDegree_flipPath_of_ne`, `improvingPath_maxOutDegree_le`, `improvingPath_potentialSq_lt`:
  exact degree transformation and potential decrease when flipping an improving directed path
  (Sections 2.1 and 3.2.1).
-/

public section

namespace Papers.arxiv_2301_06968

open Finset

/-! ### 1. Orientations, Out-Degree, and Maximum Out-Degree -/

section OrientationDefs

variable {V : Type*}

/-- A directed graph `D` is an orientation of a simple graph `G` if `D` has no antiparallel
(or loop) arcs and every undirected edge of `G` appears in `D` in at least one (hence unique)
direction (Section 2.1). -/
def IsOrientationOf (D : Digraph V) (G : SimpleGraph V) : Prop :=
  (∀ u v, ¬ (D.Adj u v ∧ D.Adj v u)) ∧ ∀ u v, G.Adj u v ↔ D.Adj u v ∨ D.Adj v u

/-- Characterization of `IsOrientationOf`. -/
theorem isOrientationOf_iff {D : Digraph V} {G : SimpleGraph V} :
    IsOrientationOf D G ↔
      (∀ u v, ¬ (D.Adj u v ∧ D.Adj v u)) ∧ ∀ u v, G.Adj u v ↔ D.Adj u v ∨ D.Adj v u :=
  Iff.rfl

/-- An orientation of a simple graph is loopless. -/
theorem IsOrientationOf.loopless {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (v : V) : ¬ D.Adj v v :=
  fun h ↦ hD.1 v v ⟨h, h⟩

/-- Every arc of an orientation underlies an edge of `G`. -/
theorem IsOrientationOf.adj_of_dir {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : D.Adj u v) : G.Adj u v :=
  (hD.2 u v).2 (Or.inl huv)

/-- Every arc of an orientation connects distinct vertices. -/
theorem IsOrientationOf.ne_of_adj {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : D.Adj u v) : u ≠ v :=
  (hD.adj_of_dir huv).ne

/-- No pair of vertices has arcs in both directions. -/
theorem IsOrientationOf.not_adj_symm {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : D.Adj u v) : ¬ D.Adj v u :=
  fun hvu ↦ hD.1 u v ⟨huv, hvu⟩

/-- Undirected adjacency is decided by checking the out-neighborhoods of both endpoints
(Section 1; Algorithm 1 `Adjacent`). -/
theorem IsOrientationOf.adj_iff {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u v : V) :
    G.Adj u v ↔ D.Adj u v ∨ D.Adj v u :=
  hD.2 u v

/-- The empty digraph is an orientation of the empty simple graph. -/
theorem isOrientationOf_bot : IsOrientationOf (⊥ : Digraph V) (⊥ : SimpleGraph V) := by
  refine ⟨fun _ _ h ↦ h.1, fun _ _ ↦ ?_⟩
  simp

/-- The digraph induced by a TauCeti multigraph orientation of `Graph.ofSimpleGraph G`. -/
def digraphOfGraphOrientation {G : SimpleGraph V} (o : (Graph.ofSimpleGraph G).Orientation) :
    Digraph V where
  Adj u v := ∃ h : G.Adj u v,
    (o.tail ⟨s(u, v), G.mem_edgeSet.2 h⟩).1 = u ∧
    (o.head ⟨s(u, v), G.mem_edgeSet.2 h⟩).1 = v

/-- The digraph associated with a TauCeti `Graph.Orientation (Graph.ofSimpleGraph G)` is an
orientation of `G`. -/
theorem isOrientationOf_digraphOfGraphOrientation {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) :
    IsOrientationOf (digraphOfGraphOrientation o) G := by
  constructor
  · rintro u v ⟨⟨huv, ht1, _⟩, ⟨_, ht2, _⟩⟩
    have he : (⟨s(u, v), G.mem_edgeSet.2 huv⟩ : (Graph.ofSimpleGraph G).edgeSet) =
        ⟨s(v, u), G.mem_edgeSet.2 huv.symm⟩ := Subtype.ext (Sym2.eq_swap)
    rw [← he] at ht2
    exact huv.ne (ht1.symm.trans ht2)
  · intro u v
    constructor
    · intro huv
      have hlink := o.isLink ⟨s(u, v), G.mem_edgeSet.2 huv⟩
      rw [Graph.ofSimpleGraph_isLink] at hlink
      rcases Sym2.eq_iff.mp hlink.1.symm with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨huv, ht, hh⟩
      · refine Or.inr ⟨huv.symm, ?_, ?_⟩
        · have he : (⟨s(v, u), G.mem_edgeSet.2 huv.symm⟩ : (Graph.ofSimpleGraph G).edgeSet) =
              ⟨s(u, v), G.mem_edgeSet.2 huv⟩ := Subtype.ext Sym2.eq_swap
          rw [he]; exact ht
        · have he : (⟨s(v, u), G.mem_edgeSet.2 huv.symm⟩ : (Graph.ofSimpleGraph G).edgeSet) =
              ⟨s(u, v), G.mem_edgeSet.2 huv⟩ := Subtype.ext Sym2.eq_swap
          rw [he]; exact hh
    · rintro (⟨huv, _, _⟩ | ⟨hvu, _, _⟩)
      · exact huv
      · exact hvu.symm

private theorem exists_dirPair_of_isOrientationOf {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (e : (Graph.ofSimpleGraph G).edgeSet) :
    ∃ p : V × V, D.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 := by
  obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective e.1
  have he' : s(u, v) = e.1 := he
  have huv : G.Adj u v := G.mem_edgeSet.1 (he' ▸ e.2)
  rcases (hD.2 u v).1 huv with hdir | hrev
  · exact ⟨(u, v), hdir, he⟩
  · exact ⟨(v, u), hrev, Sym2.eq_swap.trans he⟩

/-- Construct a TauCeti `Graph.Orientation (Graph.ofSimpleGraph G)` from an `IsOrientationOf`
digraph `D`. -/
noncomputable def graphOrientationOfDigraph {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) : (Graph.ofSimpleGraph G).Orientation where
  tail e := ⟨(exists_dirPair_of_isOrientationOf hD e).choose.1, Set.mem_univ _⟩
  head e := ⟨(exists_dirPair_of_isOrientationOf hD e).choose.2, Set.mem_univ _⟩
  isLink e := by
    rw [Graph.ofSimpleGraph_isLink]
    exact ⟨(exists_dirPair_of_isOrientationOf hD e).choose_spec.2.symm, e.2⟩

/-- Round-trip: recovering the digraph from `graphOrientationOfDigraph hD` returns `D`. -/
theorem digraphOfGraphOrientation_graphOrientationOfDigraph {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) :
    digraphOfGraphOrientation (graphOrientationOfDigraph hD) = D := by
  ext u v
  constructor
  · rintro ⟨huv, ht, hh⟩
    let e : (Graph.ofSimpleGraph G).edgeSet := ⟨s(u, v), G.mem_edgeSet.2 huv⟩
    have hspec := (exists_dirPair_of_isOrientationOf hD e).choose_spec
    change (exists_dirPair_of_isOrientationOf hD e).choose.1 = u at ht
    change (exists_dirPair_of_isOrientationOf hD e).choose.2 = v at hh
    rw [← ht, ← hh]
    exact hspec.1
  · intro huv
    have hG : G.Adj u v := hD.adj_of_dir huv
    refine ⟨hG, ?_⟩
    let e : (Graph.ofSimpleGraph G).edgeSet := ⟨s(u, v), G.mem_edgeSet.2 hG⟩
    have hspec := (exists_dirPair_of_isOrientationOf hD e).choose_spec
    have hpair := Sym2.eq_iff.mp hspec.2
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exfalso
      have hvu : D.Adj v u := by
        have := hspec.1
        rwa [h1, h2] at this
      exact hD.not_adj_symm huv hvu

/-- `IsOrientationOf D G` holds if and only if `D` arises from a TauCeti multigraph orientation
of `Graph.ofSimpleGraph G`. -/
theorem isOrientationOf_iff_exists_graphOrientation {D : Digraph V} {G : SimpleGraph V} :
    IsOrientationOf D G ↔
      ∃ o : (Graph.ofSimpleGraph G).Orientation, digraphOfGraphOrientation o = D :=
  ⟨fun hD ↦ ⟨graphOrientationOfDigraph hD,
      digraphOfGraphOrientation_graphOrientationOfDigraph hD⟩,
    fun ⟨o, ho⟩ ↦ ho ▸ isOrientationOf_digraphOfGraphOrientation o⟩

/-- The finite set of out-neighbors of `v` in `D`. -/
def outNeighbors [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  Finset.univ.filter (D.Adj v)

/-- Membership in `outNeighbors`. -/
@[simp]
theorem mem_outNeighbors [Fintype V] {D : Digraph V} [DecidableRel D.Adj] {v w : V} :
    w ∈ outNeighbors D v ↔ D.Adj v w := by
  simp [outNeighbors]

/-- `outNeighbors D v` equals `Finset.univ.filter (D.Adj v)`. -/
theorem outNeighbors_eq_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    outNeighbors D v = Finset.univ.filter (D.Adj v) := by
  rfl

/-- The out-degree of a vertex `v` in a digraph `D` (Section 2.1). -/
noncomputable def outDegree (D : Digraph V) (v : V) : ℕ :=
  {w : V | D.Adj v w}.ncard

/-- `outDegree` agrees with the cardinality of `outNeighbors` on finite decidable digraphs. -/
theorem outDegree_eq_card_outNeighbors [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    outDegree D v = (outNeighbors D v).card := by
  rw [outDegree, outNeighbors, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

/-- `outDegree` agrees with TauCeti's `Graph.Orientation.outdegree` on `Graph.ofSimpleGraph G`. -/
theorem outDegree_digraphOfGraphOrientation [Finite V] {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) [Fintype (Graph.ofSimpleGraph G).edgeSet] (v : V) :
    outDegree (digraphOfGraphOrientation o) v = o.outdegree ⟨v, Set.mem_univ v⟩ := by
  classical
  have := Fintype.ofFinite V
  rw [outDegree_eq_card_outNeighbors, Graph.Orientation.outdegree_def]
  refine Finset.card_bij
    (fun w hw ↦ ⟨s(v, w), G.mem_edgeSet.2 ((mem_outNeighbors.1 hw).1)⟩)
    (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
    (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Subtype.ext (mem_outNeighbors.1 hw).2.1
  · have h1 := (mem_outNeighbors.1 hw₁).2
    have h2 := (mem_outNeighbors.1 hw₂).2
    have heq : (⟨s(v, w₁), G.mem_edgeSet.2 (mem_outNeighbors.1 hw₁).1⟩ :
        (Graph.ofSimpleGraph G).edgeSet) =
        ⟨s(v, w₂), G.mem_edgeSet.2 (mem_outNeighbors.1 hw₂).1⟩ := h
    rw [heq] at h1
    exact h1.2.symm.trans h2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨(o.head e).1, ?_, ?_⟩
    · have hlink := o.isLink e
      rw [Graph.ofSimpleGraph_isLink] at hlink
      have htail : (o.tail e).1 = v := congrArg Subtype.val he
      have hadj : G.Adj v (o.head e).1 := by
        rw [← htail]
        exact G.mem_edgeSet.1 (hlink.1 ▸ hlink.2)
      have he_eq : (⟨s(v, (o.head e).1), G.mem_edgeSet.2 hadj⟩ :
          (Graph.ofSimpleGraph G).edgeSet) = e := Subtype.ext (htail ▸ hlink.1.symm)
      rw [mem_outNeighbors]
      refine ⟨hadj, ?_, ?_⟩
      · rw [he_eq]; exact htail
      · rw [he_eq]
    · have hlink := o.isLink e
      rw [Graph.ofSimpleGraph_isLink] at hlink
      have htail : (o.tail e).1 = v := congrArg Subtype.val he
      exact Subtype.ext (htail ▸ hlink.1.symm)

/-- The out-degree in the empty digraph is zero. -/
@[simp]
theorem outDegree_bot (v : V) : outDegree (⊥ : Digraph V) v = 0 := by
  simp [outDegree]

/-- Out-degree is monotone with respect to the subdigraph order on finite vertex types. -/
theorem outDegree_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    outDegree D₁ v ≤ outDegree D₂ v :=
  Set.ncard_le_ncard (fun _ hw ↦ h hw) (Set.toFinite _)

/-- The out-degree of a disjoint union of digraphs is the sum of their out-degrees. -/
theorem outDegree_sup_of_disjoint [Finite V] {D₁ D₂ : Digraph V}
    (hdisj : ∀ u w, ¬ (D₁.Adj u w ∧ D₂.Adj u w)) (v : V) :
    outDegree (D₁ ⊔ D₂) v = outDegree D₁ v + outDegree D₂ v := by
  have hset : {w : V | (D₁ ⊔ D₂).Adj v w} = {w : V | D₁.Adj v w} ∪ {w : V | D₂.Adj v w} := by
    ext w; simp
  rw [outDegree, outDegree, outDegree, hset]
  exact Set.ncard_union_eq (Set.disjoint_left.2 fun w hw₁ hw₂ ↦ hdisj v w ⟨hw₁, hw₂⟩)
    (Set.toFinite _) (Set.toFinite _)

/-- The sum of out-degrees of an orientation equals the number of undirected edges. -/
theorem IsOrientationOf.sum_outDegree_eq_card_edgeFinset [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hD : IsOrientationOf D G) :
    ∑ v : V, outDegree D v = G.edgeFinset.card := by
  classical
  have hE : Fintype (Graph.ofSimpleGraph G).edgeSet := Fintype.ofFinite _
  let o := graphOrientationOfDigraph hD
  have hdo : digraphOfGraphOrientation o = D :=
    digraphOfGraphOrientation_graphOrientationOfDigraph hD
  have hsum : ∑ v : V, outDegree D v = ∑ v : (Graph.ofSimpleGraph G).vertexSet, o.outdegree v := by
    rw [← hdo]
    refine Finset.sum_bij (fun v _ ↦ ⟨v, Set.mem_univ v⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v _ ↦ ⟨v.1, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun v _ ↦ outDegree_digraphOfGraphOrientation o v)
  rw [hsum, Graph.Orientation.sum_outdegree]
  rw [SimpleGraph.edgeFinset_card]
  exact Fintype.card_congr (Equiv.refl _)

/-- The maximum out-degree $\Delta(\overline{G})$ of a digraph on a finite vertex set
(Section 2.1). -/
noncomputable def maxOutDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup (outDegree D)

/-- Every vertex out-degree is at most `maxOutDegree D`. -/
theorem outDegree_le_maxOutDegree [Fintype V] (D : Digraph V) (v : V) :
    outDegree D v ≤ maxOutDegree D :=
  Finset.le_sup (f := outDegree D) (Finset.mem_univ v)

/-- `maxOutDegree D ≤ c` if and only if every vertex has out-degree at most `c`. -/
theorem maxOutDegree_le_iff [Fintype V] {D : Digraph V} {c : ℕ} :
    maxOutDegree D ≤ c ↔ ∀ v : V, outDegree D v ≤ c := by
  simp [maxOutDegree]

/-- The maximum out-degree of the empty digraph is `0`. -/
@[simp]
theorem maxOutDegree_bot [Fintype V] : maxOutDegree (⊥ : Digraph V) = 0 := by
  simp [maxOutDegree]

/-- On a nonempty finite vertex set, `maxOutDegree D` is attained by some vertex. -/
theorem exists_outDegree_eq_maxOutDegree [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ v : V, outDegree D v = maxOutDegree D := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (outDegree D)
  exact ⟨v, hv.symm⟩

/-- `D` is a $c$-orientation of `G` if `D` is an orientation of `G` with maximum out-degree at
most `c` (Section 2.1). -/
def IsCOrientation [Fintype V] (D : Digraph V) (G : SimpleGraph V) (c : ℕ) : Prop :=
  IsOrientationOf D G ∧ maxOutDegree D ≤ c

/-- Characterization of `IsCOrientation`. -/
theorem isCOrientation_iff [Fintype V] {D : Digraph V} {G : SimpleGraph V} {c : ℕ} :
    IsCOrientation D G c ↔ IsOrientationOf D G ∧ ∀ v : V, outDegree D v ≤ c := by
  simp [IsCOrientation, maxOutDegree_le_iff]

/-- Extract the underlying orientation from a $c$-orientation. -/
theorem IsCOrientation.isOrientationOf [Fintype V] {D : Digraph V} {G : SimpleGraph V} {c : ℕ}
    (h : IsCOrientation D G c) : IsOrientationOf D G :=
  h.1

/-- Extract the maximum out-degree bound from a $c$-orientation. -/
theorem IsCOrientation.maxOutDegree_le [Fintype V] {D : Digraph V} {G : SimpleGraph V} {c : ℕ}
    (h : IsCOrientation D G c) : maxOutDegree D ≤ c :=
  h.2

/-- Construct `IsCOrientation` from an orientation and a `maxOutDegree` bound. -/
theorem IsCOrientation.of_maxOutDegree_le [Fintype V] {D : Digraph V} {G : SimpleGraph V} {c : ℕ}
    (hD : IsOrientationOf D G) (hle : maxOutDegree D ≤ c) : IsCOrientation D G c :=
  ⟨hD, hle⟩

/-- Monotonicity of $c$-orientations in the bound `c`. -/
theorem IsCOrientation.mono [Fintype V] {D : Digraph V} {G : SimpleGraph V} {c₁ c₂ : ℕ}
    (h : IsCOrientation D G c₁) (hle : c₁ ≤ c₂) : IsCOrientation D G c₂ :=
  ⟨h.1, h.2.trans hle⟩

/-- Every simple graph admits an orientation. -/
theorem exists_isOrientationOf (G : SimpleGraph V) :
    ∃ D : Digraph V, IsOrientationOf D G :=
  ⟨digraphOfGraphOrientation (Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G)),
    isOrientationOf_digraphOfGraphOrientation _⟩

/-- The minimum possible maximum out-degree over all orientations of a finite simple graph `G`
(Section 3.1). -/
noncomputable def minMaxOutDegree [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ D : Digraph V, IsCOrientation D G c}

/-- The set of feasible orientation bounds is nonempty on any finite simple graph. -/
theorem nonempty_cOrientation_bounds [Fintype V] (G : SimpleGraph V) :
    {c : ℕ | ∃ D : Digraph V, IsCOrientation D G c}.Nonempty := by
  obtain ⟨D, hD⟩ := exists_isOrientationOf G
  exact ⟨maxOutDegree D, D, hD, le_rfl⟩

/-- Every finite simple graph admits an orientation achieving `minMaxOutDegree G`. -/
theorem exists_isCOrientation_minMaxOutDegree [Fintype V] (G : SimpleGraph V) :
    ∃ D : Digraph V, IsCOrientation D G (minMaxOutDegree G) :=
  Nat.sInf_mem (nonempty_cOrientation_bounds G)

/-- `minMaxOutDegree G` is a lower bound on the maximum out-degree of every orientation of `G`. -/
theorem minMaxOutDegree_le_of_isOrientationOf [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) : minMaxOutDegree G ≤ maxOutDegree D :=
  Nat.sInf_le ⟨D, hD, le_rfl⟩

/-- `minMaxOutDegree G ≤ c` if and only if `G` admits a $c$-orientation. -/
theorem minMaxOutDegree_le_iff [Fintype V] {G : SimpleGraph V} {c : ℕ} :
    minMaxOutDegree G ≤ c ↔ ∃ D : Digraph V, IsCOrientation D G c := by
  constructor
  · intro h
    obtain ⟨D, hD⟩ := exists_isCOrientation_minMaxOutDegree G
    exact ⟨D, hD.mono h⟩
  · rintro ⟨D, hD, hle⟩
    exact (minMaxOutDegree_le_of_isOrientationOf hD).trans hle

/-- Adjacency query procedure `Adjacent(u, v)` from Algorithm 1: tests membership in the
out-neighbor sets of both `u` and `v`. -/
def adjacentQuery (D : Digraph V) [DecidableRel D.Adj] (u v : V) : Bool :=
  decide (D.Adj v u ∨ D.Adj u v)

/-- Correctness of `adjacentQuery`: returns `true` iff `G.Adj u v` (Section 1; Algorithm 1). -/
theorem adjacentQuery_eq_true_iff {D : Digraph V} [DecidableRel D.Adj]
    {G : SimpleGraph V} (hD : IsOrientationOf D G) (u v : V) :
    adjacentQuery D u v = true ↔ G.Adj u v := by
  simp only [adjacentQuery, decide_eq_true_eq, hD.adj_iff, or_comm]

/-- The combined size of the two adjacency lists searched by `adjacentQuery` is at most `2Δ`. -/
theorem adjacentQuery_work_le [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (u v : V) :
    (outNeighbors D u).card + (outNeighbors D v).card ≤ 2 * maxOutDegree D := by
  rw [← outDegree_eq_card_outNeighbors, ← outDegree_eq_card_outNeighbors]
  have hu := outDegree_le_maxOutDegree D u
  have hv := outDegree_le_maxOutDegree D v
  omega

end OrientationDefs

/-! ### 2. Dynamic Graph Edits and Edit-Sequences -/

section DynamicEdits

variable {V : Type*}

/-- Insert an undirected edge `{u, v}` into a simple graph `G` (for `u ≠ v`, adds `{u, v}`). -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Delete an undirected edge `{u, v}` from a simple graph `G`. -/
def deleteEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

/-- Adjacency characterization of `addEdge`. -/
theorem addEdge_adj {G : SimpleGraph V} {u v x y : V} :
    (addEdge G u v).Adj x y ↔
      G.Adj x y ∨ (x ≠ y ∧ (x = u ∧ y = v ∨ x = v ∧ y = u)) := by
  simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  tauto

/-- Adjacency characterization of `deleteEdge`. -/
theorem deleteEdge_adj {G : SimpleGraph V} {u v x y : V} :
    (deleteEdge G u v).Adj x y ↔
      G.Adj x y ∧ ¬ (x = u ∧ y = v ∨ x = v ∧ y = u) := by
  simp only [deleteEdge, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

/-- A single dynamic edge update operation (insertion or deletion). -/
inductive EdgeUpdate (V : Type*) where
  /-- Insert undirected edge `{u, v}`. -/
  | insert (u v : V)
  /-- Delete undirected edge `{u, v}`. -/
  | delete (u v : V)
deriving DecidableEq

/-- Apply a single `EdgeUpdate` to an undirected graph. -/
def applyUpdate (G : SimpleGraph V) : EdgeUpdate V → SimpleGraph V
  | .insert u v => addEdge G u v
  | .delete u v => deleteEdge G u v

/-- A valid single-edge edit step transforms `G` into `G'` by inserting a non-edge or deleting
an existing edge (Section 2.1). -/
def IsEditStep (G G' : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧
    ((¬ G.Adj u v ∧ G' = addEdge G u v) ∨ (G.Adj u v ∧ G' = deleteEdge G u v))

/-- Characterization of `IsEditStep`. -/
theorem isEditStep_iff {G G' : SimpleGraph V} :
    IsEditStep G G' ↔
      ∃ u v : V, u ≠ v ∧
        ((¬ G.Adj u v ∧ G' = addEdge G u v) ∨ (G.Adj u v ∧ G' = deleteEdge G u v)) :=
  Iff.rfl

/-- A finite sequence of graphs `(G_0, ..., G_t)` is an edit-sequence if consecutive graphs
differ by a single edge insertion or deletion (Section 2.1). -/
def IsEditSequence {t : ℕ} (Gs : Fin (t + 1) → SimpleGraph V) : Prop :=
  ∀ i : Fin t, IsEditStep (Gs i.castSucc) (Gs i.succ)

/-- Characterization of `IsEditSequence`. -/
theorem isEditSequence_iff {t : ℕ} {Gs : Fin (t + 1) → SimpleGraph V} :
    IsEditSequence Gs ↔ ∀ i : Fin t, IsEditStep (Gs i.castSucc) (Gs i.succ) :=
  Iff.rfl

/-- A sequence of digraphs is a sequence of orientations of `Gs` if each `Ds i` orients `Gs i`
(Section 2.1). -/
def IsOrientationSequence {t : ℕ} (Ds : Fin (t + 1) → Digraph V)
    (Gs : Fin (t + 1) → SimpleGraph V) : Prop :=
  ∀ i : Fin (t + 1), IsOrientationOf (Ds i) (Gs i)

/-- A sequence of digraphs is a sequence of $c$-orientations of `Gs` if each `Ds i` is a
$c$-orientation of `Gs i` (Section 2.1). -/
def IsCOrientationSequence [Fintype V] {t : ℕ} (Ds : Fin (t + 1) → Digraph V)
    (Gs : Fin (t + 1) → SimpleGraph V) (c : ℕ) : Prop :=
  ∀ i : Fin (t + 1), IsCOrientation (Ds i) (Gs i) c

/-- Characterization of `IsCOrientationSequence`. -/
theorem isCOrientationSequence_iff [Fintype V] {t : ℕ} {Ds : Fin (t + 1) → Digraph V}
    {Gs : Fin (t + 1) → SimpleGraph V} {c : ℕ} :
    IsCOrientationSequence Ds Gs c ↔ ∀ i : Fin (t + 1), IsCOrientation (Ds i) (Gs i) c :=
  Iff.rfl

/-- Insert a directed arc `(u, v)` into a digraph `D`. -/
def insertArc (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := D.Adj x y ∨ (x = u ∧ y = v)

/-- Adjacency characterization of `insertArc`. -/
@[simp]
theorem insertArc_adj {D : Digraph V} {u v x y : V} :
    (insertArc D u v).Adj x y ↔ D.Adj x y ∨ (x = u ∧ y = v) := Iff.rfl

/-- Delete both directions `(u, v)` and `(v, u)` of an undirected edge `{u, v}` from a digraph
(matching `deletion(u, v)` in Algorithms 1, 2, 3, and 5). -/
def deleteUndirectedArc (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := D.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))

/-- Adjacency characterization of `deleteUndirectedArc`. -/
@[simp]
theorem deleteUndirectedArc_adj {D : Digraph V} {u v x y : V} :
    (deleteUndirectedArc D u v).Adj x y ↔
      D.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := Iff.rfl

/-- Inserting arc `(u, v)` for a non-edge `{u, v}` (`u ≠ v`) yields an orientation of
`addEdge G u v`. -/
theorem IsOrientationOf.insertArc {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    IsOrientationOf (insertArc D u v) (addEdge G u v) := by
  have hnuv : ¬ D.Adj u v := fun h ↦ hnadj (hD.adj_of_dir h)
  have hnvu : ¬ D.Adj v u := fun h ↦ hnadj (hD.adj_of_dir h).symm
  constructor
  · rintro x y ⟨hxy | ⟨rfl, rfl⟩, hyx | ⟨h1, h2⟩⟩
    · exact hD.1 x y ⟨hxy, hyx⟩
    · subst h1 h2; exact hnvu hxy
    · exact hnvu hyx
    · exact hne h1.symm
  · intro x y
    rw [addEdge_adj, insertArc_adj, insertArc_adj, hD.adj_iff]
    constructor
    · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact h.imp Or.inl Or.inl
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro ((h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩))
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩

/-- Deleting `{u, v}` from an orientation `D` of `G` yields an orientation of `deleteEdge G u v`. -/
theorem IsOrientationOf.deleteUndirectedArc {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) (u v : V) :
    IsOrientationOf (deleteUndirectedArc D u v) (deleteEdge G u v) := by
  constructor
  · rintro x y ⟨⟨hxy, _⟩, ⟨hyx, _⟩⟩
    exact hD.1 x y ⟨hxy, hyx⟩
  · intro x y
    rw [deleteEdge_adj, deleteUndirectedArc_adj, deleteUndirectedArc_adj, hD.adj_iff]
    tauto

/-- Out-degree of `u` increases by `1` when inserting a new arc `(u, v)`. -/
theorem outDegree_insertArc_self [Finite V] {D : Digraph V} {u v : V} (hnuv : ¬ D.Adj u v) :
    outDegree (insertArc D u v) u = outDegree D u + 1 := by
  have hset : {w : V | (insertArc D u v).Adj u w} = insert v {w : V | D.Adj u w} := by
    ext w
    simp [eq_comm, or_comm]
  rw [outDegree, outDegree, hset]
  exact Set.ncard_insert_of_notMem hnuv (Set.toFinite _)

/-- Out-degree of any vertex `w ≠ u` is unchanged when inserting arc `(u, v)`. -/
theorem outDegree_insertArc_of_ne {D : Digraph V} {u v w : V} (hw : w ≠ u) :
    outDegree (insertArc D u v) w = outDegree D w := by
  have hset : {x : V | (insertArc D u v).Adj w x} = {x : V | D.Adj w x} := by
    ext x
    simp [hw]
  rw [outDegree, outDegree, hset]

/-- Deleting an undirected edge never increases any vertex out-degree. -/
theorem outDegree_deleteUndirectedArc_le [Finite V] (D : Digraph V) (u v w : V) :
    outDegree (deleteUndirectedArc D u v) w ≤ outDegree D w :=
  outDegree_mono (D₁ := deleteUndirectedArc D u v) (D₂ := D) (fun _ _ h ↦ h.1) w

/-- Deleting an undirected edge never increases the maximum out-degree. -/
theorem maxOutDegree_deleteUndirectedArc_le [Fintype V] (D : Digraph V) (u v : V) :
    maxOutDegree (deleteUndirectedArc D u v) ≤ maxOutDegree D :=
  maxOutDegree_le_iff.2 fun w ↦
    (outDegree_deleteUndirectedArc_le D u v w).trans (outDegree_le_maxOutDegree D w)

/-- **Section 3.3 Pruning Rule 1**: if inserting `(u, v)` leaves `u`'s new out-degree strictly
below the previous maximum out-degree $\Delta$, then $\Delta$ is unchanged. -/
theorem maxOutDegree_insertArc_eq_of_lt [Fintype V] {D : Digraph V} {u v : V}
    (hlt : outDegree (insertArc D u v) u < maxOutDegree D) :
    maxOutDegree (insertArc D u v) = maxOutDegree D := by
  apply le_antisymm
  · rw [maxOutDegree_le_iff]
    intro w
    by_cases hwu : w = u
    · subst hwu; exact hlt.le
    · rw [outDegree_insertArc_of_ne hwu]
      exact outDegree_le_maxOutDegree D w
  · rw [maxOutDegree_le_iff]
    intro w
    exact (outDegree_mono (D₁ := D) (D₂ := insertArc D u v) (fun _ _ h ↦ Or.inl h) w).trans
      (outDegree_le_maxOutDegree _ w)

/-- **Section 3.3 Pruning Rule 2**: every orientation of a nonempty graph has maximum out-degree
at least `1`, so any $1$-orientation is already optimal. -/
theorem one_le_maxOutDegree_of_adj [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : G.Adj u v) :
    1 ≤ maxOutDegree D := by
  rcases (hD.adj_iff u v).1 huv with hdir | hrev
  · have hpos : 0 < outDegree D u :=
      Set.ncard_pos (Set.toFinite _) |>.2 ⟨v, hdir⟩
    exact (Nat.succ_le_of_lt hpos).trans (outDegree_le_maxOutDegree D u)
  · have hpos : 0 < outDegree D v :=
      Set.ncard_pos (Set.toFinite _) |>.2 ⟨u, hrev⟩
    exact (Nat.succ_le_of_lt hpos).trans (outDegree_le_maxOutDegree D v)

/-- If a graph has at least one edge and admits a $1$-orientation, then its optimal maximum
out-degree is `1` (Section 3.3). -/
theorem minMaxOutDegree_eq_one_of_oneOrientation [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsCOrientation D G 1) {u v : V} (huv : G.Adj u v) :
    minMaxOutDegree G = 1 := by
  apply le_antisymm
  · exact minMaxOutDegree_le_iff.2 ⟨D, hD⟩
  · obtain ⟨Dopt, hDopt, hle⟩ := exists_isCOrientation_minMaxOutDegree G
    exact (one_le_maxOutDegree_of_adj hDopt huv).trans hle

end DynamicEdits

/-! ### 3. Arboricity, Forest-Rooting $\alpha$-Orientations, and the $C_3$ Example -/

section Arboricity

variable {V : Type*}

/-- A simple graph `G` admits a `k`-forest partition if its edges can be partitioned into `k`
pairwise edge-disjoint acyclic spanning subgraphs (Sections 1 and 2.1). -/
def IsForestPartition (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → SimpleGraph V,
    (∀ i, (F i).IsAcyclic) ∧
    (∀ i, F i ≤ G) ∧
    (⨆ i, F i = G) ∧
    Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet)

/-- Characterization of `IsForestPartition`. -/
theorem isForestPartition_iff {G : SimpleGraph V} {k : ℕ} :
    IsForestPartition G k ↔
      ∃ F : Fin k → SimpleGraph V,
        (∀ i, (F i).IsAcyclic) ∧
        (∀ i, F i ≤ G) ∧
        (⨆ i, F i = G) ∧
        Pairwise (fun i j ↦ Disjoint (F i).edgeSet (F j).edgeSet) :=
  Iff.rfl

/-- Monotonicity of forest partitions in the number of forests. -/
theorem IsForestPartition.mono {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (h : IsForestPartition G k) : IsForestPartition G m := by
  classical
  rcases h with ⟨F, hacyc, hle, hsup, hdisj⟩
  refine ⟨fun i ↦ if hi : i.1 < k then F ⟨i.1, hi⟩ else ⊥, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < k
    · simp only [dite_eq_left, hi]; exact hacyc ⟨i.1, hi⟩
    · simp only [hi]; exact SimpleGraph.isAcyclic_bot
  · intro i
    by_cases hi : i.1 < k
    · simp only [dite_eq_left, hi]; exact hle ⟨i.1, hi⟩
    · simp only [hi]; exact bot_le
  · apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      by_cases hi : i.1 < k
      · simp only [dite_eq_left, hi]; exact hle ⟨i.1, hi⟩
      · simp only [hi]; exact bot_le
    · rw [← hsup]
      refine iSup_le fun j ↦ ?_
      have hj : (⟨j.1, lt_of_lt_of_le j.2 hkm⟩ : Fin m).1 < k := j.2
      calc F j = (if h : (⟨j.1, lt_of_lt_of_le j.2 hkm⟩ : Fin m).1 < k
              then F ⟨j.1, h⟩ else ⊥) := by simp [hj]
        _ ≤ _ := le_iSup (fun i : Fin m ↦ if hi : i.1 < k then F ⟨i.1, hi⟩ else ⊥)
            ⟨j.1, lt_of_lt_of_le j.2 hkm⟩
  · intro i j hij
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [dite_eq_left, hi, hj]
      exact hdisj (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

/-- Every finite simple graph can be partitioned into `|E(G)|` single-edge forests. -/
theorem exists_isForestPartition [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, IsForestPartition G k := by
  classical
  have := Fintype.ofFinite V
  let eEquiv := Fintype.equivFin G.edgeFinset
  refine ⟨Fintype.card G.edgeFinset,
    fun i ↦ SimpleGraph.fromEdgeSet {(eEquiv.symm i).1}, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd : c.edges.Nodup := hc.isTrail.edges_nodup
    have hsub : ∀ e ∈ c.edges, e = (eEquiv.symm i).1 := by
      intro e he
      have hmem : e ∈ (SimpleGraph.fromEdgeSet {(eEquiv.symm i).1}).edgeSet :=
        c.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hmem
      exact Set.mem_singleton_iff.1 hmem.1
    have hle1 : c.edges.length ≤ 1 := by
      cases hed : c.edges with
      | nil => simp
      | cons e₁ rest =>
        cases rest with
        | nil => simp
        | cons e₂ rest' =>
          exfalso
          have h1 : e₁ = (eEquiv.symm i).1 := hsub e₁ (by simp [hed])
          have h2 : e₂ = (eEquiv.symm i).1 := hsub e₂ (by simp [hed])
          rw [hed, List.nodup_cons] at hnd
          exact hnd.1 (by simp [h1, h2])
    rw [SimpleGraph.Walk.length_edges] at hle1
    omega
  · intro i u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    have hmem : s(u, v) ∈ G.edgeFinset := by
      rw [Set.mem_singleton_iff.1 huv.1]
      exact (eEquiv.symm i).2
    exact G.mem_edgeSet.1 (G.mem_edgeFinset.1 hmem)
  · apply le_antisymm
    · refine iSup_le fun i u v huv ↦ ?_
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      have hmem : s(u, v) ∈ G.edgeFinset := by
        rw [Set.mem_singleton_iff.1 huv.1]
        exact (eEquiv.symm i).2
      exact G.mem_edgeSet.1 (G.mem_edgeFinset.1 hmem)
    · intro u v huv
      rw [SimpleGraph.iSup_adj]
      let e : G.edgeFinset := ⟨s(u, v), G.mem_edgeFinset.2 (G.mem_edgeSet.2 huv)⟩
      refine ⟨eEquiv e, ?_⟩
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨by simp [e], huv.ne⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he₁ he₂
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he₁ he₂
    have h1 := Set.mem_singleton_iff.1 he₁.1
    have h2 := Set.mem_singleton_iff.1 he₂.1
    exact hij (eEquiv.symm.injective (Subtype.ext (h1.symm.trans h2)))

/-- The arboricity $\alpha(G)$ of a finite simple graph: the smallest `k` such that `G` can be
partitioned into `k` forests (Sections 1 and 2.1). -/
noncomputable def arboricity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsForestPartition G k}

/-- `arboricity G ≤ k` if and only if `G` admits a `k`-forest partition. -/
theorem arboricity_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    arboricity G ≤ k ↔ IsForestPartition G k := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_isForestPartition G
    exact (Nat.sInf_mem (⟨m, hm⟩ : {n : ℕ | IsForestPartition G n}.Nonempty)).mono h
  · intro h
    exact Nat.sInf_le h

/-- A graph-sequence `Gs` has bounded arboricity `α` if `arboricity (Gs i) ≤ α` for all `i`
(Section 2.1). -/
def HasBoundedArboricity {t : ℕ} (Gs : Fin (t + 1) → SimpleGraph V) (α : ℕ) : Prop :=
  0 < α ∧ ∀ i : Fin (t + 1), arboricity (Gs i) ≤ α

/-- Characterization of `HasBoundedArboricity`. -/
theorem hasBoundedArboricity_iff {t : ℕ} {Gs : Fin (t + 1) → SimpleGraph V} {α : ℕ} :
    HasBoundedArboricity Gs α ↔ 0 < α ∧ ∀ i : Fin (t + 1), arboricity (Gs i) ≤ α :=
  Iff.rfl

/-- Every finite forest admits a $1$-orientation (Section 1: rooting each tree and orienting edges
towards the root). -/
theorem exists_oneOrientation_of_isAcyclic [Fintype V] {F : SimpleGraph V} (hF : F.IsAcyclic) :
    ∃ D : Digraph V, IsCOrientation D F 1 := by
  classical
  have hE : Fintype (Graph.ofSimpleGraph F).edgeSet := Fintype.ofFinite _
  have hcond : ∀ S : Finset (Graph.ofSimpleGraph F).vertexSet,
      #((Graph.ofSimpleGraph F).internalEdges S) ≤ ∑ _x ∈ S, (1 : ℕ) := by
    intro S
    let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : #((Graph.ofSimpleGraph F).internalEdges S) ≤
        (F.induce (S' : Set V)).edgeSet.ncard := by
      rw [← (F.induce (S' : Set V)).coe_edgeFinset, Set.ncard_coe_finset,
        SimpleGraph.edgeFinset_card]
      let f : {e : (Graph.ofSimpleGraph F).edgeSet //
          e ∈ (Graph.ofSimpleGraph F).internalEdges S} → (F.induce (S' : Set V)).edgeSet :=
        fun ⟨e, he⟩ ↦ by
          have hex := (Graph.mem_internalEdges (G := Graph.ofSimpleGraph F)).1 he
          let x := hex.choose
          have hx := hex.choose_spec
          let y := hx.2.choose
          have hy := hx.2.choose_spec
          have hlink := hy.2
          rw [Graph.ofSimpleGraph_isLink] at hlink
          have hxS : x.1 ∈ (S' : Set V) := Finset.mem_coe.2 (Finset.mem_map_of_mem _ hx.1)
          have hyS : y.1 ∈ (S' : Set V) := Finset.mem_coe.2 (Finset.mem_map_of_mem _ hy.1)
          have hadj : (F.induce (S' : Set V)).Adj ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ :=
            F.mem_edgeSet.1 (hlink.1 ▸ hlink.2)
          exact ⟨s(⟨x.1, hxS⟩, ⟨y.1, hyS⟩), (F.induce (S' : Set V)).mem_edgeSet.2 hadj⟩
      have hfinj : Function.Injective f := by
        rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfeq
        have hval := congrArg (Sym2.map Subtype.val ∘ Subtype.val) hfeq
        dsimp [f] at hval
        have hlink₁ := ((Graph.mem_internalEdges (G := Graph.ofSimpleGraph F)).1
          he₁).choose_spec.2.choose_spec.2
        have hlink₂ := ((Graph.mem_internalEdges (G := Graph.ofSimpleGraph F)).1
          he₂).choose_spec.2.choose_spec.2
        rw [Graph.ofSimpleGraph_isLink] at hlink₁ hlink₂
        exact Subtype.ext (Subtype.ext (hlink₁.1.trans (hval.trans hlink₂.1.symm)))
      have hle := Fintype.card_le_of_injective f hfinj
      simpa only [Fintype.card_coe] using hle
    have hacycS : (F.induce (S' : Set V)).IsAcyclic := hF.induce (S' : Set V)
    have hedge_le : (F.induce (S' : Set V)).edgeSet.ncard ≤ S'.card := by
      have hcc := hacycS.ncard_edgeSet_add_card_connectedComponent
      have hcardV : Nat.card (S' : Set V) = S'.card := by simp
      omega
    have hS' : S'.card = S.card := Finset.card_map _
    calc #((Graph.ofSimpleGraph F).internalEdges S)
        ≤ (F.induce (S' : Set V)).edgeSet.ncard := hcard
      _ ≤ S'.card := hedge_le
      _ = S.card := hS'
      _ = ∑ _x ∈ S, (1 : ℕ) := by simp
  obtain ⟨o, ho⟩ :=
    (@Graph.exists_orientation_outdegree_le_iff V (Sym2 V) (Graph.ofSimpleGraph F) hE _
      (fun _ ↦ 1)).2 hcond
  refine ⟨digraphOfGraphOrientation o, isOrientationOf_digraphOfGraphOrientation o, ?_⟩
  rw [maxOutDegree_le_iff]
  intro v
  rw [outDegree_digraphOfGraphOrientation]
  exact ho ⟨v, Set.mem_univ v⟩

/-- **Static $\alpha$-orientation existence (Section 1)**: if `G` can be partitioned into `k`
forests, then `G` admits a `k`-orientation. -/
theorem exists_cOrientation_of_isForestPartition [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hpart : IsForestPartition G k) : ∃ D : Digraph V, IsCOrientation D G k := by
  classical
  rcases hpart with ⟨F, hacyc, hle, hsup, hdisj⟩
  have hD : ∀ i : Fin k, ∃ D : Digraph V, IsCOrientation D (F i) 1 :=
    fun i ↦ exists_oneOrientation_of_isAcyclic (hacyc i)
  choose D hD using hD
  let Dtot : Digraph V := ⨆ i : Fin k, D i
  have hDtot_adj : ∀ u v, Dtot.Adj u v ↔ ∃ i, (D i).Adj u v := fun u v ↦ by
    change (sSup (Set.range D)).Adj u v ↔ ∃ i, (D i).Adj u v
    simp [Digraph.sSup_adj]
  have hdisj_dir : ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ u v, ¬ ((D i).Adj u v ∧ (D j).Adj u v) := by
    intro i j hij u v ⟨hi, hj⟩
    have h1 : s(u, v) ∈ (F i).edgeSet := (F i).mem_edgeSet.2 ((hD i).1.adj_of_dir hi)
    have h2 : s(u, v) ∈ (F j).edgeSet := (F j).mem_edgeSet.2 ((hD j).1.adj_of_dir hj)
    exact Set.disjoint_left.1 (hdisj hij) h1 h2
  have hdisj_opp : ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ u v, ¬ ((D i).Adj u v ∧ (D j).Adj v u) := by
    intro i j hij u v ⟨hi, hj⟩
    have h1 : s(u, v) ∈ (F i).edgeSet := (F i).mem_edgeSet.2 ((hD i).1.adj_of_dir hi)
    have h2 : s(u, v) ∈ (F j).edgeSet :=
      (F j).mem_edgeSet.2 ((hD j).1.adj_of_dir hj).symm
    exact Set.disjoint_left.1 (hdisj hij) h1 h2
  refine ⟨Dtot, ⟨?_, ?_⟩, ?_⟩
  · rintro u v ⟨huv, hvu⟩
    rw [hDtot_adj] at huv hvu
    rcases huv with ⟨i, hi⟩
    rcases hvu with ⟨j, hj⟩
    by_cases hij : i = j
    · subst hij; exact (hD i).1.not_adj_symm hi hj
    · exact hdisj_opp hij u v ⟨hi, hj⟩
  · intro u v
    rw [← hsup, SimpleGraph.iSup_adj, hDtot_adj, hDtot_adj]
    constructor
    · rintro ⟨i, hi⟩
      rcases ((hD i).1.adj_iff u v).1 hi with hdir | hrev
      · exact Or.inl ⟨i, hdir⟩
      · exact Or.inr ⟨i, hrev⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨i, (hD i).1.adj_of_dir hi⟩
      · exact ⟨i, ((hD i).1.adj_of_dir hi).symm⟩
  · rw [maxOutDegree_le_iff]
    intro v
    have hsub : {w : V | Dtot.Adj v w} = ⋃ i : Fin k, {w : V | (D i).Adj v w} := by
      ext w
      simp [hDtot_adj]
    rw [outDegree, hsub]
    have hfin : (⋃ i : Fin k, {w : V | (D i).Adj v w}).ncard ≤
        ∑ i : Fin k, ({w : V | (D i).Adj v w}).ncard := by
      have hcard_eq : (⋃ i : Fin k, {w : V | (D i).Adj v w}).ncard =
          (Finset.univ.biUnion (fun i : Fin k ↦ Finset.univ.filter ((D i).Adj v))).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext w
        simp
      rw [hcard_eq]
      calc (Finset.univ.biUnion (fun i : Fin k ↦ Finset.univ.filter ((D i).Adj v))).card
          ≤ ∑ i : Fin k, (Finset.univ.filter ((D i).Adj v)).card := Finset.card_biUnion_le
        _ = ∑ i : Fin k, ({w : V | (D i).Adj v w}).ncard := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Set.ncard_coe_finset]
            congr 1
            ext w
            simp
    calc (⋃ i : Fin k, {w : V | (D i).Adj v w}).ncard
        ≤ ∑ i : Fin k, outDegree (D i) v := hfin
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ (isCOrientation_iff.1 (hD i)).2 v
      _ = k := by simp

/-- Every finite simple graph `G` admits an $\alpha(G)$-orientation (Section 1). -/
theorem exists_arboricityOrientation [Fintype V] (G : SimpleGraph V) :
    ∃ D : Digraph V, IsCOrientation D G (arboricity G) :=
  exists_cOrientation_of_isForestPartition (arboricity_le_iff.1 le_rfl)

/-- The optimal maximum out-degree never exceeds the arboricity: $\Delta^*(G) \le \alpha(G)$. -/
theorem minMaxOutDegree_le_arboricity [Fintype V] (G : SimpleGraph V) :
    minMaxOutDegree G ≤ arboricity G :=
  minMaxOutDegree_le_iff.2 (exists_arboricityOrientation G)

/-- Cyclic $1$-orientation of the $3$-cycle $C_3$ (`0 → 1 → 2 → 0`). -/
def cyclicTriangleDigraph : Digraph (Fin 3) where
  Adj u v := v = u + 1

/-- `cyclicTriangleDigraph` is a $1$-orientation of `SimpleGraph.cycleGraph 3` (Section 3). -/
theorem isCOrientation_cyclicTriangleDigraph :
    IsCOrientation cyclicTriangleDigraph (SimpleGraph.cycleGraph 3) 1 := by
  constructor
  · constructor
    · intro u v ⟨h1, h2⟩
      fin_cases u <;> fin_cases v <;> simp [cyclicTriangleDigraph] at h1 h2
    · intro u v
      constructor
      · intro huv
        exact TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv
      · rintro (rfl | rfl)
        · exact TauCeti.cycleGraph_adj_add_one (by decide) u
        · exact (TauCeti.cycleGraph_adj_add_one (by decide) v).symm
  · rw [maxOutDegree_le_iff]
    intro v
    have hset : {w : Fin 3 | cyclicTriangleDigraph.Adj v w} = {v + 1} := by
      ext w; simp [cyclicTriangleDigraph]
    rw [outDegree, hset, Set.ncard_singleton]

/-- The optimal maximum out-degree of $C_3$ is `1` (Section 3). -/
theorem cycleGraph_three_minMaxOutDegree_eq_one :
    minMaxOutDegree (SimpleGraph.cycleGraph 3) = 1 :=
  minMaxOutDegree_eq_one_of_oneOrientation isCOrientation_cyclicTriangleDigraph
    (TauCeti.cycleGraph_adj_add_one (by decide) 0)

/-- The $3$-cycle $C_3$ is not acyclic, so it has no $1$-forest partition. -/
theorem not_isForestPartition_cycleGraph_three_one :
    ¬ IsForestPartition (SimpleGraph.cycleGraph 3) 1 := by
  rintro ⟨F, hacyc, hle, hsup, _⟩
  have hF0 : F 0 = SimpleGraph.cycleGraph 3 := by
    have : (⨆ i : Fin 1, F i) = F 0 := ciSup_unique
    exact this.symm.trans hsup
  have h01 : (SimpleGraph.cycleGraph 3).Adj 0 1 := TauCeti.cycleGraph_adj_add_one (by decide) 0
  have h12 : (SimpleGraph.cycleGraph 3).Adj 1 2 := TauCeti.cycleGraph_adj_add_one (by decide) 1
  have h20 : (SimpleGraph.cycleGraph 3).Adj 2 0 := TauCeti.cycleGraph_adj_add_one (by decide) 2
  have hcyc : ¬ (SimpleGraph.cycleGraph 3).IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    push Not
    refine ⟨0, SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil)), ?_⟩
    constructor
    · constructor
      · simp [SimpleGraph.Walk.edges]
      · intro h; cases h
    · simp [SimpleGraph.Walk.support]
  exact hcyc (hF0 ▸ hacyc 0)

private lemma cycleGraph_three_adj_of_ne {u v : Fin 3} (h : u ≠ v) :
    (SimpleGraph.cycleGraph 3).Adj u v := by
  fin_cases u <;> fin_cases v
  · exact (h rfl).elim
  · exact TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 0
  · exact (TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 2).symm
  · exact (TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 0).symm
  · exact (h rfl).elim
  · exact TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 1
  · exact TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 2
  · exact (TauCeti.cycleGraph_adj_add_one (m := 3) (by decide) 1).symm
  · exact (h rfl).elim

/-- The $3$-cycle $C_3$ can be partitioned into `2` forests (Section 3). -/
theorem isForestPartition_cycleGraph_three_two :
    IsForestPartition (SimpleGraph.cycleGraph 3) 2 := by
  let F0 : SimpleGraph (Fin 3) :=
    SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3)), s((1 : Fin 3), (2 : Fin 3))}
  let F1 : SimpleGraph (Fin 3) :=
    SimpleGraph.fromEdgeSet {s((2 : Fin 3), (0 : Fin 3))}
  refine ⟨![F0, F1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin 3 ↦ x.val) ?_
      intro v u w huv huw hu hw
      fin_cases v <;> fin_cases u <;> fin_cases w <;>
        simp [F0, SimpleGraph.fromEdgeSet_adj] at huv huw hu hw ⊢
    · refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun x : Fin 3 ↦ x.val) ?_
      intro v u w huv huw hu hw
      fin_cases v <;> fin_cases u <;> fin_cases w <;>
        simp [F1, SimpleGraph.fromEdgeSet_adj] at huv huw hu hw ⊢
  · intro i u v huv
    exact cycleGraph_three_adj_of_ne huv.ne
  · ext u v
    rw [SimpleGraph.iSup_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact cycleGraph_three_adj_of_ne hi.ne
    · intro huv
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
      · fin_cases u
        · exact ⟨0, by simp [F0, SimpleGraph.fromEdgeSet_adj]⟩
        · exact ⟨0, by simp [F0, SimpleGraph.fromEdgeSet_adj]⟩
        · exact ⟨1, by simp [F1, SimpleGraph.fromEdgeSet_adj]⟩
      · fin_cases v
        · exact ⟨0, by simp [F0, SimpleGraph.fromEdgeSet_adj]⟩
        · exact ⟨0, by simp [F0, SimpleGraph.fromEdgeSet_adj]⟩
        · exact ⟨1, by simp [F1, SimpleGraph.fromEdgeSet_adj]⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.inductionOn with
    | _ u v =>
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · fin_cases u <;> fin_cases v <;>
          simp [F0, F1, SimpleGraph.edgeSet_fromEdgeSet] at he₁ he₂
      · fin_cases u <;> fin_cases v <;>
          simp [F0, F1, SimpleGraph.edgeSet_fromEdgeSet] at he₁ he₂

/-- The arboricity of $C_3$ is `2` (Section 3). -/
theorem cycleGraph_three_arboricity_eq_two :
    arboricity (SimpleGraph.cycleGraph 3) = 2 := by
  apply le_antisymm
  · exact arboricity_le_iff.2 isForestPartition_cycleGraph_three_two
  · by_contra hlt
    have hle1 : arboricity (SimpleGraph.cycleGraph 3) ≤ 1 := by omega
    exact not_isForestPartition_cycleGraph_three_one (arboricity_le_iff.1 hle1)

/-- **Section 3 separation example**: an $\alpha$-orientation is not necessarily optimal, since
$C_3$ has $\Delta^*(C_3) = 1 < 2 = \alpha(C_3)$. -/
theorem cycleGraph_three_minMaxOutDegree_lt_arboricity :
    minMaxOutDegree (SimpleGraph.cycleGraph 3) < arboricity (SimpleGraph.cycleGraph 3) := by
  rw [cycleGraph_three_minMaxOutDegree_eq_one, cycleGraph_three_arboricity_eq_two]
  omega

end Arboricity

/-! ### 4. Edge Flipping, Directed Paths, and Improving-Path Reorientation -/

section Flipping

variable {V : Type*}

/-- Flip a single directed edge `(u, v)` to `(v, u)`: removes `(u, v)` and inserts `(v, u)`
(Section 2.1). -/
def flipEdge (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := (D.Adj x y ∧ ¬ (x = u ∧ y = v)) ∨ (x = v ∧ y = u)

/-- Adjacency characterization of `flipEdge`. -/
@[simp]
theorem flipEdge_adj {D : Digraph V} {u v x y : V} :
    (flipEdge D u v).Adj x y ↔ (D.Adj x y ∧ ¬ (x = u ∧ y = v)) ∨ (x = v ∧ y = u) :=
  Iff.rfl

/-- Flipping an existing arc `(u, v)` of an orientation `D` of `G` yields another orientation
of `G`. -/
theorem IsOrientationOf.flipEdge {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : D.Adj u v) :
    IsOrientationOf (flipEdge D u v) G := by
  have hne : u ≠ v := hD.ne_of_adj huv
  have hnvu : ¬ D.Adj v u := hD.not_adj_symm huv
  constructor
  · rintro x y ⟨⟨hxy, hne1⟩ | ⟨rfl, rfl⟩, ⟨hyx, hne2⟩ | ⟨h1, h2⟩⟩
    · exact hD.1 x y ⟨hxy, hyx⟩
    · subst h1 h2; exact hne1 ⟨rfl, rfl⟩
    · exact hne2 ⟨rfl, rfl⟩
    · exact hne h2.symm
  · intro x y
    rw [hD.adj_iff, flipEdge_adj, flipEdge_adj]
    constructor
    · rintro (h | h)
      · by_cases hxy : x = u ∧ y = v
        · exact Or.inr (Or.inr ⟨hxy.2, hxy.1⟩)
        · exact Or.inl (Or.inl ⟨h, hxy⟩)
      · by_cases hyx : y = u ∧ x = v
        · exact Or.inl (Or.inr ⟨hyx.2, hyx.1⟩)
        · exact Or.inr (Or.inl ⟨h, hyx⟩)
    · rintro ((⟨h, _⟩ | ⟨rfl, rfl⟩) | (⟨h, _⟩ | ⟨rfl, rfl⟩))
      · exact Or.inl h
      · exact Or.inr huv
      · exact Or.inr h
      · exact Or.inl huv

/-- Flipping `(u, v)` decreases the out-degree of `u` by `1`. -/
theorem outDegree_flipEdge_self {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : D.Adj u v) :
    outDegree (flipEdge D u v) u = outDegree D u - 1 := by
  have hne : u ≠ v := hD.ne_of_adj huv
  have hset : {w : V | (flipEdge D u v).Adj u w} = {w : V | D.Adj u w} \ {v} := by
    ext w
    simp [hne]
  rw [outDegree, outDegree, hset, Set.ncard_sdiff_singleton_of_mem huv]

/-- Flipping `(u, v)` increases the out-degree of `v` by `1`. -/
theorem outDegree_flipEdge_target [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : D.Adj u v) :
    outDegree (flipEdge D u v) v = outDegree D v + 1 := by
  have hne : v ≠ u := (hD.ne_of_adj huv).symm
  have hnvu : ¬ D.Adj v u := hD.not_adj_symm huv
  have hset : {w : V | (flipEdge D u v).Adj v w} = insert u {w : V | D.Adj v w} := by
    ext w
    simp [hne, eq_comm, or_comm]
  rw [outDegree, outDegree, hset]
  exact Set.ncard_insert_of_notMem hnvu (Set.toFinite _)

/-- Flipping `(u, v)` leaves the out-degree of every vertex `w ∉ {u, v}` unchanged. -/
theorem outDegree_flipEdge_of_ne {D : Digraph V} {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    outDegree (flipEdge D u v) w = outDegree D w := by
  have hset : {x : V | (flipEdge D u v).Adj w x} = {x : V | D.Adj w x} := by
    ext x
    simp [hwu, hwv]
  rw [outDegree, outDegree, hset]

/-- The quadratic out-degree potential $\sum_{v \in V} \mathrm{outdeg}(v)^2$. -/
noncomputable def potentialSq [Fintype V] (D : Digraph V) : ℕ :=
  ∑ v : V, outDegree D v ^ 2

/-- Flipping an arc `(u, v)` with `outDegree D v + 1 < outDegree D u` strictly decreases
`potentialSq`. -/
theorem potentialSq_flipEdge_lt [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u v : V} (huv : D.Adj u v)
    (himpr : outDegree D v + 1 < outDegree D u) :
    potentialSq (flipEdge D u v) < potentialSq D := by
  classical
  have hne : u ≠ v := hD.ne_of_adj huv
  have hpos : 1 ≤ outDegree D u := by omega
  have hrest : ∀ w ∈ (Finset.univ.erase u).erase v,
      outDegree (flipEdge D u v) w ^ 2 = outDegree D w ^ 2 := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    rw [outDegree_flipEdge_of_ne hw.2.1 hw.1]
  have hsplit : ∀ f : V → ℕ,
      ∑ w : V, f w = f u + f v + ∑ w ∈ (Finset.univ.erase u).erase v, f w := by
    intro f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ u)]
    have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ f hv, add_assoc]
  rw [potentialSq, potentialSq, hsplit, hsplit]
  have hsum_eq :
      ∑ w ∈ (Finset.univ.erase u).erase v, outDegree (flipEdge D u v) w ^ 2 =
        ∑ w ∈ (Finset.univ.erase u).erase v, outDegree D w ^ 2 :=
    Finset.sum_congr rfl hrest
  rw [hsum_eq, outDegree_flipEdge_self hD huv, outDegree_flipEdge_target hD huv]
  have hdu : outDegree D u = (outDegree D u - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  nlinarith

/-- A list `L : List V` represents a simple directed $u$-$y$-path in `D` if it has no repeated
vertices, starts at `u`, ends at `y`, and consecutive vertices are adjacent in `D`
(Section 2.1). -/
def IsSimpleDirectedPath (D : Digraph V) (u y : V) (L : List V) : Prop :=
  L.Nodup ∧ L.head? = some u ∧ L.getLast? = some y ∧ L.IsChain D.Adj

/-- Characterization of `IsSimpleDirectedPath`. -/
theorem isSimpleDirectedPath_iff {D : Digraph V} {u y : V} {L : List V} :
    IsSimpleDirectedPath D u y L ↔
      L.Nodup ∧ L.head? = some u ∧ L.getLast? = some y ∧ L.IsChain D.Adj :=
  Iff.rfl

/-- Flip every consecutive edge along a vertex list `L` (Section 2.1). -/
def flipPath (D : Digraph V) : List V → Digraph V
  | [] => D
  | [_] => D
  | u :: v :: rest => flipPath (flipEdge D u v) (v :: rest)

/-- Flipping a `0`- or `1`-vertex list does not change `D`. -/
@[simp]
theorem flipPath_nil (D : Digraph V) : flipPath D [] = D := by
  rfl

/-- Flipping a singleton path does not change `D`. -/
@[simp]
theorem flipPath_singleton (D : Digraph V) (u : V) : flipPath D [u] = D := by
  rfl

/-- Unfolding `flipPath` on a path of length at least one edge. -/
@[simp]
theorem flipPath_cons_cons (D : Digraph V) (u v : V) (rest : List V) :
    flipPath D (u :: v :: rest) = flipPath (flipEdge D u v) (v :: rest) := by
  rfl

/-- Helper: in a simple directed path `u :: v :: rest`, `u` is distinct from all vertices in
`v :: rest`, so subsequent flips in `v :: rest` do not alter `outDegree _ u` or arcs incident
to `u`. -/
private theorem outDegree_flipPath_of_notMem {D : Digraph V} {L : List V} {w : V}
    (hw : w ∉ L) : outDegree (flipPath D L) w = outDegree D w := by
  induction L generalizing D with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [List.mem_cons, not_or] at hw
      rw [flipPath_cons_cons, ih (by simp [hw.2]), outDegree_flipEdge_of_ne hw.1 hw.2.1]

/-- Helper: flipping `flipEdge D u v` preserves `IsChain` along any list not containing `u`. -/
private theorem isChain_flipEdge_of_notMem {D : Digraph V} {u v : V} {L : List V}
    (hnot : u ∉ L) (hchain : L.IsChain D.Adj) :
    L.IsChain (flipEdge D u v).Adj := by
  induction L with
  | nil => exact List.IsChain.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.IsChain.singleton a
    | cons b tail =>
      simp only [List.mem_cons, not_or] at hnot
      rw [List.isChain_cons_cons] at hchain ⊢
      refine ⟨Or.inl ⟨hchain.1, fun ⟨hau, _⟩ ↦ hnot.1 hau.symm⟩, ih ?_ hchain.2⟩
      simp [hnot.2]

private theorem flipPath_isOrientationOf_aux {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {L : List V} (hnd : L.Nodup) (hchain : L.IsChain D.Adj) :
    IsOrientationOf (flipPath D L) G := by
  induction L generalizing D with
  | nil => exact hD
  | cons a rest ih =>
    cases rest with
    | nil => exact hD
    | cons b tail =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons] at hchain
      rw [flipPath_cons_cons]
      exact ih (hD.flipEdge hchain.1) hnd.2 (isChain_flipEdge_of_notMem hnd.1 hchain.2)

/-- Flipping all edges of a simple directed path `L` in an orientation `D` of `G` yields another
orientation of `G` (Sections 2.1 and 3.2.1). -/
theorem IsOrientationOf.flipPath {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u y : V} {L : List V}
    (hP : IsSimpleDirectedPath D u y L) :
    IsOrientationOf (flipPath D L) G :=
  flipPath_isOrientationOf_aux hD hP.1 hP.2.2.2

/-- Exact vertex out-degree update under `flipPath` for any simple directed path `L` with
distinct endpoints `u ≠ y`: `u` loses `1`, `y` gains `1`, and every intermediate or off-path
vertex keeps its out-degree (Section 3.2.1). -/
private theorem outDegree_flipPath_aux [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) :
    ∀ {L : List V} {u y : V}, L.Nodup → L.head? = some u → L.getLast? = some y →
      L.IsChain D.Adj → u ≠ y →
      outDegree (flipPath D L) u = outDegree D u - 1 ∧
      outDegree (flipPath D L) y = outDegree D y + 1 ∧
      ∀ w : V, w ≠ u → w ≠ y → outDegree (flipPath D L) w = outDegree D w
  | [], _, _, _, hhead, _, _, _ => by simp at hhead
  | [a], u, y, _, hhead, hlast, _, hne => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    exact (hne (hhead.symm.trans hlast)).elim
  | [a, b], u, y, hnd, hhead, hlast, hchain, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    rw [List.isChain_cons_cons] at hchain
    refine ⟨?_, ?_, ?_⟩
    · simpa [flipPath] using outDegree_flipEdge_self hD hchain.1
    · simpa [flipPath] using outDegree_flipEdge_target hD hchain.1
    · intro w hwu hwy
      simpa [flipPath] using outDegree_flipEdge_of_ne hwu hwy
  | a :: b :: c :: tail, u, y, hnd, hhead, hlast, hchain, hne => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst a
    rw [List.nodup_cons] at hnd
    rw [List.isChain_cons_cons] at hchain
    have hD' : IsOrientationOf (flipEdge D u b) G := hD.flipEdge hchain.1
    have hchain' : (b :: c :: tail).IsChain (flipEdge D u b).Adj :=
      isChain_flipEdge_of_notMem hnd.1 hchain.2
    have hlast' : (b :: c :: tail).getLast? = some y := by
      simpa using hlast
    have hy_mem : y ∈ c :: tail := by
      have hmem := List.mem_of_getLast? hlast'
      have hne_by : b ≠ y := by
        intro hby
        subst hby
        have hnd2 := hnd.2
        rw [List.nodup_cons] at hnd2
        have hlast2 : (c :: tail).getLast? = some b := by simpa using hlast'
        exact hnd2.1 (List.mem_of_getLast? hlast2)
      rcases List.mem_cons.1 hmem with rfl | h
      · exact (hne_by rfl).elim
      · exact h
    have hby : b ≠ y := by
      intro heq
      subst heq
      have hnd2 := hnd.2
      rw [List.nodup_cons] at hnd2
      exact hnd2.1 hy_mem
    have ih := outDegree_flipPath_aux hD' hnd.2 rfl hlast' hchain' hby
    rw [flipPath_cons_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [outDegree_flipPath_of_notMem hnd.1, outDegree_flipEdge_self hD hchain.1]
    · rw [ih.2.1, outDegree_flipEdge_of_ne hne.symm hby.symm]
    · intro w hwu hwy
      by_cases hwb : w = b
      · subst hwb
        rw [ih.1, outDegree_flipEdge_target hD hchain.1]
        omega
      · rw [ih.2.2 w hwb hwy, outDegree_flipEdge_of_ne hwu hwb]

/-- Flipping a simple directed $u$-$y$-path (`u ≠ y`) decreases `outDegree u` by `1`
(Section 3.2.1). -/
theorem outDegree_flipPath_start [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u y : V} {L : List V}
    (hP : IsSimpleDirectedPath D u y L) (hne : u ≠ y) :
    outDegree (flipPath D L) u = outDegree D u - 1 :=
  (outDegree_flipPath_aux hD hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hne).1

/-- Flipping a simple directed $u$-$y$-path (`u ≠ y`) increases `outDegree y` by `1`
(Section 3.2.1). -/
theorem outDegree_flipPath_end [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u y : V} {L : List V}
    (hP : IsSimpleDirectedPath D u y L) (hne : u ≠ y) :
    outDegree (flipPath D L) y = outDegree D y + 1 :=
  (outDegree_flipPath_aux hD hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hne).2.1

/-- Flipping a simple directed $u$-$y$-path (`u ≠ y`) leaves all other out-degrees unchanged
(Section 3.2.1). -/
theorem outDegree_flipPath_of_ne [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u y w : V} {L : List V}
    (hP : IsSimpleDirectedPath D u y L) (hne : u ≠ y) (hwu : w ≠ u) (hwy : w ≠ y) :
    outDegree (flipPath D L) w = outDegree D w :=
  (outDegree_flipPath_aux hD hP.1 hP.2.1 hP.2.2.1 hP.2.2.2 hne).2.2 w hwu hwy

/-- **Improving path non-increase (Sections 3.2.1 and 3.2.2)**: flipping a simple directed
$u$-$y$-path with `outDegree D y + 1 < outDegree D u` keeps both endpoints strictly below
`outDegree D u` and never increases `maxOutDegree`. -/
theorem improvingPath_maxOutDegree_le [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u y : V} {L : List V}
    (hP : IsSimpleDirectedPath D u y L) (himpr : outDegree D y + 1 < outDegree D u) :
    maxOutDegree (flipPath D L) ≤ maxOutDegree D := by
  have hne : u ≠ y := fun h ↦ by subst h; omega
  rw [maxOutDegree_le_iff]
  intro w
  by_cases hwu : w = u
  · subst w
    rw [outDegree_flipPath_start hD hP hne]
    exact (Nat.sub_le _ _).trans (outDegree_le_maxOutDegree D u)
  · by_cases hwy : w = y
    · subst hwy
      rw [outDegree_flipPath_end hD hP hne]
      exact himpr.le.trans (outDegree_le_maxOutDegree D u)
    · rw [outDegree_flipPath_of_ne hD hP hne hwu hwy]
      exact outDegree_le_maxOutDegree D w

/-- **Improving path endpoint improvement**: after flipping an improving simple directed
$u$-$y$-path (`outDegree D y + 1 < outDegree D u`), both `u` and `y` have out-degree strictly
smaller than the original out-degree of `u`. -/
theorem improvingPath_endpoints_lt [Finite V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u y : V} {L : List V}
    (hP : IsSimpleDirectedPath D u y L) (himpr : outDegree D y + 1 < outDegree D u) :
    outDegree (flipPath D L) u < outDegree D u ∧ outDegree (flipPath D L) y < outDegree D u := by
  have hne : u ≠ y := fun h ↦ by subst h; omega
  rw [outDegree_flipPath_start hD hP hne, outDegree_flipPath_end hD hP hne]
  omega

/-- **Improving path quadratic potential drop**: flipping an improving simple directed
$u$-$y$-path strictly decreases `potentialSq D`. -/
theorem improvingPath_potentialSq_lt [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    (hD : IsOrientationOf D G) {u y : V} {L : List V}
    (hP : IsSimpleDirectedPath D u y L) (himpr : outDegree D y + 1 < outDegree D u) :
    potentialSq (flipPath D L) < potentialSq D := by
  classical
  have hne : u ≠ y := fun h ↦ by subst h; omega
  have hpos : 1 ≤ outDegree D u := by omega
  have hsplit : ∀ f : V → ℕ,
      ∑ w : V, f w = f u + f y + ∑ w ∈ (Finset.univ.erase u).erase y, f w := by
    intro f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ u)]
    have hy : y ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ y⟩
    rw [← Finset.add_sum_erase _ f hy, add_assoc]
  rw [potentialSq, potentialSq, hsplit, hsplit]
  have hsum_eq :
      ∑ w ∈ (Finset.univ.erase u).erase y, outDegree (flipPath D L) w ^ 2 =
        ∑ w ∈ (Finset.univ.erase u).erase y, outDegree D w ^ 2 := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    rw [outDegree_flipPath_of_ne hD hP hne hw.2.1 hw.1]
  rw [hsum_eq, outDegree_flipPath_start hD hP hne, outDegree_flipPath_end hD hP hne]
  have hdu : outDegree D u = (outDegree D u - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  nlinarith

end Flipping

end Papers.arxiv_2301_06968
