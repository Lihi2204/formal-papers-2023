module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Dhannya, N. S. Narayanaswamy, K. K.
   Nisha, "Exactly Hittable Interval Graphs", arXiv:2301.00387,
   https://arxiv.org/abs/2301.00387, DOI: https://doi.org/10.46298/dmtcs.10762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.SubtreeModel

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Order

/-!
# Core Definitions for "Exactly Hittable Interval Graphs" (`arXiv:2301.00387`)

This module defines the fundamental objects studied in S. M. Dhannya, N. S. Narayanaswamy, and
K. K. Nisha, *Exactly Hittable Interval Graphs* (`arXiv:2301.00387`):

* Hypergraph hitting sets, exact hitting sets, and intersection graphs of indexed set families and
  hypergraphs (`Hypergraph.IsHittingSet`, `Hypergraph.IsExactHittingSet`,
  `Hypergraph.IsExactlyHittable`, `setFamilyIntersectionGraph`).
* Discrete intervals, interval intersection models (`DiscreteInterval`, `IntervalModel`),
  interval graphs (`IsIntervalGraph`), proper interval graphs (`IsProperIntervalGraph`), and
  exactly hittable interval graphs (`IsExactlyHittableIntervalGraph`).
* Linear orderings of maximal cliques (`IsCliqueOrdering`), vertex clique endpoints
  (`leftCliqueIdx`, `rightCliqueIdx`), twin-freeness (`IsTwinFree`), and minimum clique covers
  of closed neighborhoods and graphs (`IsCliqueCover`, `IsMinCliqueCover`,
  `IsMinMaximalCliqueCoverOf`).
* The forbidden family $\mathcal{F}$ of Definition 1 (`InForbiddenFamily`,
  `ContainsForbiddenStructure`) and ordered clique partitions (`OrderedCliquePartition`,
  `HasOrderedCliquePartition`).
-/

public section

namespace Papers.arxiv_2301_00387

open SimpleGraph

/-! ### 1. Hypergraphs, Exact Hitting Sets, and Intersection Graphs -/

section Hypergraphs

variable {α : Type*} {V : Type*}

/-- A subset `T ⊆ V(H)` is a *hitting set* of a hypergraph `H` if every hyperedge of `H`
intersects `T`. -/
def HypergraphIsHittingSet (H : Hypergraph α) (T : Set α) : Prop :=
  T ⊆ H.vertexSet ∧ ∀ e ∈ H.edgeSet, (e ∩ T).Nonempty

theorem hypergraphIsHittingSet_iff {H : Hypergraph α} {T : Set α} :
    HypergraphIsHittingSet H T ↔ T ⊆ H.vertexSet ∧ ∀ e ∈ H.edgeSet, (e ∩ T).Nonempty :=
  Iff.rfl

/-- A subset `T ⊆ V(H)` is an *exact hitting set* of a hypergraph `H` if every hyperedge of `H`
contains a unique element of `T`. -/
def HypergraphIsExactHittingSet (H : Hypergraph α) (T : Set α) : Prop :=
  T ⊆ H.vertexSet ∧ ∀ e ∈ H.edgeSet, ∃! x, x ∈ e ∧ x ∈ T

theorem hypergraphIsExactHittingSet_iff {H : Hypergraph α} {T : Set α} :
    HypergraphIsExactHittingSet H T ↔
      T ⊆ H.vertexSet ∧ ∀ e ∈ H.edgeSet, ∃! x, x ∈ e ∧ x ∈ T :=
  Iff.rfl

/-- A hypergraph `H` is *exactly hittable* if it admits an exact hitting set. -/
def HypergraphIsExactlyHittable (H : Hypergraph α) : Prop :=
  ∃ T : Set α, HypergraphIsExactHittingSet H T

theorem hypergraphIsExactlyHittable_iff {H : Hypergraph α} :
    HypergraphIsExactlyHittable H ↔ ∃ T : Set α, HypergraphIsExactHittingSet H T :=
  Iff.rfl

/-- Every exact hitting set of `H` is a hitting set of `H`. -/
theorem HypergraphIsExactHittingSet.isHittingSet {H : Hypergraph α} {T : Set α}
    (h : HypergraphIsExactHittingSet H T) : HypergraphIsHittingSet H T :=
  ⟨h.1, fun e he ↦ let ⟨x, hx, _⟩ := h.2 e he; ⟨x, hx⟩⟩

/-- The *intersection graph* of a hypergraph `H`: vertices are hyperedges `e ∈ E(H)` and two
distinct hyperedges are adjacent iff they share a vertex. -/
def hypergraphIntersectionGraph (H : Hypergraph α) : SimpleGraph H.edgeSet where
  Adj e f := e ≠ f ∧ (e.1 ∩ f.1).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem hypergraphIntersectionGraph_adj {H : Hypergraph α} {e f : H.edgeSet} :
    (hypergraphIntersectionGraph H).Adj e f ↔ e ≠ f ∧ (e.1 ∩ f.1).Nonempty :=
  Iff.rfl

/-- The *intersection graph* of an indexed family of sets `F : V → Set α`. -/
def setFamilyIntersectionGraph (F : V → Set α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (F u ∩ F v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem setFamilyIntersectionGraph_adj {F : V → Set α} {u v : V} :
    (setFamilyIntersectionGraph F).Adj u v ↔ u ≠ v ∧ (F u ∩ F v).Nonempty :=
  Iff.rfl

/-- A set `S : Set α` is an *exact hitting set* of an indexed family `F : V → Set α` if every
member `F v` contains a unique element of `S`. -/
def FamilyIsExactHittingSet (F : V → Set α) (S : Set α) : Prop :=
  ∀ v : V, ∃! x, x ∈ S ∧ x ∈ F v

theorem familyIsExactHittingSet_iff {F : V → Set α} {S : Set α} :
    FamilyIsExactHittingSet F S ↔ ∀ v : V, ∃! x, x ∈ S ∧ x ∈ F v :=
  Iff.rfl

/-- An indexed family `F : V → Set α` is *exactly hittable* if it has an exact hitting set. -/
def FamilyIsExactlyHittable (F : V → Set α) : Prop :=
  ∃ S : Set α, FamilyIsExactHittingSet F S

theorem familyIsExactlyHittable_iff {F : V → Set α} :
    FamilyIsExactlyHittable F ↔ ∃ S : Set α, FamilyIsExactHittingSet F S :=
  Iff.rfl

/-- A subtree model `(T, S)` of `G` is *exactly hittable* if the family of vertex sets
`fun v ↦ (S v).verts` admits an exact hitting set in the host tree `T`. -/
def SubtreeModelIsExactlyHittable {I : Type*} (G : SimpleGraph V) {T : SimpleGraph I}
    (S : V → T.Subgraph) : Prop :=
  G.IsSubtreeModel T S ∧ FamilyIsExactlyHittable (fun v ↦ (S v).verts)

theorem subtreeModelIsExactlyHittable_iff {I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {S : V → T.Subgraph} :
    SubtreeModelIsExactlyHittable G S ↔
      G.IsSubtreeModel T S ∧ FamilyIsExactlyHittable (fun v ↦ (S v).verts) :=
  Iff.rfl

end Hypergraphs

/-! ### 2. Discrete Intervals, Interval Hypergraphs, and Interval Graphs -/

section Intervals

/-- A nonempty discrete interval `{i, i + 1, ..., j}` inside `Fin n` (modeling `[n] = {1, ..., n}`
via 0-based indexing). -/
@[ext]
structure DiscreteInterval (n : ℕ) where
  /-- Left endpoint of the interval. -/
  left : Fin n
  /-- Right endpoint of the interval. -/
  right : Fin n
  /-- Validity invariant `left ≤ right` ensuring nonemptiness. -/
  left_le_right : left ≤ right
  deriving DecidableEq

/-- The underlying set `{x : Fin n | I.left ≤ x ∧ x ≤ I.right}` of a discrete interval `I`. -/
@[expose]
def DiscreteInterval.toSet {n : ℕ} (I : DiscreteInterval n) : Set (Fin n) :=
  Set.Icc I.left I.right

@[simp]
theorem DiscreteInterval.mem_toSet {n : ℕ} {I : DiscreteInterval n} {x : Fin n} :
    x ∈ I.toSet ↔ I.left ≤ x ∧ x ≤ I.right :=
  Iff.rfl

theorem DiscreteInterval.left_mem_toSet {n : ℕ} (I : DiscreteInterval n) :
    I.left ∈ I.toSet :=
  ⟨le_rfl, I.left_le_right⟩

theorem DiscreteInterval.right_mem_toSet {n : ℕ} (I : DiscreteInterval n) :
    I.right ∈ I.toSet :=
  ⟨I.left_le_right, le_rfl⟩

theorem DiscreteInterval.toSet_nonempty {n : ℕ} (I : DiscreteInterval n) :
    I.toSet.Nonempty :=
  ⟨I.left, I.left_mem_toSet⟩

/-- Two discrete intervals intersect iff each left endpoint is at most the other right endpoint. -/
theorem DiscreteInterval.inter_nonempty_iff {n : ℕ} (I J : DiscreteInterval n) :
    (I.toSet ∩ J.toSet).Nonempty ↔ I.left ≤ J.right ∧ J.left ≤ I.right := by
  constructor
  · rintro ⟨x, ⟨hIl, hIr⟩, ⟨hJl, hJr⟩⟩
    exact ⟨hIl.trans hJr, hJl.trans hIr⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max I.left J.left, ⟨le_max_left _ _, ?_⟩, ⟨le_max_right _ _, ?_⟩⟩
    · exact max_le I.left_le_right h2
    · exact max_le h1 J.left_le_right

/-- Subset relation on discrete intervals expressed via endpoints. -/
theorem DiscreteInterval.toSet_subset_iff {n : ℕ} (I J : DiscreteInterval n) :
    I.toSet ⊆ J.toSet ↔ J.left ≤ I.left ∧ I.right ≤ J.right := by
  constructor
  · intro h
    exact ⟨(h I.left_mem_toSet).1, (h I.right_mem_toSet).2⟩
  · rintro ⟨hl, hr⟩ x ⟨hx1, hx2⟩
    exact ⟨hl.trans hx1, hx2.trans hr⟩

/-- Equality of underlying sets is equivalent to equality of discrete intervals. -/
theorem DiscreteInterval.toSet_injective (n : ℕ) :
    Function.Injective (DiscreteInterval.toSet (n := n)) := by
  intro I J h
  have h1 := (DiscreteInterval.toSet_subset_iff I J).mp h.subset
  have h2 := (DiscreteInterval.toSet_subset_iff J I).mp h.symm.subset
  exact DiscreteInterval.ext (le_antisymm h2.1 h1.1) (le_antisymm h1.2 h2.2)

/-- An *interval hypergraph* on `[n]` (Definition in Section 1.1, `main.tex:139-141`): a
`Hypergraph (Fin n)` with full vertex set `Set.univ` whose hyperedges are nonempty discrete
intervals `Set.Icc i j`. -/
def IsIntervalHypergraph {n : ℕ} (H : Hypergraph (Fin n)) : Prop :=
  H.vertexSet = Set.univ ∧ ∀ e ∈ H.edgeSet, ∃ I : DiscreteInterval n, e = I.toSet

theorem isIntervalHypergraph_iff {n : ℕ} {H : Hypergraph (Fin n)} :
    IsIntervalHypergraph H ↔
      H.vertexSet = Set.univ ∧ ∀ e ∈ H.edgeSet, ∃ I : DiscreteInterval n, e = I.toSet :=
  Iff.rfl

/-- An interval hypergraph `H` is *proper* if no hyperedge is properly contained in another
(`main.tex:142`). -/
def IsProperIntervalHypergraph {n : ℕ} (H : Hypergraph (Fin n)) : Prop :=
  IsIntervalHypergraph H ∧ ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, ¬ (e ⊂ f)

theorem isProperIntervalHypergraph_iff {n : ℕ} {H : Hypergraph (Fin n)} :
    IsProperIntervalHypergraph H ↔
      IsIntervalHypergraph H ∧ ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, ¬ (e ⊂ f) :=
  Iff.rfl

/-- An *interval representation* (intersection model) of a simple graph `G` on `[n]`: assigns a
nonempty discrete interval `interval v` to each vertex `v : V` so that distinct vertices are
adjacent iff their intervals intersect. -/
@[ext]
structure IntervalModel {V : Type*} (G : SimpleGraph V) (n : ℕ) where
  /-- The discrete interval assigned to each vertex. -/
  interval : V → DiscreteInterval n
  /-- Intersection-graph fidelity condition. -/
  adj_iff : ∀ ⦃u v : V⦄, u ≠ v →
    (G.Adj u v ↔ ((interval u).toSet ∩ (interval v).toSet).Nonempty)

/-- Endpoint characterization of adjacency in an `IntervalModel`. -/
theorem IntervalModel.adj_iff_le {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) {u v : V} (hne : u ≠ v) :
    G.Adj u v ↔ (M.interval u).left ≤ (M.interval v).right ∧
      (M.interval v).left ≤ (M.interval u).right := by
  rw [M.adj_iff hne, DiscreteInterval.inter_nonempty_iff]

/-- Transport an interval model along a graph isomorphism. -/
def IntervalModel.mapIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (M : IntervalModel G n) (e : G ≃g H) : IntervalModel H n where
  interval w := M.interval (e.symm w)
  adj_iff u v hne := by
    rw [← e.symm.map_adj_iff]
    exact M.adj_iff (e.symm.injective.ne hne)

/-- Restrict an interval model to an induced subgraph. -/
def IntervalModel.induce {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) (S : Set V) : IntervalModel (G.induce S) n where
  interval v := M.interval v.1
  adj_iff _ _ hne := M.adj_iff (Subtype.coe_ne_coe.mpr hne)

/-- Pull back an interval model along a graph embedding. -/
def IntervalModel.comapEmb {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (M : IntervalModel H n) (f : G ↪g H) : IntervalModel G n where
  interval v := M.interval (f v)
  adj_iff u v hne := by
    rw [← f.map_rel_iff]
    exact M.adj_iff (f.injective.ne hne)

/-- The hypergraph induced by an interval model `M` (forgetting twin multiplicities). -/
def IntervalModel.toHypergraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := Set.range (fun v ↦ (M.interval v).toSet)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

theorem IntervalModel.toHypergraph_isIntervalHypergraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) : IsIntervalHypergraph M.toHypergraph :=
  ⟨rfl, by rintro e ⟨v, rfl⟩; exact ⟨M.interval v, rfl⟩⟩

/-- A subset `S ⊆ Fin n` is an *exact hitting set* of an interval model `M` if every vertex
interval contains a unique element of `S`. -/
def IntervalModel.IsExactHittingSet {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) (S : Set (Fin n)) : Prop :=
  FamilyIsExactHittingSet (fun v ↦ (M.interval v).toSet) S

theorem IntervalModel.isExactHittingSet_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {M : IntervalModel G n} {S : Set (Fin n)} :
    M.IsExactHittingSet S ↔ ∀ v : V, ∃! x, x ∈ S ∧ x ∈ (M.interval v).toSet :=
  Iff.rfl

/-- An interval model `M` is *exactly hittable* if it admits an exact hitting set. -/
def IntervalModel.IsExactlyHittable {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) : Prop :=
  ∃ S : Set (Fin n), M.IsExactHittingSet S

theorem IntervalModel.isExactlyHittable_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {M : IntervalModel G n} :
    M.IsExactlyHittable ↔ ∃ S : Set (Fin n), M.IsExactHittingSet S :=
  Iff.rfl

theorem IntervalModel.isExactlyHittable_iff_toHypergraph {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) :
    M.IsExactlyHittable ↔ HypergraphIsExactlyHittable M.toHypergraph := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S, Set.subset_univ _, ?_⟩
    rintro e ⟨v, rfl⟩
    obtain ⟨x, ⟨hxS, hxv⟩, huniq⟩ := hS v
    exact ⟨x, ⟨hxv, hxS⟩, fun y ⟨hyv, hyS⟩ ↦ huniq y ⟨hyS, hyv⟩⟩
  · rintro ⟨S, _, hS⟩
    refine ⟨S, fun v ↦ ?_⟩
    obtain ⟨x, ⟨hxv, hxS⟩, huniq⟩ := hS _ ⟨v, rfl⟩
    exact ⟨x, ⟨hxS, hxv⟩, fun y ⟨hyS, hyv⟩ ↦ huniq y ⟨hyv, hyS⟩⟩

/-- An interval model `M` is *proper* if no vertex interval is properly contained in another
(`main.tex:142`). -/
def IntervalModel.IsProper {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (M : IntervalModel G n) : Prop :=
  ∀ u v : V, ¬ ((M.interval u).toSet ⊂ (M.interval v).toSet)

theorem IntervalModel.isProper_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {M : IntervalModel G n} :
    M.IsProper ↔ ∀ u v : V, ¬ ((M.interval u).toSet ⊂ (M.interval v).toSet) :=
  Iff.rfl

/-- A simple graph `G` is an *interval graph* if it admits a discrete interval representation. -/
def IsIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, Nonempty (IntervalModel G n)

theorem isIntervalGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsIntervalGraph G ↔ ∃ n : ℕ, Nonempty (IntervalModel G n) :=
  Iff.rfl

/-- A simple graph `G` is a *proper interval graph* if it admits a proper interval
representation (`main.tex:142`). -/
def IsProperIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (M : IntervalModel G n), M.IsProper

theorem isProperIntervalGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsProperIntervalGraph G ↔ ∃ (n : ℕ) (M : IntervalModel G n), M.IsProper :=
  Iff.rfl

/-- A simple graph `G` is an *exactly hittable interval graph* (`EHIG`) if it admits an
exactly hittable interval representation (`main.tex:52, 154`). -/
def IsExactlyHittableIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (M : IntervalModel G n), M.IsExactlyHittable

theorem isExactlyHittableIntervalGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsExactlyHittableIntervalGraph G ↔
      ∃ (n : ℕ) (M : IntervalModel G n), M.IsExactlyHittable :=
  Iff.rfl

/-- Every proper interval graph is an interval graph. -/
theorem IsProperIntervalGraph.isIntervalGraph {V : Type*} {G : SimpleGraph V}
    (h : IsProperIntervalGraph G) : IsIntervalGraph G :=
  let ⟨n, M, _⟩ := h; ⟨n, ⟨M⟩⟩

/-- Every exactly hittable interval graph is an interval graph. -/
theorem IsExactlyHittableIntervalGraph.isIntervalGraph {V : Type*} {G : SimpleGraph V}
    (h : IsExactlyHittableIntervalGraph G) : IsIntervalGraph G :=
  let ⟨n, M, _⟩ := h; ⟨n, ⟨M⟩⟩

/-- Hereditary closure of interval graphs under induced embeddings. -/
theorem IsIntervalGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsIntervalGraph H) : IsIntervalGraph G :=
  let ⟨n, ⟨M⟩⟩ := hH; ⟨n, ⟨M.comapEmb f⟩⟩

/-- Hereditary closure of interval graphs under induced subgraphs. -/
theorem IsIntervalGraph.induce {V : Type*} {G : SimpleGraph V}
    (hG : IsIntervalGraph G) (S : Set V) : IsIntervalGraph (G.induce S) :=
  let ⟨n, ⟨M⟩⟩ := hG; ⟨n, ⟨M.induce S⟩⟩

/-- Isomorphism invariance of interval graphs. -/
theorem Iso.isIntervalGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsIntervalGraph G ↔ IsIntervalGraph H :=
  ⟨fun ⟨n, ⟨M⟩⟩ ↦ ⟨n, ⟨M.mapIso e⟩⟩, fun ⟨n, ⟨M⟩⟩ ↦ ⟨n, ⟨M.mapIso e.symm⟩⟩⟩

/-- Hereditary closure of proper interval graphs under induced embeddings. -/
theorem IsProperIntervalGraph.of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : IsProperIntervalGraph H) : IsProperIntervalGraph G := by
  obtain ⟨n, M, hP⟩ := hH
  exact ⟨n, M.comapEmb f, fun u v ↦ hP (f u) (f v)⟩

/-- Isomorphism invariance of proper interval graphs. -/
theorem Iso.isProperIntervalGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsProperIntervalGraph G ↔ IsProperIntervalGraph H := by
  constructor
  · rintro ⟨n, M, hP⟩
    exact ⟨n, M.mapIso e, fun u v ↦ hP (e.symm u) (e.symm v)⟩
  · rintro ⟨n, M, hP⟩
    exact ⟨n, M.mapIso e.symm, fun u v ↦ hP (e u) (e v)⟩

/-- Hereditary closure of `EHIG` under induced embeddings. -/
theorem IsExactlyHittableIntervalGraph.of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) (hH : IsExactlyHittableIntervalGraph H) :
    IsExactlyHittableIntervalGraph G := by
  obtain ⟨n, M, S, hS⟩ := hH
  exact ⟨n, M.comapEmb f, S, fun v ↦ hS (f v)⟩

/-- Isomorphism invariance of `EHIG`. -/
theorem Iso.isExactlyHittableIntervalGraph_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsExactlyHittableIntervalGraph G ↔ IsExactlyHittableIntervalGraph H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- General order-convex interval model over an arbitrary linear order `T` (covering real closed,
open, half-open, or discrete intervals uniformly). -/
structure LinearOrderIntervalModel {V : Type*} (G : SimpleGraph V) (T : Type*)
    [LinearOrder T] where
  /-- Order-convex interval assigned to each vertex. -/
  interval : V → Set T
  /-- Each assigned interval is nonempty. -/
  nonempty : ∀ v : V, (interval v).Nonempty
  /-- Each assigned interval is order-convex. -/
  ordConnected : ∀ v : V, (interval v).OrdConnected
  /-- Intersection-graph fidelity condition. -/
  adj_iff : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ (interval u ∩ interval v).Nonempty)

end Intervals

/-! ### 3. Forbidden Family $\mathcal{F}$ (Definition 1, `main.tex:54-56`) -/

section ForbiddenFamily

variable {V : Type*}

/-- The *open neighborhood* $N(S)$ of a vertex set `S` in `G`: vertices outside `S` adjacent to
at least one vertex in `S`. -/
def openNeighborhoodSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {w : V | w ∉ S ∧ ∃ v ∈ S, G.Adj v w}

/-- The *closed neighborhood* $N[v]$ of a vertex `v` in `G`. -/
def closedNeighborhoodSet (G : SimpleGraph V) (v : V) : Set V :=
  {w : V | w = v ∨ G.Adj v w}

theorem mem_openNeighborhoodSet_iff {G : SimpleGraph V} {S : Set V} {w : V} :
    w ∈ openNeighborhoodSet G S ↔ w ∉ S ∧ ∃ v ∈ S, G.Adj v w :=
  Iff.rfl

theorem mem_closedNeighborhoodSet_iff {G : SimpleGraph V} {v w : V} :
    w ∈ closedNeighborhoodSet G v ↔ w = v ∨ G.Adj v w :=
  Iff.rfl

theorem self_mem_closedNeighborhoodSet (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborhoodSet G v :=
  Or.inl rfl

/-- Definition 1 (`def:forbidPattern`, `main.tex:54-56`): a graph `F` belongs to the forbidden
family $\mathcal{F}$ iff `F` is an interval graph containing an induced path `P` on `k ≥ 1`
vertices whose open neighborhood `N(P)` contains an independent set of size at least `k + 3`. -/
def InForbiddenFamily {W : Type*} (F : SimpleGraph W) : Prop :=
  IsIntervalGraph F ∧
    ∃ (k : ℕ), 1 ≤ k ∧ ∃ (p : pathGraph k ↪g F) (X : Finset W),
      F.IsIndepSet (X : Set W) ∧
      (∀ x ∈ X, x ∈ openNeighborhoodSet F (Set.range p)) ∧
      k + 3 ≤ X.card

theorem inForbiddenFamily_iff {W : Type*} {F : SimpleGraph W} :
    InForbiddenFamily F ↔
      IsIntervalGraph F ∧
        ∃ (k : ℕ), 1 ≤ k ∧ ∃ (p : pathGraph k ↪g F) (X : Finset W),
          F.IsIndepSet (X : Set W) ∧
          (∀ x ∈ X, x ∈ openNeighborhoodSet F (Set.range p)) ∧
          k + 3 ≤ X.card :=
  Iff.rfl

/-- `G` contains a graph from the forbidden family $\mathcal{F}$ as an induced subgraph
(`main.tex:105, 262`). -/
def ContainsForbiddenStructure (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, InForbiddenFamily (G.induce S)

theorem containsForbiddenStructure_iff {G : SimpleGraph V} :
    ContainsForbiddenStructure G ↔ ∃ S : Set V, InForbiddenFamily (G.induce S) :=
  Iff.rfl

/-- Characterization of `ContainsForbiddenStructure` for interval graphs: an interval graph `G`
contains a graph from $\mathcal{F}$ as an induced subgraph iff `G` itself has an induced path `P`
on `k ≥ 1` vertices with an independent set of size `≥ k + 3` in `N_G(P)`. -/
theorem containsForbiddenStructure_iff_of_isIntervalGraph {G : SimpleGraph V}
    (hInt : IsIntervalGraph G) :
    ContainsForbiddenStructure G ↔
      ∃ (k : ℕ), 1 ≤ k ∧ ∃ (p : pathGraph k ↪g G) (X : Finset V),
        G.IsIndepSet (X : Set V) ∧
        (∀ x ∈ X, x ∈ openNeighborhoodSet G (Set.range p)) ∧
        k + 3 ≤ X.card := by
  classical
  constructor
  · rintro ⟨S, _, k, hk, p, X, hXind, hXnbr, hXcard⟩
    let inc : G.induce S ↪g G := Embedding.induce S
    refine ⟨k, hk, p.trans inc, X.image Subtype.val, ?_, ?_, ?_⟩
    · intro u hu v hv hne
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hu hv
      obtain ⟨u', hu', rfl⟩ := hu
      obtain ⟨v', hv', rfl⟩ := hv
      exact hXind hu' hv' (fun h ↦ hne (congrArg Subtype.val h))
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨hx'not, v', ⟨i, rfl⟩, hadj⟩ := hXnbr x' hx'
      refine ⟨?_, p i, ⟨i, rfl⟩, hadj⟩
      rintro ⟨j, hj⟩
      exact hx'not ⟨j, Subtype.ext hj⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hXcard
  · rintro ⟨k, hk, p, X, hXind, hXnbr, hXcard⟩
    let S : Set V := Set.range p ∪ (X : Set V)
    refine ⟨S, hInt.induce S, k, hk, ?_⟩
    let pS : pathGraph k ↪g G.induce S :=
      { toFun := fun i ↦ ⟨p i, Or.inl ⟨i, rfl⟩⟩
        inj' := fun i j h ↦ p.injective (congrArg Subtype.val h)
        map_rel_iff' := fun {i j} ↦ p.map_rel_iff }
    let XS : Finset S := X.attach.image (fun x ↦ ⟨x.1, Or.inr x.2⟩)
    refine ⟨pS, XS, ?_, ?_, ?_⟩
    · intro u hu v hv hne
      simp only [XS, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach,
        true_and, Subtype.exists] at hu hv
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      exact hXind ha hb (fun h ↦ hne (Subtype.ext h))
    · intro x hx
      simp only [XS, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨hanot, v, ⟨i, rfl⟩, hadj⟩ := hXnbr a ha
      refine ⟨?_, pS i, ⟨i, rfl⟩, hadj⟩
      rintro ⟨j, hj⟩
      exact hanot ⟨j, congrArg Subtype.val hj⟩
    · have hinj : Function.Injective (fun x : {x // x ∈ X} ↦ (⟨x.1, Or.inr x.2⟩ : S)) := by
        intro a b h
        exact Subtype.ext (by simpa using congrArg Subtype.val h)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      exact hXcard

end ForbiddenFamily

/-! ### 4. Maximal-Clique Linear Orderings, Endpoints, and Clique Covers -/

section CliqueOrderings

variable {V : Type*}

/-- A *linear ordering of maximal cliques* (`thm:linord`, `main.tex:146-149`): an injective family
`Q : Fin t → Set V` enumerating all inclusion-maximal cliques of `G` with the consecutive-ones
property for every vertex. -/
structure IsCliqueOrdering (G : SimpleGraph V) (t : ℕ) (Q : Fin t → Set V) : Prop where
  /-- The maximal cliques `Q i` are pairwise distinct. -/
  injective : Function.Injective Q
  /-- Every `Q i` is an inclusion-maximal clique of `G`. -/
  maximal : ∀ i : Fin t, Maximal G.IsClique (Q i)
  /-- Every inclusion-maximal clique of `G` appears in `Q`. -/
  surj_maximal : ∀ C : Set V, Maximal G.IsClique C → ∃ i : Fin t, Q i = C
  /-- Consecutive-ones property: the maximal cliques containing `v` form an interval. -/
  consecutive : ∀ (v : V) {i j k : Fin t}, i ≤ j → j ≤ k → v ∈ Q i → v ∈ Q k → v ∈ Q j

theorem IsCliqueOrdering.isClique {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (i : Fin t) : G.IsClique (Q i) :=
  (hQ.maximal i).prop

/-- Every vertex of a finite graph belongs to at least one clique in any clique ordering. -/
theorem IsCliqueOrdering.exists_mem [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) : ∃ i : Fin t, v ∈ Q i := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨C, hC, hvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp)
  obtain ⟨i, hi⟩ := hQ.surj_maximal (C : Set V)
    (by rwa [SimpleGraph.mem_maximalCliquesFinset_iff] at hC)
  exact ⟨i, hi.symm ▸ Finset.singleton_subset_iff.mp hvC⟩

/-- Every pair of adjacent vertices lies in a common maximal clique of `Q`. -/
theorem IsCliqueOrdering.exists_mem_of_adj [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) {u v : V} (hadj : G.Adj u v) :
    ∃ i : Fin t, u ∈ Q i ∧ v ∈ Q i := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcl : G.IsClique ({u, v} : Finset V) := by
    intro a ha b hb hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hne
  obtain ⟨C, hC, hsub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl
  obtain ⟨i, hi⟩ := hQ.surj_maximal (C : Set V)
    (by rwa [SimpleGraph.mem_maximalCliquesFinset_iff] at hC)
  exact ⟨i, hi.symm ▸ hsub (by simp), hi.symm ▸ hsub (by simp)⟩

/-- In a clique ordering of a finite graph, distinct vertices are adjacent iff they share a
maximal clique. -/
theorem IsCliqueOrdering.adj_iff_exists_mem [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) {u v : V} (hne : u ≠ v) :
    G.Adj u v ↔ ∃ i : Fin t, u ∈ Q i ∧ v ∈ Q i :=
  ⟨hQ.exists_mem_of_adj, fun ⟨i, hu, hv⟩ ↦ hQ.isClique i hu hv hne⟩

/-- The set of indices in `Fin t` whose maximal clique contains `v`. -/
noncomputable def cliqueIndexFinset {t : ℕ} (Q : Fin t → Set V) (v : V) : Finset (Fin t) := by
  classical exact Finset.univ.filter (fun i ↦ v ∈ Q i)

theorem mem_cliqueIndexFinset {t : ℕ} {Q : Fin t → Set V} {v : V} {i : Fin t} :
    i ∈ cliqueIndexFinset Q v ↔ v ∈ Q i := by
  classical simp [cliqueIndexFinset]

theorem cliqueIndexFinset_nonempty [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) : (cliqueIndexFinset Q v).Nonempty := by
  obtain ⟨i, hi⟩ := hQ.exists_mem v
  exact ⟨i, mem_cliqueIndexFinset.mpr hi⟩

/-- The leftmost maximal-clique index `l(v)` containing `v` (`main.tex:178`). -/
noncomputable def leftCliqueIdx [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) : Fin t :=
  (cliqueIndexFinset Q v).min' (cliqueIndexFinset_nonempty hQ v)

/-- The rightmost maximal-clique index `r(v)` containing `v` (`main.tex:178`). -/
noncomputable def rightCliqueIdx [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) : Fin t :=
  (cliqueIndexFinset Q v).max' (cliqueIndexFinset_nonempty hQ v)

theorem leftCliqueIdx_mem [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) : v ∈ Q (leftCliqueIdx hQ v) :=
  mem_cliqueIndexFinset.mp (Finset.min'_mem _ _)

theorem rightCliqueIdx_mem [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) : v ∈ Q (rightCliqueIdx hQ v) :=
  mem_cliqueIndexFinset.mp (Finset.max'_mem _ _)

theorem leftCliqueIdx_le_rightCliqueIdx [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) (v : V) : leftCliqueIdx hQ v ≤ rightCliqueIdx hQ v :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)

theorem mem_clique_iff_between_endpoints [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) {v : V} {i : Fin t} :
    v ∈ Q i ↔ leftCliqueIdx hQ v ≤ i ∧ i ≤ rightCliqueIdx hQ v := by
  constructor
  · intro hv
    have hi : i ∈ cliqueIndexFinset Q v := mem_cliqueIndexFinset.mpr hv
    exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
  · rintro ⟨hl, hr⟩
    exact hQ.consecutive v hl hr (leftCliqueIdx_mem hQ v) (rightCliqueIdx_mem hQ v)

theorem leftCliqueIdx_le_of_mem [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) {v : V} {i : Fin t} (hv : v ∈ Q i) :
    leftCliqueIdx hQ v ≤ i :=
  ((mem_clique_iff_between_endpoints hQ).mp hv).1

theorem le_rightCliqueIdx_of_mem [Finite V] {G : SimpleGraph V} {t : ℕ} {Q : Fin t → Set V}
    (hQ : IsCliqueOrdering G t Q) {v : V} {i : Fin t} (hv : v ∈ Q i) :
    i ≤ rightCliqueIdx hQ v :=
  ((mem_clique_iff_between_endpoints hQ).mp hv).2

/-- The closed neighborhood `N[v]` is the union of all maximal cliques containing `v`. -/
theorem closedNeighborhoodSet_eq_biUnion_cliques [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) (v : V) :
    closedNeighborhoodSet G v = ⋃ i ∈ cliqueIndexFinset Q v, Q i := by
  ext w
  simp only [mem_closedNeighborhoodSet_iff, Set.mem_iUnion, mem_cliqueIndexFinset]
  constructor
  · rintro (rfl | hadj)
    · obtain ⟨i, hi⟩ := hQ.exists_mem w
      exact ⟨i, hi, hi⟩
    · obtain ⟨i, hv, hw⟩ := hQ.exists_mem_of_adj hadj
      exact ⟨i, hv, hw⟩
  · rintro ⟨i, hv, hw⟩
    by_cases h : w = v
    · exact Or.inl h
    · exact Or.inr (hQ.isClique i hv hw (Ne.symm h))

/-- A graph is *true-twin-free* (Observation `obs:imp1`, `main.tex:156-158`) if no two distinct
vertices have the same closed neighborhood (equivalently, the same maximal-clique interval). -/
def IsTwinFree (G : SimpleGraph V) : Prop :=
  ∀ u v : V, closedNeighborhoodSet G u = closedNeighborhoodSet G v → u = v

theorem isTwinFree_iff {G : SimpleGraph V} :
    IsTwinFree G ↔ ∀ u v : V, closedNeighborhoodSet G u = closedNeighborhoodSet G v → u = v :=
  Iff.rfl

theorem isTwinFree_iff_endpoints_injective [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) :
    IsTwinFree G ↔ Function.Injective (fun v ↦ (leftCliqueIdx hQ v, rightCliqueIdx hQ v)) := by
  constructor
  · intro htf u v heq
    have hl : leftCliqueIdx hQ u = leftCliqueIdx hQ v := congrArg Prod.fst heq
    have hr : rightCliqueIdx hQ u = rightCliqueIdx hQ v := congrArg Prod.snd heq
    apply htf u v
    rw [closedNeighborhoodSet_eq_biUnion_cliques hQ u,
      closedNeighborhoodSet_eq_biUnion_cliques hQ v]
    have hidx : cliqueIndexFinset Q u = cliqueIndexFinset Q v := by
      ext i
      rw [mem_cliqueIndexFinset, mem_cliqueIndexFinset,
        mem_clique_iff_between_endpoints hQ, mem_clique_iff_between_endpoints hQ, hl, hr]
    rw [hidx]
  · intro hinj u v hN
    apply hinj
    have hmem : ∀ i : Fin t, u ∈ Q i ↔ v ∈ Q i := by
      intro i
      constructor
      · intro hu
        have hsub : Q i ⊆ closedNeighborhoodSet G u := by
          intro w hw
          rw [closedNeighborhoodSet_eq_biUnion_cliques hQ u]
          exact Set.mem_biUnion (mem_cliqueIndexFinset.mpr hu) hw
        rw [hN] at hsub
        have hcl : G.IsClique (insert v (Q i)) := by
          intro a ha b hb hne
          rcases Set.mem_insert_iff.mp ha with rfl | haQ <;>
            rcases Set.mem_insert_iff.mp hb with rfl | hbQ
          · exact absurd rfl hne
          · rcases hsub hbQ with rfl | hadj
            · exact absurd rfl hne
            · exact hadj
          · rcases hsub haQ with rfl | hadj
            · exact absurd rfl hne
            · exact hadj.symm
          · exact hQ.isClique i haQ hbQ hne
        exact ((hQ.maximal i).eq_of_le hcl (Set.subset_insert v (Q i))) ▸ Set.mem_insert v (Q i)
      · intro hv
        have hsub : Q i ⊆ closedNeighborhoodSet G v := by
          intro w hw
          rw [closedNeighborhoodSet_eq_biUnion_cliques hQ v]
          exact Set.mem_biUnion (mem_cliqueIndexFinset.mpr hv) hw
        rw [← hN] at hsub
        have hcl : G.IsClique (insert u (Q i)) := by
          intro a ha b hb hne
          rcases Set.mem_insert_iff.mp ha with rfl | haQ <;>
            rcases Set.mem_insert_iff.mp hb with rfl | hbQ
          · exact absurd rfl hne
          · rcases hsub hbQ with rfl | hadj
            · exact absurd rfl hne
            · exact hadj
          · rcases hsub haQ with rfl | hadj
            · exact absurd rfl hne
            · exact hadj.symm
          · exact hQ.isClique i haQ hbQ hne
        exact ((hQ.maximal i).eq_of_le hcl (Set.subset_insert u (Q i))) ▸ Set.mem_insert u (Q i)
    have hidx : cliqueIndexFinset Q u = cliqueIndexFinset Q v := by
      ext i; simp only [mem_cliqueIndexFinset, hmem]
    exact Prod.ext
      (by simp only [leftCliqueIdx, hidx])
      (by simp only [rightCliqueIdx, hidx])

/-- A *clique cover* of a graph `G` is a finite family of cliques covering all vertices. -/
def IsCliqueCover (G : SimpleGraph V) (K : Finset (Set V)) : Prop :=
  (∀ C ∈ K, G.IsClique C) ∧ ∀ v : V, ∃ C ∈ K, v ∈ C

theorem isCliqueCover_iff {G : SimpleGraph V} {K : Finset (Set V)} :
    IsCliqueCover G K ↔ (∀ C ∈ K, G.IsClique C) ∧ ∀ v : V, ∃ C ∈ K, v ∈ C :=
  Iff.rfl

/-- A *minimum clique cover* of `G` is a clique cover of minimum cardinality. -/
def IsMinCliqueCover (G : SimpleGraph V) (K : Finset (Set V)) : Prop :=
  IsCliqueCover G K ∧ ∀ K' : Finset (Set V), IsCliqueCover G K' → K.card ≤ K'.card

theorem isMinCliqueCover_iff {G : SimpleGraph V} {K : Finset (Set V)} :
    IsMinCliqueCover G K ↔
      IsCliqueCover G K ∧ ∀ K' : Finset (Set V), IsCliqueCover G K' → K.card ≤ K'.card :=
  Iff.rfl

/-- A *maximal-clique cover* of a vertex set `S` using maximal cliques from `Q` contained in `S`
(corresponding to `C(N[v])` and `C(Q_a, ..., Q_b)` in Section 3, `main.tex:274, 285`). -/
def IsMaximalCliqueCoverOf {t : ℕ} (Q : Fin t → Set V) (S : Set V) (I : Finset (Fin t)) : Prop :=
  (∀ i ∈ I, Q i ⊆ S) ∧ S ⊆ ⋃ i ∈ I, Q i

theorem isMaximalCliqueCoverOf_iff {t : ℕ} {Q : Fin t → Set V} {S : Set V} {I : Finset (Fin t)} :
    IsMaximalCliqueCoverOf Q S I ↔ (∀ i ∈ I, Q i ⊆ S) ∧ S ⊆ ⋃ i ∈ I, Q i :=
  Iff.rfl

/-- A *minimum maximal-clique cover* of `S` from `Q`. -/
def IsMinMaximalCliqueCoverOf {t : ℕ} (Q : Fin t → Set V) (S : Set V)
    (I : Finset (Fin t)) : Prop :=
  IsMaximalCliqueCoverOf Q S I ∧
    ∀ J : Finset (Fin t), IsMaximalCliqueCoverOf Q S J → I.card ≤ J.card

theorem isMinMaximalCliqueCoverOf_iff {t : ℕ} {Q : Fin t → Set V} {S : Set V}
    {I : Finset (Fin t)} :
    IsMinMaximalCliqueCoverOf Q S I ↔
      IsMaximalCliqueCoverOf Q S I ∧
        ∀ J : Finset (Fin t), IsMaximalCliqueCoverOf Q S J → I.card ≤ J.card :=
  Iff.rfl

/-- For a vertex `v`, a maximal clique `Q i` is contained in `N[v]` iff `v ∈ Q i`. -/
theorem clique_subset_closedNeighborhood_iff [Finite V] {G : SimpleGraph V} {t : ℕ}
    {Q : Fin t → Set V} (hQ : IsCliqueOrdering G t Q) {v : V} {i : Fin t} :
    Q i ⊆ closedNeighborhoodSet G v ↔ v ∈ Q i := by
  constructor
  · intro hsub
    have hcl : G.IsClique (insert v (Q i)) := by
      intro a ha b hb hne
      rcases Set.mem_insert_iff.mp ha with rfl | haQ <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbQ
      · exact absurd rfl hne
      · rcases hsub hbQ with rfl | hadj
        · exact absurd rfl hne
        · exact hadj
      · rcases hsub haQ with rfl | hadj
        · exact absurd rfl hne
        · exact hadj.symm
      · exact hQ.isClique i haQ hbQ hne
    exact ((hQ.maximal i).eq_of_le hcl (Set.subset_insert v (Q i))) ▸ Set.mem_insert v (Q i)
  · intro hv w hw
    rw [closedNeighborhoodSet_eq_biUnion_cliques hQ v]
    exact Set.mem_biUnion (mem_cliqueIndexFinset.mpr hv) hw

end CliqueOrderings

/-! ### 5. Ordered Clique Partitions (Structural Characterization of `EHIG`) -/

section OrderedCliquePartition

variable {V : Type*}

/-- An *ordered clique partition* of a simple graph `G` into `m` cliques: a map `part : V → Fin m`
whose fibers are cliques and such that adjacent vertices differ in index by at most `1`. -/
@[ext]
structure OrderedCliquePartition (G : SimpleGraph V) (m : ℕ) where
  /-- Assignment of each vertex to a clique index in `Fin m`. -/
  part : V → Fin m
  /-- Vertices assigned the same index form a clique. -/
  adj_of_eq : ∀ ⦃u v : V⦄, u ≠ v → part u = part v → G.Adj u v
  /-- Adjacent vertices lie in the same or consecutive cliques. -/
  dist_le_one : ∀ ⦃u v : V⦄, G.Adj u v → (part u : ℕ) ≤ (part v : ℕ) + 1

/-- Symmetry of the distance-at-most-1 bound in an ordered clique partition. -/
theorem OrderedCliquePartition.abs_sub_le_one {G : SimpleGraph V} {m : ℕ}
    (P : OrderedCliquePartition G m) {u v : V} (hadj : G.Adj u v) :
    (P.part u : ℕ) ≤ (P.part v : ℕ) + 1 ∧ (P.part v : ℕ) ≤ (P.part u : ℕ) + 1 :=
  ⟨P.dist_le_one hadj, P.dist_le_one hadj.symm⟩

/-- Every fiber of an ordered clique partition is a clique. -/
theorem OrderedCliquePartition.isClique_fiber {G : SimpleGraph V} {m : ℕ}
    (P : OrderedCliquePartition G m) (a : Fin m) : G.IsClique {v : V | P.part v = a} :=
  fun _ hu _ hv hne ↦ P.adj_of_eq hne (hu.trans hv.symm)

/-- A graph admits an ordered clique partition. -/
def HasOrderedCliquePartition (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, Nonempty (OrderedCliquePartition G m)

theorem hasOrderedCliquePartition_iff {G : SimpleGraph V} :
    HasOrderedCliquePartition G ↔ ∃ m : ℕ, Nonempty (OrderedCliquePartition G m) :=
  Iff.rfl

/-- Reversing an ordered clique partition preserves all invariants. -/
def OrderedCliquePartition.rev {G : SimpleGraph V} {m : ℕ}
    (P : OrderedCliquePartition G m) : OrderedCliquePartition G m where
  part v := (P.part v).rev
  adj_of_eq u v hne h := P.adj_of_eq hne (Fin.rev_injective h)
  dist_le_one u v hadj := by
    have h := P.dist_le_one hadj.symm
    have hu := (P.part u).isLt
    have hv := (P.part v).isLt
    simp only [Fin.val_rev]
    omega

/-- Reversing an ordered clique partition reverses every vertex's assigned index. -/
theorem OrderedCliquePartition.rev_part {G : SimpleGraph V} {m : ℕ}
    (P : OrderedCliquePartition G m) (v : V) : P.rev.part v = (P.part v).rev := by
  rfl

end OrderedCliquePartition

end Papers.arxiv_2301_00387
