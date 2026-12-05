module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naivedya Amarnani, Amaury De Burgos, Wayne
   Broughton, "Packing and Covering Triangles in Bilaterally-Complete Tripartite Graphs",
   arXiv:2307.08824, https://arxiv.org/abs/2307.08824, DOI:
   https://doi.org/10.1007/s00373-024-02845-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Digraph.Menger

/-!
# Classical Theorems Used in Triangle Packing and Covering

This module formalizes the two classical combinatorial pillars invoked in Section `\label{MTMPE}`
of Naivedya Amarnani, Amaury De Burgos, and Wayne Broughton, *"Packing and Covering Triangles in
Bilaterally-Complete Tripartite Graphs"* (`arXiv:2307.08824`), anchored to
`main.tex`:

1. **Menger's Theorem for Digraphs**: terminal-excluding `(s, t)`-vertex separators
   (`IsVertexSeparator`), families of pairwise internally vertex-disjoint directed `s`–`t` paths
   (`AreInternallyDisjointPaths`), weak duality, attainment, and min-max equality.
2. **Kőnig's Line Colouring Theorem**: edge-disjoint matching partitions (`IsMatchingPartition`),
   maximum-degree lower bound, edge-count sum identity, padding to larger families using empty
   matchings `⊥`, existence of a `Δ(H)`-matching partition for finite bipartite graphs via
   `SimpleGraph.IsBipartite.colorable_lineGraph_maxDegree`, threshold characterization, and exact
   minimum-partition equality.
3. **Non-vacuity and sharpness witnesses**: the 4-vertex directed diamond digraph on `Fin 4`
   (`min_separator = max_paths = 2`), the bipartite graph `K_{2,2}` (`maxDegree = 2`, admits a
   `2`-matching partition), and the non-bipartite complete graph `K_3` (`maxDegree = 2`, admits no
   `2`-matching partition).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2307_08824`:

- **Menger's theorem**:
  `IsVertexSeparator`, `isVertexSeparator_def`, `isVertexSeparator_iff`,
  `IsVertexSeparator.notMem_left`, `IsVertexSeparator.notMem_right`,
  `IsVertexSeparator.not_reachableAvoiding`, `isVertexSeparator_iff_forall_walk`,
  `isVertexSeparator_iff_forall_isPath`, `IsVertexSeparator.mono`,
  `AreInternallyDisjointPaths`, `areInternallyDisjointPaths_def`,
  `areInternallyDisjointPaths_iff`, `AreInternallyDisjointPaths.isPath`,
  `AreInternallyDisjointPaths.internallyDisjoint`, `AreInternallyDisjointPaths.injective`,
  `AreInternallyDisjointPaths.card_le_card_of_isVertexSeparator`,
  `exists_paths_isVertexSeparator_card_eq`, `exists_isLeast_separator_isGreatest_paths`,
  `isLeast_sInf_isVertexSeparator`, `isGreatest_sSup_areInternallyDisjointPaths`,
  `menger_min_separator_eq_max_paths`.
- **Kőnig's line colouring theorem**:
  `IsMatchingPartition`, `isMatchingPartition_def`, `isMatchingPartition_iff`,
  `IsMatchingPartition.isMatching`, `IsMatchingPartition.disjoint_edgeSet`,
  `IsMatchingPartition.iUnion_edgeSet`, `IsMatchingPartition.exists_mem_edgeSet`,
  `IsMatchingPartition.maxDegree_le`, `IsMatchingPartition.sum_card_edgeSet_eq`,
  `IsMatchingPartition.sum_card_toFinset_edgeSet_eq`, `IsMatchingPartition.pad_fin`,
  `IsMatchingPartition.colorable_lineGraph`,
  `exists_isMatchingPartition_of_isProperEdgeColoring`,
  `exists_isMatchingPartition_maxDegree_of_isBipartite`,
  `exists_isMatchingPartition_fin_iff_of_isBipartite`,
  `isLeast_isMatchingPartition_maxDegree_of_isBipartite`,
  `konig_min_matchingPartition_eq_maxDegree`.
- **Witnesses**:
  `diamondDigraph`, `diamondDigraph_def`, `diamondDigraph_adj`,
  `isVertexSeparator_diamondDigraph_one_two`,
  `not_isVertexSeparator_diamondDigraph_one`, `diamondPathLeft`,
  `diamondPathLeft_def`, `vertices_diamondPathLeft`, `diamondPathRight`,
  `diamondPathRight_def`, `vertices_diamondPathRight`, `diamondPaths`,
  `diamondPaths_def`, `diamondPaths_zero`, `diamondPaths_one`,
  `areInternallyDisjointPaths_diamondDigraph`,
  `isLeast_separator_diamondDigraph`, `isGreatest_paths_diamondDigraph`,
  `min_separator_diamondDigraph_eq_two`, `max_paths_diamondDigraph_eq_two`,
  `exists_isMatchingPartition_completeBipartiteGraph_fin_two`,
  `not_exists_isMatchingPartition_completeBipartiteGraph_fin_two_one`,
  `konig_min_matchingPartition_completeBipartiteGraph_fin_two`,
  `not_exists_isMatchingPartition_top_fin_three_two`,
  `exists_isMatchingPartition_top_fin_three_three`,
  `konig_min_matchingPartition_top_fin_three`,
  `top_fin_three_bipartite_sharpness`.

## Source correspondence

Anchored to `main.tex` (Section `\label{MTMPE}`):

- `\label{MT}` (`\hypertarget{MT}{}`, Menger's Theorem for Digraphs):
  `IsVertexSeparator`, `AreInternallyDisjointPaths`,
  `exists_paths_isVertexSeparator_card_eq`, `menger_min_separator_eq_max_paths`.
- `\label{KT}` (`\hypertarget{KT}{}`, Kőnig's Line Colouring Theorem):
  `IsMatchingPartition`, `exists_isMatchingPartition_maxDegree_of_isBipartite`,
  `exists_isMatchingPartition_fin_iff_of_isBipartite`,
  `konig_min_matchingPartition_eq_maxDegree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08824

open Finset SimpleGraph

/-! ### Part 1: Menger's Theorem for Digraphs -/

section Menger

open Digraph

variable {V : Type*}

/-- A finite set `X` of vertices is an *`(s, t)`-vertex separator* in a digraph `D` if `X` avoids
both `s` and `t` and every directed walk from `s` to `t` in `D` visits at least one vertex of `X`.
-/
def IsVertexSeparator (D : Digraph V) (s t : V) (X : Finset V) : Prop :=
  s ∉ X ∧ t ∉ X ∧ ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t

/-- Definitional expansion of `IsVertexSeparator`. -/
lemma isVertexSeparator_def (D : Digraph V) (s t : V) (X : Finset V) :
    IsVertexSeparator D s t X =
      (s ∉ X ∧ t ∉ X ∧ ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t) :=
  rfl

/-- Logical characterization of `IsVertexSeparator`. -/
@[simp, grind =]
theorem isVertexSeparator_iff {D : Digraph V} {s t : V} {X : Finset V} :
    IsVertexSeparator D s t X ↔
      s ∉ X ∧ t ∉ X ∧ ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t :=
  Iff.rfl

/-- A vertex separator avoids its source terminal `s`. -/
theorem IsVertexSeparator.notMem_left {D : Digraph V} {s t : V} {X : Finset V}
    (hX : IsVertexSeparator D s t X) : s ∉ X :=
  hX.1

/-- A vertex separator avoids its target terminal `t`. -/
theorem IsVertexSeparator.notMem_right {D : Digraph V} {s t : V} {X : Finset V}
    (hX : IsVertexSeparator D s t X) : t ∉ X :=
  hX.2.1

/-- Deleting a vertex separator leaves `t` unreachable from `s`. -/
theorem IsVertexSeparator.not_reachableAvoiding {D : Digraph V} {s t : V} {X : Finset V}
    (hX : IsVertexSeparator D s t X) : ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t :=
  hX.2.2

/-- A finite set `X` is an `(s, t)`-vertex separator if and only if it avoids `s` and `t` and
intersects every directed `s`–`t` walk in `D`. -/
theorem isVertexSeparator_iff_forall_walk {D : Digraph V} {s t : V} {X : Finset V} :
    IsVertexSeparator D s t X ↔
      s ∉ X ∧ t ∉ X ∧ ∀ p : TauCeti.ArrowWalk D.AdjHom s t, ∃ v ∈ p.vertices, v ∈ X := by
  rw [isVertexSeparator_iff, TauCeti.reachableAvoiding_def]
  push Not
  rfl

/-- A finite set `X` is an `(s, t)`-vertex separator if and only if it avoids `s` and `t` and
intersects every directed `s`–`t` path in `D`. -/
theorem isVertexSeparator_iff_forall_isPath {D : Digraph V} {s t : V} {X : Finset V} :
    IsVertexSeparator D s t X ↔
      s ∉ X ∧ t ∉ X ∧
        ∀ p : TauCeti.ArrowWalk D.AdjHom s t, p.IsPath → ∃ v ∈ p.vertices, v ∈ X := by
  rw [isVertexSeparator_iff_forall_walk]
  refine ⟨fun ⟨hs, ht, hwalk⟩ ↦ ⟨hs, ht, fun p _ ↦ hwalk p⟩,
    fun ⟨hs, ht, hpath⟩ ↦ ⟨hs, ht, fun p ↦ ?_⟩⟩
  obtain ⟨p', hp', hsub⟩ := p.exists_isPath_vertices_subset
  obtain ⟨v, hv, hvX⟩ := hpath p' hp'
  exact ⟨v, hsub hv, hvX⟩

/-- Any superset `Y` of a vertex separator `X` that still avoids both terminals is a vertex
separator. -/
theorem IsVertexSeparator.mono {D : Digraph V} {s t : V} {X Y : Finset V}
    (hX : IsVertexSeparator D s t X) (hXY : X ⊆ Y) (hs : s ∉ Y) (ht : t ∉ Y) :
    IsVertexSeparator D s t Y :=
  ⟨hs, ht, fun hY ↦ hX.not_reachableAvoiding (hY.mono (Finset.coe_subset.mpr hXY))⟩

/-- A family `P : ι → TauCeti.ArrowWalk D.AdjHom s t` consists of *pairwise internally
vertex-disjoint directed paths* if each `P i` is a directed path and distinct members share no
vertex other than `s` and `t`. -/
def AreInternallyDisjointPaths (D : Digraph V) (s t : V) {ι : Type*}
    (P : ι → TauCeti.ArrowWalk D.AdjHom s t) : Prop :=
  (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)

/-- Definitional expansion of `AreInternallyDisjointPaths`. -/
lemma areInternallyDisjointPaths_def (D : Digraph V) (s t : V) {ι : Type*}
    (P : ι → TauCeti.ArrowWalk D.AdjHom s t) :
    AreInternallyDisjointPaths D s t P =
      ((∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :=
  rfl

/-- Logical characterization of `AreInternallyDisjointPaths`. -/
@[simp, grind =]
theorem areInternallyDisjointPaths_iff {D : Digraph V} {s t : V} {ι : Type*}
    {P : ι → TauCeti.ArrowWalk D.AdjHom s t} :
    AreInternallyDisjointPaths D s t P ↔
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) :=
  Iff.rfl

/-- Every member of an internally disjoint path family is a directed path. -/
theorem AreInternallyDisjointPaths.isPath {D : Digraph V} {s t : V} {ι : Type*}
    {P : ι → TauCeti.ArrowWalk D.AdjHom s t} (hP : AreInternallyDisjointPaths D s t P)
    (i : ι) : (P i).IsPath :=
  hP.1 i

/-- Distinct members of an internally disjoint path family are internally vertex-disjoint. -/
theorem AreInternallyDisjointPaths.internallyDisjoint {D : Digraph V} {s t : V} {ι : Type*}
    {P : ι → TauCeti.ArrowWalk D.AdjHom s t} (hP : AreInternallyDisjointPaths D s t P) :
    Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) :=
  hP.2

/-- When `s ≠ t` and no arc runs from `s` to `t`, pairwise internally disjoint `s`–`t` paths are
pairwise distinct. -/
theorem AreInternallyDisjointPaths.injective {D : Digraph V} {s t : V} {ι : Type*}
    {P : ι → TauCeti.ArrowWalk D.AdjHom s t} (hP : AreInternallyDisjointPaths D s t P)
    (hst : s ≠ t) (hadj : ¬ D.Adj s t) : Function.Injective P :=
  TauCeti.injective_of_pairwise_internallyDisjoint hP.internallyDisjoint
    fun i ↦ (P i).exists_mem_vertices_ne_ne hst (isEmpty_adjHom_iff.2 hadj)

/-- **Weak duality for Menger's theorem**: any finite family of pairwise internally vertex-disjoint
directed `s`–`t` paths has at most as many members as any `(s, t)`-vertex separator. -/
theorem AreInternallyDisjointPaths.card_le_card_of_isVertexSeparator {D : Digraph V} {s t : V}
    {ι : Type*} [Fintype ι] {P : ι → TauCeti.ArrowWalk D.AdjHom s t} {X : Finset V}
    (hP : AreInternallyDisjointPaths D s t P) (hX : IsVertexSeparator D s t X) :
    Fintype.card ι ≤ #X :=
  TauCeti.card_le_card_of_not_reachableAvoiding hP.internallyDisjoint
    hX.notMem_left hX.notMem_right hX.not_reachableAvoiding

/-- **Menger's theorem for digraphs (witness form)**: between distinct nonadjacent vertices of a
finite digraph, there exist `k` pairwise internally vertex-disjoint directed paths and an
`(s, t)`-vertex separator of cardinality `k`. -/
theorem exists_paths_isVertexSeparator_card_eq [Finite V] {D : Digraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬ D.Adj s t) :
    ∃ (k : ℕ) (P : Fin k → TauCeti.ArrowWalk D.AdjHom s t) (X : Finset V),
      Function.Injective P ∧ AreInternallyDisjointPaths D s t P ∧
      IsVertexSeparator D s t X ∧ #X = k := by
  obtain ⟨k, P, X, hinj, hpath, hdisj, hs, ht, hreach, hcard⟩ :=
    D.exists_paths_vertexSeparator_card_eq hst hadj
  exact ⟨k, P, X, hinj, ⟨hpath, hdisj⟩, ⟨hs, ht, hreach⟩, hcard⟩

/-- **Menger's theorem for digraphs (least separator and greatest path-packing attainment)**:
between distinct nonadjacent vertices of a finite digraph, there is a common natural number `k`
attaining both the least size of an `(s, t)`-vertex separator and the greatest number of pairwise
internally vertex-disjoint directed `s`–`t` paths. -/
theorem exists_isLeast_separator_isGreatest_paths [Finite V] {D : Digraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬ D.Adj s t) :
    ∃ k : ℕ,
      IsLeast {n : ℕ | ∃ X : Finset V, IsVertexSeparator D s t X ∧ #X = n} k ∧
      IsGreatest {n : ℕ | ∃ P : Fin n → TauCeti.ArrowWalk D.AdjHom s t,
        AreInternallyDisjointPaths D s t P} k := by
  obtain ⟨k, P, X, _, hP, hX, hcard⟩ := exists_paths_isVertexSeparator_card_eq hst hadj
  refine ⟨k, ⟨⟨X, hX, hcard⟩, fun n ⟨Y, hY, hYn⟩ ↦ ?_⟩,
    ⟨⟨P, hP⟩, fun n ⟨Q, hQ⟩ ↦ ?_⟩⟩
  · simpa [hYn] using hP.card_le_card_of_isVertexSeparator hY
  · simpa [hcard] using hQ.card_le_card_of_isVertexSeparator hX

/-- The infimum of `(s, t)`-vertex separator sizes in a finite digraph with `s ≠ t` and
`¬ D.Adj s t` is attained as the least separator size. -/
theorem isLeast_sInf_isVertexSeparator [Finite V] {D : Digraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬ D.Adj s t) :
    IsLeast {n : ℕ | ∃ X : Finset V, IsVertexSeparator D s t X ∧ #X = n}
      (sInf {n : ℕ | ∃ X : Finset V, IsVertexSeparator D s t X ∧ #X = n}) := by
  obtain ⟨k, hk, _⟩ := exists_isLeast_separator_isGreatest_paths hst hadj
  rwa [hk.csInf_eq]

/-- The supremum of numbers of pairwise internally vertex-disjoint directed `s`–`t` paths in a
finite digraph with `s ≠ t` and `¬ D.Adj s t` is attained as the greatest packing size. -/
theorem isGreatest_sSup_areInternallyDisjointPaths [Finite V] {D : Digraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬ D.Adj s t) :
    IsGreatest {n : ℕ | ∃ P : Fin n → TauCeti.ArrowWalk D.AdjHom s t,
        AreInternallyDisjointPaths D s t P}
      (sSup {n : ℕ | ∃ P : Fin n → TauCeti.ArrowWalk D.AdjHom s t,
        AreInternallyDisjointPaths D s t P}) := by
  obtain ⟨k, _, hk⟩ := exists_isLeast_separator_isGreatest_paths hst hadj
  rwa [hk.csSup_eq]

/-- **Menger's Theorem for Digraphs (min-max equality)**: in a finite digraph `D`, for distinct
vertices `s` and `t` with no arc from `s` to `t`, the minimum size of an `(s, t)`-vertex separator
equals the maximum number of pairwise internally vertex-disjoint directed paths from `s` to `t`. -/
theorem menger_min_separator_eq_max_paths [Finite V] {D : Digraph V} {s t : V}
    (hst : s ≠ t) (hadj : ¬ D.Adj s t) :
    sInf {n : ℕ | ∃ X : Finset V, IsVertexSeparator D s t X ∧ #X = n} =
      sSup {n : ℕ | ∃ P : Fin n → TauCeti.ArrowWalk D.AdjHom s t,
        AreInternallyDisjointPaths D s t P} := by
  obtain ⟨k, hmin, hmax⟩ := exists_isLeast_separator_isGreatest_paths hst hadj
  exact hmin.csInf_eq.trans hmax.csSup_eq.symm

end Menger

/-! ### Part 2: Kőnig's Line Colouring Theorem (Disjoint-Matching Partition Form) -/

section Konig

variable {V : Type*}

/-- A family `M : ι → H.Subgraph` is a *disjoint-matching partition* of a simple graph `H` if each
`M i` is a matching, distinct indices have disjoint edge sets, and the union of their edge sets
equals `H.edgeSet`. Note that multiple indices may map to the empty matching `⊥`. -/
def IsMatchingPartition (H : SimpleGraph V) {ι : Type*} (M : ι → H.Subgraph) : Prop :=
  (∀ i, (M i).IsMatching) ∧
  Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
  (⋃ i, (M i).edgeSet) = H.edgeSet

/-- Definitional expansion of `IsMatchingPartition`. -/
lemma isMatchingPartition_def (H : SimpleGraph V) {ι : Type*} (M : ι → H.Subgraph) :
    IsMatchingPartition H M =
      ((∀ i, (M i).IsMatching) ∧
        Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
        (⋃ i, (M i).edgeSet) = H.edgeSet) :=
  rfl

/-- Logical characterization of `IsMatchingPartition`. -/
@[simp, grind =]
theorem isMatchingPartition_iff {H : SimpleGraph V} {ι : Type*} {M : ι → H.Subgraph} :
    IsMatchingPartition H M ↔
      (∀ i, (M i).IsMatching) ∧
      Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) ∧
      (⋃ i, (M i).edgeSet) = H.edgeSet :=
  Iff.rfl

/-- Every component subgraph in a matching partition is a matching. -/
theorem IsMatchingPartition.isMatching {H : SimpleGraph V} {ι : Type*} {M : ι → H.Subgraph}
    (hM : IsMatchingPartition H M) (i : ι) : (M i).IsMatching :=
  hM.1 i

/-- Distinct matchings in a matching partition have disjoint edge sets. -/
theorem IsMatchingPartition.disjoint_edgeSet {H : SimpleGraph V} {ι : Type*} {M : ι → H.Subgraph}
    (hM : IsMatchingPartition H M) :
    Pairwise (fun i j ↦ Disjoint (M i).edgeSet (M j).edgeSet) :=
  hM.2.1

/-- The edge sets of a matching partition cover `H.edgeSet`. -/
theorem IsMatchingPartition.iUnion_edgeSet {H : SimpleGraph V} {ι : Type*} {M : ι → H.Subgraph}
    (hM : IsMatchingPartition H M) : (⋃ i, (M i).edgeSet) = H.edgeSet :=
  hM.2.2

/-- Every edge of `H` belongs to some matching in a matching partition. -/
theorem IsMatchingPartition.exists_mem_edgeSet {H : SimpleGraph V} {ι : Type*}
    {M : ι → H.Subgraph} (hM : IsMatchingPartition H M) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    ∃ i : ι, e ∈ (M i).edgeSet := by
  have hmem : e ∈ ⋃ i, (M i).edgeSet := hM.iUnion_edgeSet.symm ▸ he
  exact Set.mem_iUnion.mp hmem

/-- **Degree lower bound**: if `H` admits a matching partition indexed by `ι`, then the maximum
degree of `H` is at most `Fintype.card ι`. -/
theorem IsMatchingPartition.maxDegree_le {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {ι : Type*} [Fintype ι] {M : ι → H.Subgraph} (hM : IsMatchingPartition H M) :
    H.maxDegree ≤ Fintype.card ι := by
  cases isEmpty_or_nonempty V with
  | inl => simp
  | inr =>
    obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
    rw [hv, ← H.card_neighborSet_eq_degree]
    have hidx : ∀ w : H.neighborSet v, ∃ i : ι, (M i).Adj v w.1 := fun w ↦ by
      have hadj : s(v, w.1) ∈ H.edgeSet := w.2
      obtain ⟨i, hi⟩ := hM.exists_mem_edgeSet hadj
      exact ⟨i, Subgraph.mem_edgeSet.mp hi⟩
    let f : H.neighborSet v → ι := fun w ↦ Classical.choose (hidx w)
    have hf_adj : ∀ w : H.neighborSet v, (M (f w)).Adj v w.1 :=
      fun w ↦ Classical.choose_spec (hidx w)
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ heq
      apply Subtype.ext
      exact (hM.isMatching (f w₁)).eq_of_adj_left (hf_adj w₁) (heq ▸ hf_adj w₂)
    exact Fintype.card_le_of_injective f hf_inj

/-- **Edge-count conservation**: in any finite matching partition of `H`, the sum of the
cardinalities of the matching edge sets (via `Set.Finite.toFinset`) equals `#H.edgeFinset`. -/
theorem IsMatchingPartition.sum_card_edgeSet_eq {H : SimpleGraph V} [Fintype V]
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] {M : ι → H.Subgraph}
    (hM : IsMatchingPartition H M) :
    ∑ i, #((M i).edgeSet.toFinite.toFinset) = #H.edgeFinset := by
  classical
  let S : ι → Finset (Sym2 V) := fun i ↦ (M i).edgeSet.toFinite.toFinset
  have hunion : Finset.univ.biUnion S = H.edgeFinset := by
    apply Finset.coe_injective
    rw [Finset.coe_biUnion, Finset.coe_univ, Set.biUnion_univ, coe_edgeFinset]
    simpa [S, Set.Finite.coe_toFinset] using hM.iUnion_edgeSet
  rw [← hunion, Finset.card_biUnion]
  intro i _ j _ hij
  exact Finset.disjoint_coe.mp (by
    simpa [S, Set.Finite.coe_toFinset] using hM.disjoint_edgeSet hij)

/-- **Edge-count conservation** (computable `Set.toFinset` form when `[∀ i, Fintype (M i).edgeSet]`
is available). -/
theorem IsMatchingPartition.sum_card_toFinset_edgeSet_eq {H : SimpleGraph V} [Fintype V]
    [DecidableRel H.Adj] {ι : Type*} [Fintype ι] {M : ι → H.Subgraph}
    (hM : IsMatchingPartition H M) [∀ i, Fintype (M i).edgeSet] :
    ∑ i, #((M i).edgeSet.toFinset) = #H.edgeFinset := by
  simpa using hM.sum_card_edgeSet_eq

/-- Padding a matching partition `Fin k → H.Subgraph` to `Fin p → H.Subgraph` for `k ≤ p` by
appending copies of the empty matching `⊥`. -/
theorem IsMatchingPartition.pad_fin {H : SimpleGraph V} {k p : ℕ} {M : Fin k → H.Subgraph}
    (hM : IsMatchingPartition H M) (hkp : k ≤ p) :
    IsMatchingPartition H (fun i : Fin p ↦ if h : i.val < k then M ⟨i.val, h⟩ else ⊥) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte]
      exact hM.isMatching ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      intro v hv
      simp at hv
  · by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := fun heq ↦
        hij (Fin.ext (by simpa using congrArg Fin.val heq))
      exact hM.disjoint_edgeSet hne
    · simp [hj]
    · simp [hi]
    · simp [hi, hj]
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ ?_) (fun e he ↦ ?_)
    · by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        exact (M ⟨i.val, hi⟩).edgeSet_subset
      · simp [hi]
    · obtain ⟨j, hj⟩ := hM.exists_mem_edgeSet he
      refine Set.mem_iUnion.mpr ⟨Fin.castLE hkp j, ?_⟩
      simpa [j.isLt] using hj

/-- Any matching partition indexed by `Fin k` induces a proper `k`-coloring of `H.lineGraph`. -/
theorem IsMatchingPartition.colorable_lineGraph {H : SimpleGraph V} {k : ℕ}
    {M : Fin k → H.Subgraph} (hM : IsMatchingPartition H M) : H.lineGraph.Colorable k := by
  classical
  have hmem : ∀ e : H.edgeSet, ∃ i : Fin k, e.1 ∈ (M i).edgeSet :=
    fun e ↦ hM.exists_mem_edgeSet e.2
  let c : H.EdgeLabeling (Fin k) := fun e ↦ Classical.choose (hmem e)
  have hc_mem : ∀ e : H.edgeSet, e.1 ∈ (M (c e)).edgeSet :=
    fun e ↦ Classical.choose_spec (hmem e)
  refine colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨c, ?_⟩
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  have hm₁ : (M (c ⟨s(v, w₁), h₁⟩)).Adj v w₁ := Subgraph.mem_edgeSet.mp (hc_mem ⟨s(v, w₁), h₁⟩)
  have hm₂ : (M (c ⟨s(v, w₁), h₁⟩)).Adj v w₂ :=
    hcol ▸ Subgraph.mem_edgeSet.mp (hc_mem ⟨s(v, w₂), h₂⟩)
  exact (hM.isMatching (c ⟨s(v, w₁), h₁⟩)).eq_of_adj_left hm₁ hm₂

/-- Any proper edge coloring `c : H.EdgeLabeling ι` induces a matching partition of `H` indexed by
`ι`, taking `verts := (c.labelGraph i).support` so unused vertices do not violate `IsMatching`. -/
theorem exists_isMatchingPartition_of_isProperEdgeColoring {H : SimpleGraph V} {ι : Type*}
    {c : H.EdgeLabeling ι} (hc : H.IsProperEdgeColoring c) :
    ∃ M : ι → H.Subgraph, IsMatchingPartition H M := by
  let M : ι → H.Subgraph := fun i ↦
    { verts := (c.labelGraph i).support
      Adj := (c.labelGraph i).Adj
      adj_sub := fun hadj ↦ c.labelGraph_le hadj
      edge_vert := fun hadj ↦ ⟨_, hadj⟩
      symm := (c.labelGraph i).symm }
  refine ⟨M, fun i v hv ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (SimpleGraph.mem_support (c.labelGraph i)).mp hv
    refine ⟨w, hw, fun w' hw' ↦ ?_⟩
    obtain ⟨h₁, hc₁⟩ := (EdgeLabeling.labelGraph_adj v w).mp hw
    obtain ⟨h₂, hc₂⟩ := (EdgeLabeling.labelGraph_adj v w').mp hw'
    exact ((isProperEdgeColoring_iff_forall_adj.mp hc) v w w' h₁ h₂ (hc₁.trans hc₂.symm)).symm
  · dsimp only
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ u v =>
    have h₁ : (c.labelGraph i).Adj u v := Subgraph.mem_edgeSet.mp he₁
    have h₂ : (c.labelGraph j).Adj u v := Subgraph.mem_edgeSet.mp he₂
    obtain ⟨_, hc₁⟩ := (EdgeLabeling.labelGraph_adj u v).mp h₁
    obtain ⟨_, hc₂⟩ := (EdgeLabeling.labelGraph_adj u v).mp h₂
    exact hij (hc₁.symm.trans hc₂)
  · ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [Set.mem_iUnion, Subgraph.mem_edgeSet, mem_edgeSet]
    refine ⟨fun ⟨i, hi⟩ ↦ c.labelGraph_le hi, fun huv ↦ ?_⟩
    exact ⟨c ⟨s(u, v), huv⟩, (EdgeLabeling.labelGraph_adj u v).mpr ⟨huv, rfl⟩⟩

/-- **Kőnig's Line Colouring Theorem (existence at `Δ(H)`)**: every finite bipartite simple graph
`H` admits a partition of its edges into `H.maxDegree` disjoint matchings. -/
theorem exists_isMatchingPartition_maxDegree_of_isBipartite [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsBipartite) :
    ∃ M : Fin H.maxDegree → H.Subgraph, IsMatchingPartition H M := by
  obtain ⟨c, hc⟩ :=
    colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hH.colorable_lineGraph_maxDegree
  exact exists_isMatchingPartition_of_isProperEdgeColoring hc

/-- **Kőnig's Line Colouring Theorem (threshold characterization)**: a finite bipartite simple
graph `H` admits a matching partition into `k` matchings if and only if `H.maxDegree ≤ k`. -/
theorem exists_isMatchingPartition_fin_iff_of_isBipartite [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsBipartite) (k : ℕ) :
    (∃ M : Fin k → H.Subgraph, IsMatchingPartition H M) ↔ H.maxDegree ≤ k := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun hk ↦ ?_⟩
  · simpa using hM.maxDegree_le
  · obtain ⟨M, hM⟩ := exists_isMatchingPartition_maxDegree_of_isBipartite hH
    exact ⟨_, hM.pad_fin hk⟩

/-- In a finite bipartite simple graph `H`, `H.maxDegree` is the least number of matchings in a
matching partition of `H`. -/
theorem isLeast_isMatchingPartition_maxDegree_of_isBipartite [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsBipartite) :
    IsLeast {k : ℕ | ∃ M : Fin k → H.Subgraph, IsMatchingPartition H M} H.maxDegree :=
  ⟨exists_isMatchingPartition_maxDegree_of_isBipartite hH,
    fun k hk ↦ (exists_isMatchingPartition_fin_iff_of_isBipartite hH k).mp hk⟩

/-- **Kőnig's Line Colouring Theorem (minimum equality)**: the minimum number of disjoint matchings
that partition the edges of a finite bipartite simple graph `H` equals `H.maxDegree`. -/
theorem konig_min_matchingPartition_eq_maxDegree [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsBipartite) :
    sInf {k : ℕ | ∃ M : Fin k → H.Subgraph, IsMatchingPartition H M} = H.maxDegree :=
  (isLeast_isMatchingPartition_maxDegree_of_isBipartite hH).csInf_eq

end Konig

/-! ### Part 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The directed 4-vertex diamond digraph on `Fin 4` with arcs `0 → 1`, `0 → 2`, `1 → 3`, and
`2 → 3`. -/
def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

/-- Definitional expansion of `diamondDigraph`. -/
lemma diamondDigraph_def :
    diamondDigraph = ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)⟩ :=
  rfl

/-- Adjacency characterization for `diamondDigraph`. -/
@[simp, grind =]
theorem diamondDigraph_adj (u v : Fin 4) :
    diamondDigraph.Adj u v ↔ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3) :=
  Iff.rfl

/-- `{1, 2}` is a `(0, 3)`-vertex separator in `diamondDigraph` (non-vacuity witness). -/
theorem isVertexSeparator_diamondDigraph_one_two :
    IsVertexSeparator diamondDigraph 0 3 {1, 2} := by
  rw [isVertexSeparator_iff_forall_walk]
  refine ⟨by decide, by decide, fun p ↦ ?_⟩
  cases p with
  | @cons u _ q e =>
    have hadj : diamondDigraph.Adj u 3 := e.down
    rw [diamondDigraph_adj] at hadj
    have hu12 : u = 1 ∨ u = 2 := by
      rcases hadj with ⟨_, h1 | h2⟩ | ⟨hu, _⟩
      · exact False.elim ((by decide : (3 : Fin 4) ≠ 1) h1)
      · exact False.elim ((by decide : (3 : Fin 4) ≠ 2) h2)
      · exact hu
    have hu_mem : u ∈ (TauCeti.ArrowWalk.cons q e).vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl (@Quiver.Path.end_mem_vertices (Fin 4) ⟨diamondDigraph.AdjHom⟩ _ _ q)
    exact ⟨u, hu_mem, by rcases hu12 with rfl | rfl <;> simp⟩

/-- Directed path `0 → 1 → 3` in `diamondDigraph`. -/
def diamondPathLeft : TauCeti.ArrowWalk diamondDigraph.AdjHom 0 3 :=
  ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨Or.inl ⟨rfl, Or.inl rfl⟩⟩).cons
    ⟨Or.inr ⟨Or.inl rfl, rfl⟩⟩

/-- Definitional expansion of `diamondPathLeft`. -/
lemma diamondPathLeft_def :
    diamondPathLeft =
      ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨Or.inl ⟨rfl, Or.inl rfl⟩⟩).cons
        ⟨Or.inr ⟨Or.inl rfl, rfl⟩⟩ :=
  rfl

/-- Vertex list of `diamondPathLeft`. -/
@[simp, grind =]
theorem vertices_diamondPathLeft : diamondPathLeft.vertices = [0, 1, 3] :=
  rfl

/-- Directed path `0 → 2 → 3` in `diamondDigraph`. -/
def diamondPathRight : TauCeti.ArrowWalk diamondDigraph.AdjHom 0 3 :=
  ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨Or.inl ⟨rfl, Or.inr rfl⟩⟩).cons
    ⟨Or.inr ⟨Or.inr rfl, rfl⟩⟩

/-- Definitional expansion of `diamondPathRight`. -/
lemma diamondPathRight_def :
    diamondPathRight =
      ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨Or.inl ⟨rfl, Or.inr rfl⟩⟩).cons
        ⟨Or.inr ⟨Or.inr rfl, rfl⟩⟩ :=
  rfl

/-- Vertex list of `diamondPathRight`. -/
@[simp, grind =]
theorem vertices_diamondPathRight : diamondPathRight.vertices = [0, 2, 3] :=
  rfl

/-- The two-element path family `[diamondPathLeft, diamondPathRight]` in `diamondDigraph`. -/
def diamondPaths : Fin 2 → TauCeti.ArrowWalk diamondDigraph.AdjHom 0 3
  | 0 => diamondPathLeft
  | 1 => diamondPathRight

/-- Definitional expansion of `diamondPaths`. -/
lemma diamondPaths_def (i : Fin 2) :
    diamondPaths i = match i with | 0 => diamondPathLeft | 1 => diamondPathRight := by
  fin_cases i <;> rfl

/-- Evaluation of `diamondPaths` at `0`. -/
@[simp, grind =]
theorem diamondPaths_zero : diamondPaths 0 = diamondPathLeft :=
  rfl

/-- Evaluation of `diamondPaths` at `1`. -/
@[simp, grind =]
theorem diamondPaths_one : diamondPaths 1 = diamondPathRight :=
  rfl

/-- `{1}` is not a `(0, 3)`-vertex separator in `diamondDigraph` (non-tautology witness). -/
theorem not_isVertexSeparator_diamondDigraph_one :
    ¬ IsVertexSeparator diamondDigraph 0 3 {1} := by
  rw [isVertexSeparator_iff_forall_walk]
  push Not
  intro _ _
  refine ⟨diamondPathRight, fun v hv hmem ↦ ?_⟩
  rw [vertices_diamondPathRight] at hv
  simp only [mem_singleton] at hmem
  subst hmem
  simp at hv

/-- The pair `diamondPaths` forms two pairwise internally vertex-disjoint directed `0`–`3` paths
in `diamondDigraph`. -/
theorem areInternallyDisjointPaths_diamondDigraph :
    AreInternallyDisjointPaths diamondDigraph 0 3 diamondPaths := by
  rw [areInternallyDisjointPaths_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · match i with
    | 0 => rw [TauCeti.ArrowWalk.isPath_def, diamondPaths_zero, vertices_diamondPathLeft]; decide
    | 1 => rw [TauCeti.ArrowWalk.isPath_def, diamondPaths_one, vertices_diamondPathRight]; decide
  · dsimp only
    rw [TauCeti.ArrowWalk.internallyDisjoint_def]
    intro v hvi hvj
    match i, j with
    | 0, 0 | 1, 1 => exact False.elim (hij rfl)
    | 0, 1 =>
      rw [diamondPaths_zero, vertices_diamondPathLeft] at hvi
      rw [diamondPaths_one, vertices_diamondPathRight] at hvj
      fin_cases v <;> simp_all
    | 1, 0 =>
      rw [diamondPaths_one, vertices_diamondPathRight] at hvi
      rw [diamondPaths_zero, vertices_diamondPathLeft] at hvj
      fin_cases v <;> simp_all

/-- Both the least `(0, 3)`-separator size and the greatest number of internally disjoint `0`–`3`
paths in `diamondDigraph` equal `2`. -/
theorem isLeast_separator_diamondDigraph :
    IsLeast {n : ℕ | ∃ X : Finset (Fin 4), IsVertexSeparator diamondDigraph 0 3 X ∧ #X = n} 2 := by
  refine ⟨⟨{1, 2}, isVertexSeparator_diamondDigraph_one_two, by decide⟩, fun n ⟨X, hX, hn⟩ ↦ ?_⟩
  simpa [hn] using areInternallyDisjointPaths_diamondDigraph.card_le_card_of_isVertexSeparator hX

/-- The greatest number of internally vertex-disjoint directed `0`–`3` paths in `diamondDigraph`
is `2`. -/
theorem isGreatest_paths_diamondDigraph :
    IsGreatest {n : ℕ | ∃ P : Fin n → TauCeti.ArrowWalk diamondDigraph.AdjHom 0 3,
      AreInternallyDisjointPaths diamondDigraph 0 3 P} 2 := by
  refine ⟨⟨diamondPaths, areInternallyDisjointPaths_diamondDigraph⟩, fun n ⟨Q, hQ⟩ ↦ ?_⟩
  have hle := hQ.card_le_card_of_isVertexSeparator isVertexSeparator_diamondDigraph_one_two
  simpa using hle

/-- Exact evaluation of the minimum `(0, 3)`-separator size in `diamondDigraph`:
`min_separator = 2`. -/
theorem min_separator_diamondDigraph_eq_two :
    sInf {n : ℕ | ∃ X : Finset (Fin 4), IsVertexSeparator diamondDigraph 0 3 X ∧ #X = n} = 2 :=
  isLeast_separator_diamondDigraph.csInf_eq

/-- Exact evaluation of the maximum number of internally disjoint `0`–`3` paths in
`diamondDigraph`: `max_paths = 2`. -/
theorem max_paths_diamondDigraph_eq_two :
    sSup {n : ℕ | ∃ P : Fin n → TauCeti.ArrowWalk diamondDigraph.AdjHom 0 3,
      AreInternallyDisjointPaths diamondDigraph 0 3 P} = 2 :=
  isGreatest_paths_diamondDigraph.csSup_eq

private lemma maxDegree_completeBipartiteGraph_fin_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).maxDegree = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have hdeg : ∀ v : Fin 2 ⊕ Fin 2, G.degree v = 2 := fun v ↦ by
    cases v with
    | inl i =>
      have hnb : G.neighborFinset (Sum.inl i) = {Sum.inr 0, Sum.inr 1} := by
        ext w; cases w with
        | inl j => simp [G]
        | inr j => fin_cases j <;> simp [G]
      rw [← card_neighborFinset_eq_degree, hnb, card_pair (by decide)]
    | inr j =>
      have hnb : G.neighborFinset (Sum.inr j) = {Sum.inl 0, Sum.inl 1} := by
        ext w; cases w with
        | inl i => fin_cases i <;> simp [G]
        | inr i => simp [G]
      rw [← card_neighborFinset_eq_degree, hnb, card_pair (by decide)]
  exact le_antisymm (G.maxDegree_le_of_forall_degree_le 2 fun v ↦ (hdeg v).le)
    ((hdeg (Sum.inl 0)).symm.le.trans (G.degree_le_maxDegree (Sum.inl 0)))

/-- The bipartite graph `K_{2,2}` admits a `2`-matching partition (positive Kőnig witness). -/
theorem exists_isMatchingPartition_completeBipartiteGraph_fin_two :
    ∃ M : Fin 2 → (completeBipartiteGraph (Fin 2) (Fin 2)).Subgraph,
      IsMatchingPartition (completeBipartiteGraph (Fin 2) (Fin 2)) M := by
  classical
  have h := exists_isMatchingPartition_maxDegree_of_isBipartite
    (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2))
  rwa [maxDegree_completeBipartiteGraph_fin_two] at h

/-- `K_{2,2}` admits no `1`-matching partition (lower-bound sharpness). -/
theorem not_exists_isMatchingPartition_completeBipartiteGraph_fin_two_one :
    ¬ ∃ M : Fin 1 → (completeBipartiteGraph (Fin 2) (Fin 2)).Subgraph,
      IsMatchingPartition (completeBipartiteGraph (Fin 2) (Fin 2)) M := by
  classical
  rw [exists_isMatchingPartition_fin_iff_of_isBipartite
      (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2)) 1,
    maxDegree_completeBipartiteGraph_fin_two]
  decide

/-- The minimum number of disjoint matchings partitioning `K_{2,2}` equals `2`. -/
theorem konig_min_matchingPartition_completeBipartiteGraph_fin_two :
    sInf {k : ℕ | ∃ M : Fin k → (completeBipartiteGraph (Fin 2) (Fin 2)).Subgraph,
      IsMatchingPartition (completeBipartiteGraph (Fin 2) (Fin 2)) M} = 2 := by
  classical
  have h := konig_min_matchingPartition_eq_maxDegree
    (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 2))
  rwa [maxDegree_completeBipartiteGraph_fin_two] at h

private lemma maxDegree_top_fin_three : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
  simp

/-- Sharpness of bipartiteness in Kőnig's theorem: `K_3` is non-bipartite and has `maxDegree = 2`,
yet admits no `2`-matching partition. -/
theorem not_exists_isMatchingPartition_top_fin_three_two :
    ¬ ∃ M : Fin 2 → (⊤ : SimpleGraph (Fin 3)).Subgraph,
      IsMatchingPartition (⊤ : SimpleGraph (Fin 3)) M :=
  fun ⟨_, hM⟩ ↦ not_colorable_lineGraph_top_fin_three_two hM.colorable_lineGraph

/-- `K_3` admits a `3`-matching partition, induced by `topFinThreeEdgeColoring`. -/
theorem exists_isMatchingPartition_top_fin_three_three :
    ∃ M : Fin 3 → (⊤ : SimpleGraph (Fin 3)).Subgraph,
      IsMatchingPartition (⊤ : SimpleGraph (Fin 3)) M :=
  exists_isMatchingPartition_of_isProperEdgeColoring isProperEdgeColoring_topFinThree

/-- The minimum number of disjoint matchings partitioning `K_3` is `3 > 2 = Δ(K_3)`. -/
theorem konig_min_matchingPartition_top_fin_three :
    sInf {k : ℕ | ∃ M : Fin k → (⊤ : SimpleGraph (Fin 3)).Subgraph,
      IsMatchingPartition (⊤ : SimpleGraph (Fin 3)) M} = 3 := by
  refine IsLeast.csInf_eq ⟨exists_isMatchingPartition_top_fin_three_three, fun k ⟨M, hM⟩ ↦ ?_⟩
  by_contra! hk
  have hdeg : 2 ≤ k := by simpa [maxDegree_top_fin_three] using hM.maxDegree_le
  have hk2 : k = 2 := by omega
  subst hk2
  exact not_exists_isMatchingPartition_top_fin_three_two ⟨M, hM⟩

/-- Sharpness bundle for Kőnig's theorem on `K_3`: `K_3` is non-bipartite and has `maxDegree = 2`,
yet admits no `2`-matching partition. -/
theorem top_fin_three_bipartite_sharpness :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 ∧
      ¬ ∃ M : Fin 2 → (⊤ : SimpleGraph (Fin 3)).Subgraph,
        IsMatchingPartition (⊤ : SimpleGraph (Fin 3)) M :=
  ⟨not_isBipartite_top_fin_three, maxDegree_top_fin_three,
    not_exists_isMatchingPartition_top_fin_three_two⟩

end Witnesses

end Papers.arxiv_2307_08824
