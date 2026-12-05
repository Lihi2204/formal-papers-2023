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

public import Papers.arxiv_2307_08824.NetworkGraph

/-!
# Main Theorem: Minimum Triangle Transversal Equals Maximum Packing

This module completes the proof of Theorem 1 in Section `\label{MTMPE}` of
Naivedya Amarnani, Amaury De Burgos, and Wayne Broughton, *"Packing and Covering Triangles in
Bilaterally-Complete Tripartite Graphs"* (`arXiv:2307.08824`), anchored to
`main.tex`:

1. **Path-family subgraph $F$** (`networkPathSubgraph`): given a family `P` of `k` directed
   `source`–`sink` walks in the auxiliary network graph $H(G)$, forms the simple graph `F` on `V`
   whose edges are the middle cross-edges `networkPathMid (P i) ∈ crossEdges G B C`. When `P`
   consists of pairwise internally vertex-disjoint directed paths and `B` and `C` are disjoint,
   `F` is bipartite with parts `B` and `C`, has `#F.edgeFinset = k`, and satisfies
   `F.maxDegree ≤ #A`.
2. **Triangle packing from a matching partition in $G[B \cup C]$**
   (`exists_isEdgeDisjointTriangleFamily_of_matchingPartition`): given an
   apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, a graph `F` with
   `F.edgeFinset ⊆ crossEdges G B C`, and a matching partition `M : Fin (#A) → F.Subgraph`,
   attaches each matching `M i` to the corresponding apex vertex `a_i ∈ A` to construct an
   edge-disjoint triangle family `𝒯` in `G` of cardinality `#𝒯 = #F.edgeFinset`.
3. **Min-max equality** (`IsApexBilaterallyCompleteTripartite.`
   `minTriangleTransversal_le_maxEdgeDisjointTriangles`,
   `IsApexBilaterallyCompleteTripartite.minTriangleTransversal_eq_maxEdgeDisjointTriangles`,
   `IsBilaterallyCompleteTripartite.minTriangleTransversal_eq_maxEdgeDisjointTriangles`,
   `IsBilaterallyCompleteTripartiteGraph.minTriangleTransversal_eq_maxEdgeDisjointTriangles`):
   connects `min_networkSeparator_eq_minTriangleTransversal`, Menger's theorem for digraphs
   (`exists_paths_isVertexSeparator_card_eq`), Kőnig's line colouring theorem
   (`exists_isMatchingPartition_fin_iff_of_isBipartite`), the matching-partition triangle packing
   construction, and weak packing–transversal duality
   (`SimpleGraph.maxEdgeDisjointTriangles_le_minTriangleTransversal`) to establish
   $\tau_\triangle(G) = \nu_\triangle(G)$ for every bilaterally-complete tripartite graph `G`.
4. **Non-vacuity witnesses**: explicit verification of the triangle packing `{0, 1, 3}`,
   `maxEdgeDisjointTriangles = 1`, and `minTriangleTransversal = maxEdgeDisjointTriangles` on
   `bilateralFinFour`, as well as on `K₃ = ⊤` over `Fin 3`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2307_08824`:

- `networkPathSubgraph`, `networkPathSubgraph_def`, `networkPathSubgraph_adj`,
  `instDecidableRelNetworkPathSubgraphAdj`, `networkPathSubgraph_le`,
  `edgeFinset_networkPathSubgraph`, `networkPathSubgraph_edgeFinset_subset_crossEdges`,
  `networkPathSubgraph_isBipartiteWith`, `networkPathSubgraph_isBipartite`
- `networkPathMid_injective`, `card_edgeFinset_networkPathSubgraph`,
  `degree_networkPathSubgraph_le`, `maxDegree_networkPathSubgraph_le`
- `exists_isEdgeDisjointTriangleFamily_of_matchingPartition`
- `IsApexBilaterallyCompleteTripartite.minTriangleTransversal_le_maxEdgeDisjointTriangles`
- `IsApexBilaterallyCompleteTripartite.minTriangleTransversal_eq_maxEdgeDisjointTriangles`
- `IsBilaterallyCompleteTripartite.minTriangleTransversal_eq_maxEdgeDisjointTriangles`
- `IsBilaterallyCompleteTripartiteGraph.minTriangleTransversal_eq_maxEdgeDisjointTriangles`
- Witnesses: `isEdgeDisjointTriangleFamily_bilateralFinFour_witness`,
  `maxEdgeDisjointTriangles_bilateralFinFour_eq_one`,
  `minTriangleTransversal_eq_maxEdgeDisjointTriangles_bilateralFinFour`,
  `minTriangleTransversal_eq_maxEdgeDisjointTriangles_top_fin_three`

## Source correspondence

Anchored to `main.tex`:

- `\label{MTMPE}` (Section 4, construction of $F$ and matching-to-packing lift):
  `networkPathSubgraph`, `card_edgeFinset_networkPathSubgraph`,
  `maxDegree_networkPathSubgraph_le`, `exists_isEdgeDisjointTriangleFamily_of_matchingPartition`.
- `\label{thm:1}` (Theorem 1, $\tau_\triangle(G) = \nu_\triangle(G)$):
  `IsApexBilaterallyCompleteTripartite.minTriangleTransversal_eq_maxEdgeDisjointTriangles`,
  `IsBilaterallyCompleteTripartite.minTriangleTransversal_eq_maxEdgeDisjointTriangles`,
  `IsBilaterallyCompleteTripartiteGraph.minTriangleTransversal_eq_maxEdgeDisjointTriangles`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08824

open Finset SimpleGraph
open scoped Papers.arxiv_2307_08824

/-! ### Part 1: Path-Family Subgraph $F$ -/

section PathSubgraph

/-- The simple graph on `V` whose edges are the middle cross-edges `networkPathMid (P i)`
traversed by a family `P` of `source`–`sink` walks in `networkGraph G A B C`. -/
def networkPathSubgraph {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    ((Finset.univ.image (fun i : Fin k ↦ (networkPathMid (P i) : Sym2 V)) : Finset (Sym2 V)) :
      Set (Sym2 V))

/-- Definitional expansion of `networkPathSubgraph`. -/
lemma networkPathSubgraph_def {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    networkPathSubgraph G A B C P =
      SimpleGraph.fromEdgeSet
        ((Finset.univ.image (fun i : Fin k ↦ (networkPathMid (P i) : Sym2 V)) :
          Finset (Sym2 V)) : Set (Sym2 V)) :=
  rfl

/-- Adjacency characterization for `networkPathSubgraph`: two vertices `u` and `v` are adjacent
in `networkPathSubgraph G A B C P` iff `s(u, v)` is the middle cross-edge of `P i` for some
`i : Fin k`. -/
@[simp, grind =]
theorem networkPathSubgraph_adj {V : Type*} (G : SimpleGraph V) (A B C : Finset V)
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) (u v : V) :
    (networkPathSubgraph G A B C P).Adj u v ↔
      ∃ i : Fin k, (networkPathMid (P i) : Sym2 V) = s(u, v) := by
  rw [networkPathSubgraph_def, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, _, hi⟩, _⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    have hadj : G.Adj u v :=
      G.mem_edgeSet.mp (hi ▸ (mem_crossEdges_iff.mp (networkPathMid (P i)).2).1)
    exact ⟨⟨i, Finset.mem_univ i, hi⟩, hadj.ne⟩

/-- Computable `DecidableRel` instance for `(networkPathSubgraph G A B C P).Adj`. -/
scoped instance instDecidableRelNetworkPathSubgraphAdj {V : Type*} (G : SimpleGraph V)
    (A B C : Finset V) [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    DecidableRel (networkPathSubgraph G A B C P).Adj :=
  fun u v ↦ decidable_of_iff (∃ i : Fin k, (networkPathMid (P i) : Sym2 V) = s(u, v))
    (networkPathSubgraph_adj G A B C P u v).symm

/-- Every path-family subgraph `networkPathSubgraph G A B C P` is a subgraph of `G`. -/
theorem networkPathSubgraph_le {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    networkPathSubgraph G A B C P ≤ G := by
  intro u v hadj
  obtain ⟨i, hi⟩ := (networkPathSubgraph_adj G A B C P u v).mp hadj
  exact G.mem_edgeSet.mp (hi ▸ (mem_crossEdges_iff.mp (networkPathMid (P i)).2).1)

/-- The edge finset of `networkPathSubgraph G A B C P` equals the image of `networkPathMid (P i)`
over `i : Fin k`. -/
theorem edgeFinset_networkPathSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B C : Finset V} [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    (networkPathSubgraph G A B C P).edgeFinset =
      Finset.univ.image (fun i : Fin k ↦ (networkPathMid (P i) : Sym2 V)) := by
  ext e
  rw [mem_edgeFinset]
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, networkPathSubgraph_adj]
  simp

/-- Every edge of `networkPathSubgraph G A B C P` lies in `crossEdges G B C`. -/
theorem networkPathSubgraph_edgeFinset_subset_crossEdges {V : Type*} [Fintype V]
    {G : SimpleGraph V} {A B C : Finset V} [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    (networkPathSubgraph G A B C P).edgeFinset ⊆ crossEdges G B C := by
  rw [edgeFinset_networkPathSubgraph]
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact (networkPathMid (P i)).2

/-- When `B` and `C` are disjoint, `networkPathSubgraph G A B C P` is bipartite with parts `B`
and `C`. -/
theorem networkPathSubgraph_isBipartiteWith {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C) {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    (networkPathSubgraph G A B C P).IsBipartiteWith (B : Set V) (C : Set V) := by
  refine ⟨Finset.disjoint_coe.mpr hBC, fun u v hadj ↦ ?_⟩
  obtain ⟨i, hi⟩ := (networkPathSubgraph_adj G A B C P u v).mp hadj
  exact (sym2_mem_crossEdges_iff.mp (hi ▸ (networkPathMid (P i)).2)).2

/-- When `B` and `C` are disjoint, `networkPathSubgraph G A B C P` is bipartite. -/
theorem networkPathSubgraph_isBipartite {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C) {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink) :
    (networkPathSubgraph G A B C P).IsBipartite :=
  (networkPathSubgraph_isBipartiteWith hBC P).isBipartite

/-- In a family of pairwise internally vertex-disjoint directed `source`–`sink` paths in
`networkGraph G A B C`, the middle cross-edges `networkPathMid (P i)` are pairwise distinct. -/
theorem networkPathMid_injective {V : Type*} {G : SimpleGraph V} {A B C : Finset V}
    [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    {P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink}
    (hP : AreInternallyDisjointPaths (networkGraph G A B C) .source .sink P) :
    Function.Injective (fun i ↦ networkPathMid (P i)) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  have hdisj := TauCeti.ArrowWalk.internallyDisjoint_def.mp (hP.internallyDisjoint hne)
  have hmid := hdisj (.mid (networkPathMid (P i))) (mid_mem_vertices_networkPath (P i))
    (hij ▸ mid_mem_vertices_networkPath (P j))
  rcases hmid with h | h <;> cases h

/-- For a family of `k` pairwise internally vertex-disjoint directed `source`–`sink` paths `P` in
`networkGraph G A B C`, `networkPathSubgraph G A B C P` has exactly `k` edges. -/
theorem card_edgeFinset_networkPathSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B C : Finset V} [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    {P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink}
    (hP : AreInternallyDisjointPaths (networkGraph G A B C) .source .sink P) :
    #(networkPathSubgraph G A B C P).edgeFinset = k := by
  have hinj : Function.Injective (fun i : Fin k ↦ (networkPathMid (P i) : Sym2 V)) :=
    Subtype.val_injective.comp (networkPathMid_injective hP)
  rw [edgeFinset_networkPathSubgraph, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

/-- When `B` and `C` are disjoint and `P` consists of pairwise internally vertex-disjoint directed
`source`–`sink` paths in `networkGraph G A B C`, every vertex has degree at most `#A` in
`networkPathSubgraph G A B C P`. -/
theorem degree_networkPathSubgraph_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B C : Finset V} [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C) {k : ℕ}
    {P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink}
    (hP : AreInternallyDisjointPaths (networkGraph G A B C) .source .sink P) (v : V) :
    (networkPathSubgraph G A B C P).degree v ≤ #A := by
  classical
  let F := networkPathSubgraph G A B C P
  rw [← F.card_neighborFinset_eq_degree]
  have hidx : ∀ w : ↥(F.neighborFinset v),
      ∃ i : Fin k, (networkPathMid (P i) : Sym2 V) = s(v, w.1) := fun w ↦
    (networkPathSubgraph_adj G A B C P v w.1).mp ((F.mem_neighborFinset v w.1).mp w.2)
  let idx : ↥(F.neighborFinset v) → Fin k := fun w ↦ Classical.choose (hidx w)
  have hidx_spec : ∀ w : ↥(F.neighborFinset v),
      (networkPathMid (P (idx w)) : Sym2 V) = s(v, w.1) :=
    fun w ↦ Classical.choose_spec (hidx w)
  have hsym2 : ∀ w : ↥(F.neighborFinset v),
      s(v, w.1) = s(((networkPathLeft (P (idx w))).2 : V),
        ((networkPathRight (P (idx w))).2 : V)) := fun w ↦
    (hidx_spec w).symm.trans (networkPathMid_eq_sym2_of_disjoint hBC (P (idx w)))
  by_cases hvB : v ∈ B
  · have hpair : ∀ w : ↥(F.neighborFinset v),
        ((networkPathLeft (P (idx w))).2 : V) = v ∧
        ((networkPathRight (P (idx w))).2 : V) = w.1 := fun w ↦ by
      rcases Sym2.eq_iff.mp (hsym2 w) with ⟨hl, hr⟩ | ⟨hr, _⟩
      · exact ⟨hl.symm, hr.symm⟩
      · exact False.elim (Finset.disjoint_left.mp hBC hvB
          (hr ▸ (networkPathRight (P (idx w))).2.2))
    let f : ↥(F.neighborFinset v) → ↥A := fun w ↦ (networkPathLeft (P (idx w))).1
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ heq
      have hleft : networkPathLeft (P (idx w₁)) = networkPathLeft (P (idx w₂)) :=
        Prod.ext heq (Subtype.ext ((hpair w₁).1.trans (hpair w₂).1.symm))
      have hi : idx w₁ = idx w₂ := by
        by_contra hne
        have hdisj := TauCeti.ArrowWalk.internallyDisjoint_def.mp (hP.internallyDisjoint hne)
        have hmem₁ := left_mem_vertices_networkPath (P (idx w₁))
        have hmem₂ := left_mem_vertices_networkPath (P (idx w₂))
        rw [← hleft] at hmem₂
        rcases hdisj _ hmem₁ hmem₂ with h | h <;> cases h
      exact Subtype.ext ((hpair w₁).2.symm.trans (by rw [hi, (hpair w₂).2]))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  · by_cases hvC : v ∈ C
    · have hpair : ∀ w : ↥(F.neighborFinset v),
          ((networkPathRight (P (idx w))).2 : V) = v ∧
          ((networkPathLeft (P (idx w))).2 : V) = w.1 := fun w ↦ by
        rcases Sym2.eq_iff.mp (hsym2 w) with ⟨hl, _⟩ | ⟨hr, hl⟩
        · exact False.elim (Finset.disjoint_right.mp hBC hvC
            (hl ▸ (networkPathLeft (P (idx w))).2.2))
        · exact ⟨hr.symm, hl.symm⟩
      let f : ↥(F.neighborFinset v) → ↥A := fun w ↦ (networkPathRight (P (idx w))).1
      have hf_inj : Function.Injective f := by
        intro w₁ w₂ heq
        have hright : networkPathRight (P (idx w₁)) = networkPathRight (P (idx w₂)) :=
          Prod.ext heq (Subtype.ext ((hpair w₁).1.trans (hpair w₂).1.symm))
        have hi : idx w₁ = idx w₂ := by
          by_contra hne
          have hdisj := TauCeti.ArrowWalk.internallyDisjoint_def.mp (hP.internallyDisjoint hne)
          have hmem₁ := right_mem_vertices_networkPath (P (idx w₁))
          have hmem₂ := right_mem_vertices_networkPath (P (idx w₂))
          rw [← hright] at hmem₂
          rcases hdisj _ hmem₁ hmem₂ with h | h <;> cases h
        exact Subtype.ext ((hpair w₁).2.symm.trans (by rw [hi, (hpair w₂).2]))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
    · have hemp : F.neighborFinset v = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hadj : F.Adj v w := (F.mem_neighborFinset v w).mp hw
        rcases (networkPathSubgraph_isBipartiteWith hBC P).2 hadj with ⟨hv, _⟩ | ⟨hv, _⟩
        · exact hvB hv
        · exact hvC hv
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _

/-- When `B` and `C` are disjoint and `P` consists of pairwise internally vertex-disjoint directed
`source`–`sink` paths in `networkGraph G A B C`, `networkPathSubgraph G A B C P` has maximum
degree at most `#A`. -/
theorem maxDegree_networkPathSubgraph_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A B C : Finset V} [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C) {k : ℕ}
    {P : Fin k → TauCeti.ArrowWalk (networkGraph G A B C).AdjHom .source .sink}
    (hP : AreInternallyDisjointPaths (networkGraph G A B C) .source .sink P) :
    (networkPathSubgraph G A B C P).maxDegree ≤ #A :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ #A fun v ↦
    degree_networkPathSubgraph_le hBC hP v

end PathSubgraph

/-! ### Part 2: Triangle Packing from a Matching Partition in $G[B \cup C]$ -/

section MatchingToPacking

private lemma mem_of_subset_triple_of_two_notMem {V : Type*} [DecidableEq V]
    {s : Finset V} {x y z : V} (hs : s ⊆ {x, y, z}) (hcard : 2 ≤ #s) (hy : y ∉ s) (hz : z ∉ s) :
    False := by
  have hsub : s ⊆ {x} := fun w hw ↦ by
    rcases Finset.mem_insert.mp (hs hw) with rfl | hw'
    · exact Finset.mem_singleton_self _
    · rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact False.elim (hy hw)
      · exact False.elim (hz ((Finset.mem_singleton.mp hw'') ▸ hw))
  have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton x).le
  omega

private lemma exists_mem_pair_of_subset_triple {V : Type*} [DecidableEq V]
    {s : Finset V} {x y z : V} (hs : s ⊆ {x, y, z}) (hcard : 2 ≤ #s) :
    (x ∈ s ∧ (y ∈ s ∨ z ∈ s)) ∨ (y ∈ s ∧ z ∈ s) := by
  by_cases hx : x ∈ s
  · refine Or.inl ⟨hx, ?_⟩
    by_contra! hno
    exact mem_of_subset_triple_of_two_notMem hs hcard hno.1 hno.2
  · refine Or.inr ⟨?_, ?_⟩
    · by_contra hy
      have hs' : s ⊆ {z, x, y} := fun w hw ↦ by
        have := hs hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        tauto
      exact mem_of_subset_triple_of_two_notMem hs' hcard hx hy
    · by_contra hz
      have hs' : s ⊆ {y, x, z} := fun w hw ↦ by
        have := hs hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        tauto
      exact mem_of_subset_triple_of_two_notMem hs' hcard hx hz

private lemma matchingPartition_triangle_key {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) {F : SimpleGraph V}
    {M : Fin (#A) → F.Subgraph} (hM : IsMatchingPartition F M)
    {a : Fin (#A) → V} (ha_mem : ∀ i, a i ∈ A) (ha_inj : Function.Injective a)
    (hE_cross : ∀ {i : Fin (#A)} {e : Sym2 V},
      e ∈ (M i).edgeSet.toFinite.toFinset → e ∈ crossEdges G B C)
    {i₁ i₂ : Fin (#A)} {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (M i₁).edgeSet.toFinite.toFinset)
    (he₂ : e₂ ∈ (M i₂).edgeSet.toFinite.toFinset)
    (hinter : 2 ≤ #(insert (a i₁) e₁.toFinset ∩ insert (a i₂) e₂.toFinset)) :
    i₁ = i₂ ∧ e₁ = e₂ := by
  classical
  have htrip := (isTripartiteWith_iff G A B C).mp hApex.isTripartiteWith
  have hAB : Disjoint A B := htrip.1
  have hAC : Disjoint A C := htrip.2.1
  have hBC : Disjoint B C := htrip.2.2.1
  obtain ⟨b₁, hb₁, c₁, hc₁, he₁_eq⟩ : ∃ b₁ ∈ B, ∃ c₁ ∈ C, e₁ = s(b₁, c₁) := by
    induction e₁ using Sym2.ind with | _ u v =>
    rcases (sym2_mem_crossEdges_iff.mp (hE_cross he₁)).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  obtain ⟨b₂, hb₂, c₂, hc₂, he₂_eq⟩ : ∃ b₂ ∈ B, ∃ c₂ ∈ C, e₂ = s(b₂, c₂) := by
    induction e₂ using Sym2.ind with | _ u v =>
    rcases (sym2_mem_crossEdges_iff.mp (hE_cross he₂)).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  have hT₁ : insert (a i₁) e₁.toFinset = {a i₁, b₁, c₁} := by
    rw [he₁_eq]
    ext x
    simp [Sym2.mem_iff]
  have hT₂ : insert (a i₂) e₂.toFinset = {a i₂, b₂, c₂} := by
    rw [he₂_eq]
    ext x
    simp [Sym2.mem_iff]
  rw [hT₁, hT₂] at hinter
  have ha_eq : a i₁ ∈ ({a i₂, b₂, c₂} : Finset V) → i₁ = i₂ := fun hmem ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ha | hb | hc
    · exact ha_inj ha
    · exact False.elim (Finset.disjoint_left.mp hAB (ha_mem i₁) (hb ▸ hb₂))
    · exact False.elim (Finset.disjoint_left.mp hAC (ha_mem i₁) (hc ▸ hc₂))
  have hb_eq : b₁ ∈ ({a i₂, b₂, c₂} : Finset V) → b₁ = b₂ := fun hmem ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ha | hb | hc
    · exact False.elim (Finset.disjoint_left.mp hAB (ha ▸ ha_mem i₂) hb₁)
    · exact hb
    · exact False.elim (Finset.disjoint_left.mp hBC hb₁ (hc ▸ hc₂))
  have hc_eq : c₁ ∈ ({a i₂, b₂, c₂} : Finset V) → c₁ = c₂ := fun hmem ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ha | hb | hc
    · exact False.elim (Finset.disjoint_left.mp hAC (ha ▸ ha_mem i₂) hc₁)
    · exact False.elim (Finset.disjoint_left.mp hBC (hb ▸ hb₂) hc₁)
    · exact hc
  rcases exists_mem_pair_of_subset_triple Finset.inter_subset_left hinter with
    ⟨ha_mem_inter, hbc⟩ | ⟨hb_mem, hc_mem⟩
  · have hi : i₁ = i₂ := ha_eq (Finset.mem_inter.mp ha_mem_inter).2
    refine ⟨hi, ?_⟩
    rcases hbc with hb_mem | hc_mem
    · have hb : b₁ = b₂ := hb_eq (Finset.mem_inter.mp hb_mem).2
      have hadj₁ : (M i₁).Adj b₁ c₁ :=
        Subgraph.mem_edgeSet.mp (he₁_eq ▸ (Set.Finite.mem_toFinset _).mp he₁)
      have hadj₂ : (M i₁).Adj b₁ c₂ :=
        Subgraph.mem_edgeSet.mp (hi ▸ hb ▸ he₂_eq ▸ (Set.Finite.mem_toFinset _).mp he₂)
      have hc : c₁ = c₂ := (hM.isMatching i₁).eq_of_adj_left hadj₁ hadj₂
      rw [he₁_eq, he₂_eq, hb, hc]
    · have hc : c₁ = c₂ := hc_eq (Finset.mem_inter.mp hc_mem).2
      have hadj₁ : (M i₁).Adj c₁ b₁ :=
        Subgraph.mem_edgeSet.mp
          ((Sym2.eq_swap.trans he₁_eq.symm) ▸ (Set.Finite.mem_toFinset _).mp he₁)
      have hadj₂ : (M i₁).Adj c₁ b₂ :=
        Subgraph.mem_edgeSet.mp
          (hi ▸ hc ▸ (Sym2.eq_swap.trans he₂_eq.symm) ▸ (Set.Finite.mem_toFinset _).mp he₂)
      have hb : b₁ = b₂ := (hM.isMatching i₁).eq_of_adj_left hadj₁ hadj₂
      rw [he₁_eq, he₂_eq, hb, hc]
  · have he_eq : e₁ = e₂ := by
      rw [he₁_eq, he₂_eq, hb_eq (Finset.mem_inter.mp hb_mem).2,
        hc_eq (Finset.mem_inter.mp hc_mem).2]
    have hi : i₁ = i₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hM.disjoint_edgeSet hne)
        ((Set.Finite.mem_toFinset _).mp he₁)
        (he_eq ▸ (Set.Finite.mem_toFinset _).mp he₂)
    exact ⟨hi, he_eq⟩

/-- Given an apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, a graph `F` whose
edges all belong to `crossEdges G B C`, and a matching partition `M : Fin (#A) → F.Subgraph` of
`F`, there exists an edge-disjoint triangle family `𝒯` in `G` with `#𝒯 = #F.edgeFinset`. -/
theorem exists_isEdgeDisjointTriangleFamily_of_matchingPartition {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) {F : SimpleGraph V}
    [DecidableRel F.Adj] (hF_sub : F.edgeFinset ⊆ crossEdges G B C)
    {M : Fin (#A) → F.Subgraph} (hM : IsMatchingPartition F M) :
    ∃ 𝒯 : Finset (Finset V), G.IsEdgeDisjointTriangleFamily 𝒯 ∧ #𝒯 = #F.edgeFinset := by
  classical
  let eA := A.equivFin
  let a : Fin (#A) → V := fun i ↦ (eA.symm i : V)
  have ha_mem : ∀ i : Fin (#A), a i ∈ A := fun i ↦ (eA.symm i).2
  have ha_inj : Function.Injective a := fun i j hij ↦ eA.symm.injective (Subtype.ext hij)
  let E : Fin (#A) → Finset (Sym2 V) := fun i ↦ (M i).edgeSet.toFinite.toFinset
  let 𝒯i : Fin (#A) → Finset (Finset V) := fun i ↦ (E i).image (fun e ↦ insert (a i) e.toFinset)
  let 𝒯 : Finset (Finset V) := Finset.univ.biUnion 𝒯i
  have hE_cross : ∀ {i : Fin (#A)} {e : Sym2 V}, e ∈ E i → e ∈ crossEdges G B C := by
    intro i e he
    have heM : e ∈ (M i).edgeSet := (Set.Finite.mem_toFinset _).mp he
    exact hF_sub (mem_edgeFinset.mpr ((M i).edgeSet_subset heM))
  have htri : ∀ {i : Fin (#A)} {e : Sym2 V}, e ∈ E i →
      G.IsNClique 3 (insert (a i) e.toFinset) := fun {i e} he ↦
    mem_cliqueFinset_iff.mp (hApex.insert_toFinset_mem_cliqueFinset (ha_mem i) (hE_cross he)).1
  have hkey : ∀ {i₁ i₂ : Fin (#A)} {e₁ e₂ : Sym2 V}, e₁ ∈ E i₁ → e₂ ∈ E i₂ →
      2 ≤ #(insert (a i₁) e₁.toFinset ∩ insert (a i₂) e₂.toFinset) →
      i₁ = i₂ ∧ e₁ = e₂ := fun he₁ he₂ hinter ↦
    matchingPartition_triangle_key hApex hM ha_mem ha_inj hE_cross he₁ he₂ hinter
  have h𝒯_fam : G.IsEdgeDisjointTriangleFamily 𝒯 := by
    rw [isEdgeDisjointTriangleFamily_def]
    refine ⟨fun T hT ↦ ?_, fun T₁ hT₁ T₂ hT₂ hne ↦ ?_⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hT
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
      exact htri he
    · by_contra! hgt
      obtain ⟨i₁, _, hi₁⟩ := Finset.mem_biUnion.mp hT₁
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hi₁
      obtain ⟨i₂, _, hi₂⟩ := Finset.mem_biUnion.mp hT₂
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hi₂
      obtain ⟨rfl, rfl⟩ := hkey he₁ he₂ hgt
      exact hne rfl
  have h𝒯i_disj :
      ((Finset.univ : Finset (Fin (#A))) : Set (Fin (#A))).PairwiseDisjoint 𝒯i := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨e₂, he₂, hTeq⟩ := Finset.mem_image.mp hT₂
    have hcard3 : 2 ≤ #(insert (a i₁) e₁.toFinset ∩ insert (a i₂) e₂.toFinset) := by
      rw [← hTeq, Finset.inter_self, (htri he₂).card_eq]
      decide
    exact hne (hkey he₁ he₂ hcard3).1
  have h𝒯i_card : ∀ i : Fin (#A), #(𝒯i i) = #(E i) := fun i ↦ by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hTeq ↦ ?_
    have hcard3 : 2 ≤ #(insert (a i) e₁.toFinset ∩ insert (a i) e₂.toFinset) := by
      rw [← hTeq, Finset.inter_self, (htri he₁).card_eq]
      decide
    exact (hkey he₁ he₂ hcard3).2
  refine ⟨𝒯, h𝒯_fam, ?_⟩
  rw [Finset.card_biUnion h𝒯i_disj]
  calc
    ∑ i : Fin (#A), #(𝒯i i) = ∑ i : Fin (#A), #(E i) := Finset.sum_congr rfl fun i _ ↦ h𝒯i_card i
    _ = #F.edgeFinset := hM.sum_card_edgeSet_eq

end MatchingToPacking

/-! ### Part 3: Main Min-Max Equality -/

section MainTheorem

namespace IsApexBilaterallyCompleteTripartite

/-- In an apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, the minimum triangle
transversal size is at most the maximum number of pairwise edge-disjoint triangles. -/
theorem minTriangleTransversal_le_maxEdgeDisjointTriangles {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    G.minTriangleTransversal ≤ G.maxEdgeDisjointTriangles := by
  have hBC : Disjoint B C := ((isTripartiteWith_iff G A B C).mp hApex.isTripartiteWith).2.2.1
  obtain ⟨k, P, X, _, hP, hX, hX_card⟩ := exists_paths_isVertexSeparator_card_eq
    (networkGraph_source_ne_sink (V := V) (A := A) (B := B) (C := C) (EBC := crossEdges G B C))
    (not_networkGraph_adj_source_sink G A B C)
  have hmin_le : G.minTriangleTransversal ≤ k := by
    rw [← min_networkSeparator_eq_minTriangleTransversal hApex]
    exact Nat.sInf_le ⟨X, hX, hX_card⟩
  let F := networkPathSubgraph G A B C P
  have hF_bip : F.IsBipartite := networkPathSubgraph_isBipartite hBC P
  have hF_deg : F.maxDegree ≤ #A := maxDegree_networkPathSubgraph_le hBC hP
  obtain ⟨M, hM⟩ := (exists_isMatchingPartition_fin_iff_of_isBipartite hF_bip #A).mpr hF_deg
  obtain ⟨𝒯, h𝒯, h𝒯_card⟩ := exists_isEdgeDisjointTriangleFamily_of_matchingPartition hApex
    (networkPathSubgraph_edgeFinset_subset_crossEdges P) hM
  calc
    G.minTriangleTransversal ≤ k := hmin_le
    _ = #F.edgeFinset := (card_edgeFinset_networkPathSubgraph hP).symm
    _ = #𝒯 := h𝒯_card.symm
    _ ≤ G.maxEdgeDisjointTriangles := h𝒯.card_le_maxEdgeDisjointTriangles

/-- In an apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, the minimum cardinality
of a triangle transversal equals the maximum cardinality of an edge-disjoint triangle packing. -/
theorem minTriangleTransversal_eq_maxEdgeDisjointTriangles {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    G.minTriangleTransversal = G.maxEdgeDisjointTriangles :=
  le_antisymm hApex.minTriangleTransversal_le_maxEdgeDisjointTriangles
    G.maxEdgeDisjointTriangles_le_minTriangleTransversal

end IsApexBilaterallyCompleteTripartite

namespace IsBilaterallyCompleteTripartite

/-- In a bilaterally-complete tripartite graph `G` on `(A, B, C)`, the minimum cardinality of a
triangle transversal equals the maximum cardinality of an edge-disjoint triangle packing. -/
theorem minTriangleTransversal_eq_maxEdgeDisjointTriangles {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (h : IsBilaterallyCompleteTripartite G A B C) :
    G.minTriangleTransversal = G.maxEdgeDisjointTriangles := by
  obtain ⟨_, _, _, _, hApex⟩ := h.exists_apex
  exact hApex.minTriangleTransversal_eq_maxEdgeDisjointTriangles

end IsBilaterallyCompleteTripartite

/-- **Min-max equality for bilaterally-complete tripartite graphs**: for every bilaterally-complete
tripartite graph `G`, `G.minTriangleTransversal = G.maxEdgeDisjointTriangles`. -/
theorem IsBilaterallyCompleteTripartiteGraph.minTriangleTransversal_eq_maxEdgeDisjointTriangles
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsBilaterallyCompleteTripartiteGraph G) :
    G.minTriangleTransversal = G.maxEdgeDisjointTriangles := by
  obtain ⟨_, _, _, hABC⟩ := (isBilaterallyCompleteTripartiteGraph_iff G).mp h
  exact hABC.minTriangleTransversal_eq_maxEdgeDisjointTriangles

end MainTheorem

/-! ### Part 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive packing witness on `bilateralFinFour`: `{{0, 1, 3}}` is an edge-disjoint triangle
family. -/
theorem isEdgeDisjointTriangleFamily_bilateralFinFour_witness :
    bilateralFinFour.IsEdgeDisjointTriangleFamily ({{0, 1, 3}} : Finset (Finset (Fin 4))) := by
  rw [isEdgeDisjointTriangleFamily_singleton_iff]
  exact is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩

/-- The maximum number of pairwise edge-disjoint triangles in `bilateralFinFour` is `1`. -/
theorem maxEdgeDisjointTriangles_bilateralFinFour_eq_one :
    bilateralFinFour.maxEdgeDisjointTriangles = 1 := by
  have hge : 1 ≤ bilateralFinFour.maxEdgeDisjointTriangles := by
    simpa using
      isEdgeDisjointTriangleFamily_bilateralFinFour_witness.card_le_maxEdgeDisjointTriangles
  have hle : bilateralFinFour.maxEdgeDisjointTriangles ≤ 1 :=
    bilateralFinFour.maxEdgeDisjointTriangles_le_minTriangleTransversal.trans_eq
      minTriangleTransversal_bilateralFinFour_eq_one
  omega

/-- Non-vacuity witness on `bilateralFinFour`: `τ_△ = ν_△` on a bilaterally-complete tripartite
graph that is not complete tripartite. -/
theorem minTriangleTransversal_eq_maxEdgeDisjointTriangles_bilateralFinFour :
    bilateralFinFour.minTriangleTransversal = bilateralFinFour.maxEdgeDisjointTriangles :=
  isBilaterallyCompleteTripartiteGraph_bilateralFinFour
    |>.minTriangleTransversal_eq_maxEdgeDisjointTriangles

/-- Non-vacuity witness on `K₃ = ⊤` over `Fin 3`: `τ_△(K₃) = ν_△(K₃)`. -/
theorem minTriangleTransversal_eq_maxEdgeDisjointTriangles_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).minTriangleTransversal =
      (⊤ : SimpleGraph (Fin 3)).maxEdgeDisjointTriangles :=
  top_fin_three_bilateral_witness.2.1.minTriangleTransversal_eq_maxEdgeDisjointTriangles

end Witnesses

end Papers.arxiv_2307_08824
