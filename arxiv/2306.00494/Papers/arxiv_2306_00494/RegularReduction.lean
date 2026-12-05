module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moises Ponce, Rebekah Herrman, Phillip C.
   Lotshaw, Sarah Powers, George Siopsis, Travis Humble, James Ostrowski, "Graph decomposition
   techniques for solving combinatorial optimization problems with variational quantum
   algorithms", arXiv:2306.00494 (v1), https://arxiv.org/abs/2306.00494v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00494.MaxCutReweighting

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Iterative Decomposition Bounds, Boundary Witnesses, and Sharp `k`-Regular Reduction

Formalizes the iterative vertex-reduction guarantees of Algorithms 1 and 2, the neighborhood-cut
degree-locality analysis, small-order boundary counterexamples, and the sharp `k`-regular graph
reduction and `3`-regular exact MaxCut corollary of `arXiv:2306.00494v1`:

1. **Neighborhood cut locality and degree analysis**: `vertexSeparation_neighborFinset`,
   `adj_decompSimpleGraph_iff_of_not_mem_insert_neighborFinset`,
   `degree_decompSimpleGraph_eq_of_not_mem_insert_neighborFinset`,
   `degree_decompSimpleGraph_add_two_le_of_mem_neighborFinset`, and the `4`-regular `K_{4,4}`
   witness `k44Graph` (`k44Graph_connected`, `k44Graph_isRegularOfDegree_four`,
   `k44Graph_neighbor_degree_increases_by_two`).
2. **Small-order boundary counterexamples**: `not_isSplittingVertexCut_top`,
   `completeGraph_four_counterexample` (`K_4`), `not_exists_isRegularOfDegree_three_fin_five`,
   `exists_isRegularOfDegree_three_lt_six_iff`, and `cycleFourGraph` (`C_4`,
   `cycleFourGraph_connected`, `cycleFourGraph_isRegularOfDegree_two`,
   `cycleFourGraph_reduction_counterexample`).
3. **Iterative decomposition bounds and `k`-regular reduction**: `subtypeMapValEquiv`,
   `weightedGraphTransport`, `ApproxMaxCutReduction` (iteration count and cumulative MaxCut
   upper bound), `ValidKCutReduction`, `kRegular_exists_validKCutReduction`
   (`⌊kn / (k + 1)⌋ ≤ kn / (k + 1)` vertices for `1 ≤ k` and `k + 3 ≤ n`), and
   `threeRegular_exists_exact_maxCut_reduction` (exact weighted MaxCut reduction for `3`-regular
   graphs on `n ≥ 6` vertices).

## Main declarations

- `Papers.arxiv_2306_00494.vertexSeparation_neighborFinset`
- `Papers.arxiv_2306_00494.adj_decompSimpleGraph_iff_of_not_mem_insert_neighborFinset`
- `Papers.arxiv_2306_00494.degree_decompSimpleGraph_eq_of_not_mem_insert_neighborFinset`
- `Papers.arxiv_2306_00494.degree_decompSimpleGraph_add_two_le_of_mem_neighborFinset`
- `Papers.arxiv_2306_00494.k44Graph`, `Papers.arxiv_2306_00494.k44Graph_connected`,
  `Papers.arxiv_2306_00494.k44Graph_isRegularOfDegree_four`,
  `Papers.arxiv_2306_00494.k44Graph_neighbor_degree_increases_by_two`
- `Papers.arxiv_2306_00494.not_isSplittingVertexCut_top`,
  `Papers.arxiv_2306_00494.completeGraph_four_counterexample`,
  `Papers.arxiv_2306_00494.not_exists_isRegularOfDegree_three_fin_five`,
  `Papers.arxiv_2306_00494.exists_isRegularOfDegree_three_lt_six_iff`
- `Papers.arxiv_2306_00494.cycleFourGraph`, `Papers.arxiv_2306_00494.cycleFourGraph_connected`,
  `Papers.arxiv_2306_00494.cycleFourGraph_isRegularOfDegree_two`,
  `Papers.arxiv_2306_00494.cycleFourGraph_reduction_counterexample`
- `Papers.arxiv_2306_00494.subtypeMapValEquiv`,
  `Papers.arxiv_2306_00494.weightedGraphTransport`,
  `Papers.arxiv_2306_00494.ApproxMaxCutReduction`,
  `Papers.arxiv_2306_00494.ValidKCutReduction`,
  `Papers.arxiv_2306_00494.kRegular_exists_validKCutReduction`,
  `Papers.arxiv_2306_00494.threeRegular_exists_exact_maxCut_reduction`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2306.00494v1`):
- Abstract (line 182) and Section IV.B (line 896): `k`-regular graph vertex-reduction bound
  `≤ nk / (k + 1)` via neighborhood cut sets `K = N(v)` and `V₂ = {v}`, preserving the degrees
  of all vertices outside `insert v (N(v))`.
- Section III.A (`\label{alg:DecompAlg}` and `\label{alg:weight}`, lines 500–570): multi-step
  vertex-cardinality decrease, `≤ |V|` iteration bound, and cumulative MaxCut upper bound.

## Formalization Notes

In `Main.tex` (`arXiv:2306.00494v1`, Abstract line 182 and
Section IV.B line 896):
1. Line 896 states that eliminating `v` via `K = N(v)` increases neighbor degrees by at most `1`;
   in general `k`-regular graphs, neighbor degrees can increase by `k - 2`, which equals `1` when
   `k = 3` and `2 > 1` on the connected `4`-regular graph `K_{4,4}`
   (`k44Graph_neighbor_degree_increases_by_two`).
2. Abstract line 182 and line 896 state the `≤ nk / (k + 1)` remaining-vertex bound without
   small-order lower bounds on `n`: at `n = k + 1` (`K_4` for `k = 3`,
   `completeGraph_four_counterexample`), no splitting vertex cut exists (`4 > 3`); for even `k`
   at `n = k + 2` (`C_4` for `k = 2`, `cycleFourGraph_reduction_counterexample`), one balanced step
   produces `K_3` on `3 > 8 / 3` vertices with no further splitting vertex cut. The sharp bound
   holds whenever `1 ≤ k` and `k + 3 ≤ n` (which for `k = 3` covers all `n ≠ 4`, as no `3`-regular
   graph on `5` vertices exists).
-/

@[expose] public section

namespace Papers.arxiv_2306_00494

open Finset

/-! ### 1. Neighborhood Cut Locality and Degree Analysis -/

section NeighborhoodCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `G.degree v + 2 ≤ Fintype.card V`, deleting `{v}` across the cut `G.neighborFinset v`
yields a balanced `VertexSeparation` with `V₁ = Finset.univ \ insert v (G.neighborFinset v)`. -/
theorem vertexSeparation_neighborFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hcard : (G.neighborFinset v).card + 2 ≤ Fintype.card V) :
    VertexSeparation G (Finset.univ \ insert v (G.neighborFinset v)) {v} (G.neighborFinset v) ∧
      ({v} : Finset V).card ≤ (Finset.univ \ insert v (G.neighborFinset v)).card := by
  let K : Finset V := G.neighborFinset v
  let V₁ : Finset V := Finset.univ \ insert v K
  have hvK : v ∉ K := G.notMem_neighborFinset_self v
  have hcard_ins : (insert v K).card = K.card + 1 := Finset.card_insert_of_notMem hvK
  have hcard_V₁ : V₁.card = Fintype.card V - (K.card + 1) := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v K))
    rw [Finset.card_univ, hcard_ins] at hs
    exact Nat.eq_sub_of_add_eq hs
  have hV₁_ge : 1 ≤ V₁.card := by
    have hk_eq : K.card = (G.neighborFinset v).card := rfl
    omega
  have hdisj12 : Disjoint V₁ {v} := Finset.disjoint_left.mpr fun x hx hxv ↦
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mp hxv ▸ Finset.mem_insert_self v K)
  have hdisj1K : Disjoint V₁ K := Finset.disjoint_left.mpr fun x hx hxK ↦
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem hxK)
  have hunion : V₁ ∪ {v} ∪ K = Finset.univ := by
    ext x
    simp only [V₁, K, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, iff_true]
    tauto
  refine ⟨⟨hdisj12, hdisj1K, G.singleton_disjoint_neighborFinset v, hunion,
    Finset.card_pos.mp hV₁_ge, Finset.singleton_nonempty v, fun u w hu hw hadj ↦ ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.mp hw] at hadj
    exact (Finset.mem_sdiff.mp hu).2
      (Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hadj.symm))
  · simpa [Finset.card_singleton] using hV₁_ge

/-- Eliminating `v` along `G.neighborFinset v` yields the erased vertex set `Finset.univ.erase v`.
-/
theorem sdiff_insert_neighborFinset_union_eq_erase (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (Finset.univ \ insert v (G.neighborFinset v)) ∪ G.neighborFinset v = Finset.univ.erase v := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and,
    Finset.mem_erase, not_or]
  constructor
  · rintro (⟨hxv, _⟩ | hxK)
    · exact ⟨hxv, trivial⟩
    · exact ⟨fun h ↦ G.notMem_neighborFinset_self v (h ▸ hxK), trivial⟩
  · rintro ⟨hxv, _⟩
    by_cases hxK : x ∈ G.neighborFinset v
    · exact Or.inr hxK
    · exact Or.inl ⟨hxv, hxK⟩

/-- In the reduced graph obtained by removing `{v}` across `G.neighborFinset v`, adjacency at any
vertex `w ∉ insert v (G.neighborFinset v)` coincides with adjacency in `G`. -/
theorem adj_decompSimpleGraph_iff_of_not_mem_insert_neighborFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V)
    {w : ↥((Finset.univ \ insert v (G.neighborFinset v)) ∪ G.neighborFinset v : Finset V)}
    (hw : w.1 ∉ insert v (G.neighborFinset v))
    (u : ↥((Finset.univ \ insert v (G.neighborFinset v)) ∪ G.neighborFinset v : Finset V)) :
    (decompSimpleGraph G (Finset.univ \ insert v (G.neighborFinset v))
      (G.neighborFinset v)).Adj w u ↔ G.Adj w.1 u.1 := by
  have hwK : w.1 ∉ G.neighborFinset v := fun h ↦ hw (Finset.mem_insert_of_mem h)
  rw [decompSimpleGraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨hw', _⟩ ↦ (hwK hw').elim, fun hadj ↦ ?_⟩
  exact ⟨fun heq ↦ G.loopless.irrefl w.1 (heq ▸ hadj), Or.inl hadj⟩

/-- Every vertex outside `insert v (G.neighborFinset v)` keeps its exact degree in the reduced
graph obtained by eliminating `{v}` across `G.neighborFinset v`. -/
theorem degree_decompSimpleGraph_eq_of_not_mem_insert_neighborFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V)
    {w : ↥((Finset.univ \ insert v (G.neighborFinset v)) ∪ G.neighborFinset v : Finset V)}
    (hw : w.1 ∉ insert v (G.neighborFinset v)) :
    (decompSimpleGraph G (Finset.univ \ insert v (G.neighborFinset v))
      (G.neighborFinset v)).degree w = G.degree w.1 := by
  let V₁ := Finset.univ \ insert v (G.neighborFinset v)
  let K := G.neighborFinset v
  let G' := decompSimpleGraph G V₁ K
  have hwK : w.1 ∉ K := fun h ↦ hw (Finset.mem_insert_of_mem h)
  have hmap : (G'.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.neighborFinset w.1 := by
    ext x
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (adj_decompSimpleGraph_iff_of_not_mem_insert_neighborFinset G v hw u).mp hu
    · intro hadj
      have hxv : x ≠ v := fun h ↦ hwK ((G.mem_neighborFinset v w.1).mpr (h ▸ hadj.symm))
      have hx_mem : x ∈ V₁ ∪ K := by
        rw [sdiff_insert_neighborFinset_union_eq_erase]
        exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
      exact ⟨⟨x, hx_mem⟩,
        (adj_decompSimpleGraph_iff_of_not_mem_insert_neighborFinset G v hw ⟨x, hx_mem⟩).mpr hadj,
        rfl⟩
  rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
    hmap, G.card_neighborFinset_eq_degree]

/-- Every neighbor `u ∈ G.neighborFinset v` has degree at most `G.degree u + k - 2` (written as
`G'.degree u + 2 ≤ G.degree u.1 + (G.neighborFinset v).card`) after eliminating `{v}` across
`G.neighborFinset v`. -/
theorem degree_decompSimpleGraph_add_two_le_of_mem_neighborFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V)
    {u : ↥((Finset.univ \ insert v (G.neighborFinset v)) ∪ G.neighborFinset v : Finset V)}
    (hu : u.1 ∈ G.neighborFinset v) :
    (decompSimpleGraph G (Finset.univ \ insert v (G.neighborFinset v))
      (G.neighborFinset v)).degree u + 2 ≤ G.degree u.1 + (G.neighborFinset v).card := by
  let V₁ := Finset.univ \ insert v (G.neighborFinset v)
  let K := G.neighborFinset v
  let G' := decompSimpleGraph G V₁ K
  have hsub : (G'.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      (G.neighborFinset u.1).erase v ∪ K.erase u.1 := by
    intro z hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz
    rw [SimpleGraph.mem_neighborFinset, decompSimpleGraph_adj] at hz'
    obtain ⟨hne, hadj | ⟨_, hzK⟩⟩ := hz'
    · have hzv : z'.1 ≠ v := by
        have hmem := z'.2
        have hmem_er : z'.1 ∈ Finset.univ.erase v :=
          sdiff_insert_neighborFinset_union_eq_erase G v ▸ hmem
        exact (Finset.mem_erase.mp hmem_er).1
      exact Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hzv, (G.mem_neighborFinset u.1 z'.1).mpr hadj⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h.symm), hzK⟩)
  have hle_union : G'.degree u ≤ ((G.neighborFinset u.1).erase v ∪ K.erase u.1).card := by
    rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact Finset.card_le_card hsub
  have hv_mem : v ∈ G.neighborFinset u.1 :=
    (G.mem_neighborFinset u.1 v).mpr ((G.mem_neighborFinset v u.1).mp hu).symm
  have h1 : ((G.neighborFinset u.1).erase v).card + 1 = G.degree u.1 := by
    rw [Finset.card_erase_add_one hv_mem, G.card_neighborFinset_eq_degree]
  have h2 : (K.erase u.1).card + 1 = K.card := Finset.card_erase_add_one hu
  have h3 := Finset.card_union_le ((G.neighborFinset u.1).erase v) (K.erase u.1)
  have hK_eq : K.card = (G.neighborFinset v).card := rfl
  have hG'_eq : G'.degree u =
      (decompSimpleGraph G (Finset.univ \ insert v (G.neighborFinset v))
        (G.neighborFinset v)).degree u := rfl
  omega

/-- Connected `4`-regular complete bipartite graph `K_{4,4}` on `Fin 8` with bipartition
`{0, 1, 2, 3}` and `{4, 5, 6, 7}`. -/
def k44Graph : SimpleGraph (Fin 8) where
  Adj u v := (u.val < 4 ∧ 4 ≤ v.val) ∨ (4 ≤ u.val ∧ v.val < 4)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidability of adjacency in `k44Graph`. -/
instance instDecidableRelK44GraphAdj : DecidableRel k44Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val < 4 ∧ 4 ≤ v.val) ∨ (4 ≤ u.val ∧ v.val < 4)))

/-- `k44Graph` is connected. -/
theorem k44Graph_connected : k44Graph.Connected := by
  have h0 : ∀ v : Fin 8, k44Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact .rfl
    · exact (SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 4 1))
    · exact (SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 4 2))
    · exact (SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 4 3))
    · exact SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 0 4)
    · exact SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 0 5)
    · exact SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 0 6)
    · exact SimpleGraph.Adj.reachable (by decide : k44Graph.Adj 0 7)
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨0⟩⟩

/-- `k44Graph` is `4`-regular. -/
theorem k44Graph_isRegularOfDegree_four : k44Graph.IsRegularOfDegree 4 := by
  intro v; fin_cases v <;> decide

/-- Eliminating vertex `0` of `k44Graph` via its `4`-element neighborhood increases the degree of
every neighbor `u ∈ k44Graph.neighborFinset 0` from `4` to `6 = 4 + 2`, showing that the `+ 1`
neighbor-degree remark in Section IV.B is specific to `k = 3`. -/
theorem k44Graph_neighbor_degree_increases_by_two :
    (k44Graph.neighborFinset 0).card = 4 ∧
      ∀ u : ↥((Finset.univ \ insert 0 (k44Graph.neighborFinset 0)) ∪
          k44Graph.neighborFinset 0 : Finset (Fin 8)),
        u.1 ∈ k44Graph.neighborFinset 0 →
          k44Graph.degree u.1 = 4 ∧
          (decompSimpleGraph k44Graph (Finset.univ \ insert 0 (k44Graph.neighborFinset 0))
            (k44Graph.neighborFinset 0)).degree u = 6 := by
  refine ⟨by decide, fun ⟨u, hu_mem⟩ huK ↦ ?_⟩
  have hdeg : k44Graph.degree u = 4 := k44Graph_isRegularOfDegree_four u
  have h6 : (decompSimpleGraph k44Graph (Finset.univ \ insert 0 (k44Graph.neighborFinset 0))
      (k44Graph.neighborFinset 0)).degree ⟨u, hu_mem⟩ = 6 := by
    let V₁ := Finset.univ \ insert (0 : Fin 8) (k44Graph.neighborFinset 0)
    let K := k44Graph.neighborFinset 0
    let G' := decompSimpleGraph k44Graph V₁ K
    have hu_cases : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by
      have hmem : ∀ x : Fin 8, x ∈ k44Graph.neighborFinset 0 →
          x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
      exact hmem u huK
    have hmap : (G'.neighborFinset ⟨u, hu_mem⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
        (Finset.univ.erase (0 : Fin 8)).erase u := by
      ext z
      simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [decompSimpleGraph_adj] at hw
        have hw_er : w.1 ∈ Finset.univ.erase (0 : Fin 8) :=
          sdiff_insert_neighborFinset_union_eq_erase k44Graph 0 ▸ w.2
        exact ⟨fun h ↦ hw.1 (Subtype.ext h.symm), (Finset.mem_erase.mp hw_er).1⟩
      · rintro ⟨hzu, hz0⟩
        have hz_mem : z ∈ V₁ ∪ K := by
          rw [sdiff_insert_neighborFinset_union_eq_erase]
          exact Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩
        refine ⟨⟨z, hz_mem⟩, ?_, rfl⟩
        rw [decompSimpleGraph_adj]
        refine ⟨fun h ↦ hzu (congrArg Subtype.val h).symm, ?_⟩
        by_cases hz4 : z.val < 4
        · have hu4 : (4 : ℕ) ≤ u.val := by rcases hu_cases with rfl | rfl | rfl | rfl <;> decide
          exact Or.inl (Or.inr ⟨hu4, hz4⟩)
        · have hzK : z ∈ K := by
            simp only [K, SimpleGraph.mem_neighborFinset]
            have h0lt : (0 : Fin 8).val < 4 := by decide
            exact Or.inl ⟨h0lt, Nat.le_of_not_lt hz4⟩
          exact Or.inr ⟨huK, hzK⟩
    rw [← G'.card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
      hmap]
    rcases hu_cases with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hdeg, h6⟩

end NeighborhoodCut

/-! ### 2. Small-Order Boundary Counterexamples (`K_4`, `n = 5`, and `C_4`) -/

section BoundaryCounterexamples

/-- Complete graphs admit no splitting vertex cut on any vertex type `V`. -/
theorem not_isSplittingVertexCut_top {V : Type*} (K : Set V) :
    ¬ IsSplittingVertexCut (⊤ : SimpleGraph V) K := by
  rw [isSplittingVertexCut_def, SimpleGraph.induce_top]
  rintro ⟨_, hnp⟩
  exact hnp SimpleGraph.preconnected_top

/-- Complete graph `K_4` is connected and `3`-regular, admits no splitting vertex cut, and yet
`3 * 4 / (3 + 1) < Fintype.card (Fin 4)`. -/
theorem completeGraph_four_counterexample :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      (∀ K : Set (Fin 4), ¬ IsSplittingVertexCut (⊤ : SimpleGraph (Fin 4)) K) ∧
      (3 : ℝ) * 4 / (3 + 1) < (Fintype.card (Fin 4) : ℝ) := by
  refine ⟨SimpleGraph.connected_top, ?_, not_isSplittingVertexCut_top, ?_⟩
  · simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))
  · norm_num

/-- By the degree-sum formula `∑ v, G.degree v = 2 * #G.edgeFinset`, no `3`-regular simple graph
exists on `5` vertices. -/
theorem not_exists_isRegularOfDegree_three_fin_five :
    ¬ ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree 3 := by
  rintro ⟨G, _, hreg⟩
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h15 : (∑ v : Fin 5, G.degree v) = 15 := by
    simp [hreg.degree_eq]
  omega

/-- Among nonempty finite vertex counts `0 < n < 6`, `n = 4` (witnessed by `K_4`) is the unique
order admitting a `3`-regular simple graph. -/
theorem exists_isRegularOfDegree_three_lt_six_iff {n : ℕ} (hn : 0 < n) (hn6 : n < 6) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.IsRegularOfDegree 3) ↔ n = 4 := by
  constructor
  · rintro ⟨G, _, hreg⟩
    have hlt : 3 < n := by
      have h3 := G.degree_lt_card_verts ⟨0, hn⟩
      rw [hreg.degree_eq, Fintype.card_fin] at h3
      exact h3
    by_cases h5 : n = 5
    · subst h5; exact (not_exists_isRegularOfDegree_three_fin_five ⟨G, inferInstance, hreg⟩).elim
    · omega
  · rintro rfl
    exact ⟨⊤, inferInstance, by simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))⟩

/-- The `4`-cycle graph `C_4` on `Fin 4`, realized via Mathlib's `SimpleGraph.cycleGraph 4`
(isomorphic to `K_{{0,2}, {1,3}}`). -/
def cycleFourGraph : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

/-- Computable decidability of adjacency in `cycleFourGraph`. -/
instance instDecidableRelCycleFourGraphAdj : DecidableRel cycleFourGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.cycleGraph 4).Adj)

/-- Explicit bipartite adjacency characterization of `cycleFourGraph` as `K_{{0,2}, {1,3}}`. -/
theorem cycleFourGraph_adj_iff (u v : Fin 4) :
    cycleFourGraph.Adj u v ↔
      (u ∈ ({0, 2} : Finset (Fin 4)) ∧ v ∈ ({1, 3} : Finset (Fin 4))) ∨
      (u ∈ ({1, 3} : Finset (Fin 4)) ∧ v ∈ ({0, 2} : Finset (Fin 4))) := by
  fin_cases u <;> fin_cases v <;> decide

/-- `cycleFourGraph` (`C_4`) is connected. -/
theorem cycleFourGraph_connected : cycleFourGraph.Connected :=
  SimpleGraph.connected_cycleGraph_add_one (n := 3)

/-- `cycleFourGraph` (`C_4`) is `2`-regular. -/
theorem cycleFourGraph_isRegularOfDegree_two : cycleFourGraph.IsRegularOfDegree 2 :=
  fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1)

/-- For every balanced `VertexSeparation` of `C_4` (`k = 2, n = 4`), the reduced graph on
`V₁ ∪ K` is the complete graph `K_3` on `3` vertices, admits no further splitting vertex cut, and
satisfies `2 * 4 / (2 + 1) < 3`. -/
theorem cycleFourGraph_reduction_counterexample :
    cycleFourGraph.Connected ∧
      cycleFourGraph.IsRegularOfDegree 2 ∧
      (∀ V₁ V₂ K : Finset (Fin 4),
        VertexSeparation cycleFourGraph V₁ V₂ K → V₂.card ≤ V₁.card →
        (V₁ ∪ K).card = 3 ∧
          (∀ x y : ↥(V₁ ∪ K : Finset (Fin 4)),
            x ≠ y → (decompSimpleGraph cycleFourGraph V₁ K).Adj x y) ∧
          (∀ K' : Set ↥(V₁ ∪ K : Finset (Fin 4)),
            ¬ IsSplittingVertexCut (decompSimpleGraph cycleFourGraph V₁ K) K')) ∧
      (2 : ℝ) * 4 / (2 + 1) < 3 := by
  refine ⟨cycleFourGraph_connected, cycleFourGraph_isRegularOfDegree_two, ?_, by norm_num⟩
  intro V₁ V₂ K hsep hbal
  have hK_ne : K.Nonempty :=
    hsep.isSplittingVertexCut.nonempty_of_connected cycleFourGraph_connected
  have hcard_add := hsep.card_add
  rw [Fintype.card_fin] at hcard_add
  have hV₁_pos : 0 < V₁.card := Finset.card_pos.mpr hsep.nonempty_V₁
  have hV₂_pos : 0 < V₂.card := Finset.card_pos.mpr hsep.nonempty_V₂
  have hK_pos : 0 < K.card := Finset.card_pos.mpr hK_ne
  have hV₂_one : V₂.card = 1 := by omega
  obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp hV₂_one
  have hv₂_nbhd : cycleFourGraph.neighborFinset v₂ ⊆ K := by
    intro w hw
    have hadj : cycleFourGraph.Adj v₂ w := (cycleFourGraph.mem_neighborFinset v₂ w).mp hw
    rcases hsep.mem_cases w with hw₁ | hw₂ | hwK
    · exact (hsep.not_adj hw₁ (hv₂ ▸ Finset.mem_singleton_self v₂) hadj.symm).elim
    · rw [hv₂, Finset.mem_singleton] at hw₂
      exact (cycleFourGraph.loopless.irrefl v₂ (hw₂ ▸ hadj)).elim
    · exact hwK
  have hK_ge2 : 2 ≤ K.card := by
    calc 2 = cycleFourGraph.degree v₂ := (cycleFourGraph_isRegularOfDegree_two v₂).symm
      _ = (cycleFourGraph.neighborFinset v₂).card :=
          (cycleFourGraph.card_neighborFinset_eq_degree v₂).symm
      _ ≤ K.card := Finset.card_le_card hv₂_nbhd
  have hV₁_one : V₁.card = 1 := by omega
  have hK_two : K.card = 2 := by omega
  obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp hV₁_one
  have hv₁_nbhd : cycleFourGraph.neighborFinset v₁ ⊆ K := by
    intro w hw
    have hadj : cycleFourGraph.Adj v₁ w := (cycleFourGraph.mem_neighborFinset v₁ w).mp hw
    rcases hsep.mem_cases w with hw₁ | hw₂ | hwK
    · rw [hv₁, Finset.mem_singleton] at hw₁
      exact (cycleFourGraph.loopless.irrefl v₁ (hw₁ ▸ hadj)).elim
    · exact (hsep.not_adj (hv₁ ▸ Finset.mem_singleton_self v₁) hw₂ hadj).elim
    · exact hwK
  have hv₁_eq_K : cycleFourGraph.neighborFinset v₁ = K := by
    refine Finset.eq_of_subset_of_card_le hv₁_nbhd ?_
    rw [cycleFourGraph.card_neighborFinset_eq_degree, cycleFourGraph_isRegularOfDegree_two v₁,
      hK_two]
  have hcard3 : (V₁ ∪ K).card = 3 := by
    rw [Finset.card_union_of_disjoint hsep.disjoint_V₁_K, hV₁_one, hK_two]
  have hadj_all : ∀ x y : ↥(V₁ ∪ K : Finset (Fin 4)),
      x ≠ y → (decompSimpleGraph cycleFourGraph V₁ K).Adj x y := by
    intro x y hne
    rw [decompSimpleGraph_adj]
    refine ⟨hne, ?_⟩
    rcases Finset.mem_union.mp x.2 with hx₁ | hxK <;>
      rcases Finset.mem_union.mp y.2 with hy₁ | hyK
    · have hx_eq : x.1 = v₁ := Finset.mem_singleton.mp (hv₁ ▸ hx₁)
      have hy_eq : y.1 = v₁ := Finset.mem_singleton.mp (hv₁ ▸ hy₁)
      exact (hne (Subtype.ext (hx_eq.trans hy_eq.symm))).elim
    · have hx_eq : x.1 = v₁ := Finset.mem_singleton.mp (hv₁ ▸ hx₁)
      have hyN : y.1 ∈ cycleFourGraph.neighborFinset v₁ := hv₁_eq_K ▸ hyK
      exact Or.inl (hx_eq ▸ (cycleFourGraph.mem_neighborFinset v₁ y.1).mp hyN)
    · have hy_eq : y.1 = v₁ := Finset.mem_singleton.mp (hv₁ ▸ hy₁)
      have hxN : x.1 ∈ cycleFourGraph.neighborFinset v₁ := hv₁_eq_K ▸ hxK
      exact Or.inl (hy_eq ▸ ((cycleFourGraph.mem_neighborFinset v₁ x.1).mp hxN).symm)
    · exact Or.inr ⟨hxK, hyK⟩
  have htop : decompSimpleGraph cycleFourGraph V₁ K = ⊤ := by
    ext x y
    rw [SimpleGraph.top_adj]
    exact ⟨fun h ↦ h.ne, hadj_all x y⟩
  exact ⟨hcard3, hadj_all, fun K' ↦ htop ▸ not_isSplittingVertexCut_top K'⟩

end BoundaryCounterexamples

/-! ### 3. Multi-Step Decomposition Bounds and Sharp `k`-Regular Reduction -/

section SubtypeTransport

variable {V : Type*}

/-- Canonical bijection between `↥S` (for `S : Finset ↥U`) and `↥(S.map Subtype.val)`. -/
def subtypeMapValEquiv {U : Finset V} (S : Finset ↥U) :
    ↥S ≃ ↥(S.map ⟨Subtype.val, Subtype.val_injective⟩) where
  toFun x := ⟨x.1.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    have hyU : y.1 ∈ U := by
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp y.2
      exact ha ▸ a.2
    ⟨⟨y.1, hyU⟩, by
      obtain ⟨a, haS, ha⟩ := Finset.mem_map.mp y.2
      exact (Subtype.ext ha.symm : (⟨y.1, hyU⟩ : ↥U) = a) ▸ haS⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl

@[simp]
theorem subtypeMapValEquiv_apply {U : Finset V} (S : Finset ↥U) (x : ↥S) :
    (subtypeMapValEquiv S x).1 = x.1.1 := rfl

@[simp]
theorem subtypeMapValEquiv_symm_apply {U : Finset V} (S : Finset ↥U)
    (y : ↥(S.map ⟨Subtype.val, Subtype.val_injective⟩)) :
    ((subtypeMapValEquiv S).symm y).1.1 = y.1 := rfl

/-- Transport a `WeightedSimpleGraph α` across a vertex equivalence `e : α ≃ β`. -/
def weightedGraphTransport {α β : Type*} (W : WeightedSimpleGraph α) (e : α ≃ β) :
    WeightedSimpleGraph β where
  graph := W.graph.comap e.symm
  weights := W.weights.submatrix e.symm e.symm
  isSymm := W.isSymm.submatrix e.symm
  eq_zero_of_not_adj _ _ hne hnadj := W.eq_zero_of_not_adj (e.symm.injective.ne hne) hnadj

@[simp]
theorem weightedGraphTransport_graph {α β : Type*} (W : WeightedSimpleGraph α) (e : α ≃ β) :
    (weightedGraphTransport W e).graph = W.graph.comap e.symm := rfl

@[simp]
theorem weightedCut_weightedGraphTransport {α β : Type*} [Fintype α] [Fintype β]
    (W : WeightedSimpleGraph α) (e : α ≃ β) (z : β → Bool) :
    weightedCut (weightedGraphTransport W e) z = weightedCut W (z ∘ e) := by
  rw [weightedCut_eq_half_sum_ne, weightedCut_eq_half_sum_ne]
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun u ↦ Fintype.sum_equiv e.symm _ _ fun v ↦ ?_
  simp [weightedGraphTransport]

@[simp]
theorem maxWeightedCut_weightedGraphTransport {α β : Type*} [Fintype α] [Fintype β]
    (W : WeightedSimpleGraph α) (e : α ≃ β) :
    maxWeightedCut (weightedGraphTransport W e) = maxWeightedCut W := by
  refine le_antisymm ?_ ?_
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      rw [weightedCut_weightedGraphTransport]
      exact weightedCut_le_maxWeightedCut W (z ∘ e)
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      have hle := weightedCut_le_maxWeightedCut (weightedGraphTransport W e) (z ∘ e.symm)
      have hcomp : (z ∘ e.symm) ∘ e = z := by ext v; simp
      rwa [weightedCut_weightedGraphTransport, hcomp] at hle

theorem isMaxWeightedCutBitstring_weightedGraphTransport_iff {α β : Type*}
    [Fintype α] [Fintype β] (W : WeightedSimpleGraph α) (e : α ≃ β) (z : β → Bool) :
    IsMaxWeightedCutBitstring (weightedGraphTransport W e) z ↔
      IsMaxWeightedCutBitstring W (z ∘ e) := by
  rw [isMaxWeightedCutBitstring_def, isMaxWeightedCutBitstring_def,
    weightedCut_weightedGraphTransport, maxWeightedCut_weightedGraphTransport]

end SubtypeTransport

section IterativeReduction

/-- Multi-step sequence of balanced vertex-cut reweightings (`Alg. 1` and `Alg. 2`) starting at
`W₀` and accumulating scalar offset `chat` over `t` steps. -/
inductive ApproxMaxCutReduction {V : Type*} [DecidableEq V] :
    ∀ {U₀ U₁ : Finset V}, WeightedSimpleGraph ↥U₀ → WeightedSimpleGraph ↥U₁ → ℝ → ℕ → Prop
  | refl {U : Finset V} (W : WeightedSimpleGraph ↥U) : ApproxMaxCutReduction W W 0 0
  | step {U₀ U₁ : Finset V} {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
      {chatAcc : ℝ} {t : ℕ} (hred : ApproxMaxCutReduction W₀ W₁ chatAcc t)
      (V₁ V₂ K : Finset ↥U₁) (hsep : VertexSeparation W₁.graph V₁ V₂ K)
      (hbal : V₂.card ≤ V₁.card) (what : Matrix K K ℝ) (chatStep : ℝ) (err : (K → Bool) → ℝ)
      (happrox : IsApproxMaxCutPatch (subproblemMaxCut W₁ V₂ K) what chatStep err) :
      ApproxMaxCutReduction W₀
        (weightedGraphTransport (patchMaxCutGraph W₁ V₁ K what happrox.1)
          (subtypeMapValEquiv (V₁ ∪ K)))
        (chatAcc + chatStep) (t + 1)

/-- Each step of `ApproxMaxCutReduction` removes at least one vertex, bounding the step count by
`U₀.card` and showing strict vertex reduction whenever `1 ≤ t`. -/
theorem ApproxMaxCutReduction.card_add_le {V : Type*} [DecidableEq V]
    {U₀ U₁ : Finset V} {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {chat : ℝ} {t : ℕ} (h : ApproxMaxCutReduction W₀ W₁ chat t) :
    U₁.card + t ≤ U₀.card := by
  induction h with
  | refl => simp
  | step _ V₁ _ _ hsep _ _ _ _ _ ih =>
    have hlt := hsep.card_union_lt
    rw [Fintype.card_coe] at hlt
    rw [Finset.card_map]
    omega

/-- Across any sequence of `ApproxMaxCutReduction` steps, the cumulative reweighted optimum
`maxWeightedCut W₁ + chat` is bounded above by `maxWeightedCut W₀`. -/
theorem ApproxMaxCutReduction.maxWeightedCut_add_le {V : Type*} [DecidableEq V]
    {U₀ U₁ : Finset V} {W₀ : WeightedSimpleGraph ↥U₀} {W₁ : WeightedSimpleGraph ↥U₁}
    {chat : ℝ} {t : ℕ} (h : ApproxMaxCutReduction W₀ W₁ chat t) :
    maxWeightedCut W₁ + chat ≤ maxWeightedCut W₀ := by
  induction h with
  | refl => simp
  | step _ V₁ V₂ K hsep _ what chatStep err happrox ih =>
    have hstep := maxWeightedCut_patchMaxCutGraph_add_le _ hsep happrox
    rw [maxWeightedCut_weightedGraphTransport]
    linarith

/-- Multi-step sequence of valid balanced `k`-cut reductions, where each step chooses a balanced
vertex separation `(V₁, V₂, K)` with `K.card = k` and `V₂.card = 1` and passes to the transported
`decompSimpleGraph`. -/
inductive ValidKCutReduction {V : Type*} [DecidableEq V] (k : ℕ) :
    ∀ {U₀ U₁ : Finset V}, SimpleGraph ↥U₀ → SimpleGraph ↥U₁ → ℕ → Prop
  | refl {U : Finset V} (G : SimpleGraph ↥U) : ValidKCutReduction k G G 0
  | step {U₀ U₁ : Finset V} {G₀ : SimpleGraph ↥U₀} {G₁ : SimpleGraph ↥U₁} {t : ℕ}
      (hred : ValidKCutReduction k G₀ G₁ t) (V₁ V₂ K : Finset ↥U₁)
      (hsep : VertexSeparation G₁ V₁ V₂ K) (hbal : V₂.card ≤ V₁.card)
      (hK : K.card = k) (hV₂ : V₂.card = 1) :
      ValidKCutReduction k G₀
        ((decompSimpleGraph G₁ V₁ K).comap (subtypeMapValEquiv (V₁ ∪ K)).symm)
        (t + 1)

/-- Each `ValidKCutReduction` step reduces the active vertex set by exactly `1`. -/
theorem ValidKCutReduction.card_add_eq {V : Type*} [DecidableEq V] {k : ℕ}
    {U₀ U₁ : Finset V} {G₀ : SimpleGraph ↥U₀} {G₁ : SimpleGraph ↥U₁} {t : ℕ}
    (h : ValidKCutReduction k G₀ G₁ t) :
    U₁.card + t = U₀.card := by
  induction h with
  | refl => simp
  | step _ V₁ _ K hsep _ _ hV₂ ih =>
    have hadd := hsep.card_add
    rw [Fintype.card_coe, hV₂] at hadd
    rw [Finset.card_map, Finset.card_union_of_disjoint hsep.disjoint_V₁_K]
    omega

private lemma div_succ_bound_arith {n k T : ℕ} (hk : 1 ≤ k) (hn : k + 3 ≤ n)
    (hT : T = (n + k) / (k + 1)) :
    T + k + 1 ≤ n ∧ n - T = (k * n) / (k + 1) ∧
      ((n - T : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) / ((k : ℝ) + 1) := by
  have hk_pos : 0 < k + 1 := by omega
  have hTk_le : T * (k + 1) ≤ n + k := by
    rw [hT]; exact Nat.div_mul_le_self (n + k) (k + 1)
  have hlt_T1 : n + k < (T + 1) * (k + 1) := by
    rw [hT]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hk_pos
  have hT_le_sub : T + k + 1 ≤ n := by
    by_cases hsmall : n ≤ 2 * k + 1
    · have hlt3 : n + k < 3 * (k + 1) := by omega
      have hT_le2 : T ≤ 2 := by
        rw [hT]
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk_pos).mpr hlt3)
      omega
    · have hbig : 2 * k + 2 ≤ n := by omega
      have hnk : n + k < (n - k) * (k + 1) := by
        zify [show k ≤ n by omega]
        nlinarith
      have hT_lt : T < n - k := by rw [hT]; exact (Nat.div_lt_iff_lt_mul hk_pos).mpr hnk
      omega
  have hn_le_T : n ≤ T * (k + 1) := by nlinarith
  have hsub_mul_le : (n - T) * (k + 1) ≤ k * n := by
    have hT_le_n : T ≤ n := by omega
    zify [hT_le_n]
    nlinarith
  have hlt_sub_mul : k * n < (n - T + 1) * (k + 1) := by
    have hT_le_n : T ≤ n := by omega
    zify [hT_le_n]
    nlinarith
  have hdiv_eq : n - T = (k * n) / (k + 1) := by
    symm
    exact Nat.div_eq_of_lt_le hsub_mul_le hlt_sub_mul
  have hreal : ((n - T : ℕ) : ℝ) ≤ (k : ℝ) * (n : ℝ) / ((k : ℝ) + 1) := by
    have hpos_r : (0 : ℝ) < (k : ℝ) + 1 := by exact_mod_cast hk_pos
    rw [le_div_iff₀ hpos_r]
    exact_mod_cast hsub_mul_le
  exact ⟨hT_le_sub, hdiv_eq, hreal⟩

private lemma kRegular_step_from_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ : SimpleGraph V) {k : ℕ}
    (t : ℕ) {U : Finset V} (G : SimpleGraph ↥U) [DecidableRel G.Adj] (S : Finset V)
    (hU_ge : k + 2 ≤ U.card) (hS_card : S.card ≤ t * (k + 1))
    (hS_lt : t * (k + 1) < Fintype.card V)
    (hinv : ∀ w : V, w ∉ S →
      ∃ hw : w ∈ U, G.degree ⟨w, hw⟩ = k ∧ ∀ u : ↥U, G.Adj ⟨w, hw⟩ u ↔ G₀.Adj w u.1) :
    ∃ (v' : ↥U) (V₁ V₂ K : Finset ↥U),
      V₂ = {v'} ∧ K = G.neighborFinset v' ∧ V₁ = Finset.univ \ insert v' K ∧
      VertexSeparation G V₁ V₂ K ∧ V₂.card ≤ V₁.card ∧ K.card = k ∧ V₂.card = 1 ∧
      let U' := (V₁ ∪ K).map ⟨Subtype.val, Subtype.val_injective⟩
      let G' := (decompSimpleGraph G V₁ K).comap (subtypeMapValEquiv (V₁ ∪ K)).symm
      let S' := S ∪ insert v'.1 (K.map ⟨Subtype.val, Subtype.val_injective⟩)
      U'.card + 1 = U.card ∧ S'.card ≤ (t + 1) * (k + 1) ∧
      ∀ w : V, w ∉ S' →
        ∃ hw' : w ∈ U', G'.degree ⟨w, hw'⟩ = k ∧ ∀ u : ↥U', G'.Adj ⟨w, hw'⟩ u ↔ G₀.Adj w u.1 := by
  classical
  have hS_lt_univ : S.card < (Finset.univ : Finset V).card := by
    simpa [Finset.card_univ] using Nat.lt_of_le_of_lt hS_card hS_lt
  have hne_compl : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos]
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    omega
  obtain ⟨v, hv_sdiff⟩ := hne_compl
  have hvS : v ∉ S := (Finset.mem_sdiff.mp hv_sdiff).2
  obtain ⟨hvU, hv_deg, _⟩ := hinv v hvS
  let v' : ↥U := ⟨v, hvU⟩
  let K : Finset ↥U := G.neighborFinset v'
  let V₂ : Finset ↥U := {v'}
  let V₁ : Finset ↥U := Finset.univ \ insert v' K
  have hK_card : K.card = k := by rw [G.card_neighborFinset_eq_degree]; exact hv_deg
  have hcard_sep : K.card + 2 ≤ Fintype.card ↥U := by
    rw [Fintype.card_coe, hK_card]; exact hU_ge
  obtain ⟨hsep, hbal⟩ := vertexSeparation_neighborFinset G v' hcard_sep
  let U' := (V₁ ∪ K).map ⟨Subtype.val, Subtype.val_injective⟩
  let G' := (decompSimpleGraph G V₁ K).comap (subtypeMapValEquiv (V₁ ∪ K)).symm
  let S' := S ∪ insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩)
  refine ⟨v', V₁, V₂, K, rfl, rfl, rfl, hsep, hbal, hK_card, Finset.card_singleton v', ?_, ?_, ?_⟩
  · have hadd := hsep.card_add
    rw [Fintype.card_coe, Finset.card_singleton] at hadd
    rw [Finset.card_map, Finset.card_union_of_disjoint hsep.disjoint_V₁_K]
    omega
  · have hK_map : (K.map ⟨Subtype.val, Subtype.val_injective⟩).card = k := by
      rw [Finset.card_map, hK_card]
    have hle_ins : (insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩)).card ≤ k + 1 :=
      (Finset.card_insert_le _ _).trans (by omega)
    have hle_un := Finset.card_union_le S (insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩))
    linarith [add_mul t 1 (k + 1)]
  · intro w hwS'
    have hwS : w ∉ S := fun h ↦ hwS' (Finset.mem_union_left _ h)
    have hw_ins : w ∉ insert v (K.map ⟨Subtype.val, Subtype.val_injective⟩) :=
      fun h ↦ hwS' (Finset.mem_union_right _ h)
    have hwv : w ≠ v := fun h ↦ hw_ins (Finset.mem_insert.mpr (Or.inl h))
    have hwK_map : w ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      fun h ↦ hw_ins (Finset.mem_insert_of_mem h)
    obtain ⟨hwU, hw_deg, hw_adj⟩ := hinv w hwS
    let w_U : ↥U := ⟨w, hwU⟩
    have hw_not_insU : w_U ∉ insert v' K := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with heq | hmemK
      · exact hwv (congrArg Subtype.val heq)
      · exact hwK_map (Finset.mem_map.mpr ⟨w_U, hmemK, rfl⟩)
    have hw_mem_VK : w_U ∈ V₁ ∪ K := by
      rw [sdiff_insert_neighborFinset_union_eq_erase G v']
      exact Finset.mem_erase.mpr ⟨fun h ↦ hwv (congrArg Subtype.val h), Finset.mem_univ w_U⟩
    have hw' : w ∈ U' := Finset.mem_map.mpr ⟨w_U, hw_mem_VK, rfl⟩
    let w' : ↥U' := ⟨w, hw'⟩
    let w_VK : ↥(V₁ ∪ K : Finset ↥U) := ⟨w_U, hw_mem_VK⟩
    let e := subtypeMapValEquiv (V₁ ∪ K)
    have he_eq : e.symm w' = w_VK := by
      ext
      rfl
    have hadj_G' : ∀ u : ↥U', G'.Adj w' u ↔ G₀.Adj w u.1 := by
      intro u
      change ((decompSimpleGraph G V₁ K).comap e.symm).Adj w' u ↔ G₀.Adj w u.1
      rw [SimpleGraph.comap_adj, he_eq,
        adj_decompSimpleGraph_iff_of_not_mem_insert_neighborFinset G v' hw_not_insU (e.symm u),
        hw_adj]
      rfl
    let hG'_iso : G' ≃g decompSimpleGraph G V₁ K := SimpleGraph.Iso.comap e.symm _
    have hdeg_eq : G'.degree w' = (decompSimpleGraph G V₁ K).degree w_VK := by
      have h := hG'_iso.degree_eq w'
      have hval : hG'_iso w' = w_VK := he_eq
      rw [hval] at h
      exact h.symm
    have hdeg_VK : (decompSimpleGraph G V₁ K).degree w_VK = G.degree w_U :=
      degree_decompSimpleGraph_eq_of_not_mem_insert_neighborFinset G v' hw_not_insU
    exact ⟨hw', hdeg_eq.trans (hdeg_VK.trans hw_deg), hadj_G'⟩

private lemma univ_comap_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (w : V) :
    (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)).degree ⟨w, Finset.mem_univ w⟩ = k := by
  let eU : ↥(Finset.univ : Finset V) ≃ V :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let hIso : G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V) ≃g G :=
    { toEquiv := eU
      map_rel_iff' := Iff.rfl }
  have hdeg := hIso.degree_eq ⟨w, Finset.mem_univ w⟩
  have hval : hIso ⟨w, Finset.mem_univ w⟩ = w := rfl
  rw [hval] at hdeg
  exact hdeg.symm.trans (hreg.degree_eq w)

private lemma kRegular_succ_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k T n t : ℕ} (hT_bound : T + k + 1 ≤ n)
    (hT_mul : T * (k + 1) ≤ n + k) (ht : t + 1 ≤ T)
    {U : Finset V} (G_t : SimpleGraph ↥U) (hdec : DecidableRel G_t.Adj) (S : Finset V)
    (hred : ValidKCutReduction k (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)) G_t t)
    (hU_card : U.card = n - t) (hS_card : S.card ≤ t * (k + 1))
    (hn_card : Fintype.card V = n)
    (hinv : ∀ w : V, w ∉ S →
      ∃ hw : w ∈ U, @SimpleGraph.degree ↥U G_t ⟨w, hw⟩
        (@Subtype.fintype ↥U (Membership.mem (G_t.neighborSet ⟨w, hw⟩))
          (fun a ↦ @SimpleGraph.neighborSet.memDecidable ↥U G_t ⟨w, hw⟩ hdec a)
          (Finset.Subtype.fintype U)) = k ∧
        ∀ u : ↥U, G_t.Adj ⟨w, hw⟩ u ↔ G.Adj w u.1) :
    ∃ (U' : Finset V) (G' : SimpleGraph ↥U') (hdec' : DecidableRel G'.Adj) (S' : Finset V),
      ValidKCutReduction k (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)) G' (t + 1) ∧
      U'.card = n - (t + 1) ∧ S'.card ≤ (t + 1) * (k + 1) ∧
      ∀ w : V, w ∉ S' →
        ∃ hw : w ∈ U', @SimpleGraph.degree ↥U' G' ⟨w, hw⟩
          (@Subtype.fintype ↥U' (Membership.mem (G'.neighborSet ⟨w, hw⟩))
            (fun a ↦ @SimpleGraph.neighborSet.memDecidable ↥U' G' ⟨w, hw⟩ hdec' a)
            (Finset.Subtype.fintype U')) = k ∧
          ∀ u : ↥U', G'.Adj ⟨w, hw⟩ u ↔ G.Adj w u.1 := by
  have hS_lt : t * (k + 1) < Fintype.card V := by
    have hmul_le : (t + 1) * (k + 1) ≤ T * (k + 1) := Nat.mul_le_mul_right _ ht
    have h1 : t * (k + 1) + (k + 1) ≤ n + k := by nlinarith
    omega
  have hU_ge : k + 2 ≤ U.card := by omega
  obtain ⟨v', V₁, V₂, K, _, _, _, hsep, hbal, hK_card, hV₂_card, hU'_card, hS'_card, hinv'⟩ :=
    @kRegular_step_from_invariant V _ _ G k t U G_t hdec S hU_ge hS_card hS_lt hinv
  let U' := (V₁ ∪ K).map ⟨Subtype.val, Subtype.val_injective⟩
  let G' := (decompSimpleGraph G_t V₁ K).comap (subtypeMapValEquiv (V₁ ∪ K)).symm
  let S' := S ∪ insert v'.1 (K.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hU'_eq : U'.card = n - (t + 1) := by
    have h1 : U'.card + 1 = U.card := hU'_card
    omega
  exact ⟨U', G', inferInstance, S',
    ValidKCutReduction.step hred V₁ V₂ K hsep hbal hK_card hV₂_card,
    hU'_eq, hS'_card, hinv'⟩

/-- Sharp `k`-regular graph vertex-reduction theorem (Abstract & Section IV.B): for `k ≥ 1` and
`n = Fintype.card V ≥ k + 3`, any `k`-regular graph `G` reduces in `T = (n + k) / (k + 1)` valid
balanced `k`-cut steps to a graph on `U` with
`U.card = n - T = (k * n) / (k + 1) ≤ k * n / (k + 1)`. -/
theorem kRegular_exists_validKCutReduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hreg : G.IsRegularOfDegree k) (hn : k + 3 ≤ Fintype.card V) :
    ∃ (U : Finset V) (G' : SimpleGraph ↥U),
      ValidKCutReduction k (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)) G'
        ((Fintype.card V + k) / (k + 1)) ∧
      U.card = Fintype.card V - (Fintype.card V + k) / (k + 1) ∧
      U.card = (k * Fintype.card V) / (k + 1) ∧
      (U.card : ℝ) ≤ (k : ℝ) * (Fintype.card V : ℝ) / ((k : ℝ) + 1) := by
  let n := Fintype.card V
  let T := (n + k) / (k + 1)
  obtain ⟨hT_bound, hdiv_eq, hreal_le⟩ := div_succ_bound_arith hk hn rfl
  let G₀ : SimpleGraph ↥(Finset.univ : Finset V) :=
    G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)
  have hprefix : ∀ t : ℕ, t ≤ T →
      ∃ (U : Finset V) (G_t : SimpleGraph ↥U) (hdec : DecidableRel G_t.Adj) (S : Finset V),
        ValidKCutReduction k G₀ G_t t ∧
        U.card = n - t ∧ S.card ≤ t * (k + 1) ∧
        ∀ w : V, w ∉ S →
          ∃ hw : w ∈ U, G_t.degree ⟨w, hw⟩ = k ∧
            ∀ u : ↥U, G_t.Adj ⟨w, hw⟩ u ↔ G.Adj w u.1 := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨Finset.univ, G₀, inferInstance, ∅, ValidKCutReduction.refl G₀, ?_, ?_, ?_⟩
      · simp [n]
      · simp
      · intro w _
        exact ⟨Finset.mem_univ w, univ_comap_degree_eq G hreg w, fun u ↦ Iff.rfl⟩
    | succ t ih =>
      obtain ⟨U, G_t, hdec, S, hred, hU_card, hS_card, hinv⟩ := ih (Nat.le_of_succ_le ht)
      exact kRegular_succ_invariant G hT_bound (Nat.div_mul_le_self (n + k) (k + 1)) ht
        G_t hdec S hred hU_card hS_card rfl hinv
  obtain ⟨U, G', _, _, hred, hU_card, _, _⟩ := hprefix T le_rfl
  refine ⟨U, G', hred, hU_card, hU_card.trans hdiv_eq, ?_⟩
  rw [hU_card]
  exact hreal_le

private lemma threeRegular_succ_invariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {T n t : ℕ} (hT_bound : T + 3 + 1 ≤ n) (hT_mul : T * 4 ≤ n + 3)
    (ht : t + 1 ≤ T)
    (W₀ : WeightedSimpleGraph ↥(Finset.univ : Finset V))
    {U : Finset V} (W_t : WeightedSimpleGraph ↥U) (hdec : DecidableRel W_t.graph.Adj)
    (chat : ℝ) (S : Finset V)
    (hredG : ValidKCutReduction 3
      (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)) W_t.graph t)
    (hredW : ApproxMaxCutReduction W₀ W_t chat t)
    (hU_card : U.card = n - t) (hS_card : S.card ≤ t * 4) (hn_card : Fintype.card V = n)
    (hopt : maxWeightedCut W_t + chat = maxWeightedCut W₀)
    (hbit : ∀ z' : ↥U → Bool,
      IsMaxWeightedCutBitstring W_t z' ↔
        ∃ z : ↥(Finset.univ : Finset V) → Bool,
          IsMaxWeightedCutBitstring W₀ z ∧ (fun u : ↥U ↦ z ⟨u.1, Finset.mem_univ u.1⟩) = z')
    (hinv : ∀ w : V, w ∉ S →
      ∃ hw : w ∈ U, @SimpleGraph.degree ↥U W_t.graph ⟨w, hw⟩
        (@Subtype.fintype ↥U (Membership.mem (W_t.graph.neighborSet ⟨w, hw⟩))
          (fun a ↦ @SimpleGraph.neighborSet.memDecidable ↥U W_t.graph ⟨w, hw⟩ hdec a)
          (Finset.Subtype.fintype U)) = 3 ∧
        ∀ u : ↥U, W_t.graph.Adj ⟨w, hw⟩ u ↔ G.Adj w u.1) :
    ∃ (U' : Finset V) (W' : WeightedSimpleGraph ↥U') (hdec' : DecidableRel W'.graph.Adj)
      (chat' : ℝ) (S' : Finset V),
      ValidKCutReduction 3
        (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)) W'.graph (t + 1) ∧
      ApproxMaxCutReduction W₀ W' chat' (t + 1) ∧
      U'.card = n - (t + 1) ∧ S'.card ≤ (t + 1) * 4 ∧
      maxWeightedCut W' + chat' = maxWeightedCut W₀ ∧
      (∀ z' : ↥U' → Bool,
        IsMaxWeightedCutBitstring W' z' ↔
          ∃ z : ↥(Finset.univ : Finset V) → Bool,
            IsMaxWeightedCutBitstring W₀ z ∧ (fun u : ↥U' ↦ z ⟨u.1, Finset.mem_univ u.1⟩) = z') ∧
      ∀ w : V, w ∉ S' →
        ∃ hw : w ∈ U', @SimpleGraph.degree ↥U' W'.graph ⟨w, hw⟩
          (@Subtype.fintype ↥U' (Membership.mem (W'.graph.neighborSet ⟨w, hw⟩))
            (fun a ↦ @SimpleGraph.neighborSet.memDecidable ↥U' W'.graph ⟨w, hw⟩ hdec' a)
            (Finset.Subtype.fintype U')) = 3 ∧
          ∀ u : ↥U', W'.graph.Adj ⟨w, hw⟩ u ↔ G.Adj w u.1 := by
  have hS_lt : t * 4 < Fintype.card V := by
    have hmul_le : (t + 1) * 4 ≤ T * 4 := Nat.mul_le_mul_right _ ht
    omega
  have hU_ge : 5 ≤ U.card := by omega
  obtain ⟨v', V₁, V₂, K, _, _, _, hsep, hbal, hK_card, hV₂_card, hU'_card, hS'_card, hinv'⟩ :=
    @kRegular_step_from_invariant V _ _ G 3 t U W_t.graph hdec S hU_ge hS_card hS_lt hinv
  have hK_le3 : K.card ≤ 3 := by omega
  let e := subtypeMapValEquiv (V₁ ∪ K)
  let U' := (V₁ ∪ K).map ⟨Subtype.val, Subtype.val_injective⟩
  let W_rew := reweightedMaxCutGraph W_t V₁ V₂ K hK_le3
  let chatStep := reweightedMaxCutOffset W_t V₂ K hK_le3
  let W' := weightedGraphTransport W_rew e
  let S' := S ∪ insert v'.1 (K.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hspec := isMaxCutPatch_reweightedMaxCutWeights W_t V₂ K hK_le3
  have happrox : IsApproxMaxCutPatch (subproblemMaxCut W_t V₂ K)
      (reweightedMaxCutWeights W_t V₂ K hK_le3) chatStep (fun _ ↦ 0) :=
    ⟨hspec.1, hspec.2.1, fun _ ↦ le_rfl, fun s ↦ by simpa using hspec.2.2 s⟩
  have hW'_graph : W'.graph = (decompSimpleGraph W_t.graph V₁ K).comap e.symm := by
    simp [W', W_rew, weightedGraphTransport_graph]
  have hopt_step := maxWeightedCut_eq_reweightedMaxCutGraph_add_offset W_t hsep hK_le3
  have hopt' : maxWeightedCut W' + (chat + chatStep) = maxWeightedCut W₀ := by
    rw [maxWeightedCut_weightedGraphTransport]
    linarith
  have hbit' : ∀ z' : ↥U' → Bool,
      IsMaxWeightedCutBitstring W' z' ↔
        ∃ z : ↥(Finset.univ : Finset V) → Bool,
          IsMaxWeightedCutBitstring W₀ z ∧
          (fun u : ↥U' ↦ z ⟨u.1, Finset.mem_univ u.1⟩) = z' := by
    intro z'
    rw [isMaxWeightedCutBitstring_weightedGraphTransport_iff,
      isMaxWeightedCutBitstring_reweightedMaxCutGraph_iff W_t hsep hK_le3]
    constructor
    · rintro ⟨z₁, hz₁, hproj₁⟩
      obtain ⟨z₀, hz₀, hproj₀⟩ := (hbit z₁).mp hz₁
      refine ⟨z₀, hz₀, ?_⟩
      ext u
      have hu_eq : (z' ∘ e) (e.symm u) = z' u := by simp
      rw [← hu_eq, ← hproj₁, ← hproj₀]
      simp [e]
    · rintro ⟨z₀, hz₀, hproj₀⟩
      refine ⟨fun u : ↥U ↦ z₀ ⟨u.1, Finset.mem_univ u.1⟩, (hbit _).mpr ⟨z₀, hz₀, rfl⟩, ?_⟩
      ext x
      have hx_eq := congr_fun hproj₀ (e x)
      simpa [e] using hx_eq
  have hU'_eq : U'.card = n - (t + 1) := by
    have h1 : U'.card + 1 = U.card := hU'_card
    omega
  let G'_step := (decompSimpleGraph W_t.graph V₁ K).comap e.symm
  let W'_step : WeightedSimpleGraph ↥U' :=
    { graph := G'_step
      weights := W'.weights
      isSymm := W'.isSymm
      eq_zero_of_not_adj := fun u v hne hn ↦
        W'.eq_zero_of_not_adj hne
          (by simpa [W', W_rew, G'_step, weightedGraphTransport_graph] using hn) }
  have hW'_step_eq : W'_step = W' := by
    ext u v
    · exact (congrFun (congrFun (congrArg SimpleGraph.Adj hW'_graph.symm) u) v).to_iff
    · rfl
  have hredG' : ValidKCutReduction 3
      (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)) W'_step.graph (t + 1) :=
    ValidKCutReduction.step hredG V₁ V₂ K hsep hbal hK_card hV₂_card
  have hredW' : ApproxMaxCutReduction W₀ W'_step (chat + chatStep) (t + 1) :=
    hW'_step_eq ▸ ApproxMaxCutReduction.step hredW V₁ V₂ K hsep hbal _ chatStep _ happrox
  have hopt'_step : maxWeightedCut W'_step + (chat + chatStep) = maxWeightedCut W₀ :=
    hW'_step_eq ▸ hopt'
  have hbit'_step : ∀ z' : ↥U' → Bool,
      IsMaxWeightedCutBitstring W'_step z' ↔
        ∃ z : ↥(Finset.univ : Finset V) → Bool,
          IsMaxWeightedCutBitstring W₀ z ∧
          (fun u : ↥U' ↦ z ⟨u.1, Finset.mem_univ u.1⟩) = z' :=
    hW'_step_eq ▸ hbit'
  exact ⟨U', W'_step, inferInstance, chat + chatStep, S', hredG', hredW', hU'_eq, hS'_card,
    hopt'_step, hbit'_step, hinv'⟩

/-- Exact `3`-regular weighted MaxCut vertex-reduction theorem: combining `reweightedMaxCutGraph`
(`MaxCutReweighting`) with the `k = 3` cut-reduction scheme reduces any `3`-regular simple graph
`G` on `n ≥ 6` vertices in `(n + 3) / 4` balanced `3`-cut steps to a weighted graph `W'` on `U`
with `U.card = n - (n + 3) / 4 = 3 * n / 4 ≤ 3 * n / 4`, preserving `G.maxCutSize` up to `chat`
and giving an exact equivalence between optimal reduced bitstrings and projections of optimal
bitstrings of `G`. -/
theorem threeRegular_exists_exact_maxCut_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hn : 6 ≤ Fintype.card V) :
    ∃ (U : Finset V) (W' : WeightedSimpleGraph ↥U) (chat : ℝ),
      ValidKCutReduction 3 (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)) W'.graph
        ((Fintype.card V + 3) / 4) ∧
      ApproxMaxCutReduction
        (WeightedSimpleGraph.ofSimpleGraph
          (G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)))
        W' chat ((Fintype.card V + 3) / 4) ∧
      U.card = Fintype.card V - (Fintype.card V + 3) / 4 ∧
      U.card = (3 * Fintype.card V) / 4 ∧
      (U.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) / 4 ∧
      maxWeightedCut W' + chat = (G.maxCutSize : ℝ) ∧
      ∀ z' : ↥U → Bool,
        IsMaxWeightedCutBitstring W' z' ↔
          ∃ z : V → Bool, IsMaxWeightedCutBitstring (WeightedSimpleGraph.ofSimpleGraph G) z ∧
            (fun u : ↥U ↦ z u.1) = z' := by
  let n := Fintype.card V
  let T := (n + 3) / 4
  obtain ⟨hT_bound, hdiv_eq, hreal_le⟩ :=
    div_succ_bound_arith (n := n) (k := 3) (by omega) hn rfl
  let G₀ : SimpleGraph ↥(Finset.univ : Finset V) :=
    G.comap (Subtype.val : ↥(Finset.univ : Finset V) → V)
  let W₀ : WeightedSimpleGraph ↥(Finset.univ : Finset V) := WeightedSimpleGraph.ofSimpleGraph G₀
  have hprefix : ∀ t : ℕ, t ≤ T →
      ∃ (U : Finset V) (W_t : WeightedSimpleGraph ↥U) (hdec : DecidableRel W_t.graph.Adj)
        (chat : ℝ) (S : Finset V),
        ValidKCutReduction 3 G₀ W_t.graph t ∧
        ApproxMaxCutReduction W₀ W_t chat t ∧
        U.card = n - t ∧ S.card ≤ t * 4 ∧
        maxWeightedCut W_t + chat = maxWeightedCut W₀ ∧
        (∀ z' : ↥U → Bool,
          IsMaxWeightedCutBitstring W_t z' ↔
            ∃ z : ↥(Finset.univ : Finset V) → Bool,
              IsMaxWeightedCutBitstring W₀ z ∧ (fun u : ↥U ↦ z ⟨u.1, Finset.mem_univ u.1⟩) = z') ∧
        ∀ w : V, w ∉ S →
          ∃ hw : w ∈ U, W_t.graph.degree ⟨w, hw⟩ = 3 ∧
            ∀ u : ↥U, W_t.graph.Adj ⟨w, hw⟩ u ↔ G.Adj w u.1 := by
    intro t ht
    induction t with
    | zero =>
      let W₀_step : WeightedSimpleGraph ↥(Finset.univ : Finset V) :=
        { graph := G₀
          weights := W₀.weights
          isSymm := W₀.isSymm
          eq_zero_of_not_adj := W₀.eq_zero_of_not_adj }
      have hW₀_step_eq : W₀_step = W₀ := by
        ext u v <;> rfl
      refine ⟨Finset.univ, W₀_step, inferInstance, 0, ∅,
        ValidKCutReduction.refl G₀, hW₀_step_eq ▸ ApproxMaxCutReduction.refl W₀,
        by simp [n], by simp, by simp [hW₀_step_eq], ?_, ?_⟩
      · intro z'
        rw [hW₀_step_eq]
        constructor
        · intro hz'
          exact ⟨z', hz', rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact hz
      · intro w _
        exact ⟨Finset.mem_univ w, univ_comap_degree_eq G hreg w, fun u ↦ Iff.rfl⟩
    | succ t ih =>
      obtain ⟨U, W_t, hdec, chat, S, hredG, hredW, hU_card, hS_card, hopt, hbit, hinv⟩ :=
        ih (Nat.le_of_succ_le ht)
      exact threeRegular_succ_invariant G hT_bound (Nat.div_mul_le_self (n + 3) 4) ht W₀ W_t
        hdec chat S hredG hredW hU_card hS_card rfl hopt hbit hinv
  obtain ⟨U, W', _, chat, _, hredG, hredW, hU_card, _, hopt, hbit, _⟩ := hprefix T le_rfl
  let univEquiv : ↥(Finset.univ : Finset V) ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hW₀_eq : W₀ =
      weightedGraphTransport (WeightedSimpleGraph.ofSimpleGraph G) univEquiv.symm := by
    ext u v
    · rfl
    · simp only [W₀, G₀, weightedGraphTransport, WeightedSimpleGraph.ofSimpleGraph_weights,
        SimpleGraph.comap_adj, Matrix.submatrix_apply, univEquiv]
      rfl
  have hmaxW₀ : maxWeightedCut W₀ = (G.maxCutSize : ℝ) := by
    rw [hW₀_eq, maxWeightedCut_weightedGraphTransport, maxWeightedCut_ofSimpleGraph G]
  have hbit_V : ∀ z' : ↥U → Bool,
      IsMaxWeightedCutBitstring W' z' ↔
        ∃ z : V → Bool, IsMaxWeightedCutBitstring (WeightedSimpleGraph.ofSimpleGraph G) z ∧
          (fun u : ↥U ↦ z u.1) = z' := by
    intro z'
    rw [hbit z']
    constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      have hzV : IsMaxWeightedCutBitstring (WeightedSimpleGraph.ofSimpleGraph G)
          (z₀ ∘ univEquiv.symm) := by
        rwa [hW₀_eq, isMaxWeightedCutBitstring_weightedGraphTransport_iff] at hz₀
      exact ⟨z₀ ∘ univEquiv.symm, hzV, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz₀ : IsMaxWeightedCutBitstring W₀ (z ∘ univEquiv) := by
        rw [hW₀_eq, isMaxWeightedCutBitstring_weightedGraphTransport_iff]
        simpa [Function.comp_assoc] using hz
      exact ⟨z ∘ univEquiv, hz₀, rfl⟩
  refine ⟨U, W', chat, hredG, hredW, hU_card, hU_card.trans hdiv_eq, ?_, hopt.trans hmaxW₀, hbit_V⟩
  rw [hU_card]
  norm_num at hreal_le
  exact hreal_le

end IterativeReduction

end Papers.arxiv_2306_00494
