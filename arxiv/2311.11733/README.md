# Linearity Property of Unique Colourings in Random Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of `arXiv:2311.11733v1` in Formal Papers.

## Source & Attribution

- **Title**: Linearity Property of Unique Colourings in Random Graphs
- **Author(s)**: Ghurumuruhan Ganesan (IISER Bhopal, India)
- **Copyright**: Original paper copyright (c) 2023 Ghurumuruhan Ganesan
- **Source**: https://arxiv.org/abs/2311.11733 (`arXiv:2311.11733v1`, 2023-11-20)
- **License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer & Adaptation Notice**: The original paper is licensed under CC BY 4.0 and provided
  without warranties of any kind (see Section 5 of
  https://creativecommons.org/licenses/by/4.0/legalcode). This directory contains an AI-generated
  Lean 4 translation and formalization of the mathematical definitions, lemmas, and theorems of the
  source paper; modifications consist of formalizing the paper's statements and proofs in Lean 4
  against Mathlib. No endorsement by the original author is implied.

## Overview & Module Structure

This formalization covers Sections 1–3 of the paper without `sorry`, using only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers/arxiv_2311_11733.lean`: Root umbrella module re-exporting all submodules under
  `Papers.arxiv_2311_11733`.
- `Papers/arxiv_2311_11733/Defs.lean`:
  - Unique vertices and unique colour counts (`IsUniqueVertexIn`, `uniqueVertexSet`,
    `uniqueColorCount`), colour-permutation invariance, and unique `k`-colourability up to colour
    permutation (`IsUniquelyKColorable`).
  - Partial `η`-injective colourings (`IsEtaInjectiveColoring`) and partial injective chromatic
    number `χ_{i,η}(G)` (`etaInjectiveChromaticNumber`, Definition 1).
  - Closed neighbourhoods (`closedNeighborSet`), `r`-unique colourings (`IsRUniqueColoring`),
    `r`-unique chromatic number `χ_{U,r}(G)` (`rUniqueChromaticNumber`), conflict-free colourings
    (`IsConflictFreeColoring`), strong injective colourings (`strongInjectiveChromaticNumber`),
    comparison inequalities `χ_{U,1}(G) ≤ χ(G) ≤ χ_{si}(G)`, and counterexample witnesses on `K₃`
    and `P₃` showing neither implication reverses.
  - `T`-unique colourings (`IsTreeUniqueColoring`), `T`-unique chromatic number `χ_T(G)`
    (`treeUniqueChromaticNumber`, Definition 2), single-edge reduction `χ_{K₂}(G) = χ(G)`
    (`treeUniqueChromaticNumber_completeGraph_two`), colour-class bound
    `card_le_mul_treeUniqueChromaticNumber`, and the `l`-level `t`-branching rooted nearly-regular
    tree `T_{l,t}` (`rootedNearlyRegularTree`, Figure 1).
- `Papers/arxiv_2311_11733/RandomGraph.lean`:
  - Binomial random graph `G(V, p)` (`SimpleGraph.binomialRandom V p`) edge-indicator bridge
    (`edgeIndicator`, `edgeIndicator_prob_one_and_zero` for Eq. (2.1), `iIndepFun_edgeIndicator`,
    `measurePreserving_comap_binomialRandom`).
  - Multiplicative Chernoff bounds (`indep_unit_sum_lower_tail`, `indep_unit_sum_upper_tail`,
    `indep_unit_sum_ge_two_mul_le`, `bernoulli_sum_concentration` for Eq. (2.4)).
  - Degree concentration bounds (`degreeConcentrationEvent` / `prob_degreeConcentrationEvent_ge`
    for Eq. (2.6) and `upperDegreeEvent` / `prob_upperDegreeEvent_ge` for Eq. (3.8)).
  - Undirected asymmetric Lovász Local Lemma (`IsDependencyGraph`, `lovasz_local_lemma` for
    Lemma 2) and uniform random `q`-colourings (`uniformColoringMeasure`,
    `isDependencyGraph_uniformColoring_of_support`).
- `Papers/arxiv_2311_11733/PartitionColoring.lean`:
  - Deterministic vertex-block colouring (`partitionBlock`, `partitionColoring`,
    `uniqueColorCount_partitionColoring_ge`) and row-singleton Chernoff bound
    `prob_partitionColoring_rUnique_ge` (Eq. (2.5)).
- `Papers/arxiv_2311_11733/UniqueColoring.lean`:
  - Uniform `q`-colouring bad-neighbourhood counting bound `bad_uniqueColorCount_prob_le`
    (Eq. (2.7)) and deterministic-to-probabilistic bridge
    `exists_rUniqueColoring_of_degreeConcentration`.
  - General `r`-unique colouring bounds `rUniqueChromaticNumber_bounds` (Lemma 1, Eq. (2.3)) and
    partial `η`-injective linearity `etaInjectiveChromaticNumber_bounds` (Theorem 1, Eq. (2.2)),
    together with intended-domain non-vacuity witnesses.
- `Papers/arxiv_2311_11733/TreeSubgraph.lean`:
  - Edge-count concentration events (`edgeUpperEvent` / `prob_edgeUpperEvent_ge` for Eq. (3.3),
    `subsetEdgeLowerEvent` / `prob_subsetEdgeLowerEvent_ge` for Eq. (3.4)), deterministic
    degree-sandwich witness (`exists_degree_sandwich_of_edge_events`), minimum-degree extraction
    (`exists_induce_minDegree_ge_of_edges`), tree embedding (`isContained_of_isTree_of_minDegree_ge`),
    finite-`n` bound `prob_contains_tree_ge_of_np`, and Lemma 3 `tree_subgraph_prob_bound`
    (Eq. (3.2)).
- `Papers/arxiv_2311_11733/TreeColoring.lean`:
  - Bounded-degree connected `t`-subset bound (`card_connectedSubsetsContaining_le`), uniform
    `q`-colouring bad-tree-support bound `bad_tree_support_prob_le` (Eq. (3.9)), LLL upper bound
    `treeUniqueChromaticNumber_le_of_upperDegreeEvent`, subset tree-containment union bound
    `prob_subsetTreeContainmentEvent_compl_le` (Eq. (3.10) in the proof of Theorem 2), Theorem 2
    `treeUniqueChromaticNumber_bounds` (Eq. (3.1)), and non-vacuity witness
    `exists_treeUniqueChromaticNumber_bounds_witness`.

## Source Correspondence

| Source item | Section | Lean declaration(s) |
| --- | --- | --- |
| Definition 1 | Section 2 | `IsEtaInjectiveColoring`, `etaInjectiveChromaticNumber` |
| Theorem 1 / Eq. (2.2) | Section 2 | `etaInjectiveChromaticNumber_bounds` |
| Lemma 1 / Eq. (2.3) | Section 2 | `rUniqueChromaticNumber_bounds` |
| Definition 2 | Section 3 | `IsTreeUniqueColoring`, `treeUniqueChromaticNumber` |
| Theorem 2 / Eq. (3.1) | Section 3 | `treeUniqueChromaticNumber_bounds` |
| Lemma 2 | Section 3 | `IsDependencyGraph`, `lovasz_local_lemma` |
| Lemma 3 / Eq. (3.2) | Section 3 | `tree_subgraph_prob_bound` |

## Formalization Notes

- In Lemma 2 (`lovasz_local_lemma`), the index set of the product in the conclusion is `Fin t`
  (matching the `t` events `A_1, ..., A_t`), resolving the minor index typo `1 ≤ i ≤ n` in the
  source text.
- In Lemma 1 (`rUniqueChromaticNumber_bounds`), the vertex-partition Chernoff regime is formalized
  without assuming `1 / p` is an integer or `p = o(1)`.
- In Theorem 2 (`treeUniqueChromaticNumber_bounds`), the Lovász Local Lemma upper bound is proved
  for arbitrary finite trees on `t ≥ 2` vertices without restricting to even `t`.
