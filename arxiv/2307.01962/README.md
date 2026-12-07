# Oriented Spanning Trees and Stationary Distribution of Digraphs (`arXiv:2307.01962`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, observation, theorem, corollary, example, and
concluding-remark identity in *Oriented spanning trees and stationary distribution of digraphs* by
Jiang Zhou and Changjiang Bu (`arXiv:2307.01962`). All declarations live in
`namespace Papers.arxiv_2307_01962` and depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms or conditional conjecture
hypotheses.

## Source & Attribution

- **Title**: *Oriented spanning trees and stationary distribution of digraphs*
- **Author(s)**: Jiang Zhou, Changjiang Bu
- **Copyright**: Copyright © 2023 Jiang Zhou, Changjiang Bu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.01962 (`arXiv:2307.01962v1`); DOI: https://doi.org/10.1016/j.aam.2023.102576; *Advances in Applied Mathematics* 150 (2023) 102576
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

Every compiled mathematical claim in
`Oriented_spanning_trees_and_stationary_distribution_of_digraphs.tex`
is formalized under standard Lean axioms on shared `Mathlib`, `TauCeti`, and `PaperLib`
directed-graph, Matrix-Tree, undirected spanning-tree, and finite Markov-chain carriers:

| Module | Main Formalized Content |
|:--- |:--- |
| `Papers/arxiv_2307_01962/Defs.lean` | Directed arcs (`DigraphArc`), `toDirectedMultigraph`, `spanningTreeCount`, `weightedTreeEnumerator`, `vertexInducedWeight`, `weightedOutDeg`, `digraphLaplacian`, `transitionMatrix`, `lineDigraph`, `iteratedLineDigraph`, `Biclique`, `IsBicliquePartition`, `bicliqueDigraph`, `omegaWeights`, `thetaWeights`, `digraphBlowUp`, `bicliqueBlowUp`, and `lineBicliquePartition`. |
| `Papers/arxiv_2307_01962/MatrixPrelims.lean` | Lemma 2.1 (`det_submatrix_digraphLaplacian_eraseOrderEmb`, `det_submatrix_digraphLaplacian_fin`, `det_submatrix_digraphLaplacian_same`, `adjugate_digraphLaplacian`), Lemma 2.3 (`stationaryVec_transitionMatrix_eq_cofactor_div`, `stationaryVec_transitionMatrix_eq_eraseOrderEmb_div`), Lemma 2.5 (`det_fromBlocks_submatrix_inr_div`, `det_fromBlocks_submatrix_inl_div`, `det_fromBlocks_submatrix_fin`), balanced root invariance (`spanningTreeCount_eq_of_isBalanced`), and Section 5's general Schur-complement spanning-tree identity (`sec5_general_spanningTree_identity`, `sec5_general_spanningTree_identity_schurGraph`). |
| `Papers/arxiv_2307_01962/EulerianCircuits.lean` | Eulerian digraphs (`IsEulerianDigraph`), closed Eulerian trails modulo cyclic rotation (`EulerianCircuit`, `eulerianCircuitCount`), and Lemma 2.2 / BEST theorem (`lemma2_2_best_theorem`, `lemma2_2_best_theorem_of_nontrivial`, `eulerianCircuitCount_eq_spanningTreeCount_mul_prod_factorial`). |
| `Papers/arxiv_2307_01962/KemenyConstant.lean` | Digraph Markov chains, `stationaryDist`, `meanFirstPassageTime`, `kemenyConstant`, rectangular characteristic-polynomial identity (`X_pow_mul_charpoly_mul_comm`), and Lemma 2.4 (`lemma2_4_kemenyConstant_eigenvalues`, `kemenyConstant_eq_sum_eigenvalue_inv_multiset`). |
| `Papers/arxiv_2307_01962/SpanningTreeReduction.lean` | Observation 1.4 (`isBicliquePartition_lineBicliquePartition`, `lineBicliqueDigraphIso`), Theorem 3.1 (`thm3_1_part1_field`, `thm3_1_part2_field`, `thm3_1_part1_indeterminates`, `thm3_1_part2_indeterminates` via bipartite Schur complements on `bipartiteBicliqueDigraph`), Theorem 3.3 (`thm3_3_part1`, `thm3_3_part2`), Theorem 1.3 (`levine_lineDigraph_weightedTreeEnumerator`), Section 3 summed Levine corollary (`levine_sum_lineDigraph_weightedTreeEnumerator`), and Theorem 1.1 (`knuth_lineDigraph_spanningTreeCount`, `knuth_lineDigraph_spanningTreeCount_balanced`). |
| `Papers/arxiv_2307_01962/EulerianReduction.lean` | Theorem 1.2 (`knuth_regular_lineDigraph_spanningTreeCount`, `knuth_regular_lineDigraph_eulerianCircuitCount_tree`, `knuth_regular_lineDigraph_eulerianCircuitCount`), Corollary 3.4 (`cor3_4_eulerian_spanningTreeCount`, `cor3_4_eulerian_eulerianCircuitCount`), and Section 5's undirected spanning-tree reduction (`card_spanningTree_eq_spanningTreeCount_toDigraph`, `sec5_undirected_spanningTree_biclique_reduction`). |
| `Papers/arxiv_2307_01962/StationaryKemeny.lean` | Theorem 4.1 (`thm4_1_stationaryDist_reduction`, `thm4_1_kemenyConstant_reduction`, plus Equations (4.1)–(4.2)), Section 4 `k`-blow-up example (`thetaWeights_bicliqueBlowUp`, `spanningTreeCount_digraphBlowUp`, `stationaryDist_digraphBlowUp`, `kemenyConstant_digraphBlowUp`), Corollary 4.2 (`stationaryDist_lineDigraph`, `kemenyConstant_lineDigraph`), iterated line-digraph corollary (`kemenyConstant_iteratedLineDigraph`), and concrete multi-vertex non-vacuity witnesses (`nonVacuity_bidirectedK22_summary`, `nonVacuity_asymmetricDigraph4`). |

## Formalization Conventions

- **Positive outdegrees on single-vertex Markov chains**: On a strongly connected digraph with at
  least two vertices (`[Nontrivial V]`), every vertex automatically has positive outdegree and
  indegree (`outDegree_pos_of_isStronglyConnected`, `inDegree_pos_of_isStronglyConnected`). For
  general `[Nonempty V]` statements covering `|V| = 1`, `∀ u, 0 < D.outDegree u` is stated
  explicitly so `transitionMatrix D w` is row-stochastic, alongside `[Nontrivial V]` corollaries
  requiring strong connectivity alone.
- **Minor source typographical conventions**: In Theorem 1.3 and its summed Section 3 corollary,
  the line-digraph vertex weights are `{w_e(G)}_{e ∈ E(G)}`; in the Section 4 `k`-blow-up
  example, the right-hand side factor for `u ∈ V_i` is `κ_i(G)` (matching `π_i(G)` in the display
  below it); and in Section 5's undirected reduction, unit vertex weights yield `Θ(ε) = Ω_1(ε)`.
