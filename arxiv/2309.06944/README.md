# Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of František Kardoš, Edita Máčajová, and Jean Paul Zerafa,
*Three-cuts are a charm: acyclicity in 3-connected cubic graphs* (`arXiv:2309.06944`,
*Combinatorica*, 2025, DOI `10.1007/s00493-024-00126-y`).

## Scope

Every original theorem, proposition, lemma, and corollary of the paper — including the complete
strong-induction proof of Theorem 1.3 (Claims 1–9), its equivalence with Theorem 1.2, all Klee-graph
and Klee-ladder structural results of Section 2, and Corollaries 3.1 and 3.2 — is formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
All declarations live inside `namespace Papers.arxiv_2309_06944` on canonical `SimpleGraph`,
`SimpleGraph.SimpleCycle`, `SimpleGraph.lineGraph`, `SimpleGraph.IsHamiltonian`,
`SimpleGraph.Subgraph.IsPerfectMatching`, and `SimpleGraph.petersenGraph` carriers.

Note on source version: the staged source (`Manuscript.tex`,
`SOURCE_LICENSE.txt`) corresponds to the published *Combinatorica* version (`2025-02-01`) of
`arXiv:2309.06944`. Section 1's historical introduction also states Mazzuoccolo's three conjectures
and quotes Theorem 1.1 (`quelling1`, 2023) as background motivation; those cited external results
are not used in any proof in this paper.

## Module Structure & Source Correspondence

| Module | Contents & Source Correspondence (`Manuscript.tex`) |
|:--- |:--- |
| `Basic.lean` | Cubic graphs (`IsCubic`), perfect matchings (`IsPerfectMatchingSet` and Mathlib `Subgraph.IsPerfectMatching` bridge), $1^+$-factors (`IsOnePlusFactor`), disjoint circuit collections, equivalence of Theorems 1.2 and 1.3 (`IsCubic.hasAcyclicQuellingAt_iff_hasCircuitHittingAt`), cyclic edge-cuts and cyclic edge-connectivity (Section 1.1), and Proposition 2.2 (`IsCubic.exists_perfectMatchingSet_hitting_of_isHamiltonian`). |
| `BaseCases.lean` | Section 3 base cases: $K_{3,3}$ (`hasCircuitHitting_completeBipartiteGraph_fin3`), 6-vertex triangle-free cubic characterization, and the Petersen graph (`hasCircuitHitting_petersenGraph`). |
| `Klee.lean` | Section 2: vertex-to-triangle expansion (`expandVertex`, `IsTriangleExpansion`), Klee-graphs (Definition 2.1, `IsKleeGraph`), cubicity, cyclic 3-edge-connectivity, Hamiltonicity, unique 3-edge-coloring (Lemma 2.1, `IsKleeGraph.unique_isThreeEdgePartition`), Proposition 2.1 (`IsKleeGraph.exists_two_perfectMatchingSets_acyclic`), Corollary 2.1 (`IsKleeGraph.exists_perfectMatchingSet_hitting`), and Lemma 2.2 (`IsKleeGraph.two_le_card_triangles_and_disjoint`). |
| `KleeLadders.lean` | Section 2.1: Klee ladders $KL_{2k+2}$ (`kleeLadderGraph`, `IsKleeLadder`), unique perfect matching through the end edge and failure of `HasCircuitHitting` (`IsKleeLadder.not_hasCircuitHitting`), uniqueness of $KL_6$ and $KL_8$, 6-vertex classification ($KL_6$ or $K_{3,3}$), and Lemma 2.3 (`IsKleeGraph.existsUnique_fourCycle_edge_of_two_triangles`, `IsKleeGraph.isKleeLadder_of_adj_two_triangles`). |
| `LaddersBasic.lean`, `Ladders.lean` | Section 3, Claim 1: grids $P_2 \square P_k$, ladders $L_{2k}$, Möbius ladders $ML_{2k}$, and quasi-ladders $QL_{2k}$; explicit Hamiltonian-cycle perfect matching $M_e$ and second perfect matching $M'_e$ yielding `Is{Ladder,MobiusLadder,QuasiLadder}.hasCircuitHitting`; recognition theorem `isLadder_or_isMobiusLadder_or_isQuasiLadder_of_grid_plus_fourCycle`. |
| `ThreeCutOps.lean`, `ThreeCut.lean` | Section 3, Claim 2: cyclic 3-edge-cut contraction (`contractThreeCut`), endpoint distinctness, cubicity, cyclic 3-edge-connectivity preservation, triangle-free non-Klee criterion, and circuit-hitting lifting for Case A (`IsCubic.hasCircuitHitting_of_threeCut_of_sides`) and Case B (`IsCubic.hasCircuitHitting_of_triangle_contraction`). |
| `FourCutOps.lean`, `FourCutNotKlee.lean`, `FourCutGeneral.lean`, `FourCut4Cycle.lean` | Section 3, Claim 3: cyclic 4-edge-cut reduction (`fourCutGlue`), cyclic 3-edge-connectivity preservation (proving the EKK lemma from first principles), non-Klee criteria for 4-cycle and $C_4$-free cuts, and circuit-hitting lifting for 4-cycle cuts (`IsCubic.hasCircuitHitting_of_fourCycle`) and general $C_4$-free cyclic 4-edge-cuts (`IsCubic.hasCircuitHitting_of_cyclicFourCut_of_no_fourCycle`). |
| `EdgeReduction.lean`, `EdgeReduceOps.lean` | Section 3, Claims 4–6: girth $\ge 5$ and order $\ge 10$ in cyclically 5-edge-connected cubic graphs, line-graph distance-2 characterization (`lineGraph_edist_eq_two_iff`), $(\alpha\beta:\gamma\delta)_{uv}$-reduction (`edgeReduce`), cyclic 3-edge-connectivity preservation, perfect-matching extension (`edgeReduce_extend_pm`), Claim 4 (`claim4_hit_of_not_isKlee_same`, `claim4_hit_of_not_isKlee_cross`), Claim 5 (`claim5_vert_traversed_and_edges`), and Claim 6 (`claim6_no_fiveCycle_through_e`). |
| `Claim7Smooth.lean` | Section 3, Claim 7: deleting an edge of a 5-cycle and smoothing its endpoints, triangle-freeness and non-Klee property, perfect-matching extension, and exclusion of 5-cycles at distance 2 from $e$ (`claim7_no_fiveCycle_at_dist_two`, `claim7_no_fiveCycle_through_two_dist_two_edges`). |
| `KleeAlternative.lean` | Section 3, Claim 4 (Klee-alternative): if $G$ is cyclically 5-edge-connected and not isomorphic to the Petersen graph, then at least one of the two reductions at any edge $uv$ is not a Klee-graph (`edgeReduce_alt_not_isKleeGraph`). |
| `DoubleReduction.lean` | Section 3, Claims 8–9 & final contradiction: double edge-reduction (`doubleEdgeReduce`), non-Klee proof (`doubleEdgeReduce_not_isKleeGraph`, Claim 8), cyclic 3-edge-connectivity when $\alpha x \notin E(G)$ (`doubleEdgeReduce_isCyclicallyEdgeConnected_three_of_not_adj`, Claim 9), and the symmetric contradiction (`doubleEdgeReduce_final_contradiction`). |
| `Main.lean` | Strong induction assembling Theorem 1.3 (`theorem_acyclic2`), Theorem 1.2 (`theorem_acyclic`, `theorem_acyclic_subgraph`), Corollary 3.1 (`cor_3ec_collection`), Corollary 3.2 (`cor_3ec_two_perfectMatchings_acyclic`), and intended-domain non-vacuity witnesses (`completeBipartiteGraph_fin3_satisfies_main_hypotheses`, `petersenGraph_satisfies_main_hypotheses`). |

## Source & Attribution

- **Title**: *Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs*
- **Author(s)**: František Kardoš, Edita Máčajová, Jean Paul Zerafa
- **Copyright**: Copyright © 2025 František Kardoš, Edita Máčajová, Jean Paul Zerafa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06944 (`arXiv:2309.06944v2`); DOI: https://doi.org/10.1007/s00493-024-00126-y; Combinatorica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
