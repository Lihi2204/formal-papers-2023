# Clique Supersaturation (`arXiv:2312.08265`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, *Clique Supersaturation* (`arXiv:2312.08265`, *SIAM Journal on Discrete Mathematics*, 2025, DOI `https://doi.org/10.1137/24m1642172`).

## Scope

- Every compiled definition, lemma, proposition, and theorem in `Temp_Clique_Supersaturation.tex` (Sections 1–4, excluding commented-out draft passages) is formalized in `Papers/arxiv_2312_08265/` inside `namespace Papers.arxiv_2312_08265`, together with the supporting hypergraph minimum-degree core lemma in `PaperLib/Combinatorics/Hypergraph/MinDegreeCore.lean`.
- All theorems and lemmas are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Open conjectures stated in the paper are formalized as explicit `Prop` predicates in `Papers/arxiv_2312_08265/Defs.lean`, and the conditional upper bound of Theorem 1.5 takes the existence of dense $\mathcal{P}_{\le 4}^t$-free bipartite graphs as an explicit hypothesis.

## Section-to-Module Mapping

| Paper Section / Result | Source Label | Lean Module & Declarations |
|:--- |:--- |:--- |
| §1 Definitions & Open Conjectures | `\label{conj:ErdosSimonovits}`, `\label{conj:K3t}` | `Papers/arxiv_2312_08265/Defs.lean`: `cliqueCount`, `IsTwoBalanced`, `betaParam`, `ErdosSimonovitsSupersatConjecture`, `C4CliqueSupersatConjecture`, `KstCliqueSupersatConjecture`, `K3tCliqueSupersatConjecture` |
| §1 Generalized Turán Threshold | `\eqref{eq:triv}` | `Papers/arxiv_2312_08265/Preliminaries.lean`: `copyCount_pos_of_generalizedExtremalNumber_lt` |
| §1 Erdős–Simonovits $K_{s,t}$ Supersaturation | `\label{prop:ESKst}` | `Papers/arxiv_2312_08265/Preliminaries.lean`: `erdos_simonovits_kst_supersat` |
| §1 Small-Graph Kruskal–Katona Bound | `\label{lem:Kruskal}` | `Papers/arxiv_2312_08265/Preliminaries.lean`: `kruskal_katona_small_graph_supersat`, `kruskal_katona_small_graph_upper` |
| §1 Random Cliques & Generalized Turán | `\label{thm:randomCliques}`, `\label{thm:TuranBound}` | `Papers/arxiv_2312_08265/RandomCliques.lean`: `generalizedExtremalNumber_twoBalanced_lower`, `exists_graph_twoBalanced_clique_supersat` |
| §1 Trees Clique Supersaturation | `\label{prop:trees}` | `Papers/arxiv_2312_08265/Supersaturation.lean`: `tree_clique_supersaturation_lower`, `tree_clique_supersaturation_upper` |
| §1 & §2 $K_{2,t}$ Lower Bound | `\label{thm:graphK2t}`, `\eqref{eq:expandTriangles}` | `Papers/arxiv_2312_08265/K2tSupersaturation.lean`: `k2t_copyCount_of_sparse_edges`, `k2t_clique_supersaturation_lower` |
| §2 Common Neighbors & Hypergraph Core | `\label{lem:commonNeighbors}`, `\label{lem:minDegree}` | `Papers/arxiv_2312_08265/Supersaturation.lean` (`common_neighbors_lower_bound`), `PaperLib/Combinatorics/Hypergraph/MinDegreeCore.lean` (`Hypergraph.exists_isSubhypergraph_minDegree_ge`) |
| §3.1 Random Clique Union Model $G_{u,m,n}$ | `\eqref{union}`, `\label{lem:Krcount}` | `Papers/arxiv_2312_08265/RandomCliqueModel.lean`: `randomCliqueGraph`, `randomCliqueGraph_cliqueCount_lower` |
| §3.1 Expected Copy Count in $G_{u,m,n}$ | `\label{lem:Z}`, `\label{lem:exp}` | `Papers/arxiv_2312_08265/RandomCliqueExpectation.lean`: `copyCount_le_coveringPairsCard`, `expected_coveringPairsCard_bound`, `expected_copyCount_randomCliqueGraph_bound` |
| §3.2 Clique Graph $K(B)$ & Extremal Bound | `\label{lem:K2lcount}`, `\label{lem:P4pExt}` | `Papers/arxiv_2312_08265/BipartiteCliques.lean`: `cliqueGraph`, `AvoidsP4Power`, `bipartiteP4ExtremalNumber`, `cliqueGraph_k2t_copyCount_le`, `bipartiteP4ExtremalNumber_lt` |
| §3.2 Bipartite Reduction & $K_{2,t}$ Upper Bounds | `\label{lem:BipToSatgraph}`, `\label{thm:graphK2t}` | `Papers/arxiv_2312_08265/K2tConstructions.lean`: `exists_graph_from_dense_bipartite_p4_free`, `k2t_clique_supersaturation_upper_unconditional`, `k2t_clique_supersaturation_upper_conditional`, `k2t_clique_supersaturation` |
| §4 Clique-Union Obstruction for $K_{s,t}$ | `\label{lem:KstFail}` | `Papers/arxiv_2312_08265/Obstructions.lean`: `union_of_cliques_kst_obstruction`, `disjoint_cliques_satisfy_obstruction_hypotheses` |

## Source & Attribution

- **Title**: *Clique Supersaturation*
- **Author(s)**: Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, Sam Spiro
- **Copyright**: Copyright © 2025 Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, Sam Spiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.08265 (`arXiv:2312.08265v1`); DOI: https://doi.org/10.1137/24m1642172; SIAM Journal on Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
