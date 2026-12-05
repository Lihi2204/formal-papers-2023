# Graph Threading (`arXiv:2309.10122`)

Complete Lean 4 (`v4.36.0`) formalization of *Graph Threading* by Erik D. Demaine, Yael Kirkpatrick, and Rebecca Lin, proved unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2309_10122`.

## Source & Attribution

- **Title**: *Graph Threading*
- **Author(s)**: Erik D. Demaine, Yael Kirkpatrick, Rebecca Lin
- **Copyright**: Copyright © 2023 Erik D. Demaine, Yael Kirkpatrick, Rebecca Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.10122 (`arXiv:2309.10122`); DOI: https://doi.org/10.4230/LIPIcs.ITCS.2024.38
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2309_10122` and are re-exported by `Papers/arxiv_2309_10122.lean`.

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `GraphThreading`, junction multigraphs (reusing `PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic`), Definition 2.1 (`IsLocalThreading`), optimality, perfection, `(C*4)`, London vertices, double threadings, and the forward half of Theorem 2.2. |
| `JunctionGraph.lean` | Spanning-tree degree-sequence realization (Lemma 2.3), Algorithm 1, and connected junction-multigraph construction (Lemma 2.4). |
| `LocalToGlobal.lean` | Eulerian closed-walk lifting and local-to-global equivalence (Theorem 2.2), for both unweighted and weighted optimal threading. |
| `Bounds.lean` | Double threading (`2m`), existence of optimal threadings, Lemma 3.1 (`2m - n`), 4-way perfect-threading characterization (Lemma 3.3), bridges and London-vertex lower bound, and Lemma 3.4 (`2m - \|C\|`, `< 2m`). |
| `MaxVisits.lean` | Maximum edge-visit bound `max x_e ≤ Δ - 1` for optimal unweighted and weighted threadings (Lemma 3.5 and Section 4.2 weighted extension). |
| `PerfectMatching.lean` | Lemma 4.1 (`(C1)+(C*4)`), auxiliary graph `H`, Claims 4.3–4.4, Theorem 4.2 (Perfect Threading ↔ Perfect Matching), size bounds, and Chiba–Nishizeki arboricity bound. |
| `OptimalMatching.lean` | Auxiliary weighted graph `\hat{H}` / `\tilde{H}`, Claims 4.6–4.7, Theorems 4.5 & 4.8 (Optimal Threading ↔ Minimum-Weight Perfect Matching), optimality corollaries, and size bounds. |
| `CubicGraphs.lean` | Section 5.1 cubic-graph reductions (double-threading optimality, Perfect Threading ↔ Perfect Matching), Errera's theorem (1922) via Tutte's theorem, and Petersen's theorem (1891). |
| `DoubleThreading.lean` | Section 5.2 equivalence between Double Threading, `{0, 2}`-degree cycle edge sets, and vertex-disjoint simple cycles, plus Algorithm 2 (`G'`) correctness and cubic-graph optimality. |
| `DoubleThreadingSize.lean` | Exact counts `\|V(G')\| = 4m` and `\|E(G')\| = m + n + ∑ d(v)^2`, self-contained proof of de Caen's inequality, and `\|E(G')\| ≤ 2nm`. |
| `Witnesses.lean` | Non-degenerate concrete witnesses and sharpness examples (`K₄`, `C₄`, 10-vertex London-vertex graph, 6-vertex dumbbell graph). |

## Paper-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2309.10122`).

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2309_10122` |
| :--- | :--- |
| Section 2 (`L213–227`): Graph threading & junction graph | `GraphThreading`, `junctionGraph`, `walkEdgeCount`, `walkWeightedLength`, `IsOptimalThreading`, `IsWeightedOptimalThreading` |
| Definition 2.1 (`L229`): Local Threading `(C1)–(C4)` | `IsLocalThreading`, `localLength`, `weightedLocalLength`, `IsOptimalLocalThreading`, `IsWeightedOptimalLocalThreading` |
| Theorem 2.2 (`L251, L367`): Local-to-Global Equivalence | `GraphThreading.isLocalThreading`, `exists_graphThreading_of_isLocalThreading`, `exists_graphThreading_iff_isLocalThreading`, `isOptimalThreading_iff_isOptimalLocalThreading`, `isWeightedOptimalThreading_iff_isWeightedOptimalLocalThreading` |
| Lemma 2.3 (`L264`, `lemma:spanning-tree`): Tree degree realization | `exists_tree_of_degree_seq` |
| Lemma 2.4 & Algorithm 1 (`L286, L324`): Connected junction multigraph | `exists_redundant_edges_and_tree_degrees`, `exists_junctionGraph_pairList`, `exists_junctionGraph` |
| Section 3.1 (`L377`): Double threading upper bound `2m` | `isLocalThreading_const_two`, `isDoubleLocalThreading_const_two`, `localLength_const_two`, `exists_isOptimalLocalThreading`, `exists_isWeightedOptimalLocalThreading` |
| Lemma 3.1 (`L383`, `lm:perfectlowerbound`): Length `≥ 2m - n` | `localLength_ge_two_mul_edges_sub_verts`, `graphThreading_length_ge_two_mul_edges_sub_verts` |
| Definition 3.2 (`L397`, `def:perfect-threading`): Perfect threading | `IsPerfectThreading`, `IsPerfectLocalThreading`, `SatisfiesC4Star` |
| Lemma 3.3 (`L401`, `lm:perfect`): 4-way perfect characterization | `isPerfectLocalThreading_iff_satisfiesC4Star`, `isPerfectThreading_tfae` |
| Section 3.1 (`L413–419`): Bridges & London vertices | `IsLondonVertex`, `even_of_isBridge_of_isLocalThreading`, `two_le_of_isBridge_of_isLocalThreading`, `localLength_ge_london_bound`, `not_isPerfectLocalThreading_of_exists_londonVertex` |
| Lemma 3.4 (`L422`, `lemma:cycle-bound`): Cycle bound `2m - \|C\|` & `< 2m` | `exists_doubleLocalThreading_of_vertexDisjointCycles`, `optimal_localLength_le_of_vertexDisjointCycles`, `optimal_localLength_lt_two_mul_edges` |
| Lemma 3.5 (`L437`, `lm:dmax`) & Weighted extension (`L723`): `max x_e ≤ Δ - 1` | `exists_strictly_smaller_of_ge_maxDegree`, `optimal_max_visits_le`, `weighted_optimal_max_visits_le`, `optimalThreading_max_visits_le`, `weightedOptimalThreading_max_visits_le` |
| Lemma 4.1 (`L503`, `lm:perfect-c1-c4*`): `(C1)+(C*4)` perfection | `isPerfectLocalThreading_iff_c1_c4Star` |
| Section 4.1 (`L515–529`): Auxiliary graph `H` | `PerfVert`, `perfectGraph`, `phi` |
| Claim 4.3 (`L540`, `clm:perfectthread`) & Claim 4.4 (`L550`, `clm:perfectthreadreverse`) | `isPerfectLocalThreading_phi`, `exists_perfectMatching_phi_eq` |
| Theorem 4.2 (`L530`, `thm:perfectgtoh`): Perfect Threading ↔ Perfect Matching | `exists_isPerfectLocalThreading_iff_exists_perfectMatching`, `exists_isPerfectThreading_iff_exists_perfectMatching` |
| Section 4.1 (`L576–592`): Size of `H` & Chiba–Nishizeki bound | `card_perfVert_eq`, `card_perfVert_le`, `card_edgeFinset_perfectGraph_le`, `sum_min_degree_le_of_forest_cover` |
| Section 4.2 (`L604–620, L725–727`): Auxiliary graph `\hat{H}` / `\tilde{H}` | `OptVert`, `optGraph`, `optWeight`, `matchingWeight`, `psi` |
| Claim 4.6 (`L623`, `lm:matching-to-threading`) & Claim 4.7 (`L680`) | `weighted_matching_to_threading`, `matching_to_threading`, `exists_perfectMatching_psi_eq` |
| Theorem 4.5 (`L613`, `thm:optimalgtoh`) & Theorem 4.8 (`L730`, `thm:weightoptimalgtoh`) | `exists_localThreading_iff_exists_perfectMatching`, `exists_graphThreading_iff_exists_perfectMatching`, `exists_weighted_localThreading_iff_exists_perfectMatching`, `exists_weighted_graphThreading_iff_exists_perfectMatching`, `exists_optGraph_perfectMatching`, `isOptimalLocalThreading_psi_of_minWeight`, `isWeightedOptimalLocalThreading_psi_of_minWeight` |
| Section 4.2 (`L710`): Size of `\hat{H}` / `\tilde{H}` | `card_optVert_eq`, `card_optVert_le`, `card_edgeFinset_optGraph_le` |
| Section 5.1 (`L742–745`): Cubic graphs, Errera's & Petersen's theorems | `cubic_optimal_max_visits_le_two`, `cubic_isOptimalDoubleLocalThreading_iff`, `cubic_perfectLocalThreading_unique_double`, `cubic_hasPerfectLocalThreading_iff_hasPerfectMatching`, `cubic_hasPerfectThreading_iff_hasPerfectMatching`, `exists_isPerfectMatching_of_cubic_bridges_on_path`, `exists_perfectThreading_of_cubic_bridges_on_path`, `exists_isPerfectMatching_of_bridgeless_cubic`, `exists_perfectThreading_of_bridgeless_cubic` |
| Section 5.2 (`L746–775`): Double threading & Algorithm 2 (`G'`) | `IsCycleEdgeSet`, `exists_vertexDisjointCycles_of_isCycleEdgeSet`, `exists_isDoubleLocalThreading_iff_exists_vertexDisjointCycles`, `DoubleVert`, `doubleGraph`, `doubleWeight`, `doubleMatchingWeight`, `doubleMatchingEdges`, `doubleLocalOfMatching`, `exists_doubleMatching_iff_exists_vertexDisjointCycles`, `exists_doubleMatching_iff_exists_doubleLocalThreading`, `isOptimalDoubleLocalThreading_of_maxWeight_doubleMatching`, `cubic_isOptimalLocalThreading_of_maxWeight_doubleMatching` |
| Section 5.2 (`L776–779`): Size of `G'` & de Caen's inequality | `card_doubleVert_eq`, `card_edgeFinset_doubleGraph_eq`, `sum_sq_degree_le_deCaen`, `card_edgeFinset_doubleGraph_le_deCaen`, `card_edgeFinset_doubleGraph_le_two_mul_verts_mul_edges` |
| Intended-domain witnesses & sharpness (`Fig. 4(b)`, Lemma 3.1, Lemma 3.5) | `k4_joint_witness`, `c4_perfect_witness`, `london_sharpness_witness`, `dumbbell_max_visits_tight` |

## Upstream Reuse

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Subgraph.IsPerfectMatching`, `SimpleGraph.tutte` (Tutte's matching theorem), `SimpleGraph.IsBridge`, `SimpleGraph.Connected`, `SimpleGraph.IsAcyclic`, and finite combinatorics / `Sym2` libraries.
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic` (`Combinatorics.Multigraph`, `IsLoopless`, `IsSimpleMultigraph`, `vertexDegree`, `handshaking_sum_degree`, `toSimpleGraph`) for junction multigraphs in `Defs.lean` and `JunctionGraph.lean`.
