# Characterization of Random Walks on Space of Unordered Trees Using Efficient Metric Simulation (`arXiv:2308.10861`)

Lean 4 (`v4.36.0`) formalization of the mathematical theory, algorithms, and asymptotic analysis from *Characterization of random walks on space of unordered trees using efficient metric simulation* by Farah Ben Naoum, Christophe Godin, and Romain Azaïs (`arXiv:2308.10861`).

## Source & Attribution

- **Title**: *Characterization of random walks on space of unordered trees using efficient metric simulation*
- **Author(s)**: Farah Ben Naoum, Christophe Godin, Romain Azaïs
- **Copyright**: Copyright © 2023 Farah Ben Naoum, Christophe Godin, Romain Azaïs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.10861 (`arXiv:2308.10861`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, combinatorial characterizations, recursive and minimum-cost-flow reductions, incremental edit-distance update rules (**Algorithm 1**), complexity bounds (**Proposition 1**), Markov-chain lumping, and theoretical escape-rate asymptotics in `arXiv:2308.10861` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2308_10861`.

The numerical experiments in Section 4.1 (`ss:comptimes`, Python `treex` wall-clock benchmarks) and the empirical regression fits in Section 4.2 (`main.tex:650-693`, including the fitted empirical formula `eq:est:sharp:rate` with $\beta = 17.83953$) are simulation measurements rather than proved mathematical theorems and are not formalized.

### Upstream Libraries Reused

- **`Mathlib`**: metric spaces, Stirling's formula (`Stirling.tendsto_stirlingSeq_sqrt_pi`), central binomial coefficients (`Nat.centralBinom`), asymptotic equivalence (`Asymptotics.IsEquivalent`), and `PMF`.
- **`PaperLib`**: canonical rooted trees and automorphisms (`PaperLib.Combinatorics.SimpleGraph.RootedTree`, `PaperLib.Combinatorics.SimpleGraph.RootedTreeAut`), bridged to `UnorderedTree` via `UnorderedTree.equivFinRootedTreeQuot`.
- **`Cslib` / `CslibFrontier`**: minimum-cost flow networks, negative-cycle optimality, and Bellman–Ford cycle cancellation (`CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow`), discrete Markov chains (`CslibFrontier.Probability.MarkovChain.Basic`), and uniform/real-valued `PMF` utilities (`Cslib.Probability.PMF`, `CslibFrontier.Probability.PMF`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2308_10861.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2308_10861/Trees.lean` | Rooted trees (`OTree`), tree isomorphism quotient (`UnorderedTree`), characteristics (`size`, `leafCount`, `height`, `outdegree`, `strahler`), positions, subtrees, and ancestors |
| `Papers/arxiv_2308_10861/TreeGraphBridge.lean` | Graph-theoretic bridge to `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`UnorderedTree.equivFinRootedTreeQuot`) |
| `Papers/arxiv_2308_10861/EditOps.lean` | Constrained edit operations (`EditOp`), operation cardinalities, `cutedDist`, `MetricSpace UnorderedTree`, local finiteness of `neighbors`, and size-distance bounds (`eq:size:dist`, `eq:rel:size:dist`) |
| `Papers/arxiv_2308_10861/ForestMapping.lean` | Constrained forest mappings (`ForestMapping`) and optimal forest mapping cost (`minForestMappingCost`) |
| `Papers/arxiv_2308_10861/ZhangDP.lean` | Zhang's recursive DP (`recursive-equations`, `zhangDist`, `zhangForestDist`, `zhangFM`) and exact equivalence `zhangDist_eq_cutedDist` |
| `Papers/arxiv_2308_10861/ForestMCF.lean` | Minimum-cost flow reduction (`forestCostNetwork`), exact bijection with forest mappings, and Problem A dynamic re-optimization (`solveProblemA`, `solveProblemA_trees_isMinCost`) |
| `Papers/arxiv_2308_10861/ForestMCFProblemB.lean` | Problem B dynamic re-optimization (`restoreInsertLeaf`, `restoreDeleteLeaf`) and Case 2a witness (`problemB_case2a_requires_increment`) |
| `Papers/arxiv_2308_10861/Incremental.lean` | Computable **Algorithm 1** (`incrementalUpdate`), exactness (`incrementalUpdate_valid`, `incrementalUpdate_treeDist_root`), **Proposition 1** (`proposition_1_complexity_bound`), and `#T' = 1` witness (`proposition_1_single_node_witness`) |
| `Papers/arxiv_2308_10861/RandomWalk.lean` | `isotropicRandomWalk`, `balancedRandomWalk`, `star3_multiplicity_counterexample`, Markov lumping to `reflectedSRW`, central-binomial formulas, and Stirling escape rates (`eq:esc:srw`, `eq:escrate`) |

## Mapping to Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2308_10861` | Notes |
| :--- | :--- | :--- |
| §2.1 Unordered rooted trees & characteristics (`main.tex:151-171`) | `OTree`, `UnorderedTree`, `UnorderedTree.equivFinRootedTreeQuot`, `size`, `leafCount`, `height`, `outdegree`, `strahler`, `witness_tree_characteristics` | Canonical quotient by rooted tree isomorphism, bridged to `PaperLib` rooted simple-graph trees |
| §2.2 CUTED edit operations & metric (`eq:def:tree dist`, `main.tex:176-202`) | `EditOp`, `EditOp.apply`, `OneStepEdit`, `EditReach`, `cutedDist`, `instMetricSpaceUnorderedTree` | Exact minimum edit-sequence length metric |
| §2.3 Neighbor graph & operation counts (`main.tex:207-236`) | `neighbors`, `finite_neighbors`, `nonempty_neighbors`, `neighbors_leaf_eq_singleton`, `EditOp.card_addLeafOp`, `EditOp.card_delLeafOp`, `EditOp.card_addInternalOp`, `EditOp.card_delInternalOp_le`, `EditOp.card_addOps`, `EditOp.card_delOps_le` | Exact cardinalities of $\mathcal{O}_{\text{AL}}$, $\mathcal{O}_{\text{DL}}$, $\mathcal{O}_{\text{AIN}}$, $\mathcal{O}_{\text{DIN}}$ |
| §2.3 Isotropic & balanced random walks (`eq:def:Q`, `main.tex:209-253`) | `isotropicRandomWalk`, `isotropicRandomWalk_apply_of_mem`, `balancedRandomWalk`, `balancedRandomWalk_apply_of_add`, `balancedRandomWalk_apply_of_del`, `mem_support_balancedRandomWalk_iff`, `star3_multiplicity_counterexample` | Pushforward kernel with exact operation-to-class multiplicity (see Formalization Notes) |
| §3.1 Zhang recursive DP & forest mappings (`recursive-equations`, `main.tex:274-301`) | `ForestMapping`, `minForestMappingCost`, `zhangDist`, `zhangForestDist`, `zhangFM`, `zhangDist_eq`, `zhangForestDist_eq`, `zhangDist_eq_cutedDist`, `witness_zhangDist_examples` | Exact equivalence of Zhang's DP and `cutedDist` (see Formalization Notes on line 284) |
| §3.1 MCF reduction (`main.tex:311-340`) | `forestCostNetwork`, `toForestMapping`, `ofForestMapping`, `isMinCost_iff_totalCost_eq_minForestMappingCost` | Exact equivalence on `CslibFrontier`'s `CostNetwork` |
| §3.2 Problem A (`main.tex:457-458, 512-534`) | `problemA_cost_gap_le_two`, `problemA_case_dec`, `problemA_case1b`, `problemA_case2bi`, `problemA_case2bii`, `solveProblemA`, `solveProblemA_trees_isMinCost` | All 5 proof cases and exact single-negative-cycle re-optimization |
| §3.2 Problem B (`main.tex:460-488, 537`) | `restoreInsertLeaf`, `restoreInsertLeaf_isMinCost`, `restoreDeleteLeaf`, `restoreDeleteLeaf_isMinCost`, `problemB_case2a_requires_increment` | Feasibility and optimality restoration for leaf insertion/deletion (see Formalization Notes) |
| §3.2 & Appendix A Algorithm 1 (`alg:tree-edit-distance`, `main.tex:371-434, 763-790`) | `DistTable`, `initDistTable`, `incrementalUpdate`, `incrementalUpdate_valid`, `incrementalUpdate_treeDist_root`, `updateChildTable_preserves_other_child` | Computable incremental table update proved exact for all four edit operations |
| §3.2 Proposition 1 (`main.tex:503-551`) | `problemACost`, `problemBCost`, `incrementalOpCount`, `proposition_1_complexity_bound`, `proposition_1_complexity_bound_all`, `proposition_1_single_node_witness` | Complexity bound proved for `#T_{h+1} ≥ 2` and all trees with `#T₀` floor (see Formalization Notes) |
| §4.2 Size-distance inequalities (`eq:size:dist`, `eq:rel:size:dist`, `main.tex:626-633`) | `size_dist_bounds`, `rel_size_dist_bounds` | Exact deterministic bounds |
| §4.2 Reflected SRW lumping & escape rates (`eq:esc:srw`, `eq:escrate`, `main.tex:634-645`) | `srwInt`, `reflectedSRW`, `balancedRandomWalk_pow_map_size_sub_one`, `expectedAbsSRW_zero_even`, `expectedAbsSRW_zero_odd`, `rho`, `expectedReflectedSRW_isEquivalent_rho`, `expectedSize_isEquivalent_rho`, `expectedEndToEndDist_isEquivalent_rho` | Proved unconditionally via central binomial coefficients and Stirling's formula |

## Formalization Notes

During formalization of `arXiv:2308.10861`, four minor discrepancies in the compiled source text (`main.tex`) were identified and resolved with compiling Lean witnesses under standard Lean axioms:

1. **Operation-to-class multiplicities and `#T = 1` boundary in `eq:def:Q` (`main.tex:241-250`)**: The prose immediately preceding `eq:def:Q` defines the balanced random walk by choosing uniformly from $\mathcal{O}_{\text{AL}} \cup \mathcal{O}_{\text{AIN}}$ with probability $1/2$ and uniformly from $\mathcal{O}_{\text{DL}} \cup \mathcal{O}_{\text{DIN}}$ with probability $1/2$. When pushing forward to isomorphism classes of unordered trees, distinct edit operations can yield isomorphic trees, so the transition probability $Q(T, T')$ carries the fiber multiplicity $\lvert \{o : [o(T)] = T'\} \rvert$ omitted in the displayed formula `eq:def:Q`. In addition, when $\#T = 1$, $\mathcal{O}_{\text{DL}} \cup \mathcal{O}_{\text{DIN}} = \emptyset$, and the walk follows the reflecting rule $\mathbb{P}(\#T_{h+1} = 2 \mid \#T_h = 1) = 1$ stated in `main.tex:638`. The theorem `Papers.arxiv_2308_10861.star3_multiplicity_counterexample` verifies on the 3-node cherry tree (`star3OTree`) that the 4 adding operations map onto 3 distinct unordered neighbors with multiplicities $1, 2, 1$ and the 2 deleting operations map onto 1 neighbor with multiplicity $2$, so the unweighted display sums to $5/8 \neq 1$, while the pushforward `balancedRandomWalk` sums to $1$ and lumps exactly onto the reflected simple random walk (`balancedRandomWalk_pow_map_size_sub_one`).

2. **Unmatched-subtree terms in `recursive-equations` (`main.tex:284` vs. `main.tex:299`)**: In the inline display of $\delta_{FM}(v, w)$ on `main.tex:284`, only the matched pairs $\sum_{(v_i, w_j) \in M^\ast(v, w)} \delta(v_i, w_j)$ are printed, omitting the unmatched subtree costs $\sum_{x \in M^-(v,w)} \delta(x, \Theta) + \sum_{y \in M^+(v,w)} \delta(\Theta, y)$ that appear explicitly in the defining equation of $M^\ast(v, w)$ on `main.tex:299` and in the minimum-cost flow formulation (`main.tex:311-315`). The formalization uses the complete objective (`Papers.arxiv_2308_10861.ForestMapping.cost` and `Papers.arxiv_2308_10861.zhangFM`), matching `main.tex:299` and yielding the exact identity `zhangDist_eq_cutedDist`.

3. **Sign in Problem B, Case 2, first bullet (`main.tex:484`)**: When a right-hand vertex $n_k$ is deleted in the regime where $\theta$ lies on the right-hand side and the left vertex $i$ previously carried unit flow on $(i, n_k)$ (so $f(i, \theta) = 0$), `main.tex:484` writes "decrease the flow on edge $(i, \theta)$ to verify the node law at $i$ and $\theta$". Because the flow on $(i, n_k)$ is decremented from $1$ to $0$ while the flow on $(\theta, t)$ is incremented by $1$, flow conservation at $i$ and $\theta$ requires **increasing** the flow on $(i, \theta)$ from $0$ to $1$. This is verified by the compiling witness `Papers.arxiv_2308_10861.problemB_case2a_requires_increment`, and `Papers.arxiv_2308_10861.restoreDeleteLeaf` implements the corrected increment and is proved optimal (`restoreDeleteLeaf_isMinCost`).

4. **Single-node boundary case in Proposition 1 (`main.tex:503-505, 548`)**: When $\#T_{h+1} = 1$ (e.g., deleting a leaf from the 2-node tree), $\mathcal{H}(T_{h+1}) = \mathcal{D}(T_{h+1}) = 0$, so the product $\#T_0 \cdot \mathcal{H}(T_{h+1}) \cdot \mathcal{D}(T_{h+1}) \cdot \max(\mathcal{D}(T_0), \mathcal{D}(T_{h+1}))$ vanishes while Algorithm 1 still traverses all vertices $v \in T_0$ (accounting for the leading $\#T_0$ term on `main.tex:544-547` before it is absorbed on line 548). The theorem `Papers.arxiv_2308_10861.proposition_1_single_node_witness` verifies that the product is $0$ while `incrementalOpCount star3OTree leaf .root = 5 > 0`. For every tree with $\#T_{h+1} \ge 2$, `Papers.arxiv_2308_10861.proposition_1_complexity_bound` proves the exact $O(\#T_0 \cdot \mathcal{H}(T_{h+1}) \cdot \mathcal{D}(T_{h+1}) \cdot \max(\mathcal{D}(T_0), \mathcal{D}(T_{h+1})))$ bound, and `Papers.arxiv_2308_10861.proposition_1_complexity_bound_all` proves the universal bound with the explicit $\#T_0$ additive term for all trees.
