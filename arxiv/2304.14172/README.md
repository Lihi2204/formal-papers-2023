# A sufficient condition for a hypergraph to have a Berge-$k$-factor (`arXiv:2304.14172v3`)

## Source & Attribution

- **Title**: *A sufficient condition for a hypergraph to have a Berge-$k$-factor*
- **Author(s)**: Yuping Gao, Songling Shan, Gexin Yu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2304.14172 (`arXiv:2304.14172v3`, 2026-01-05); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes every definition and result of `arXiv:2304.14172v3` (2026-01-05) in Lean 4 under `namespace Papers.arxiv_2304_14172`, exported via `Papers/arxiv_2304_14172.lean`:

- **Theorem 2.1** (`\label{partial}`, Kano–Matsuda 2001): recalled 1:1 from `PaperLib.Combinatorics.GraphFactor.KanoMatsuda` as `thm2_2_kano_matsuda` (proved from Tutte's theorem under standard Lean axioms, without megatheorem axioms).
- **Theorem 1.1**: bipartite `({0,2}, k)`-factor theorems `thm2_bipartite_two_k_factor` and `thm2_bipartite_two_k_factor_of_yToughness` for finite bipartite graphs `G[X, Y]` with no isolated `X`-vertices, `τ_Y(G) ≥ k` (`IsYTough G Y k` / `(k : EReal) ≤ yToughness G Y`), even `k * |Y|`, and `|Y| ≥ k + 1`.
- **Corollary 1.2**: `thm2_k_factor_in_hypergraph` (on `Hypergraph V`) and `thm2_k_factor_in_hypergraph_multi` (on `MultiHypergraph V E`, supporting loops and parallel edges), establishing Berge-`k`-factors for every finite-vertex `k`-tough hypergraph (`k ≥ 1`, `Even (k * |V(H)|)`, `k + 1 ≤ |V(H)|`). Specializations are also proved for `k = 1` (`thm2_k_factor_in_hypergraph_simple_one`), linear hypergraphs (`thm2_k_factor_in_hypergraph_simple_of_isLinear`), and Berge-complete hypergraphs (`thm2_k_factor_in_hypergraph_simple_of_complete`, `thm2_k_factor_in_hypergraph_multi_simple_of_complete`, `thm2_k_factor_in_hypergraph_multi_of_complete`).
- **Enomoto–Jackson–Katerinis–Saito (1985) Corollary** (`arxiv.tex:202-203`): `thm1_k_factor_in_graph` directly on canonical `SimpleGraph.IsTough`, deduced from Corollary 1.2.
- **Section 2 & 3 Lemmas, Claims, Multi-Hypergraph Bridges, and Witnesses**:
  - `Basic.lean`: `Hypergraph` deletion (`hypergraphDelete` via `Hypergraph.deleteVertices`), `HasNoHypergraphCutset`, `IsHypergraphTough`, `stripEmptyEdges` invariance, Berge-completeness (`IsCompleteHypergraph`), `HasSimpleBergeKFactor` vs. `HasBergeKFactor` bridges, `counterexample_simple_berge_converse`, `yToughness` (`EReal`), `leviGraph` toughness and `({0,2}, k)`-factor equivalences, and no-`Y`-cutset theorem (`hasTwoKFactor_of_not_exists_isYCutset`).
  - `MultiHypergraphBridge.lean`: full `MultiHypergraph V E` bridge allowing loops and parallel edges (`multiHypergraphDelete`, `IsMultiHypergraphTough`, `stripEmptyEdgesMulti`, `IsCompleteMultiHypergraph`, `HasBergeKFactorMulti`, `HasSimpleBergeKFactorMulti`, `toSimpleHypergraph`, `associatedMultiHypergraph` at `arxiv.tex:147-149`, `H.leviGraph` reductions, and intended-domain loop/parallel witness `exists_intended_domain_multiHypergraph_factor`).
  - `Barrier.lean`: `twoKDelta`, `IsBarrier`, `IsBiasedBarrier`, Lemma 2.2 (`partialParityDelta_twoK_even`), Theorem 2.3 (`biasedBarrier_properties` with `q(Z)`), and Claim 3.1 (`two_mul_add_two_le_ncard_Y_of_exists_isYCutset`).
  - `OddComponents.lean`: Claim 3.2 (`nonSingletonOddComps_ncard_eq_one`, `nonSingletonOddComps_singleton_Y`, `crossEdgeCount_B_compVerts_le_ncard`, `nonSingletonOddComps_mem_X_and_exists_Y_neighbor`) and Eq. (5) (`partialParityDelta_eq_six`, `barrier_eq_six_lt_zero`).
  - `CaseOne.lean`: Case 1 (`k = 1`) contradiction (`case_one_contradiction`).
  - `CaseTwoPartition.lean`: Case 2 greedy peeling (`exists_greedy_B1`), inductive split (`CaseTwoSplit`, `exists_caseTwoSplit`), staged subsets `A₁₂^i` and Claim 3.3 (`claim_Sk_ind`: $N_G(S_k) \cap A_{12}^k = \emptyset$), plus counting bounds (`sum_card_A₁_star_i_le`, `sum_card_T_succ_le`).
  - `CaseTwoHelpers.lean`: covering, component-cut, and strong-deletion helpers for Case 2.
  - `CaseTwo.lean`: Claims 3.4 and 3.5 (`claim1`, `claim2`) and Case 2 (`k ≥ 2`) contradiction (`case_two_contradiction`).
  - `Witnesses.lean`: intended-domain non-complete witnesses (`exists_intended_domain_noncomplete_hypergraph`, `exists_intended_domain_noncomplete_bipartite`, `exists_intended_domain_noncomplete_graph`, `exists_intended_domain_noncomplete_multiHypergraph`), `completeHypergraph_not_one_tough_fin_three`, and sharpness examples (`sharpness_parity_odd_mul`, `sharpness_order_lt_succ`, `sharpness_toughness_lt_k`).
  - `Main.lean`: top-level theorem assembly.

## Formalization Notes

1. **Multigraph vs. simple-graph Berge-$k$-factors (`arxiv.tex:155-160, 187-188`, `arXiv:2304.14172v3`):**
   - At `arxiv.tex:155-160`, a hypergraph $H$ contains a Berge-$G$ if there is an injection $\varphi : E(G) \to E(H)$ with $e \subseteq \varphi(e)$, and $H$ has a Berge-$k$-factor if it contains a Berge copy of a $k$-regular graph $G$.
   - At `arxiv.tex:187-188`, the authors state that a Berge-$k$-factor of $H$ is a $(\{0,2\}, k)$-factor of the incidence bipartite graph $\mathcal{I}(H)$ and vice versa.
   - If $G$ is required to be a **simple** $k$-regular graph (`HasSimpleBergeKFactor`), the reverse equivalence at `arxiv.tex:187-188` fails for $k \ge 2$, because two distinct hyperedges $e_1, e_2$ sharing two vertices can both receive degree $2$ on the same vertex pair in a $(\{0,2\}, k)$-factor of $\mathcal{I}(H)$ (forming parallel edges in $G$). `Basic.lean` commits `counterexample_simple_berge_converse` (`Fin 5`, `k = 2`) refuting the literal simple-graph converse under standard Lean axioms, and proves the exact equivalences `hasBergeKFactor_iff_leviGraph_hasTwoKFactor` and `hasBergeKFactorMulti_iff_leviGraph_hasTwoKFactor` for loopless $k$-regular **multigraph** Berge-$k$-factors (`HasBergeKFactor` / `HasBergeKFactorMulti`).
   - Corollary 1.2 (`thm2_k_factor_in_hypergraph`, `thm2_k_factor_in_hypergraph_multi`) holds in full generality for multigraph Berge-$k$-factors, and the literal simple-graph version `HasSimpleBergeKFactor` is additionally proved for $k = 1$ (`thm2_k_factor_in_hypergraph_simple_one`), linear hypergraphs (`thm2_k_factor_in_hypergraph_simple_of_isLinear`), Berge-complete hypergraphs (`thm2_k_factor_in_hypergraph_simple_of_complete`, `thm2_k_factor_in_hypergraph_multi_simple_of_complete`), and hypergraphs containing all vertex pairs (`hasSimpleBergeKFactor_of_twoEdges`).

2. **Berge-complete hypergraphs and $\tau(H) = \infty$ (`arxiv.tex:160, 175-176, 185-186`, `arXiv:2304.14172v3`):**
   - `arxiv.tex:160` defines a hypergraph $H$ to be *complete* if it contains a Berge-complete graph $G$ with $V(G) = V(H)$, while `arxiv.tex:175-176` defines $\tau(H) = \infty$ if $H$ is complete and `arxiv.tex:185-186` states that $\tau_Y(\mathcal{I}(H)) = \tau(H)$.
   - A hypergraph can contain a Berge-$K_{|V(H)|}$ while still having a vertex cutset, e.g. $V = \{0,1,2\}$ with $E = \{\{0,1\}, \{0,2\}, \{0,1,2\}\}$, which contains a Berge-$K_3$ yet has cutset $\{0\}$ with two components ($\tau_Y(\mathcal{I}(H)) = 1/2$). `Witnesses.lean` commits `completeHypergraph_not_one_tough_fin_three` witnessing `IsCompleteHypergraph H`, `IsHypergraphTough H (1 / 2)`, and `¬ IsHypergraphTough H 1`.
   - Corollary 1.2 (`thm2_k_factor_in_hypergraph`, `thm2_k_factor_in_hypergraph_multi`) explicitly assumes $k$-toughness (`IsHypergraphTough` / `IsMultiHypergraphTough`) and is unaffected; `thm2_k_factor_in_hypergraph_simple_of_complete` and `thm2_k_factor_in_hypergraph_multi_simple_of_complete` prove Berge-$k$-factors for Berge-complete hypergraphs directly from `ContainsSimpleBerge H ⊤`, while `HasNoHypergraphCutset.twoEdges` and `HasNoHypergraphCutset.isHypergraphTough` preserve the cutset-free facts cleanly.

3. **Empty-edge handling in Levi incidence reduction (`arxiv.tex:145-149, 180-188`, `arXiv:2304.14172v3`):**
   - Empty hyperedges ($\emptyset \in E(H)$) would create isolated $X$-vertices in $\mathcal{I}(H)$. `Basic.lean` and `MultiHypergraphBridge.lean` formalize `stripEmptyEdges` and `stripEmptyEdgesMulti` and prove invariance of vertex reachability, component count, completeness, $t$-toughness, and Berge-$k$-factor existence, avoiding any silent non-empty-hyperedge assumption in Corollary 1.2.
