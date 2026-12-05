# Flip Colouring of Graphs (`arXiv:2312.08777v1`)

## Formalization Notes

### 1. Positivity Condition $k \geq 1$ in Theorem 5.1(ii)

- **Source location**: Section 5.1, Theorem 5.1(ii) (`sections/section5.tex`, line 18 of `arXiv:2312.08777v1`).
- **Source statement**: *"Suppose $k \in \mathbb{N}$ and $r \geq 3k$. Then $\binom{r}{2} - k \notin \mathsf{spec}(r)$."*
- **Note**: Under the paper's convention $\mathbb{N} = \{0, 1, 2, \dots\}$ (used throughout the paper, e.g., when indexing sequences and counting edges), $k = 0$ satisfies $k \in \mathbb{N}$ and $r \geq 3k$ for every $r \in \mathbb{N}$. However, for $k = 0$ and any $r \geq 1$, the complete graph $K_{r+1}$ is $r$-regular and every vertex neighbourhood induces $K_r$, which has $\binom{r}{2} = \binom{r}{2} - 0$ edges; thus $\binom{r}{2} - 0 \in \mathsf{spec}(r)$. The proof of Theorem 5.1(ii) implicitly assumes $k \geq 1$ when picking a non-edge in the neighbourhood of a vertex.
- **Lean 4 counterexample & sharp statement**:
  - Counterexample at $k = 0$, $r = 3$ witnessed by $K_4 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 4))$:
    `Papers.arxiv_2312_08777.rcConst_k_zero_counterexample` (`Nat.choose 3 2 - 0 ∈ rcSpectrum 3`) in `Papers/arxiv_2312_08777/RCConstant.lean`.
  - Sharp theorem for $1 \leq k$ and $3k \leq r$:
    `Papers.arxiv_2312_08777.rcConst_not_mem` (`1 ≤ k → 3 * k ≤ r → Nat.choose r 2 - k ∉ rcSpectrum r`) in `Papers/arxiv_2312_08777/RCConstant.lean`.

## Source & Attribution

- **Title**: *Flip colouring of graphs*
- **Author(s)**: Yair Caro, Josef Lauri, Xandru Mifsud, Raphael Yuster, Christina Zarb
- **Copyright**: Copyright © 2023 Yair Caro, Josef Lauri, Xandru Mifsud, Raphael Yuster, Christina Zarb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.08777 (`arXiv:2312.08777v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, explicit constructions, lemmas, propositions, theorems, and corollaries in Sections 1–6 of Caro, Lauri, Mifsud, Yuster, and Zarb (*Flip colouring of graphs*, `arXiv:2312.08777v1`). Section 7 states only concluding remarks and open problems (`Problem` environments) with no theorem claims. Every theorem, including the cited Erdős–Sachs and Sauer–Spencer–Catlin prerequisites in `PaperLib`, is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 5.1, Theorem 5.1(ii) (`RC_Const_Exists`) in the source preprint omits the positivity condition $k \geq 1$; the sharp statement for $k \geq 1$ is proved in `rcConst_not_mem`, and the $k = 0$ counterexample ($K_4$ for $r = 3$) is proved in `rcConst_k_zero_counterexample` and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Source Results | Lean 4 Module(s) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Edge-colour counts, $k$-flip & $(a_1, \dots, a_k)$-flip colourings, flip sequences, flipping intervals; Figure 1 (`flip_4_3_smallest`) | `Papers/arxiv_2312_08777/Defs.lean`, `Papers/arxiv_2312_08777/TwoColorWitnesses.lean` | `colorDeg`, `colorEdgeCount`, `colorOpenNeighEdges`, `colorClosedNeighEdges`, `colorClosedNeighEdges_eq_open_add_colorDeg`, `IsFlipColoring`, `IsFlipGraph`, `IsSeqFlipColoring`, `IsSeqFlipGraph`, `IsFlipSequence`, `IsFlippingInterval`, `fig1Graph`, `fig1Coloring`, `isSeqFlipGraph_fig1`, `minFlipOrder_three_four_le_sixteen` |
| Section 2 | Lemma 2.2 (`CPColourLemma`), $(r, b)$-regular & $(r, c)$-constant definitions, Lemma 2.3 (`CCPL1`), Lemma 2.4 (`CCPL2`), constant-link/regular/constant CCP applications, cyclic $1$-factorization of $K_{m,m}$ | `Papers/arxiv_2312_08777/Defs.lean`, `Papers/arxiv_2312_08777/CartesianProduct.lean` | `IsConstantLink`, `IsLocallyRegular`, `IsRCConstant`, `boxProdEdgeLabeling`, `piBoxProdEdgeLabeling`, `colorDeg_boxProd`, `colorClosedNeighEdges_boxProd`, `colorDeg_piBoxProd`, `colorClosedNeighEdges_piBoxProd`, `ccpl1`, `ccpl2_i`, `ccpl2_ii`, `ccpl2_iii`, `ccpl2_iv`, `sigmaGraph`, `IsLocallyRegular.isRCConstant`, `IsConstantLink.isRCConstant`, `isSeqFlipGraph_boxProd_of_isConstantLink`, `isSeqFlipGraph_boxProd_of_isLocallyRegular`, `isSeqFlipGraph_boxProd_of_isRCConstant`, `isKFactorization_completeBipartiteGraph` |
| Section 3 | Theorem 3.1 (`RBClassification`), Lemma 3.2 (`rbLemma1`), Proposition 3.3 (`rb_upperBoundThm`), Theorem 3.4 (`upperbound_hrb`), Lemma 3.5 (`minima_hrb`), Corollary 3.6 (`hrb_best_bound`), weak-flip witnesses (Figure 4 `3_2_weak_flip`, $K_{3,3} \square K_3$), Proposition 3.7 | `Papers/arxiv_2312_08777/TwoColorWitnesses.lean`, `Papers/arxiv_2312_08777/TwoColor.lean` | `twoColorProductGraph`, `twoColorProductColoring`, `isSeqFlipGraph_twoColorProduct`, `fig4Graph`, `isWeakFlipGraph_fig4`, `isWeakFlipGraph_two_three_product`, `RootedTriangleType`, `rootedTriangleCount`, `sum_rootedTriangleCount_RRB_and_BBR`, `lt_choose_succ_two_of_isFlipSequence`, `bounds_of_isFlipSequence`, `not_isFlipSequence_of_lt_three`, `not_isFlipSequence_two`, `not_isFlipSequence_choose_succ_two`, `isFlipSequence_two_color_iff`, `minFlipOrder_le_two_mul_of_choose_gt`, `minFlipOrder_le_sInf_two_mul`, `optimalFactorParam`, `optimalFactorParam_spec`, `minFlipOrder_le_floor_bound`, `minFlipOrder_pred_le`, `not_isWeakFlipGraph_one` |
| Section 4 | Theorem 4.1 (`3colour_bound`), Proposition 4.2 (`3colour_construction`), quadratic-gap $a_1 = \lceil \sqrt{2r} \rceil$ family, Definition 4.3 (strong product colouring), Theorem 4.4 (`arbitraryGapsThm`) | `Papers/arxiv_2312_08777/MultiColor.lean` | `threeColour_bound`, `threeColour_construction_i`, `threeColour_construction_ii`, `exists_threeColour_quadraticGap`, `exists_threeColour_quadraticGap_ceil_sqrt`, `strongProdEdgeLabeling`, `colorDeg_strongProdEdgeLabeling`, `colorDeg_strongProdEdgeLabeling_top`, `colorClosedNeighEdges_strongProdEdgeLabeling_of_isBipartite_top`, `arbitraryGapsThm` |
| Section 5 | Section 5.1 greedy triangular decomposition, Theorem 5.1 (`RC_Const_Exists`, sharp `(ii)` + $k = 0$ counterexample), Theorem 5.2 (`intervalFlippingThm`), Corollary 5.3 (`sufficientKFlip`), closing Cartesian-product observation | `Papers/arxiv_2312_08777/Defs.lean`, `Papers/arxiv_2312_08777/RCConstant.lean` | `rcSpectrum`, `reznick_caro_yuster_triangular_decomp`, `rcConst_exists_mem`, `rcConst_not_mem`, `rcConst_k_zero_counterexample`, `intervalFlippingThm_i`, `intervalFlippingThm_ii`, `intervalFlippingThm`, `sufficientKFlip`, `exists_edgeColoring_of_isRCConstant` |
| Section 6.1 | $t$-neighbourhood definitions, Theorem 6.1 (`CayleyTFlip`) via Boolean Cayley graphs | `Papers/arxiv_2312_08777/Defs.lean`, `Papers/arxiv_2312_08777/TNeighborhood.lean`, `Papers/arxiv_2312_08777/TNeighborhoodCayley.lean` | `openTNeigh`, `closedTNeigh`, `colorOpenTNeighEdges`, `colorClosedTNeighEdges`, `IsTFlipColoring`, `IsTFlipGraph`, `IsSeqTFlipColoring`, `IsSeqTFlipGraph`, `BinVec`, `cayleyFlipGraph`, `cayleyFlipColoring`, `edist_zero_cayleyFlipGraph`, `cayleyFlipTrans`, `cayleyTFlip` |
| Section 6.2 | Theorems 6.2–6.3 (Erdős–Sachs & Sauer–Spencer–Catlin in `PaperLib`), Theorem 6.4 (`PackingTFlip`) via line-graph balls | `PaperLib/Combinatorics/ExtremalGraphTheory/ConnectedRegularGirth.lean`, `PaperLib/Combinatorics/SimpleGraph/SauerSpencer.lean`, `Papers/arxiv_2312_08777/TNeighborhoodPacking.lean`, `Papers/arxiv_2312_08777/TNeighborhoodGirth.lean` | `SimpleGraph.exists_connected_isRegularOfDegree_and_le_egirth`, `SimpleGraph.exists_disjoint_map_of_two_mul_maxDegree_lt`, `isAcyclic_card_edgeFinset_lt`, `lineGraph_isRegularOfDegree`, `lineGraph_closedTNeigh_edges_ge`, `packingTFlipSeq`, `packingTFlip` |
| Top-level | Re-exports all paper modules in `Papers.arxiv_2312_08777` | `Papers/arxiv_2312_08777.lean` | Re-exports all public declarations above |
