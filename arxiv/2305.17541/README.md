# Minimal Posets with Prescribed Maximal Chain Cardinalities (`arXiv:2305.17541v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Todd Bichoupan, *Minimal Posets with Prescribed Maximal Chain Cardinalities* (`arXiv:2305.17541v1`).

## Source & Attribution

- **Title**: *Minimal Posets with Prescribed Maximal Chain Cardinalities*
- **Author(s)**: Todd Bichoupan
- **Copyright**: Copyright © 2023 Todd Bichoupan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.17541 (`arXiv:2305.17541v1`, staged as `arXiv:2305.17541`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, intermediate lemmas, propositions, theorems, and counterexamples across Sections 1–7 of `arXiv:2305.17541v1` (including Theorems 1, 2, and 3, Figures 1–3, the Section 7 polynomial validation theorems with explicit sparse-support bounds across all intermediate matrix powers `A^k` and `L₀`, and unconditional `NP` membership of the Section 7 minimal poset cardinality decision problems in both `Cslib.Complexity.NP` and `Computability.InNP`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Every declaration in `Papers/arxiv_2305_17541/` resides inside `namespace Papers.arxiv_2305_17541`.

Scope notes on prose-only sections:
- Section 8 (`Future Problems`) poses two open research questions without mathematical claims to formalize.

## Formalization Notes

Four minor statement-level clarifications in `main.tex` (`arXiv:2305.17541v1`) are documented via formally verified counterexamples and sharp repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-saturated chains vs. covering sequences (`main.tex:47`, Section 1)**:
   The source states that a nonempty finite set $C \subseteq P$ is a chain if and only if its elements can be ordered as a covering sequence $a_0 \prec a_1 \prec \dots \prec a_n$, and maximal if and only if $a_0$ is minimal and $a_n$ is maximal. The backward direction holds generally, while the forward direction requires $C$ to be suborder-saturated (a covering chain): on $P = \mathrm{Fin}\; 3$, `Papers.arxiv_2305_17541.fin_three_chain_zero_two_not_covBy_seq` verifies that $C = \{0, 2\}$ is a nonempty chain of cardinality $2$ with minimum $0$ and maximum $2$ that admits no covering enumeration in $\mathrm{Fin}\; 3$. Restricting to `IsCoveringChainSet` yields the exact equivalence `isCoveringChainSet_iff_exists_covBy_seq`, and `isCoveringChainSet_of_isMaxChain` yields the unconditional maximal-chain characterization `mem_maximalChains_iff_exists_covBy_seq`.

2. **Covering adjacency matrix powers count covering chains (`main.tex:52`, Section 2, Counting Chains with Matrices)**:
   Inheriting the Section 1 saturation condition, entry $(i, j)$ of $A^k$ counts covering (saturated) chains of cardinality $k + 1$ with minimum $p_i$ and maximum $p_j$ rather than arbitrary non-saturated chains: `Papers.arxiv_2305_17541.fin_three_coveringAdjMatrix_pow_one_zero_two` verifies on $\mathrm{Fin}\; 3$ that `((coveringAdjMatrix (Fin 3) ℕ) ^ 1) 0 2 = 0` whereas $\{\{0, 2\}\}$ has cardinality $1$. The exact entry identity holds for `IsCoveringChainSet` (`coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween`, `coveringAdjMatrix_pow_apply_eq_ncard`), and the maximal-chain multiplicity sums `sum_minimalElements_maximalElements_coveringAdjMatrix_pow` and `count_maxChainCardMultiset_eq_sum_coveringAdjMatrix_pow` hold unconditionally.

3. **Non-consecutive shortcut arcs in the compressed digraph (`main.tex:234`, Section 7)**:
   The rule adding a weighted edge for any $x, y \in M'$ with $x \not\prec y$ requires both $x < y$ (for acyclicity) and consecutivity of $x, y$ in $M'$ ($\forall z \in M', \neg(x < z \land z < y)$). Without consecutivity in $M'$, shortcut arcs cause multiple walks to represent the same maximal chain, as witnessed on the non-degenerate $4$-element poset `TrivialUpperPoset {3, 3}` ($n = 2$, $m = 3$, $|P| = 4 \le m + n - 1$, $1 \notin S$) by `Papers.arxiv_2305_17541.trivialUpperPoset_three_three_rawCompressedPolyAdjMatrix_overcounts` (where `rawCompressedPolyAdjMatrix M`, the literal matrix of `compressedDigraph M`, gives $x^2$-coefficient sum $\ge 3$ instead of `Multiset.count 3 {3, 3} = 2`). Enforcing consecutivity in `compressedStepDigraph` and `compressedPolyAdjMatrix` yields the bijection `compressedWalkEquivMaximalChain` and exact coefficient counts.

4. **Lower index $k = 1$ vs. $k = 0$ in the validation polynomial $L$ (`main.tex:236`, Section 7)**:
   Because every edge weight in $G$ is at least $1$, starting $L = \sum_{k=1}^{3n-1} A^k$ at $k = 1$ omits $A^0 = I$ (length-$0$ walks at isolated elements, corresponding to maximal chains of cardinality $1$ and length $l = 0$). Whenever $l = 0$ and $1 \in S$, $L$ gives $x^0$-coefficient sum $0$ instead of $\mathrm{count}(1, S)$, as witnessed by `Papers.arxiv_2305_17541.fin_one_validationPoly_coeff_zero` (`Fin 1`, $S = \{1\}$, $n = 1$, $m = 1$) and `Papers.arxiv_2305_17541.trivialUpperPoset_one_two_validationPoly_coeff_zero` (`TrivialUpperPoset {1, 2}`, $|P| = 3$, $n = 2$, $m = 2$, $1 \in S$). Including $k = 0$ (`L₀`) gives the unconditional identity `sum_minimalElements_maximalElements_validationPolyZero_coeff` for all $l \in \mathbb{N}$, while for the source sum $L$, `sum_minimalElements_maximalElements_validationPoly_coeff_of_pos` holds for all $l \ge 1$ and `sum_minimalElements_maximalElements_validationPoly_coeff_of_one_notMem` holds for all $l \in \mathbb{N}$ whenever $1 \notin S$.

## Module Map

| Module | Paper Section | Key Declarations (`Papers.arxiv_2305_17541.*`) |
| :--- | :--- | :--- |
| [MaximalChains.lean](Papers/arxiv_2305_17541/MaximalChains.lean) | §§1, 3 | `maximalChains`, `maximalChainsEquivFlag`, `maxChainCardMultiset`, `IsMinCardPosetFor`, `IsMinCardPosetFor.card_le` |
| [CoveringDigraph.lean](Papers/arxiv_2305_17541/CoveringDigraph.lean) | §1 | `le_iff_reflTransGen_covBy`, `coveringDigraph`, `exists_partialOrder_coveringDigraph_eq_iff`, `IsCoveringChainSet`, `mem_maximalChains_iff_exists_covBy_seq`, `fin_three_chain_zero_two_not_covBy_seq` |
| [AdjacencyCounting.lean](Papers/arxiv_2305_17541/AdjacencyCounting.lean) | §2 (Counting Chains with Matrices) | `coveringAdjMatrix`, `coveringWalkEquivChain`, `coveringAdjMatrix_pow_apply_eq_card_coveringChainsBetween`, `sum_minimalElements_maximalElements_coveringAdjMatrix_pow`, `coveringAdjMatrix_pow_eq_zero_of_card_le`, `fin_three_coveringAdjMatrix_pow_one_zero_two` |
| [TrivialBounds.lean](Papers/arxiv_2305_17541/TrivialBounds.lean) | §4 (Trivial Bounds, Fig. 1) | `trivial_lower_bound`, `TrivialUpperPoset`, `card_trivialUpperPoset`, `maxChainCardMultiset_trivialUpperPoset`, `exists_poset_card_eq_sup_add_card_sub_one`, `figUBMultiset` |
| [LowerBound.lean](Papers/arxiv_2305_17541/LowerBound.lean) | §5 (Thms. 1–2, Fig. 2) | `card_maxChainCardMultiset_le_two_pow`, `clog_card_maxChainCardMultiset_le`, `sup_add_logb_card_maxChainCardMultiset_le`, `LowerBoundSharpPoset`, `isMinCardPosetFor_lowerBoundSharpPoset`, `exists_poset_lowerBound_sharp`, `figLBMultiset` |
| [SplittingElements.lean](Papers/arxiv_2305_17541/SplittingElements.lean) | §6 (Fig. 3) | `IsSplittingElement`, `maximalChainsIicEquivCoveringWalk`, `isSplittingElement_iff_nontrivial_coveringWalks`, `not_isSplittingElement_of_sparse`, `FigSplPoset`, `not_isSplittingElement_figSplPoset` |
| [InOutEdges.lean](Papers/arxiv_2305_17541/InOutEdges.lean) | §6 | `IsInEdge`, `IsOutEdge`, `chainOrderEmb`, `isSplittingElement_of_inEdge_le_outEdge`, `out_index_lt_in_index_of_no_splitting`, `atMostOne_inEdge_of_mem_maximalChains`, `atMostOne_outEdge_of_mem_maximalChains` |
| [ChainEdgeLabels.lean](Papers/arxiv_2305_17541/ChainEdgeLabels.lean) | §6 | `chainOutIndex`, `chainInIndex`, `chainOutIndex_lt_chainInIndex`, `inter_maximalChain_eq_filter`, `card_maximalChain_eq_index_formula`, `least_sdiff_covBy_or_minimal`, `greatest_sdiff_covBy_or_maximal` |
| [UpperBoundLabels.lean](Papers/arxiv_2305_17541/UpperBoundLabels.lean) | §6 | `chainLabel`, `chainLabel_injOn_erase`, `nonSpineLabels`, `outMinLabels`, `inMaxLabels`, `combined_label_card_le` |
| [UpperBound.lean](Papers/arxiv_2305_17541/UpperBound.lean) | §6 (Thm. 3, The Upper Bound) | `sup_add_card_sub_one_le_of_card_le_three`, `IsMinCardPosetFor.bounds`, `sup_add_card_sub_one_le_of_sparse`, `isMinCardPosetFor_trivialUpperPoset_of_sparse`, `figSparseUBMultiset`, `isMinCardPosetFor_trivialUpperPoset_figSparseUB` |
| [CompressedDigraph.lean](Papers/arxiv_2305_17541/CompressedDigraph.lean) | §7 | `multisetBitSize`, `multisetBitSize_bounds`, `compressedSpine`, `card_compressedSpine_le_two_mul_card`, `card_compressedSpine_union_compl_le_three_mul_bitSize`, `compressedDigraph`, `isAcyclic_compressedDigraph` |
| [CompressedPolyMatrix.lean](Papers/arxiv_2305_17541/CompressedPolyMatrix.lean) | §7 | `compressedStepDigraph`, `compressedPolyAdjMatrix`, `rawCompressedPolyAdjMatrix`, `walkWeight`, `compressedPolyAdjMatrix_pow_eq_zero_of_three_mul_bitSize_sub_one_le` |
| [CompressedWalks.lean](Papers/arxiv_2305_17541/CompressedWalks.lean) | §7 | `compressedEdgeChain`, `compressedEdgeChain_spec`, `walkToChain`, `walkToChain_spec`, `walkWeight_lt_sup_of_mem_maximalChains`, `compressedPolyAdjMatrix_pow_apply_coeff_eq_zero_of_sup_le` |
| [Validation.lean](Papers/arxiv_2305_17541/Validation.lean) | §7 | `compressedWalkEquivMaximalChain`, `sum_minimalElements_maximalElements_validationPolyZero_coeff`, `validationPolyZero_natDegree_lt_sup`, `sum_minimalElements_maximalElements_validationPoly_coeff_of_pos`, `sum_minimalElements_maximalElements_validationPoly_coeff_of_one_notMem`, `compressedValidationCertificate_bounds`, `compressedValidationCertificate_sparse_bounds` |
| [ValidationNPVerifier.lean](Papers/arxiv_2305_17541/ValidationNPVerifier.lean) | §7 (Polynomial-Time Verifier) | `ValidationWitness`, `encValidationWitness`, `decoderValidationWitness`, `verifyValidation`, `computableInPolyTime_verifyValidation`, `verifyValidation_eq_true_iff` |
| [ValidationNPSound.lean](Papers/arxiv_2305_17541/ValidationNPSound.lean) | §7 (Verifier Soundness) | `exists_poset_of_verifyValidation` |
| [ValidationNP.lean](Papers/arxiv_2305_17541/ValidationNP.lean) | §7 (`NP` Membership) | `minPosetCardLanguage`, `minPosetCardBoundedLanguage`, `verifyValidation_sound`, `verifyValidation_complete`, `minPosetCardLanguage_mem_cslibNP`, `minPosetCardLanguage_inNP`, `minPosetCardBoundedLanguage_mem_cslibNP`, `minPosetCardBoundedLanguage_inNP`, `length_encList_nat_le_multisetBitSize`, `minPosetCardBoundedLanguage_poly_in_multisetBitSize` |
| [ValidationErrata.lean](Papers/arxiv_2305_17541/ValidationErrata.lean) | §7 | `fin_one_validationPoly_coeff_zero`, `trivialUpperPoset_one_two_validationPoly_coeff_zero`, `trivialUpperPoset_three_three_rawCompressedPolyAdjMatrix_overcounts` |
