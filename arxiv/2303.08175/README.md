# On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ling-Hua Chang, Po-Ning Chen, and Fady Alajaji, *"On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input"*, `arXiv:2303.08175v2` (`DOI: 10.3390/e25040668`).

## Scope

All definitions, lemmas, propositions, theorems, corollaries, remarks, and the worked $M = n = 4$ example in the compiled source (`arXiv:2303.08175v2`, Sections 1–4 and Appendices A–B) are formalized inside `namespace Papers.arxiv_2303_08175`. Section 2's Figure 1 is a two-panel set diagram illustrating the Example 1 partition subsets of $\{0,1\}^4$ formalized in `MainTheorem.lean`.

Every statement is expressed directly on canonical upstream mathematical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- `InformationTheory.binarySymmetricChannel`, `InformationTheory.dmcExtend`, `InformationTheory.channelJointPMF`, `InformationTheory.channelOutputPMF`, and `InformationTheory.avgDecoderErrProb` (`PaperLib.InformationTheory.ChannelCapacity.Defs`)
- `InformationTheory.IsMLDecoder`, `InformationTheory.codeWordError`, `InformationTheory.decoderErrProb`, `InformationTheory.errExponent`, `InformationTheory.errExponent_antitone`, and `InformationTheory.errExponent_of_pos` (`PaperLib.InformationTheory.ChannelCoding.Basic`)
- `hammingDist` (`Mathlib.InformationTheory.Hamming`) and `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Basic`, `TauCeti.Probability.ProbabilityMassFunction.Finite`)

## Section-to-Module Mapping

| Paper Reference (`arXiv:2303.08175v2`) | Lean Module | Key Declarations (`Papers.arxiv_2303_08175`) |
| :--- | :--- | :--- |
| Section 1–2, Channel model, joint/output/posterior PMF, MAP/ML decoders, Eq. (1)–(3) | `Papers/arxiv_2303_08175/Basic.lean` | `hammingDistOn`, `bscRatio`, `bscCodeJoint`, `jointProb`, `outputProb`, `posteriorProb`, `jointProb_eq_pow_mul_bscRatio_pow`, `IsMAPDecoder`, `isMAPDecoder_iff_posterior`, `isMAPDecoder_uniform_iff_isMLDecoder`, `decoderErrProbWeighted`, `decoderErrProbWeighted_eq_sum_channelBlockCode`, `minMapErrProb`, `exists_isMAPDecoder` |
| Section 2–3, Tie set $\mathscr{T}_i$, non-tie error set $\mathscr{E}_i$, $\mathrm{P}_{\mathrm{tie}}$, $\mathrm{P}_{\mathrm{e,notie}}$, Footnote 1, Eq. (5), Eq. (14) | `Papers/arxiv_2303_08175/Basic.lean` | `tieSet`, `mem_tieSet_iff_posterior`, `noTieErrSet`, `mem_noTieErrSet_iff_posterior`, `tieProb`, `noTieErrProb`, `xorWords`, `jointProb_xorWords`, `minMapErrProb_xorWords`, `tieProb_xorWords`, `noTieErrProb_xorWords`, `noTieErrProb_le_minMapErrProb`, `minMapErrProb_le_noTieErrProb_add_tieProb`, `sum_le_mul_sum_of_forall_le` |
| Section 3.1–3.2, Tie branches $\mathcal{T}_{j\|i}$, $\mathscr{T}_{j\|i}$, $\mathcal{N}_{j\|i}$, Definitions 1–2, Propositions 1–2, Remark 3, Eq. (28)–(34) | `Papers/arxiv_2303_08175/Partition.lean` | `competingTieIndices`, `diffCoords`, `tieBranch`, `unflippableTieBranch`, `noTieBranch`, `biUnion_tieBranch_union_unflippableTieBranch_eq`, `noTieBranch_pairwiseDisjoint`, `unflippableTieBranch_uniform_eq_empty`, `unflippableTieBranch_transfers_to_tieBranch`, `sum_unflippableTieBranch_le_sum_tieBranch`, `tieProb_le_two_mul_sum_tieBranch` |
| Section 3.3, Atomic index sets $\mathcal{S}_{i,j}^{(m)}$, cumulative sets $\mathscr{S}_{i,j}^{(m)}$, threshold stage $\eta_k$, Definitions 3–4, Propositions 3–4 | `Papers/arxiv_2303_08175/AtomicPartition.lean` | `remIndices`, `atomicDiffCoords`, `cumDiffCoords`, `cumDiffCard`, `thresholdStage`, `cumDiffCard_thresholdStage_pred_le`, `tieBranchStage`, `noTieBranchStage`, `tieBranchStage_pairwiseDisjoint`, `biUnion_tieBranchStage_eq`, `noTieBranchStage_pairwiseDisjoint`, `tieBranchFiber`, `noTieBranchFiber`, `exists_repSet_tieBranchFiber_partition` |
| Section 3.4 & Appendix B, Fiber witness, cardinality & mass bounds, Proposition 9 | `Papers/arxiv_2303_08175/FiberBound.lean` | `exists_mem_noTieBranchFiber`, `jointProb_eq_of_fiber_conditions`, `mem_noTieBranchFiber_iff_agreement_and_weight`, `choose_le_card_noTieBranchFiber`, `card_tieBranchFiber_le`, `card_tieBranchFiber_le_n_mul_card_noTieBranchFiber`, `tieBranchFiber_mass_le_bscRatio_mul_n_mul_noTieBranchFiber_mass` |
| Section 1–2, Theorem 1 ($\mathrm{P}_{\mathrm{tie}} \le 2n \frac{1-p}{p} \mathrm{P}_{\mathrm{e,notie}}$ and MAP error sandwich) & uniform-prior specialization | `Papers/arxiv_2303_08175/MainTheorem.lean` | `tieBranchStage_mass_le_bscRatio_mul_n_mul_noTieBranchStage_mass`, `tieBranch_mass_le_bscRatio_mul_n_mul_noTieBranch_mass`, `tieProb_le_two_mul_bscRatio_mul_n_mul_noTieErrProb`, `minMapErrProb_bounds`, `tieProb_uniform_le_bscRatio_mul_n_mul_noTieErrProb`, `minMapErrProb_uniform_bounds`, `codebook_minMapErrProb_bounds` |
| Section 2 & 4, Remark 1 (error-exponent invariance when $\frac{\log n}{n} \to 0$) | `Papers/arxiv_2303_08175/MainTheorem.lean` | `errExponent_minMapErrProb_bounds`, `errExponent_minMapErrProb_ge_sub_logb`, `tendsto_logb_one_add_two_mul_div_atTop`, `tendsto_neg_logb_div_minMapErrProb_iff` |
| Section 2 & Appendix A, Example 1, Figure 1 & Remark 3 ($M = n = 4$ codebook with non-empty $\mathscr{T}_{2\|1}$) | `Papers/arxiv_2303_08175/MainTheorem.lean` | `exampleCode4`, `exampleCode4_injective`, `examplePrior4`, `example4_mem_tieSet_zero`, `example4_mem_unflippableTieBranch_zero_one`, `example4_probs_pos`, `example4_0111_mem_unflippableTieBranch_zero_one` |

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On Decoder Ties for the Binary Symmetric Channel with Arbitrarily Distributed Input*
- **Author(s)**: Ling-Hua Chang, Po-Ning Chen, Fady Alajaji
- **Copyright**: Copyright © 2023 Ling-Hua Chang, Po-Ning Chen, Fady Alajaji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.08175 (`arXiv:2303.08175v2`); DOI: https://doi.org/10.3390/e25040668; arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
