# Set Learning for Accurate and Calibrated Models (`arXiv:2307.02245v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, algorithms, lemmas, propositions, and
theorems from Lukas Muttenthaler, Robert A. Vandermeulen, Qiuyi Zhang, Thomas Unterthiner, and
Klaus-Robert Müller, *Set Learning for Accurate and Calibrated Models* (`arXiv:2307.02245v4`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Set Learning for Accurate and Calibrated Models*
- **Author(s)**: Lukas Muttenthaler, Robert A. Vandermeulen, Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller
- **Copyright**: Copyright © 2023 Lukas Muttenthaler, Robert A. Vandermeulen, Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.02245 (`arXiv:2307.02245v4`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, probability construction, lemma, proposition, and
theorem in the compiled LaTeX source (`main.tex`, `arXiv:2307.02245v4`)
is formalized and proved in Lean 4 under standard Lean axioms. Empirical benchmark evaluations,
training curves, and Appendix A JAX code listings are outside the scope of the mathematical
formalization. No formalization notes were found in the compiled theoretical statements (see
`## Formalization Notes`).

## Module Map

| Paper item | Source label / section | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| OKO sampling & risks | , ,  | `Papers/arxiv_2307_02245/OkoLoss.lean` | `okoDatasetSamplePMF`, `okoPopSamplePMF`, `okoSoftLoss`, `okoHardLoss`, `okoExpectedSoftRisk`, `okoExpectedHardRisk` |
| Error re-weighting & batch-balancing | , , Appendix B.3 Proposition | `Papers/arxiv_2307_02245/BatchBalancing.lean` | `batchBalancedIndexPMF`, `reweightedBatchRisk`, `exists_pos_expected_reweighted_eq_batchBalanced`, `exists_pos_expected_reweightedScaled_eq_batchBalanced` |
| Relative cross-entropy & calibration | , , ,  | `Papers/arxiv_2307_02245/RelativeCrossEntropy.lean` | `relativeCrossEntropy`, `hardRelativeCrossEntropyReal`, `relativeCrossEntropy_pure_left_nonneg`, `hardRelativeCrossEntropyReal_nonneg`, `IsCalibratedPredictor`, `integral_hardRelativeCrossEntropyReal_eq_zero`, `pmf_expected_hardRelativeCrossEntropyReal_eq_zero` |
| Logit-shift equivalence & toy 16-term risk | , ,  | `Papers/arxiv_2307_02245/ToySetting.lean` | `exists_zero_first_coord_softmax_sum_eq`, `toyJointPMF`, `toyOkoSamplePMF`, `toyRiskPoly`, `okoExpectedHardRisk_toyOkoSamplePMF_eq_toyRiskPoly` |
| Toy low-entropy minimizer & limits | ,  | `Papers/arxiv_2307_02245/ToyMinimizer.lean` | `exists_isMinOn_okoExpectedHardRisk_toy`, `tendsto_softmax_of_isMinOn_okoExpectedHardRisk_toy` |
| Memorized matrix risks & derivation | , ,  | `Papers/arxiv_2307_02245/MemorizedRisks.lean` | `oddLabelSets`, `okoMatrixSoftRisk`, `okoMatrixHardRisk`, `okoExpectedSoftRisk_pop_memorized`, `okoExpectedHardRisk_pop_memorized` |
| Support lemma & single-entry minima | ,  | `Papers/arxiv_2307_02245/LossLandscape.lean` | `supportLossSum`, `strictConvexOn_and_existsUnique_isMinOn_supportLossSum`, `strictConvexOn_and_existsUnique_isMinOn_okoMatrixHardRisk_entry`, `strictConvexOn_and_existsUnique_isMinOn_okoMatrixSoftRisk_entry` |
| Invariant manifold & GD divergence |  | `Papers/arxiv_2307_02245/GradientDivergence.lean` | `symLogitEuclid`, `gradient_hardRiskEuclid_symLogit`, `gdIter_symLogit_divergence`, `exists_gdIter_okoMatrixHardRisk_tendsto` |
