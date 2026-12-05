# Broadcasting with Random Matrices (`arXiv:2302.11657v1`)

## Source & Attribution

- **Title**: *Broadcasting with Random Matrices*
- **Author(s)**: Charilaos Efthymiou, Kostas Zampetakis
- **Copyright**: Copyright © 2023 Charilaos Efthymiou, Kostas Zampetakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.11657 (`arXiv:2302.11657v1`); arXiv cs.DM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes in Lean 4 (`namespace Papers.arxiv_2302_11657`) the mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs of Charilaos Efthymiou and Kostas Zampetakis, *"Broadcasting with Random Matrices"* (`arXiv:2302.11657v1`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass`.

The paper determines the exact Kesten–Stigum reconstruction threshold $\Delta_{\mathrm{KS}}(\beta, \phi)$ for tree broadcasting with i.i.d. random two-state spin-glass matrices $M_e(\beta, J_e)$, establishes its coincidence with the regular $\Delta$-ary and Galton–Watson tree spin-glass reconstruction thresholds (including the Edwards–Anderson Gaussian case $\Delta_{\mathrm{EA}}(\beta)$), and combines Guerra–Toninelli (2004) with the Gaussian extensions of Coja-Oghlan–Efthymiou–Jaafari–Kang–Kapetanopoulos (2018, Corollary 1.5) — carried explicitly in Lean as `EAGraphLocalWeakConvergenceConjecture` and `EAGraphSupercriticalTransferConjecture` — to deduce $d_{\mathrm{recon}}(\beta) = d_{\mathrm{cond}}(\beta) = \Delta_{\mathrm{EA}}(\beta)$ for the diluted Edwards–Anderson spin glass on $G(n, d/n)$.

---

## Module Map

### Paper Modules (`Papers/arxiv_2302_11657/`)

| Module | Role |
|---|---|
| [`Papers/arxiv_2302_11657.lean`](Papers/arxiv_2302_11657/) | Umbrella module re-exporting all eight paper submodules |
| [`TreeGibbs.lean`](Papers/arxiv_2302_11657/TreeGibbs.lean) | Finite-tree path/LCA combinatorics, exact tree partition functions, single-edge Markov transitions, and edge-cut weight factorizations |
| [`BroadcastingSpectrum.lean`](Papers/arxiv_2302_11657/BroadcastingSpectrum.lean) | Deterministic and random-matrix broadcasting (`sec:IndProdEquiv` bridge), Kesten–Stigum tensor $\Xi$, and Appendix B Klein-four spectrum (`ob:LinearSpec`, `lem:CommuteEL`) |
| [`TreeInfluences.lean`](Papers/arxiv_2302_11657/TreeInfluences.lean) | Section 3 (`sec:TreeRecurInf`) pinned Gibbs marginals, belief-propagation recursions $F_\Delta, H_\Delta$, edge influences $\Gamma_e, \widehat{\Gamma}_e$, and `cl:WhatIsGamma` |
| [`PairwiseInfluence.lean`](Papers/arxiv_2302_11657/PairwiseInfluence.lean) | Section 3 pairwise conditional total-variation influence bound (`thrm:PairwiseInfluenceBound`) |
| [`DownCoupling.lean`](Papers/arxiv_2302_11657/DownCoupling.lean) | Sections 6–7 and Appendix C down-up chain, Bayes identities, `lem:UpDwnUpperBound`, `lem:NoClue`, hybrid interpolation (`lemma:UpDownBoundInterpol`, `pro:HammingPlusWorstCaseBoundUPDown`), and `prop:UpDownDistance` |
| [`NonReconstruction.lean`](Papers/arxiv_2302_11657/NonReconstruction.lean) | Section 5 non-uniform tree bound (`thrm:ReconBoundNonUniform`), Markov $L^2$-to-$L^1$ decay, and $\Delta$-ary non-reconstruction |
| [`Reconstruction.lean`](Papers/arxiv_2302_11657/Reconstruction.lean) | Sections 9–12 second-moment TV lower bound (`lem:LowerTV`, `lem:YuvalSecSpin`, `thm:TVtoSecond`), spin correlation factorizations (`lem:ExpSigma`, `lem:ExpSigmaSigma`), `def:DefOfFlipMaj`, `prop:RatioOfFh`, `lem:lowerBoundDtree`, and $\Delta$-ary reconstruction |
| [`GaltonWatsonAndGraph.lean`](Papers/arxiv_2302_11657/GaltonWatsonAndGraph.lean) | Section 2 (`thrm:GeneralDeltary`, `cor:EAIsingDeltaAry`), Sections 8 & 13 (`thrm:GeneralGWtree`, `cor:EAIsingGW`), and Section 2.2 (`thrm:DcondValueEAIsingG`, `eaCondThreshold_le_eaGraphReconThreshold`, and conditional $d_{\mathrm{recon}}(\beta) = d_{\mathrm{cond}}(\beta)$) |

### Upstream Diluted Spin-Glass Foundations (`PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/`)

- [`PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/Defs.lean): Canonical indicator spin-glass Gibbs measures, sphere conditional laws and total variation, random-matrix spin-glass channels, Kesten–Stigum thresholds (`ksThreshold`, `eaThreshold`), Ulam–Harris finite tree graphs, Galton–Watson reconstruction (`GWSpinGlassReconstruction`), and diluted Edwards–Anderson quantities on $G(n, d/n)$ (`EAGraphReconstruction`, `eaGraphReconThreshold`, `eaCondThreshold`).
- [`PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/HighTempExpansion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/HighTempExpansion.lean), [`FreeEnergySplit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/FreeEnergySplit.lean), [`InterpolationCarrier.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/InterpolationCarrier.lean), [`SubcriticalFreeEnergy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/SubcriticalFreeEnergy.lean), [`TaylorExpansionUpper.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/TaylorExpansionUpper.lean), [`ReplicaSymmetryInterpolation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/ReplicaSymmetryInterpolation.lean): Unconditional high-temperature expansion, Efron–Stein concentration, Hubbard–Stratonovich second-moment bound, Guerra–Toninelli replica-symmetric interpolation, and $t = 0$ multilinear Taylor upper bound for the diluted Edwards–Anderson free energy.
- [`PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/PhaseThresholds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StatisticalMechanics/DilutedSpinGlass/PhaseThresholds.lean): Base-case, parameter-sharpness, and non-degenerate ground-witness theorems, the Guerra–Toninelli (2004) condensation threshold identity (`guerraToninelli_diluted_spinGlass_condensation`) proved unconditionally under standard Lean axioms, explicit open-extension conjecture predicates (`EAGraphLocalWeakConvergenceConjecture` and `EAGraphSupercriticalTransferConjecture`), and conditional threshold corollaries.

---

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2302.11657v1`) | Lean Declaration(s) |
|---|---|
| Def `def:DetermReconstruction`, `\eqref{def:DetermDeltaKS}` | `DetermReconstruction`, `determBroadcastMeasure`, `determDeltaKS` |
| Def `def:RandomReconstruction` | `RandomMatrixReconstruction`, `randomMatrixBroadcastMeasure`, `randomMatrixReconstruction_spinGlass_iff` |
| `\eqref{def:MatrixXi}`, `\eqref{def:GlassDeltaKS}`, `\eqref{eq:DeltaKSBPhi}` | `matrixXi`, `orthoMarginalsSubspace`, `generalDeltaKS`, `ProbabilityTheory.ksThreshold`, `generalDeltaKS_spinGlass_eq` |
| `\eqref{def:SpinGlass}`, Appendix A (`sec:IndProdEquiv`) | `ProbabilityTheory.spinGlassGibbsMeasure`, `prodSpinGlassGibbsMeasure`, `prodSpinGlassGibbsMeasure_eq_spinGlassGibbsMeasure`, `randomMatrixBroadcastMeasure_spinGlass_eq` |
| Theorem `thrm:GeneralDeltary` | `generalDeltaAry_reconstruction_and_nonReconstruction` (`deltaAry_nonReconstruction`, `deltaAry_reconstruction`) |
| Corollary `cor:EAIsingDeltaAry` | `eaIsingDeltaAry_reconstruction_and_nonReconstruction` |
| Def `def:GWRandomRecon`, Theorem `thrm:GeneralGWtree` | `ProbabilityTheory.GWSpinGlassReconstruction`, `gw_nonReconstruction`, `gw_reconstruction`, `generalGWTree_reconstruction_and_nonReconstruction` |
| Corollary `cor:EAIsingGW` | `eaIsingGWTree_reconstruction_and_nonReconstruction` |
| Theorem `thrm:DcondValueEAIsingG` | `eaCondThreshold_eq_eaThreshold` |
| Def `def:GnpRecon`, Section 2.2 Theorem ($d_{\mathrm{recon}}(\beta) = d_{\mathrm{cond}}(\beta)$) | `ProbabilityTheory.EAGraphReconstruction`, `ProbabilityTheory.eaGraphReconThreshold`, `eaCondThreshold_le_eaGraphReconThreshold`, `eaGraphReconThreshold_eq_eaCondThreshold`, `eaGraph_reconstruction_and_nonReconstruction` |
| Section 3 (`sec:TreeRecurInf`), `\eqref{eq:DefOfR}`, `\eqref{def:OfGammae}`, `\eqref{eq:defSignedGamma}` | `condPinnedSpinGlassMeasure`, `rootMarginalRatio`, `treeRatioRecursionF`, `treeLogRatioRecursionH`, `rootMarginalRatio_eq_treeRatioRecursionF`, `log_rootMarginalRatio_eq_treeLogRatioRecursionH`, `edgeInfluence`, `signedEdgeInfluence`, `abs_signedEdgeInfluence` |
| Claim `cl:WhatIsGamma` (`\eqref{eq:whatisgamma}`), Theorem `thrm:PairwiseInfluenceBound` | `sup_abs_partialDeriv_treeLogRatioRecursionH`, `condVertexLaw`, `extendPinning`, `pairwiseInfluenceBound` |
| Theorem `thrm:ReconBoundNonUniform` | `nonUniform_sphereTV_sq_le`, `nonUniform_sphereTV_le` |
| Lemma `lem:UpDwnUpperBound`, Proposition `prop:UpDownDistance` | `downUpRootLaw`, `downUpTV`, `downUpTV_eq_expected_sq`, `sphereTV_sq_le_downUpTV`, `sphereTV_le_sqrt_downUpTV`, `downUpTV_le_sum_prod_sq` |
| Lemma `lem:NoClue`, Prop `pro:HammingPlusWorstCaseBoundUPDown`, Lemma `lemma:UpDownBoundInterpol` | `IsSphereCoupling`, `downUpTV_le_coupling_integral`, `interpolatingSeq`, `downUpTV_le_interpolatingSeq`, `downUpTV_le_hamming_mul_worstCase` |
| Lemma `lem:LowerTV`, Lemma `lem:YuvalSecSpin`, Theorem `thm:TVtoSecond`, `\eqref{eq:GWTVtoSecond}` | `condRootGivenStat`, `expected_condRootDiff_abs_le_sphereTV`, `expected_condRootDiff_sq_le_sphereTV`, `sq_expected_diff_le_secondMoment`, `secondMoment_sphereTV_lowerBound`, `gw_secondMoment_sphereTV_lowerBound` |
| Lemma `lem:ExpSigma`, Lemma `lem:ExpSigmaSigma`, Def `def:DefOfFlipMaj`, Prop `prop:RatioOfFh`, Lemma `lem:lowerBoundDtree` | `condSpinExp_eq_prod_signedEdgeInfluence`, `twoPointSpinCorr_eq_prod_signedEdgeInfluence`, `flippedMajorityVote`, `flippedMajorityVote_expected_diff`, `flippedMajorityVote_expected_sq`, `deltaAry_flippedMajorityVote_ratio_ge` |
| Observation `ob:LinearSpec`, Lemma `lem:CommuteEL` | `kleinFourMatrix`, `kleinFourEigenvalues`, `kleinFourEigenvector`, `kleinFourMatrix_mulVec_eigenvector`, `kleinFourMatrix_charpoly`, `kleinFour_eigenvalue_expectation_commute` |

---

## Conditional Hypotheses

- **Explicit conjecture / open-extension hypothesis binders:**
  - `ProbabilityTheory.EAGraphLocalWeakConvergenceConjecture` (explicit hypothesis of `eaCondThreshold_le_eaGraphReconThreshold`, `eaGraphReconThreshold_eq_eaCondThreshold`, and `eaGraph_reconstruction_and_nonReconstruction`): Coja-Oghlan et al. (2018, *Commun. Math. Phys.* 359, 603–698, Corollary 1.5) prove replica-symmetric local weak convergence for finite strictly positive weight sets $\Psi$ and the Bethe variational condensation threshold; because `arXiv:2302.11657v1` Section 2.2 invokes it for continuous unbounded Gaussian $\mathcal{N}(0, 1)$ couplings and the real-analyticity condensation threshold `eaCondThreshold` without proving the extension, that local weak convergence transfer is carried as an explicit `Prop` hypothesis rather than an axiom.
  - `ProbabilityTheory.EAGraphSupercriticalTransferConjecture` (explicit hypothesis of `eaGraphReconThreshold_eq_eaCondThreshold` and `eaGraph_reconstruction_and_nonReconstruction`; not required by `eaCondThreshold_le_eaGraphReconThreshold`): Coja-Oghlan et al. (2018, *Commun. Math. Phys.* 359, 603–698, Corollary 1.5) prove supercritical transfer for finite strictly positive weight sets $\Psi$, the Bethe variational condensation threshold, and $\limsup_{n \to \infty}$; because `arXiv:2302.11657v1` Section 2.2 invokes it for continuous unbounded Gaussian $\mathcal{N}(0, 1)$ couplings, `eaCondThreshold`, and $\liminf_{n \to \infty}$-based `EAGraphReconstruction` without proving the extension, that supercritical transfer is carried as an explicit `Prop` hypothesis rather than an axiom.

---

## Formalization Notes

None.
