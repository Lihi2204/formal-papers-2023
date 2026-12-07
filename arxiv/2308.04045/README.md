# Formalization of `arXiv:2308.04045v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2308.04045v1`, August 8, 2023).

### 1. Boundary degeneracy at $\beta \in \pi \mathbb{Z}$ in Lemma 1

- **Source location**: `main.tex`, Results, Lemma 1 (lines 208–216); cf. Methods, "Proof of Lemma 1" (lines 518–522).
- **Note**: Lemma 1 states:
  > For each $\beta \in \mathbb{R}$, the parametric curve $\gamma_\beta(\theta) := (\cos(\theta), \cos(\theta+\beta), \cos(\theta+2\beta))$, $\theta \in [0, 2\pi)$, is an ellipse embedded in $\mathbb{R}^3$.

  When $\beta \in \pi \mathbb{Z}$ (in particular at $\beta = 0$, which lies inside the interval $[0, \pi/2)$ appearing in the next sentence of Lemma 1), $\sin \beta = 0$, so the linear map $\Phi_\beta : \mathbb{R}^2 \to \mathbb{R}^3$ has rank $1$ rather than $2$, its smaller singular value $\sigma_1(\beta) = \sqrt{1 - \cos(2\beta)}$ vanishes, and $\gamma_\beta$ folds the circle two-to-one onto a closed line segment of zero enclosed area (for $\beta = 0$, the segment $\{ t(1, 1, 1) : t \in [-1, 1] \}$; for general $\beta \in \pi \mathbb{Z}$, $\{ t(1, \cos\beta, 1) : t \in [-1, 1] \}$). Consequently $\gamma_\beta|_{[0, 2\pi)}$ is neither injective nor an embedded non-degenerate ellipse. Note that the Methods proof itself remarks at $\beta = 0$ that one obtains a "degenerate ellipse (a line segment) passing through the origin in the direction $[1, 1, 1]$" as the $\beta \to 0$ limiting direction of $[\sin(2\beta), 2\sin\beta, \sin(2\beta)]$.
- **Lean counterexamples** (`Papers/arxiv_2308_04045/DelayEmbedding.lean`, `Papers.arxiv_2308_04045`):
  - `range_gammaCurve_zero` and `range_gammaCurve_of_sin_eq_zero`: proves $\mathrm{range}(\gamma_0) = \{ t(1, 1, 1) : t \in [-1, 1] \}$ and $\mathrm{range}(\gamma_\beta) = \{ t(1, \cos\beta, 1) : t \in [-1, 1] \}$ whenever $\sin \beta = 0$.
  - `not_injOn_gammaCurve_zero`, `not_injOn_gammaCurve_of_sin_eq_zero`, and `not_forall_injOn_gammaCurve_Ico`: proves $\gamma_0(\pi/3) = \gamma_0(5\pi/3)$, non-injectivity on $[0, 2\pi)$ whenever $\sin \beta = 0$, and the negation of Lemma 1's universal injectivity claim over $\beta \in \mathbb{R}$.
  - `singularValues_phiMap_zero_one`, `phiMap_injective_iff_sin_ne_zero`, and `tendsto_orthAxisVec_div_sin_zero`: proves the second singular value of $\Phi_0$ is $0$, $\Phi_\beta$ is injective if and only if $\sin \beta \neq 0$, and the normalized orthogonal axis direction converges to $[1, 1, 1]$ as $\beta \to 0$.
- **Sharp repaired characterization** (`Papers/arxiv_2308_04045/DelayEmbedding.lean`):
  - Under the exact non-degeneracy hypothesis $\sin \beta \neq 0$ (i.e. $\beta \notin \pi \mathbb{Z}$): `phiMap_injective_of_sin_ne_zero`, `isClosedEmbedding_phiMap_of_sin_ne_zero`, `sphereHomeomorphRangeGamma`, `injOn_gammaCurve_Ico`, `gammaCurve_ellipse_equation`, and `mem_range_gammaCurve_iff_ellipse_eq` establish that $\gamma_\beta|_{[0, 2\pi)}$ is an injective topological embedding onto the non-degenerate ellipse in $p_\beta$ with semi-axis lengths $\sigma_1(\beta) > 0$ and $\sigma_2(\beta) > 0$, while `disjoint_range_gammaCurve_of_Icc` establishes pairwise disjointness across the full closed interval $[0, \pi/2]$ (extending $[0, \pi/2)$).

### 2. Time-dependent drift in quarter-period delay embeddings of Models M & A

- **Source location**: `main.tex`, Results, "Model M" / "Model A" and "Delay embedding with a drift in the mean and amplitude: Models M & A" (lines 110–139, 188–193; Fig. 2).
- **Note**: `Papers/arxiv_2308_04045/ModelsDelay.lean` formalizes both the constant step-drift cylinder embeddings (`modelMDelay2`, `modelMDelay3`, `modelADelay2`, including the zero-drift planar annulus image `image_modelADelay2_zero_Icc`) and the exact `forwardDelayEmbed` reconstructions along trajectories of `modelMMap d α` for general time-dependent drift $d : \mathbb{R} \to \mathbb{R}$ (`modelMDelay3TwoStep`, `injective_modelMDelay3TwoStep`, `not_injective_forwardDelayEmbed_modelMTimeSeries_two`, `injective_forwardDelayEmbed_modelMTimeSeries_three`, `injOn_forwardDelayEmbed_modelATimeSeries_two`), together with trajectory-level injectivity `injOn_trajectory_forwardDelayEmbed_modelATimeSeries_linearDrift` for the linear drift $d(t) = t/10$ of Fig. 2.

## Source & Attribution

- **Title**: *Revealing trends and persistent cycles of non-autonomous systems with operator-theoretic techniques: Applications to past and present climate dynamics*
- **Author(s)**: Gary Froyland, Dimitrios Giannakis, Edoardo Luna, Joanna Slawinska
- **Copyright**: Copyright © 2023 Gary Froyland, Dimitrios Giannakis, Edoardo Luna, Joanna Slawinska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04045 (`arXiv:2308.04045v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, idealized non-autonomous dynamical models, time-delay embedding geometry, operator-theoretic transfer/Koopman duality, data-driven Gaussian kernel and Markov transition matrices, and biorthonormal eigenfunction reconstruction framework from `main.tex` (`arXiv:2308.04045v1`).

- **Empirical sections**: The observational climate reanalysis diagnostics in `main.tex` (ERSSTv4 Indo-Pacific SST, NOAAGlobalTemp SAT, 20CRv3 South American precipitation, and the LR04 benthic $\delta^{18}\mathrm{O}$ stack) present numerical dataset plots and contain no theorem statements.
- **Note**: Lemma 1 asserts embedded ellipses for all $\beta \in \mathbb{R}$, whereas at $\beta \in \pi\mathbb{Z}$ (including $\beta = 0$) the curve collapses two-to-one onto a degenerate line segment. See [Formalization Notes](#formalization-notes) for the Lean counterexamples and sharp repaired characterization ($\sin \beta \neq 0$).

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Main declarations (`Papers.arxiv_2308_04045`) |
|:--- |:--- |:--- |
| Model M & Model A (Eq. (1), lines 105–139) | [`NonautonomousModels.lean`](Papers/arxiv_2308_04045/NonautonomousModels.lean) | `modelMMap`, `modelMVectorField`, `modelMObs`, `modelAObs`, `iterate_modelMMap`, `iterate_modelMMap_linearDrift` |
| Model F (Results, "Model F", Eq. (2), lines 141–167) | [`NonautonomousModels.lean`](Papers/arxiv_2308_04045/NonautonomousModels.lean) | `fDelta`, `fDeltaIcc`, `unitIccMeasure`, `measurePreserving_fDelta`, `condProb_switch_left_to_right`, `volume_Icc_left_inter_preimage_fDelta_Icc_left`, `volume_Icc_right_inter_preimage_fDelta_Icc_right`, `switchingWeight`, `modelFMap`, `measurePreserving_modelFMap` |
| Model F' (Methods, Eqs. (6)–(7), lines 494–508) | [`NonautonomousModels.lean`](Papers/arxiv_2308_04045/NonautonomousModels.lean) | `modelFPrimeMap`, `modelFPrimeObs`, `measurePreserving_modelFPrimeMap`, `isKoopmanEigenfunction_modelFPrimeMap_fst`, `isKoopmanEigenfunction_modelFPrimeMap_snd`, `isKoopmanEigenfunction_modelFPrimeMap_combo` |
| Takens delay embeddings & Models M & A (lines 181–193; Fig. 2) | [`ModelsDelay.lean`](Papers/arxiv_2308_04045/ModelsDelay.lean) | `delayEmbed`, `forwardDelayEmbed`, `modelMDelay2`, `not_injective_modelMDelay2`, `modelMDelay3`, `injective_modelMDelay3`, `modelMDelay3TwoStep`, `injective_modelMDelay3TwoStep`, `not_injective_forwardDelayEmbed_modelMTimeSeries_two`, `injective_forwardDelayEmbed_modelMTimeSeries_three`, `modelADelay2`, `injOn_modelADelay2`, `injOn_forwardDelayEmbed_modelATimeSeries_two`, `injOn_trajectory_forwardDelayEmbed_modelATimeSeries_linearDrift`, `image_modelADelay2_zero_Icc` |
| Frequency-switching embedding & Lemma 1 (Eq. (3), Proof in Methods, lines 195–250, 510–528) | [`DelayEmbedding.lean`](Papers/arxiv_2308_04045/DelayEmbedding.lean) | `gammaCurve`, `phiMap`, `gammaCurve_eq_phiMap`, `ellipsePlane`, `inf_ellipsePlane_eq_span_pivotAxis`, `singularValues_phiMap_zero`, `singularValues_phiMap_one`, `phiMap_injective_iff_sin_ne_zero`, `sphereHomeomorphRangeGamma`, `injOn_gammaCurve_Ico`, `range_gammaCurve_of_sin_eq_zero`, `not_forall_injOn_gammaCurve_Ico`, `tendsto_orthAxisVec_div_sin_zero`, `disjoint_range_gammaCurve_of_Icc`, `singularValues_phiMap_zero_eq_one_iff_of_mem_Icc`, `ellipseArea_le_three_halves_pi`, `ellipseArea_lt_of_mem_Icc_ne`, `disjoint_sampledBursts_of_Ioc` |
| Transfer/Koopman duality, kernel `S` (Eq. (4)), Markov matrix `P` (Eq. (5)), block spectral separation (lines 252–282, 377–381) | [`TransferKernel.lean`](Papers/arxiv_2308_04045/TransferKernel.lean) | `transferL2`, `transferL2_eq_koopmanL2CLM_inv`, `transferL2_eigenfunction_of_koopman_eigenfunction`, `kthNeighborDist`, `kthNeighborDist_pos_of_injective`, `kernelMatrix`, `kernelMatrix_lt_one_iff_of_pos`, `kernelMatrix_transpose_eq_self_of_zero`, `transitionMatrix`, `transitionMatrix_mem_rowStochastic`, `transitionMatrix_mulVec_one`, `transitionMatrix_eq_one_of_norm_eq_one`, `existsUnique_stationaryDist_transitionMatrix`, `hasEigenvalue_fromBlocks_zero_iff`, `endToEnd_pipeline_witness` |
| Reconstruction of observables by projection onto eigenfunctions (Methods, lines 531–539) | [`ProjectionReconstruction.lean`](Papers/arxiv_2308_04045/ProjectionReconstruction.lean) | `conjInner`, `conjInner_eq_zero_of_eigenvectors`, `rankOneProj`, `rankOneProj_mul_self`, `IsBiorthonormal`, `rankRProj`, `rankRProj_mul_self_of_isBiorthonormal`, `range_rankRProj_eq_span_of_isBiorthonormal`, `reconstructObs`, `reconstructObs_rankRProj_eq_sum`, `IsConjClosedPair`, `reconstructObs_im_eq_zero_of_isConjClosedPair` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system \
  Papers.arxiv_2308_04045.NonautonomousModels \
  Papers.arxiv_2308_04045.ModelsDelay \
  Papers.arxiv_2308_04045.DelayEmbedding \
  Papers.arxiv_2308_04045.ProjectionReconstruction \
  Papers.arxiv_2308_04045.TransferKernel
lake exe axioms --module Papers.arxiv_2308_04045.TransferKernel
```
