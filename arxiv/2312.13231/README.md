# Random Matrices and the Free Energy of Ising-Like Models with Disorder

## Formalization Notes

### 1. Fourier Matrix Ordering in the Skew-Circulant Spectral Decomposition (Section 2.3, Eqs. (16)–(17))

- **Source location**: `arXiv:2312.13231v1` (`scipost_submission.tex`, Section 2.3, Eqs. (16)–(17)).
- **Note**: With the paper's definitions
  $$G_{i,j} = \frac{1}{\sqrt{M}}\,\omega^{i(j + 1/2)}, \qquad \lambda_{h,i} = \omega^{i + 1/2}, \qquad \omega = \exp\!\left(\frac{2\pi \mathrm{i}}{M}\right),$$
  the $(i, j)$-entry of $G\,\mathrm{diag}(\lambda_h)\,G^\dagger$ is
  $$\frac{1}{M}\sum_{r=0}^{M-1} \omega^{i(r + 1/2)} \omega^{r + 1/2} \omega^{-j(r + 1/2)} = \frac{1}{M}\sum_{r=0}^{M-1} \omega^{(i - j + 1)(r + 1/2)} = \delta_{i+1,\,j} - \delta_{i,\,M-1}\delta_{j,\,0} = (h^\top)_{i,j} = (h^{-1})_{i,j},$$
  rather than $h_{i,j} = \delta_{i-1,\,j} - \delta_{i,\,0}\delta_{j,\,M-1}$. Similarly, $G\,\mathrm{diag}(\lambda_S)\,G^\dagger = S^\top$.
- **Lean counterexample & repaired decomposition** (in [`SkewCirculant.lean`](Papers/arxiv_2312_13231/SkewCirculant.lean)):
  - Counterexample at $M = 2$: `Papers.arxiv_2312_13231.skewFourierG_two_mul_diagonal_ne_shift` proves
    `skewFourierG 2 * Matrix.diagonal (skewShiftEig 2) * (skewFourierG 2)ᴴ ≠ (skewShift 2).map Complex.ofReal`.
  - Transpose identity: `Papers.arxiv_2312_13231.skewFourierG_mul_diagonal_mul_conjTranspose_shift` proves
    `skewFourierG M * Matrix.diagonal (skewShiftEig M) * (skewFourierG M)ᴴ = ((skewShift M)ᵀ).map Complex.ofReal`.
  - Corrected forward decomposition: `Papers.arxiv_2312_13231.skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self` proves
    `((skewFourierG M)ᵀ)ᴴ * Matrix.diagonal (skewCirculantEig v) * (skewFourierG M)ᵀ = (skewCirculant v).map Complex.ofReal`
    for every $M > 0$ and $v : \mathrm{Fin}\,M \to \mathbb{R}$. Because $G^\top$ is unitary (`skewFourierG_transpose_mul_conjTranspose`), this preserves the determinant, trace, and eigenvalue identities in Eqs. (18)–(24) unchanged.

### 2. Coupling-Strength Variance Rescaling Prefactor (Section 5, Eq. (62))

- **Source location**: `arXiv:2312.13231v1` (`scipost_submission.tex`, Section 5, Eq. (62)).
- **Note**: Under the rescaling substitution $S \mapsto (\sqrt{2\sigma^2})^{-1} S$ (equivalently $S_{\mathrm{old}} = \sqrt{2\sigma^2}\, S_{\mathrm{new}}$) in the $M$-dimensional Gaussian integral of Eq. (32), the volume element $\mathrm{d}[S]$ contributes a Jacobian factor $(2\sigma^2)^{M/2}$. Combined with the original normalization $(2\pi\sigma^2)^{-M/2}$, the factor $(2\sigma^2)^{M/2}$ cancels, yielding the right-hand-side prefactor $\pi^{-M/2}$ rather than $(2\pi\sigma^2)^{-M/2}$.
- **Lean formalization** (in [`ScalingAndCLT.lean`](Papers/arxiv_2312_13231/ScalingAndCLT.lean)):
  - `Papers.arxiv_2312_13231.couplingRescaledGaussianIntegral_eq` proves the exact change-of-variables identity with the repaired right-hand-side prefactor $\pi^{-M/2}$.

### 3. Eigenvalue Integral Formulation and Half-Spectrum Jacobian (Section 3, Eqs. (32)–(37))

- **Source location**: `arXiv:2312.13231v1` (`scipost_submission.tex`, Section 3, Eqs. (32)–(37)).
- **Note**: Between Eqs. (32) and (37), the paper remarks that the change of variables from the $M$ real skew-circulant entries $(S_0, \ldots, S_{M-1}) \in \mathbb{R}^M$ to the $M/2$ independent complex eigenvalues $\lambda_{S,0}, \ldots, \lambda_{S,M/2-1} \in \mathbb{C}^{M/2}$ has Jacobian unity. For even $M$, identifying $\mathbb{C}^{M/2} \cong \mathbb{R}^M$ via real and imaginary parts yields a real linear map $T$ satisfying $T^\top T = (M/2)\,I_M$, whose exact Jacobian determinant is $|\det T| = (M/2)^{M/2}$ rather than $1$.
- **Lean formalization**:
  - In [`SkewCirculant.lean`](Papers/arxiv_2312_13231/SkewCirculant.lean), `Papers.arxiv_2312_13231.abs_det_halfSpectrumRealMatrix` proves the true Jacobian $|\det T| = (M/2)^{M/2}$ (using `halfSpectrumRealMatrix_transpose_mul_self`).
  - In [`CharacteristicFunction.lean`](Papers/arxiv_2312_13231/CharacteristicFunction.lean), `Papers.arxiv_2312_13231.skewCirculant_complex_gaussian_integral` starts directly from the properly normalized $\mathbb{C}^{M/2}$ eigenvalue Gaussian integral (Eq. (37)) to establish the characteristic function formula in Eq. (50).

## Source & Attribution

- **Title**: *Random Matrices and the Free Energy of Ising-Like Models with Disorder*
- **Author(s)**: Nils Gluth, Thomas Guhr, Alfred Hucht
- **Copyright**: Copyright © 2023 Nils Gluth, Thomas Guhr, Alfred Hucht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.13231 (`arXiv:2312.13231v1`); DOI: https://doi.org/10.21468/SciPostPhys.17.4.122; SciPost Phys. 17, 122 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, exact analytical identities, probabilistic
cumulant and limit theorems, scaling regime classifications, and distribution-approximation
formulas of `arXiv:2312.13231v1` in namespace `Papers.arxiv_2312_13231`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized analytical results**: Sections 2.1, 2.3, 2.4, 3, 4 (4.1–4.2), 5 (5.1–5.2),
  6.1, 6.2.1, 6.2.2, 7, and Appendices A–C.
- **Scope boundary for numerical sections**: The paper's Monte Carlo sampling, numerical Fourier
  quadrature plots, and empirical parameter fits in Sections 6.2–7 are represented via their
  exact mathematical definitions and theorems: the half-line real-part Fourier integral reduction
  (Eq. (90)), the reflected log-normal density and moments (Eqs. (91)–(95)), the four-cumulant
  Gram–Charlier approximation (Eqs. (96), (110)–(113)), and the discrete Kullback–Leibler,
  Jensen–Shannon, and Hellinger similarity measures (Eqs. (97)–(100)) bridged to Mathlib's
  measure-theoretic divergences.

## Canonical Mathematical Carriers

- **Matrices & spectral theory**: `Matrix (Fin M) (Fin M) ℝ`, `Matrix (Fin M) (Fin M) ℂ`,
  `Matrix.det`, `Matrix.trace`, `Module.End.HasEigenvalue`
- **Special functions**:
  - `Complex.kummerM` (`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer`)
  - `Real.besselI` (`TauCeti.Analysis.SpecialFunctions.BesselI`), `Complex.besselJ`
    (`Mathlib.Analysis.SpecialFunctions.Bessel`)
  - `Real.upperIncompleteGamma`
    (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`)
  - `Real.digamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Real`), `Complex.polygamma`,
    `Real.polygamma` (`PaperLib.Analysis.SpecialFunctions.Polygamma`),
    `Real.eulerMascheroniConstant` (`Mathlib.NumberTheory.Harmonic.EulerMascheroni`)
- **Probability, cumulants & CLT**:
  - `ProbabilityTheory.cumulant` (`PaperLib.Probability.Moments.Cumulant`)
  - `ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib`,
    `ProbabilityTheory.isLindebergArray_mul_of_identDistrib`
    (`PaperLib.Probability.CentralLimitTheorem.LindebergFeller`)
  - `MeasureTheory.Measure.infinitePi` (`Mathlib.Probability.ProductMeasure`),
    `ProbabilityTheory.iIndepFun_infinitePi` (`Mathlib.Probability.Independence.InfinitePi`)
  - `TauCeti.Probability.logNormalPDFReal`, `TauCeti.Probability.logNormalMeasure`
    (`TauCeti.Probability.Distributions.LogNormal.Basic`)
  - `Polynomial.hermite` (`Mathlib.RingTheory.Polynomial.Hermite.Basic`)
- **Information-theoretic divergences**:
  - `InformationTheory.klDiv` (`Mathlib.InformationTheory.KullbackLeibler.Basic`)
  - `InformationTheory.jensenShannonDiv`
    (`PaperLib.InformationTheory.KullbackLeibler.JointConvexity`)
  - `InformationTheory.hellingerSq`
    (`PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds`)

## Section-to-Module Mapping

| Paper Section | Equations | Module (`Papers/arxiv_2312_13231/...`) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 2.1 (2D Ising cylinder & critical `Q`) | Eqs. (1)–(8) | [`SkewCirculant.lean`](Papers/arxiv_2312_13231/SkewCirculant.lean) | `isingCylinderHamiltonian`, `isingPartitionFunction`, `IsCriticalCoupling`, `isingDisorderFreeEnergy`, `isingCriticalQ`, `norm_skewCirculantEig_isingCriticalQGen`, `isingCriticalQ_orthogonal`, `norm_eq_one_of_hasEigenvalue_isingCriticalQ` |
| Sec. 2.3 (Skew-circulant matrices & Jacobian) | Eqs. (14)–(24) | [`SkewCirculant.lean`](Papers/arxiv_2312_13231/SkewCirculant.lean) | `skewCirculant`, `skewShift`, `skewShift_pow_dim`, `skewCirculant_eq_sum_pow`, `skewFourierG`, `skewCirculantEig`, `skewFourierG_transpose_conjTranspose_mul_diagonal_mul_self`, `det_skewCirculant_eq_prod_normSq`, `trace_skewCirculant_mul_conjTranspose_eq_two_sum_normSq`, `abs_det_halfSpectrumRealMatrix` |
| Sec. 2.4 & Sec. 3 (Olver `𝐌` & characteristic function) | Eqs. (25)–(50), (89) | [`CharacteristicFunction.lean`](Papers/arxiv_2312_13231/CharacteristicFunction.lean) | `olverM`, `kummerM_eq_gamma_mul_olverM`, `olverM_ode`, `olverM_kummer_transform_general`, `angular_gaussian_integral_eq_besselI`, `angular_gaussian_integral_unit_eq_besselJ`, `radial_laplace_besselI_integral`, `modeCharFun`, `skewCirculantCharFun`, `single_mode_complex_gaussian_integral`, `skewCirculant_complex_gaussian_integral`, `skewCirculantCharFun_zero`, `skewCirculantCharFun_neg` |
| Sec. 4 (Cumulants & CGF of log-determinant) | Eqs. (51)–(53), (65)–(67) | [`Cumulants.lean`](Papers/arxiv_2312_13231/Cumulants.lean) | `olverMParamDeriv`, `realModeCGF`, `modeCGF`, `rescaledCumulant`, `freeEnergyCumulant`, `modeGaussianMeasure`, `modeLogNormSq`, `cgf_modeLogNormSq_eq_realModeCGF`, `cumulant_modeLogNormSq_eq_rescaledCumulant`, `cumulant_pi_modeLogNormSq_eq_freeEnergyCumulant` |
| Secs. 4.1–4.2 & Apps. A–B (Closed-form `κ₁` & small-`x` asymptotics) | Eqs. (54)–(61), (68), (79), (96)–(109) | [`CumulantAsymptotics.lean`](Papers/arxiv_2312_13231/CumulantAsymptotics.lean) | `rescaledCumulant_one`, `freeEnergyCumulant_one`, `tendsto_upperIncompleteGamma_zero_add_log_add_eulerMascheroni`, `upperIncompleteGamma_zero_lt_exp_neg`, `abs_upperIncompleteGamma_zero_sub_linear_le`, `rescaledCumulant_eq_polygamma_add_logOlver`, `rescaledCumulant_two`, `rescaledCumulant_three`, `rescaledCumulant_four`, `tendsto_rescaledCumulant_nhdsGT_zero` |
| Secs. 5 & 6.2.1 (Scaling regimes, CLT & half-line Fourier integral) | Eqs. (62)–(84), (88)–(90) | [`ScalingAndCLT.lean`](Papers/arxiv_2312_13231/ScalingAndCLT.lean) | `couplingRescaledGaussianIntegral_eq`, `scaledSigma`, `scaledSkewCirculantCharFun_eq_skewCirculantCharFun`, `identDistrib_modeLogNormSqAt`, `rescaledCumulant_two_pos`, `tendstoInDistribution_freeEnergy_standardized`, `tendsto_charFun_freeEnergy_standardized`, `tendsto_scaledRescaledCumulant_one_add_log_add_eulerMascheroni`, `abs_scaledFreeEnergyCumulant_one_sub_asymptotic_le`, `tendsto_scaledFreeEnergyCumulant_div_polygamma_of_neg`, `tendsto_scaledFreeEnergyCumulant_two_div_of_neg`, `tendsto_scaledFreeEnergyCumulant_one_of_pos`, `posRegimeCumulantExponent_classification`, `freeEnergyDensity_integral_eq_halfLine` |
| Secs. 6.1, 6.2.2, 7 & App. C (Log-normal, Gram–Charlier & divergences) | Eqs. (87), (91)–(100), (110)–(113) | [`ApproximationAndSimilarity.lean`](Papers/arxiv_2312_13231/ApproximationAndSimilarity.lean) | `cumulantRatioExponent`, `tendsto_rpow_cumulantRatioExponent_atTop`, `reflectedLogNormalPDF`, `reflectedLogNormalPDF_eq_inv_mul_logNormalPDFReal`, `integral_reflectedLogNormalPDF`, `integral_mul_id_reflectedLogNormalPDF`, `integral_sq_sub_mean_reflectedLogNormalPDF`, `tendsto_reflectedLogNormalPDF_gaussian`, `gramCharlierApprox4`, `gramCharlierApprox4_eq_iteratedDeriv`, `gramCharlierApprox4_eq_standardized`, `discreteKLDiv_eq_klDiv`, `ofReal_discreteJSD_eq_jensenShannonDiv`, `discreteHellinger_eq_sqrt_half_hellingerSq`, `discreteJSD_le_log_two`, `discreteHellinger_le_one` |
