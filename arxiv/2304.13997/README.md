# Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral Densities from Gappy Data (`arXiv:2304.13997v1`)

Lean 4 formalization of Nils Damaschke, Volker Kühn, and Holger Nobach, *Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral Densities from Gappy Data* (`arXiv:2304.13997v1`, 2023), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical derivations, expectation formulas, bias matrices, Bessel-type linear corrections, and zero-padded DFT identities in Nils Damaschke, Volker Kühn, and Holger Nobach, *Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral Densities from Gappy Data* (`arXiv:2304.13997v1`, `Gappy_BiasFree_arXiv.tex`) hold as stated.

Minor typographical slips in the source TeX exposition do not affect any theorem statement and are resolved directly in the formalization:

1. **Section 3.3 (`Gappy_BiasFree_arXiv.tex`, line 677)**: In the auxiliary display for $D_\mathrm{y}$, the upper summation limit is printed as $N_\mathrm{x} - 1$ rather than $N_\mathrm{y} - 1$; Table 1 (line 238) and Appendix C (lines 1221–1233) confirm the intended sum $\sum_{i=0}^{N_\mathrm{y}-1} w_{\mathrm{y},i}$ (`totalWeight w_y`).
2. **Appendix B (`Gappy_BiasFree_arXiv.tex`, line 1176) and Appendix C (lines 1212–1254)**: The summation limits on $i$ are written $N_1$ to $N_2$ in intermediate display steps, with the surrounding lines (lines 1183 and 1235) explicitly defining them as $I_1 = \max(0, -k)$ and $I_2 = \min(N, N - k) - 1$ (respectively $I_2 = \min(N_\mathrm{x}, N_\mathrm{y} - k) - 1$), formalized via `validAutoLag` and `validCrossLag`.

## Source & Attribution

- **Title**: *Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral Densities from Gappy Data*
- **Author(s)**: Nils Damaschke, Volker Kühn, Holger Nobach
- **Copyright**: Copyright © 2023 Nils Damaschke, Volker Kühn, Holger Nobach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.13997 (`arXiv:2304.13997v1`); arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algebraic expansions, finite-sample expectations, bias mapping matrices, Bessel-type matrix-inversion corrections, zero-padded discrete Fourier transform (`FFT`/`IFFT`) identities, and finite-memory mean-variance decay bounds in Sections 2–3, Section 4.2, and Appendices A–C of `arXiv:2304.13997v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4.1's Monte-Carlo simulation plots (Figures 1–5, comparing numerical realizations of an order-100 autoregressive process) are empirical illustrations rather than mathematical theorem claims.

## Module Structure

- [`Papers/arxiv_2304_13997.lean`](Papers/arxiv_2304_13997/): root module exporting all paper submodules.
- [`Papers/arxiv_2304_13997/Basic.lean`](Papers/arxiv_2304_13997/Basic.lean): Section 2 definitions (`IsBinaryWeights`, `IsMaskedObservation`, `totalWeight`, `gappyMean`, `gappySampleVariance`, `autoCrossProductSum`, `autoPairWeightSum`, `gappyAutocovariance`, `crossProductSum`, `crossPairWeightSum`, `gappyCrossCovariance`, `spectralDensityFromCov`, `gappyPSD`, `gappyCrossPSD`), lag-window equivalences, `C_0 = s^2` for binary weights, and Appendix A–C algebraic expansions.
- [`Papers/arxiv_2304_13997/UnbiasedEstimation.lean`](Papers/arxiv_2304_13997/UnbiasedEstimation.lean): exact unbiasedness of the weighted mean (`integral_gappyMean_eq`), mean-estimator variance (`variance_gappyMean_eq`), sample-variance bias and Bessel correction (`integral_gappySampleVariance_eq`, `integral_correctedSampleVariance_eq`, `classical_bessel_correction`), DFT spectral unbiasedness (`integral_gappyPSD_eq_true`, `integral_gappyCrossPSD_eq_true`), finite-memory `O(1 / D)` consistency (`variance_gappyMean_le_of_finite_memory`), and a non-vacuity witness on a nontrivial weakly stationary process (`nonvacuity_unbiased_gappyMean_and_variance`).
- [`Papers/arxiv_2304_13997/AutocovarianceCorrection.lean`](Papers/arxiv_2304_13997/AutocovarianceCorrection.lean): finite-sample autocovariance bias (`autoCovarianceBias`, `integral_gappyAutocovariance_eq`), triple-weight sums (`autoTripleWeightG`, `autoTripleWeightH`), bias matrix (`autoBiasMatrix`, `integral_gappyAutocovariance_eq_matrix_mul`), Bessel-corrected autocovariance (`correctedAutocovariance`, `integral_correctedAutocovariance_eq`, `correctedAutocovariance_zero_eq_correctedSampleVariance`), full-range singularity (`autoBiasMatrix_fullRange_det_eq_zero`), and a concrete `N = 3` benchmark (`correctedAutocovariance_three_one_zero_eq`).
- [`Papers/arxiv_2304_13997/CrossCovarianceCorrection.lean`](Papers/arxiv_2304_13997/CrossCovarianceCorrection.lean): finite-sample cross-covariance bias (`crossCovarianceBias`, `integral_gappyCrossCovariance_eq`), cross triple-weight sums (`crossTripleWeightG`, `crossTripleWeightH`), cross-bias matrix (`crossBiasMatrix`, `integral_gappyCrossCovariance_eq_matrix_mul`), Bessel-corrected cross-covariance (`correctedCrossCovariance`, `integral_correctedCrossCovariance_eq`), and full-range singularity (`crossBiasMatrix_fullRange_det_eq_zero`).
- [`Papers/arxiv_2304_13997/ZeroPaddedFFT.lean`](Papers/arxiv_2304_13997/ZeroPaddedFFT.lean): circular and alias-free zero-padded linear cross-correlation identities on `ZMod L` (`invDFT_star_dft_mul_dft`, `invDFT_star_dft_mul_dft_zeroPad`) and FFT/IFFT representations of `Z_k`, `W_k`, `Z_{xy,k}`, `W_{xy,k}`, `G_{kj}`, `H_{kj}`, `G_{xy,kj}`, and `H_{xy,kj}`.
- `## Formalization Notes`: formalization notes on the source preprint.

## Main Results

| Source Result (`Gappy_BiasFree_arXiv.tex`) | Lean Declaration (`namespace Papers.arxiv_2304_13997`) |
|:--- |:--- |
| Weighted mean & unbiasedness (§2.1, Eqs. (2)–(4)) | `gappyMean`, `integral_gappyMean_eq` |
| Sample variance & double-sum expansion (§2.1, Eq. (6); App. A, Eqs. (49)–(54)) | `gappySampleVariance`, `gappySampleVariance_eq_double_sum` |
| Empirical autocovariance & lag bounds (§2.2, Eqs. (8)–(10)) | `gappyAutocovariance`, `validAutoLag_iff_bounds` |
| Zero-padded FFT/IFFT for `Z_k, W_k` (§2.2, Eqs. (11)–(12)) | `autoCrossProductSum_eq_invDFT`, `autoPairWeightSum_eq_invDFT` |
| Auto-PSD & spectral unbiasedness (§2.2, Eqs. (13)–(14)) | `gappyPSD`, `integral_gappyPSD_eq_true` |
| Empirical cross-covariance & lag bounds (§2.3, Eqs. (16)–(18)) | `gappyCrossCovariance`, `validCrossLag_iff_bounds` |
| Zero-padded FFT/IFFT for `Z_{xy,k}, W_{xy,k}` (§2.3, Eqs. (19)–(20)) | `crossProductSum_eq_invDFT`, `crossPairWeightSum_eq_invDFT` |
| Cross-PSD & spectral unbiasedness (§2.3, Eqs. (21)–(22)) | `gappyCrossPSD`, `integral_gappyCrossPSD_eq_true` |
| Mean variance & Bessel-corrected variance (§3.1, Eqs. (23)–(25), Footnote 2; App. A) | `variance_gappyMean_eq`, `integral_gappySampleVariance_eq`, `integral_correctedSampleVariance_eq`, `classical_bessel_correction` |
| Autocovariance bias & matrix `A` (§3.2, Eqs. (26)–(33); App. B) | `autoCovarianceBias`, `integral_gappyAutocovariance_eq`, `autoBiasMatrix`, `integral_gappyAutocovariance_eq_matrix_mul` |
| Zero-padded FFT/IFFT for `G_{kj}, H_{kj}` (§3.2, Eqs. (34)–(35)) | `autoTripleWeightG_eq_invDFT`, `autoTripleWeightH_eq_invDFT` |
| Corrected autocovariance `\hat{C} = A^{-1} C`, singularity, & `\hat{C}_0 = \hat{s}^2` (§3.2, Eq. (36)) | `correctedAutocovariance`, `integral_correctedAutocovariance_eq`, `autoBiasMatrix_fullRange_det_eq_zero`, `correctedAutocovariance_zero_eq_correctedSampleVariance` |
| Cross-covariance bias & matrix `A_{xy}` (§3.3, Eqs. (37)–(45); App. C) | `crossCovarianceBias`, `integral_gappyCrossCovariance_eq`, `crossBiasMatrix`, `integral_gappyCrossCovariance_eq_matrix_mul` |
| Zero-padded FFT/IFFT for `G_{xy,kj}, H_{xy,kj}` (§3.3, Eqs. (46)–(47)) | `crossTripleWeightG_eq_invDFT`, `crossTripleWeightH_eq_invDFT` |
| Corrected cross-covariance `\hat{C}_{xy} = A_{xy}^{-1} C_{xy}` & singularity (§3.3, Eq. (48)) | `correctedCrossCovariance`, `integral_correctedCrossCovariance_eq`, `crossBiasMatrix_fullRange_det_eq_zero` |
| Finite-memory `O(1 / D)` consistency bound (§4.2) | `meanEstimatorVariance_le_of_finite_memory`, `variance_gappyMean_le_of_finite_memory` |
