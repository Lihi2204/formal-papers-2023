# Normalized Gompertz Wavelets and Their Application (`arXiv:2307.01867`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Grzegorz Rządkowski, *"Normalized Gompertz wavelets and their application"* (`arXiv:2307.01867`, `Gompertz_G_Rzadkowski.tex`).

## Source & Attribution

- **Title**: *Normalized Gompertz wavelets and their application*
- **Author(s)**: Grzegorz Rządkowski
- **Copyright**: Copyright © 2023 Grzegorz Rządkowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.01867 (`arXiv:2307.01867v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, equations, lemmas, and theorems in Sections 1–4 of `arXiv:2307.01867` are formalized inside `namespace Papers.arxiv_2307_01867` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **External classical identities proved in Lean**: Dwight's table Mellin–sinh integrals (`860.502` and `860.509`), the Bernoulli-number $L^2$-norm identity for $x^{(n)}$ (proved via Plancherel's theorem and Euler's even-zeta identity), and Daubechies's sufficient condition for wavelet admissibility are all proved directly from Mathlib, TauCeti, and PaperLib under standard Lean axioms.
- **Empirical data & software plots**: Section 4.2 applies the CWT estimator `(5b)` to COVID-19 case counts for Saudi Arabia retrieved from Our World in Data (`2020-03-12` to `2022-07-20`) using Matlab's Wavelet Toolbox scalograms (Figures 1–5). The analytical saturation formulas `(6a)` and line 504 are verified numerically, whereas external empirical datasets and Matlab GUI scalogram peak-picking plots are outside the mathematical theorems of the paper.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2307_01867.GompertzDeriv` | Sections 1–2 (`(2a)`–`(2e)`, Table 1) | `gompertzFun`, `gompertzFun_deriv_eq`, `gompertzInflectionPoint`, `stirlingSecond_cast_eq_sum`, `hasSum_stirlingSecond_egf`, `stirlingSecond_table1_values`, `iteratedDeriv_gompertzFun`, `iteratedDeriv_two_gompertzFun`, `iteratedDeriv_three_gompertzFun`, `gompertzThirdDerivZero` |
| `Papers.arxiv_2307_01867.WaveletGeneral` | Section 3.1 (`(3a)`–`(3b)`) | `unitaryFourierTransform`, `admissibilityConst`, `IsAdmissibleWavelet`, `integral_eq_zero_of_isAdmissible`, `isAdmissibleWavelet_of_integral_zero_moment`, `childWavelet`, `integral_sq_childWavelet`, `cwt`, `cwt_self_of_norm_sq_eq_one`, `abs_cwt_le_norm_mul_norm` |
| `Papers.arxiv_2307_01867.GompertzWaveletTwo` | Section 3.2 (`(3c)`–`(3n)`) | `stdGompertz`, `stdGompertzDeriv1`, `stdGompertzDeriv2`, `gompertzWavelet2`, `integral_stdGompertzDeriv2`, `integral_abs_stdGompertzDeriv2`, `integral_sq_stdGompertzDeriv2`, `unitaryFourierTransform_gompertzWavelet2`, `normSq_complexGamma_one_add_mul_I`, `integral_rpow_div_sinh_Ioi`, `isAdmissibleWavelet_gompertzWavelet2`, `admissibilityConst_gompertzWavelet2` |
| `Papers.arxiv_2307_01867.BernoulliProperties` | Section 3.3 (Bernoulli background) | `hasSum_bernoulli_egf_of_ne_zero`, `bernoulli_eq_zero_of_odd_ge_three`, `sum_Ico_pow_eq_bernoulli`, `riemannZeta_two_mul_eq_bernoulli`, `hasSum_inv_pow_two_mul_eq_bernoulli`, `bernoulli_table_values`, `abs_bernoulli_two_mul_pos` |
| `Papers.arxiv_2307_01867.GompertzWaveletHigher` | Section 3.3 (`(4a)`–`(4d)`) | `iteratedDeriv_stdGompertz_eq_sum`, `integrable_iteratedDeriv_stdGompertz`, `integral_abs_iteratedDeriv_stdGompertz_le`, `unitaryFourierTransform_iteratedDeriv_stdGompertz`, `integral_sq_iteratedDeriv_stdGompertz`, `gompertzWaveletN`, `integral_sq_gompertzWaveletN`, `unitaryFourierTransform_gompertzWaveletN`, `isAdmissibleWavelet_gompertzWaveletN`, `admissibilityConst_gompertzWaveletN` |
| `Papers.arxiv_2307_01867.Applications` | Section 4 (`Lemma*`, `(5a)`–`(5d)`, `(6a)`) | `firstDiff`, `secondDiff`, `iteratedDeriv_two_gompertzFun_eq_childWavelet`, `cwt_gompertzSecondDeriv_abs_le`, `cwt_gompertzSecondDeriv_self`, `discreteCwtIndex`, `estimateSaturationLevel`, `continuous_saturation_recovery`, `twoGompertzModel`, `numerical_saturation_5c`, `numerical_saturation_5d`, `numerical_saturation_6a`, `numerical_saturation_covid_single` |
| `Papers.arxiv_2307_01867` | Umbrella export | Re-exports all modules above |
