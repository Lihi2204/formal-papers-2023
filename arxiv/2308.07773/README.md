# A Mathematical Analysis of Benford's Law and its Generalization (`arXiv:2308.07773v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, distribution models, periodized log-density bounds,
and Fourier-analytic compliance characterization of **Alex E. Kossovsky** and **Wayne M. Lawton**,
*A Mathematical Analysis of Benford's Law and its Generalization* (`arXiv:2308.07773v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Mathematical Analysis of Benford's Law and its Generalization*
- **Author(s)**: Alex E. Kossovsky, Wayne M. Lawton
- **Copyright**: Copyright © 2023 Alex E. Kossovsky, Wayne M. Lawton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07773 (`arXiv:2308.07773v1`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All formalizable mathematical definitions, lemmas, theorems, remarks, and appendix derivations in
`arXiv:2308.07773v1` (`Benf_11_Aug.tex`) are formalized inside
`namespace Papers.arxiv_2308_07773` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), stated directly on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`
(`Real.mantissa`, `ProbabilityTheory.benfordMeasure`, `ProbabilityTheory.benfordDigitProb`,
`ProbabilityTheory.IsBenfordRV`, `ProbabilityTheory.gaussianPDFReal`,
`ProbabilityTheory.gaussianReal`, `TauCeti.Probability.logNormalMeasure`,
`TauCeti.Probability.gumbelMeasure`, `TauCeti.Probability.weibullMeasure`,
`TauCeti.laplaceTransform`, `TauCeti.RepresentsLaplace`,
`ProbabilityTheory.stableSubDensity`, `MeasureTheory.IsRiemannIntegrableOn`,
`MeasureTheory.periodicLatticeSum`, `Real.fourierIntegral`, `Real.fourierIntegralInv`,
`Complex.Gamma`).

Four minor statement discrepancies in `arXiv:2308.07773v1` (the printed error bound in Equation
(14), the location-parameter sign in the stated mean of the reflected Gumbel density on lines
503–504, the missing $\beta > 1$ domain condition in Lemma 4 on Weibull exponential mixtures, and
the missing square on $y$ in the normal Fourier transform in Lemma 5 on line 702) are documented
under `## Formalization Notes` below together with concrete Lean 4 counterexamples and repaired
theorems.

Empirical dataset tables and histograms in Sections 3–6 (US city populations, exoplanet masses,
NASDAQ market capitalizations, electronics catalogue prices, street addresses, and 2012 earthquake
inter-arrival times) and the MATLAB scripts in Appendix 2 are numerical illustrations; all
underlying theoretical probability models, distribution identities, asymptotic limits, and
compliance theorems are formalized in full.

## Section-to-Module Mapping

| Paper Section (`Benf_11_Aug.tex`) | Lean 4 Module | Main Formalized Results |
| :--- | :--- | :--- |
| Section 1, Section 2 | `Papers/arxiv_2308_07773/GeneralLaw.lean` | Truncated sequence $T_\delta(s)$ and variability ratio $R_\delta(s)$ (`sortedSeq`, `truncCount`, `truncatedSeq`, `truncatedVariabilityRatio`, `variabilityRatio`, `truncatedVariabilityRatio_eq_variabilityRatio`, `truncatedVariabilityRatio_comp_perm`, `truncatedVariabilityRatio_const_mul`, `truncatedVariabilityRatio_antitone`, `MeetsVariabilityThreshold`; Eqs. (1), (2), (8)); Kossovsky's generalized Benford partition $\Sigma_{F,D}(d)$ (`mantissaBin`, `sigmaFD`, `mem_sigmaFD_iff_mantissa`, `pairwiseDisjoint_sigmaFD`, `biUnion_sigmaFD_eq_Ioi`; Eq. (3)); rank function $R_{F,D}(x)$ (`rankFD`, `rankFD_eq_iff_mem_sigmaFD`, `rankFD_add_one_eq_floor_mantissa`; Eq. (4)); empirical rank frequencies and GLORQ distribution $L_{F,D}(d)$ (`rankFreq`, `glorqProb`, `sum_glorqProb_Icc`, `glorqProb_add_one_eq_benfordDigitProb`, `benfordMeasure_real_mantissaBin_eq_glorqProb`; Eqs. (5), (7)); sum-of-squares deviation $E_{F,D}(s)$ (`glorqSSD`; Eq. (9)); $(F,D)$-flat sequences, non-vacuity witness, and Lemma 1 (`IsFDFlat`, `exists_isFDFlat`, `mul_glorqSSD_of_isFDFlat`; Definition 1, Lemma 1, Eq. (10)); logarithmic bounds, strict antitonicity, and endpoint ratio limit (`glorqProb_lower_bound`, `glorqProb_upper_bound`, `glorqProb_strictAntiOn`, `tendsto_glorqProb_last_div_first`; Eqs. (11)–(12)); $S(F)$ and integral comparison (`glorqS`, `abs_mul_sum_glorqProb_sq_sub_glorqS_le`, `tendsto_mul_sum_glorqProb_sq`, `counterexample_limD2_paper_bound`; Eqs. (13)–(14)); Remark 1 flat limits (`tendsto_glorqProb_nhdsGT_one`, `tendsto_glorqS_sub_one_nhdsGT_one`; Remark 1); Lemma 2 divisibility monotonicity (`mul_sum_sq_sub_glorqProb_le_of_dvd`, `mul_glorqSSD_le_of_dvd`; Lemma 2). |
| Appendix 1 | `Papers/arxiv_2308_07773/KossovskyPartition.lean` | Kossovsky's truncated, shifted, and scaled partitions (`kossovskyTruncatedPartition_eq_Ioi`, `kossovskyTruncatedPartition_disjoint_Ioo`, `kossovskyTruncatedPartition_pairwiseDisjoint`, `existsUnique_zpow_mul_Ico_of_pos`, `kossovskyShiftedPartition_eq_Ioi`, `kossovskyScaledPartition_eq_Ioi`, `mem_const_mul_sigmaFD_iff_rankFD_div`, `mem_const_mul_sigmaFD_add_one_iff`; Eqs. (37)–(39)); reciprocal-density probability measure on $[w, L]$ and George Andrews' limit theorem (`reciprocalMeasure`, `isProbabilityMeasure_reciprocalMeasure`, `reciprocalRankProb`, `tendsto_reciprocalRankProb_atTop`; Eq. (40)). |
| Section 4, Section 5 (Eq. (20) & Lemma 3), Section 6 (Eq. (26)) | `Papers/arxiv_2308_07773/Distributions.lean` | Normal density and log-normal pushforward (`normalDensity`, `normalDensity_eq_gaussianPDFReal`, `logPushforwardDensity`, `logPushforwardDensity_logNormalPDFReal`, `map_log_logNormalMeasure`, `map_log_withDensity_Ioi`, `integral_Ico_logPushforwardDensity_eq`, `tendsto_prob_log_Ico_div`, `tendsto_logPushforwardDensity_Ico_div`; Eqs. (15), (26)); Kolmogorov–Smirnov asymptotic tail series (`ksAsymptoticTail`, `summable_ksAsymptoticTail_term`, `ksAsymptoticTail_first_term_bound`; Eq. (17)); reflected Gumbel density, measure, variance, standard deviation, mean, and sign-discrepancy counterexample (`reflectedGumbelDensity`, `reflectedGumbelMeasure`, `reflectedGumbelDensity_eq_gumbelPDFReal_neg`, `reflectedGumbelMeasure_eq_withDensity`, `integral_reflectedGumbelDensity_eq_one`, `variance_id_reflectedGumbelMeasure`, `stdDev_id_reflectedGumbelMeasure`, `integral_id_reflectedGumbelMeasure`, `integral_id_reflectedGumbelMeasure_neg_loc`, `counterexample_reflectedGumbel_mean_sign`; Eq. (20)); Lemma 3 Weibull pushforward of reflected Gumbel (`reflectedGumbelDensity_eq_logPushforward_weibullPDFReal`, `map_exp_reflectedGumbelMeasure_eq_weibullMeasure`; Lemma 3, Eq. (22)). |
| Section 5 (Lemma 4) | `Papers/arxiv_2308_07773/WeibullMixture.lean` | Exponential characterization of Weibull laws at $\beta = 1$ for fixed and arbitrary positive rates (`weibullMeasure_inv_eq_expMeasure_iff`, `weibullPDFReal_inv_eq_exp_density_iff`, `exists_expMeasure_eq_weibullMeasure_inv_iff`, `exists_exp_density_eq_weibullPDFReal_inv_iff`; Lemma 4); Hausdorff–Bernstein–Widder Laplace representation and a.e. uniqueness for $\beta \ge 1$ (`existsUnique_weibull_survival_laplace_measure`, `weibull_exp_mixture_laplace_eq_survival`, `weibull_exp_mixture_density_unique_ae`); constructive continuous strictly positive exponential-mixture density for $\beta > 1$ via positive stable subordinators (`weibullMixtureDensity`, `continuous_weibullMixtureDensity`, `weibullMixtureDensity_pos`, `integral_weibullMixtureDensity_Ioi`, `laplace_weibullMixtureDensity`, `weibullPDFReal_eq_exp_mixture_weibullMixtureDensity`, `exists_weibull_exp_mixture_density`; Eq. (23)); sharp nonexistence of Lebesgue mixture densities at $\beta = 1$ and for all $0 < \beta < 1$, yielding the complete $\beta > 1$ equivalence (`not_exists_weibull_exp_mixture_density_one`, `not_exists_weibull_exp_mixture_of_lt_one`, `counterexample_weibull_exp_mixture_beta_lt_one`, `exists_weibull_exp_mixture_density_iff`). |
| Section 6 (Part 1: Law of Large Numbers, Periodization & Theorem 1) | `Papers/arxiv_2308_07773/RandomVariables.lean` | Random-variable rank probabilities and SSD (`rvRankProb`, `rvGlorqSSD`) and Strong Law of Large Numbers almost-sure convergence (`tendsto_rankFreq_ae_eq_rvRankProb`, `tendsto_glorqSSD_ae_eq_rvGlorqSSD`; Eqs. (24)–(25)); logarithmic intervals $I_{F,D}(d)$ and rank characterization (`logBin`, `biUnion_logBin_eq_Ico`, `volume_real_logBin_eq`, `integral_exp_logBin_eq`, `rankFD_eq_iff_log_mem_logBin_add_zmultiples`; Eqs. (28)–(29)); $\ln F$-periodized log-density $\widetilde{p}$ bridged to `MeasureTheory.periodicLatticeSum` (`periodizedLogDensity`, `periodizedLogDensity_eq_periodicLatticeSum`, `periodizedLogDensity_periodic`, `integral_periodizedLogDensity_Ico_eq_one`, `densityRankProb`, `densityGlorqSSD`, `rvRankProb_eq_densityRankProb`, `periodizedLogDensity_ae_const_glorq`; Eqs. (27), (30)–(31)); Theorem 1 weighted $L^2$ upper bound, divisibility monotonicity, and $D \to \infty$ limit for general $L^2$ and Riemann-integrable $\widetilde{p}$ (`integral_exp_neg_mul_sq_sub_logBin`, `mul_densityGlorqSSD_le_integral`, `mul_rvGlorqSSD_le_integral`, `mul_densityGlorqSSD_le_of_dvd`, `mul_rvGlorqSSD_le_of_dvd`, `tendsto_mul_densityGlorqSSD_atTop_of_memLp`, `tendsto_mul_densityGlorqSSD_atTop_of_isRiemannIntegrableOn`, `tendsto_mul_densityGlorqSSD_atTop`, `tendsto_mul_rvGlorqSSD_atTop_of_memLp`, `tendsto_mul_rvGlorqSSD_atTop_of_isRiemannIntegrableOn`; Theorem 1, Eqs. (32)–(34)). |
| Section 6 (Part 2a: Density Fourier Transforms, Inversion & Fejér Kernel) | `Papers/arxiv_2308_07773/FourierTransforms.lean` | Definition 2 density Fourier transform $\widehat{p}(y)$ (`fourierTransformDensity`, `fourierTransformDensity_eq_fourierIntegral`, `fourierTransformDensity_eq_charFun`; Definition 2); Lemma 5 normal and reflected Gumbel Fourier transforms and nonvanishing (`fourierTransformDensity_normalDensity`, `fourierTransformDensity_normalDensity_ne_zero`, `counterexample_normal_fourier_paper_exponent`, `fourierTransformDensity_reflectedGumbelDensity`, `fourierTransformDensity_reflectedGumbelDensity_ne_zero`, `gamma_mul_gamma_one_sub`; Lemma 5, Eq. (35)); Lemma 6 Fourier inversion theorem (`inverseFourierTransform`, `fourierIntegral_inverseFourierTransform_eq`, `fourierTransformDensity_of_eq_inverseFourierTransform`; Lemma 6); explicit Fejér / squared-sinc density construction $h_K, f_K = h_K * h_K, p_K$ (`fejerBox`, `fejerTent`, `fejerSincDensity`, `fejerTent_eq_conv_fejerBox`, `fourierTransformDensity_fejerSincDensity`, `integral_fejerSincDensity_eq_one`, `fourierTransformDensity_fejerSincDensity_eq_zero_of_log_le`). |
| Section 6 (Part 2b: Periodized Fourier Coefficients, $F$-Perfection & Theorem 2) | `Papers/arxiv_2308_07773/FourierPerfection.lean` | Lemma 7 periodized Fourier-series criterion (`integral_periodizedLogDensity_exp_eq_fourierTransformDensity`, `periodizedLogDensity_ae_eq_inv_log_iff_fourierTransformDensity_eq_zero`, `periodizedLogDensity_eq_inv_log_iff_fourierTransformDensity_eq_zero`; Lemma 7, Eq. (36)); Definition 3 $F$-perfect random variables and log-densities bridged to `ProbabilityTheory.IsBenfordRV` (`IsFPerfect`, `IsFPerfectDensity`, `isFPerfect_iff_isBenfordRV`) and Lemma 8 generalized Smith compliance criterion (`isFPerfectDensity_iff_fourierTransformDensity_eq_zero`, `isFPerfect_iff_fourierTransformDensity_eq_zero`; Lemma 8); Theorem 2 nonexistence of universally $F_j$-perfect random variables as $F_j \to \infty$ (both in full generality for arbitrary measurable positive random variables and for densities), existence of positive $F$-perfect random variables for $\ln F \le 1/K$ via the Fejér / squared-sinc log-density, and non-$F$-perfection of lognormal and log reflected Gumbel distributions (`not_forall_isFPerfect_of_tendsto_atTop_general`, `not_forall_isFPerfectDensity_of_tendsto_atTop`, `not_forall_isFPerfect_of_tendsto_atTop`, `isFPerfectDensity_fejerSincDensity`, `fejerLogMeasure`, `ae_pos_fejerLogMeasure`, `map_log_fejerLogMeasure`, `isFPerfect_fejerLogMeasure`, `exists_rv_isFPerfect_of_log_le`, `not_isFPerfectDensity_normalDensity`, `not_isFPerfect_logNormal`, `not_isFPerfectDensity_reflectedGumbelDensity`, `not_isFPerfect_logReflectedGumbel`; Theorem 2). |

## Formalization Notes

This section records four minor statement discrepancies identified in the compiled source of
Alex E. Kossovsky and Wayne M. Lawton, *A Mathematical Analysis of Benford's Law and its
Generalization*, `arXiv:2308.07773v1` (`Benf_11_Aug.tex`), together
with their compiling Lean 4 counterexamples and repaired statements in
`namespace Papers.arxiv_2308_07773` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Section 2, Equation (14) (`Benf_11_Aug.tex` lines 314–317): Integral-Comparison Bound for $D \sum_{d=1}^D (L_{F,D}(d))^2 - S(F)$

- **Compiled source statement (`arXiv:2308.07773v1`, `Benf_11_Aug.tex` lines 314–317)**:
  For $F > 1$ and integer $D \ge 2$, with $S(F) := \frac{(F-1)^2}{F(\ln F)^2}$, Equation (14) states
  $$\left| D \sum_{d=1}^D (L_{F,D}(d))^2 - S(F) \right| \le \frac{1}{D}\frac{F-1}{F \ln F}.$$
- **Mathematical note**:
  By Equation (11), each term $D \, L_{F,D}(d)$ lies between
  $\frac{F-1}{\ln F} x_d^{-1}$ and $\frac{F-1}{\ln F} x_{d-1}^{-1}$ where
  $x_k = 1 + k \frac{F-1}{D}$, while $\frac{D}{F-1} \int_{x_{d-1}}^{x_d} x^{-2}\,dx = (x_{d-1} x_d)^{-1}$
  also lies between $x_d^{-2}$ and $x_{d-1}^{-2}$. Squaring the prefactor $\frac{F-1}{\ln F}$ and
  telescoping $\sum_{d=1}^D (x_{d-1}^{-2} - x_d^{-2}) = 1 - F^{-2}$ yields the width
  $\frac{1}{D}\left(\frac{F-1}{\ln F}\right)^2 \left(1 - \frac{1}{F^2}\right)$, whereas the printed
  right-hand side $\frac{1}{D}\frac{F-1}{F \ln F}$ omits the second factor of $\frac{F-1}{\ln F}$
  (and $1 + F^{-1}$). For $F = 8$ and $D = 2$ (both satisfying the standing assumptions $F > 1$ and
  $D \ge 2$), the left-hand side is approximately $0.2170$, exceeding the printed bound
  $\frac{1}{2}\frac{7}{8 \ln 8} \approx 0.2104$.
- **Lean 4 counterexample and repaired theorem (`Papers/arxiv_2308_07773/GeneralLaw.lean`)**:
  - Counterexample to printed bound at $F = 8, D = 2$:
    `Papers.arxiv_2308_07773.counterexample_limD2_paper_bound`
  - Repaired integral-comparison bound and $D \to \infty$ limit:
    `Papers.arxiv_2308_07773.abs_mul_sum_glorqProb_sq_sub_glorqS_le` and
    `Papers.arxiv_2308_07773.tendsto_mul_sum_glorqProb_sq`

### 2. Section 5, Equation (20) (`Benf_11_Aug.tex` lines 499–506): Sign of the Location Parameter in the Reflected Gumbel Mean

- **Compiled source statement (`arXiv:2308.07773v1`, `Benf_11_Aug.tex` lines 499–504)**:
  Equation (20) defines the reflected Gumbel density
  $$p(x) = \frac{1}{\beta} \exp(z - e^z), \qquad z = \frac{x + \mu}{\beta}$$
  for $\mu \in \mathbb{R}$ and $\beta > 0$, and lines 503–504 state that its standard deviation
  equals $\pi\beta / \sqrt{6}$ and its mean equals $\mu - \beta\gamma$, where $\gamma$ is the
  Euler–Mascheroni constant.
- **Mathematical note**:
  Substituting $z = (x + \mu)/\beta$ gives $x = \beta z - \mu$, and since
  $\int_{\mathbb{R}} z e^{z - e^z}\,dz = -\gamma$, the mean of the density in Equation (20) is
  $-\mu - \beta\gamma$, not $\mu - \beta\gamma$. (With the opposite location sign
  $z = (x - \mu)/\beta$, as used in the paper's Appendix 2 MATLAB routine `GLGumbel` on line 898,
  the mean is indeed $\mu - \beta\gamma$; both parameterizations have variance $\pi^2 \beta^2 / 6$
  and standard deviation $\pi \beta / \sqrt{6}$.) At $\mu = 1$ and $\beta = 1$, the actual mean of
  Equation (20) is $-1 - \gamma \ne 1 - \gamma$.
- **Lean 4 counterexample and repaired theorems (`Papers/arxiv_2308_07773/Distributions.lean`)**:
  - Counterexample at $\mu = 1, \beta = 1$:
    `Papers.arxiv_2308_07773.counterexample_reflectedGumbel_mean_sign`
  - Exact mean for both conventions and standard deviation:
    `Papers.arxiv_2308_07773.integral_id_reflectedGumbelMeasure`,
    `Papers.arxiv_2308_07773.integral_id_reflectedGumbelMeasure_neg_loc`,
    `Papers.arxiv_2308_07773.variance_id_reflectedGumbelMeasure`, and
    `Papers.arxiv_2308_07773.stdDev_id_reflectedGumbelMeasure`

### 3. Section 5, Lemma 4 (`Benf_11_Aug.tex` lines 551–560): Exponential-Mixture Representation of the Weibull Density

- **Compiled source statement (`arXiv:2308.07773v1`, `Benf_11_Aug.tex` lines 551–560)**:
  For the Weibull distribution $q(x) = \frac{k}{\lambda}\left(\frac{x}{\lambda}\right)^{k-1} e^{-(x/\lambda)^k}$
  with shape $k = 1/\beta$ ($\beta > 0$) and scale $\lambda = e^{-\mu} > 0$, Lemma 4 (the second
  lemma of Section 5) states that the Weibull distribution is exponential if and only if $\beta = 1$,
  and otherwise equals a mixture of exponential distributions
  $$q(x) = \int_0^\infty y f(y) e^{-y x}\,dy$$
  where $f$ is a uniquely determined probability density.
- **Mathematical note**:
  As noted in the proof on lines 558–559, the representation $q(x) = -\frac{d}{dx}\mathcal{L}(f)(x)$
  requires the Weibull survival function $S(x) = \exp(-(x/\lambda)^{1/\beta})$ to be the Laplace
  transform of a probability measure on $[0, \infty)$. By Bernstein's theorem, the stretched
  exponential $x \mapsto \exp(-(x/\lambda)^{1/\beta})$ is completely monotone on $[0, \infty)$ if
  and only if $0 < 1/\beta \le 1$, i.e., $\beta \ge 1$ (which holds for the paper's earthquake
  parameter $\beta = 1.0724 > 1$). When $\beta > 1$, the representing probability measure is
  absolutely continuous with an explicit continuous strictly positive probability density (a
  rescaled positive $(1/\beta)$-stable subordinator density), unique almost everywhere. At
  $\beta = 1$, the unique representing measure is the Dirac mass at $\lambda^{-1}$ (no Lebesgue
  density exists). When $0 < \beta < 1$ (so $k = 1/\beta > 1$, e.g., $\beta = 1/2$, $k = 2$,
  $\lambda = 1$), any Laplace integral $\int_0^\infty y f(y) e^{-y x}\,dy$ with a nonnegative
  function $f \ge 0$ is monotone non-increasing in $x > 0$, whereas the Weibull density satisfies
  $q(e^{-2/(k-1)}\lambda) < q(\lambda)$ (and at $\beta = 1/2, \lambda = 1$, $q(1/4) < q(1/2)$).
  Thus a measurable nonnegative probability density representing $q$ as an exponential mixture
  exists if and only if $\beta > 1$.
- **Lean 4 counterexamples and repaired theorems (`Papers/arxiv_2308_07773/WeibullMixture.lean`)**:
  - Nonexistence for every $0 < \beta < 1$ ($\lambda > 0$), concrete counterexample at
    $\beta = 1/2, \lambda = 1$, and nonexistence of a Lebesgue density at $\beta = 1$:
    `Papers.arxiv_2308_07773.not_exists_weibull_exp_mixture_of_lt_one`,
    `Papers.arxiv_2308_07773.counterexample_weibull_exp_mixture_beta_lt_one`, and
    `Papers.arxiv_2308_07773.not_exists_weibull_exp_mixture_density_one`
  - Exponential characterization at $\beta = 1$ (fixed and arbitrary positive rate):
    `Papers.arxiv_2308_07773.weibullMeasure_inv_eq_expMeasure_iff`,
    `Papers.arxiv_2308_07773.weibullPDFReal_inv_eq_exp_density_iff`,
    `Papers.arxiv_2308_07773.exists_expMeasure_eq_weibullMeasure_inv_iff`, and
    `Papers.arxiv_2308_07773.exists_exp_density_eq_weibullPDFReal_inv_iff`
  - Repaired Hausdorff–Bernstein–Widder Laplace representation, constructive continuous strictly
    positive mixture density for $\beta > 1$, almost-everywhere uniqueness, and complete
    $\beta > 1$ equivalence:
    `Papers.arxiv_2308_07773.existsUnique_weibull_survival_laplace_measure`,
    `Papers.arxiv_2308_07773.weibull_exp_mixture_laplace_eq_survival`,
    `Papers.arxiv_2308_07773.weibull_exp_mixture_density_unique_ae`,
    `Papers.arxiv_2308_07773.weibullMixtureDensity`,
    `Papers.arxiv_2308_07773.weibullPDFReal_eq_exp_mixture_weibullMixtureDensity`,
    `Papers.arxiv_2308_07773.exists_weibull_exp_mixture_density`, and
    `Papers.arxiv_2308_07773.exists_weibull_exp_mixture_density_iff`

### 4. Section 6, Lemma 5 (`Benf_11_Aug.tex` lines 695–704): Quadratic Exponent in the Normal Fourier Transform

- **Compiled source statement (`arXiv:2308.07773v1`, `Benf_11_Aug.tex` lines 697–704)**:
  The normal density $p(x) = \frac{1}{\sigma\sqrt{2\pi}} \exp\left(-\frac{1}{2\sigma^2}(x-\mu)^2\right)$
  ($\sigma > 0$) is stated on line 702 to have Fourier transform
  $$\widehat{p}(y) = \exp(-2\pi i \mu y)\,\exp(-2\pi^2 \sigma^2 y).$$
- **Mathematical note**:
  Line 702 contains a typographical omission of the exponent $2$ on $y$ in the Gaussian factor: the
  Fourier transform $\int_{\mathbb{R}} p(x) e^{-2\pi i y x}\,dx$ is
  $\exp(-2\pi i \mu y)\,\exp(-2\pi^2 \sigma^2 y^2)$ (which likewise never vanishes on $\mathbb{R}$).
  At $\mu = 0, \sigma = 1, y = -1$, $\|\widehat{p}(-1)\| \le \int_{\mathbb{R}} p(x)\,dx = 1$,
  whereas the printed linear-exponent expression evaluates to $e^{2\pi^2} > 1$.
- **Lean 4 counterexample and repaired theorems (`Papers/arxiv_2308_07773/FourierTransforms.lean`)**:
  - Counterexample to the linear-exponent formula at $\mu = 0, \sigma = 1, y = -1$:
    `Papers.arxiv_2308_07773.counterexample_normal_fourier_paper_exponent`
  - Repaired normal Fourier transform and nonvanishing:
    `Papers.arxiv_2308_07773.fourierTransformDensity_normalDensity` and
    `Papers.arxiv_2308_07773.fourierTransformDensity_normalDensity_ne_zero`
