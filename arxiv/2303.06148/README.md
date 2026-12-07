# Probabilistic Overview of Probabilities of Default for Low Default Portfolios (`arXiv:2303.06148v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrius Grigutis, *Probabilistic Overview of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche* (`arXiv:2303.06148v1`), verified with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records typographical discrepancies identified in the compiled LaTeX source `elsarticle-template-harv.tex` (`arXiv:2303.06148v1`) during formalization, together with machine-checked counterexamples in `Papers/arxiv_2303_06148/Errata.lean`.

### 1. Exponents in the Beta Probability Density Function (`Section 1`, line 169)

- **Source statement**: In Section 1 (`elsarticle-template-harv.tex:169`, `arXiv:2303.06148v1`), the Beta probability density function with parameters $\alpha > 0$ and $\beta > 0$ is printed as
  $$b_{\alpha,\beta}(x) := \frac{x^\alpha (1-x)^\beta}{B(\alpha,\beta)}, \quad x \in (0, 1).$$
- **Note**: The exponents are $\alpha - 1$ and $\beta - 1$ rather than $\alpha$ and $\beta$, as confirmed by the Beta integral calculations in Section 4 (`elsarticle-template-harv.tex:504,534`). For $\alpha = \beta = 1$ (satisfying the standing assumptions $\alpha, \beta > 0$), the printed expression integrates to $\int_0^1 x(1-x)\,dx = 1/6 \ne 1$.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2303_06148.erratum_beta_density_integral_ne_one`. Throughout the formalization, we use the standard density $x^{\alpha-1}(1-x)^{\beta-1}/B(\alpha,\beta)$ via `ProbabilityTheory.betaPDFReal` and `ProbabilityTheory.betaNormalPDFReal`.

### 2. Missing Square on $\sigma_2$ in the Log-Return Variance (`Section 2.2`, line 277)

- **Source statement**: In Section 2.2 (`elsarticle-template-harv.tex:277`, `arXiv:2303.06148v1`), for independent $S \sim \mathcal{N}(\mu_1, \sigma_1^2)$ and $\xi \sim \mathcal{N}(\mu_2, \sigma_2^2)$, the distribution of $r_{\log} = \beta S + \xi$ is printed as
  $$r_{\log} \sim \mathcal{N}(\beta\mu_1 + \mu_2,\, \beta^2 \sigma_1^2 + \sigma_2).$$
- **Note**: The idiosyncratic variance term is $\sigma_2^2$ rather than $\sigma_2$, matching the denominator $\beta^2 \sigma_S^2 + \sigma_\xi^2$ in `\eqref{rho}` (`elsarticle-template-harv.tex:274`). For $\beta = 0$, $\sigma_1 = 1$, $\sigma_2 = 2$, $\mathrm{Var}(r_{\log}) = \sigma_2^2 = 4 \ne 2 = \beta^2 \sigma_1^2 + \sigma_2$.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2303_06148.erratum_logReturn_variance_missing_sq`. In `Papers.arxiv_2303_06148.logReturn_factor_hasLaw`, we prove the exact law $\mathcal{N}(\beta\mu_1 + \mu_2, \beta^2\sigma_1^2 + \sigma_2^2)$.

### 3. Swapped Complement Target in Proof of Proposition 1 (`Section 4`, lines 511–515)

- **Source statement**: In the proof of Proposition 1 (`elsarticle-template-harv.tex:513-514`, `arXiv:2303.06148v1`), the intermediate goal is printed as
  $$1 - \mathcal{B}in_{n,p}(k) = \mathcal{B}_{n-k, k+1}(1-p).$$
- **Note**: As correctly stated in Proposition 1 itself (`elsarticle-template-harv.tex:418`) and established by the derivative calculation on lines 518–535, $1 - \mathcal{B}in_{n,p}(k) = \mathcal{B}_{k+1, n-k}(p)$ while $\mathcal{B}in_{n,p}(k) = \mathcal{B}_{n-k, k+1}(1-p)$. For $n = 1$, $k = 0$, and $p = 1/4$, the left-hand side is $1 - 3/4 = 1/4$, whereas the right-hand side is $\mathcal{B}_{1, 1}(3/4) = 3/4 \ne 1/4$.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2303_06148.erratum_prop1_proof_complement`. The corrected identity $1 - \mathcal{B}in_{n,p}(k) = \mathcal{B}_{k+1, n-k}(p)$ and Proposition 1 (`binomCDF_eq_regularizedIncompleteBeta`) are proved in `Papers/arxiv_2303_06148/BetaBinomialEquiv.lean`.

### 4. Shift Denominator in Proof of Corollary 1 (`Section 4`, line 565)

- **Source statement**: In the proof of Corollary 1 (`elsarticle-template-harv.tex:565`, `arXiv:2303.06148v1`), the parameters $(a, b)$ specializing $\mathbb{P}(Y_1 < aX + b, \dots, Y_n < aX + b)$ to `\eqref{c_first}` are printed as
  $$a = \sqrt{\frac{\varrho}{1-\varrho}}, \quad b = -\frac{\Phi^{-1}(p)}{\sqrt{1-p}}.$$
- **Note**: The denominator of $b$ is $\sqrt{1-\varrho}$ rather than $\sqrt{1-p}$, matching `\eqref{c_first}` (`elsarticle-template-harv.tex:455`) and the subsequent equation on line 569. For $p = 1/2 \in (0, 1)$ and $\varrho = 1/4 \in [0, 1)$, $\sqrt{1-p} = 1/\sqrt{2} \ne \sqrt{3}/2 = \sqrt{1-\varrho}$.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2303_06148.erratum_corollary_shift_denominator`. In `vasicekBinomialCDF_zero_k_eq_integral` and `vasicekBinomialCDF_zero_k_eq_copula`, we use $b = -\Phi^{-1}(p)/\sqrt{1-\varrho}$.

### 5. Omitted $1 -$ Prefix in Table 4 Row Headers and Reversed Inequality on Line 709 (`Section 5`, lines 697–703 and 709)

- **Source statement**: In Section 5 (`elsarticle-template-harv.tex:697-703`, `Table 4`, `arXiv:2303.06148v1`), the row headers are written as $\mathcal{B}^{-1}_{1493,\,8}(1-\gamma)$, $\mathcal{B}^{-1}_{1095,\,6}(1-\gamma)$, $\mathcal{B}^{-1}_{396,\,5}(1-\gamma)$, and $\mathcal{B}^{-1}_{149,\,2}(1-\gamma)$, and line 709 states
  $$\mathcal{B}^{-1}_{396,\,5}(1/2) > \mathcal{B}^{-1}_{149,\,2}(1/2).$$
- **Note**: Each row header omits the leading $1 -$ from `\eqref{p_est_no_syst}` ($1 - \mathcal{B}^{-1}_{n-k,\,k+1}(1-\gamma)$), whereas the reported percentages ($0.51\%$, $0.52\%$, $1.17\%$, $1.12\%$ at $\gamma = 0.5$) evaluate $1 - \mathcal{B}^{-1}_{n-k,\,k+1}(1-\gamma)$ as in Table 1. Correspondingly, the upper-bound reversal $1 - \mathcal{B}^{-1}_{396,5}(1/2) > 1 - \mathcal{B}^{-1}_{149,2}(1/2)$ ($1.17\% > 1.12\%$) is equivalent to the reversed inequality $\mathcal{B}^{-1}_{396,5}(1/2) < \mathcal{B}^{-1}_{149,2}(1/2)$ rather than $>$.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2303_06148.erratum_table4_missing_one_sub`, `Papers.arxiv_2303_06148.erratum_table4_line709_reversed_ineq`, and `Papers.arxiv_2303_06148.example2_table4_reversal`, using `clopperPearsonUpperBound n k γ = 1 - TauCeti.inverseRegularizedIncompleteBeta (n - k) (k + 1) (1 - γ)`.

### 6. Reversed Quantile Inequality Direction for Table 5/6 (`Section 5`, line 751)

- **Source statement**: In Section 5 (`elsarticle-template-harv.tex:751`, `arXiv:2303.06148v1`), the text states:
  > Notice that $F_{396,\,5,\,0.12}^{-1}(1/2) > F_{149,\,2,\,0.12}^{-1}(1/2)$ in Table 5 and consequently the corresponding upper bounds of $p_C$ and $p_D$ in Table 6 maintain the upper bound reversal.
- **Note**: The upper bound `\eqref{p_est_syst}` is $1 - \Phi(\sqrt{1-\varrho}\, F^{-1}_{n-k,k+1,\varrho}(1-\gamma))$, which is strictly decreasing in $F^{-1}_{n-k,k+1,\varrho}(1-\gamma)$ for $\varrho < 1$. Hence the upper-bound reversal $p_C > p_D$ ($1.64\% > 1.56\%$ in Table 6) corresponds to $F^{-1}_{396,5,0.12}(1/2) < F^{-1}_{149,2,0.12}(1/2)$ ($2.27 < 2.30$ in Table 5), not $>$.
- **Counterexample & resolution**: Formalized in `Papers.arxiv_2303_06148.plutoTascheUpperBound_lt_iff_mixInvCDF_gt` and `Papers.arxiv_2303_06148.erratum_line751_reversed_quantile_direction`.

## Source & Attribution

- **Title**: *Probabilistic Overview of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche*
- **Author(s)**: Andrius Grigutis
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2303.06148 (`arXiv:2303.06148v1`); DOI: https://doi.org/10.17721/1812-5409.2023/2.7; arXiv q-fin.RM (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: All definitions, factor-model derivations, propositions, corollaries, proofs, and exact algebraic/rational portfolio calculations in Sections 1–5 of `elsarticle-template-harv.tex` (`arXiv:2303.06148v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including `ProbabilityTheory.binomial`, `ProbabilityTheory.betaNormalMeasure`, `TauCeti.Probability.multivariateGaussianPDFReal`, and `ProbabilityTheory.multivariateGaussianCDF`).
- **Numerical root-finding tables & illustrative plots**: Figures 1–7 depict illustrative Mathematica plots of the mixture densities, CDFs, and 3D joint density surfaces. In Section 5, Tables 2, 3, 5, and 6 report floating-point quantile approximations of the Vasicek–Beta-Normal mixture CDF $F_{n-k, k+1, \varrho}$ computed numerically in Mathematica via `FindRoot`. The exact quantile function `plutoTascheMixInvCDF`, the systematic upper confidence bound `plutoTascheUpperBound`, their characterizing Galois equivalences (`vasicekBinomialCDF_ge_iff`), and the strict antitonicity between `plutoTascheUpperBound` and `plutoTascheMixInvCDF` (`plutoTascheUpperBound_lt_iff_mixInvCDF_gt`) are proved in full generality, while the exact rational binomial bounds in Tables 1 and 4 (including the Grade C/D upper-bound reversal at $\gamma = 0.5$) are verified in `Examples.lean`.
- **Formalization notes**: Six typographical discrepancies identified in `arXiv:2303.06148v1` are logged with machine-checked counterexamples in `## Formalization Notes` and `Papers/arxiv_2303_06148/Errata.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2303_06148` | Root umbrella re-exporting all formalization modules |
| `Papers.arxiv_2303_06148.Distributions` | Binomial PMF/CDF and Bernoulli-sum law, standard normal CDF/quantile identities, log-return asset correlation, Vasicek conditional default map, and Pluto–Tasche mixture CDF/quantile (`Sections 1–2`) |
| `Papers.arxiv_2303_06148.FactorModel` | Gaussian factor-model law and algebraic standardization, unit variance and systematic covariance, default indicator probability, default-count PMF/CDF identities (`\eqref{dist_bin_s1}`, `\eqref{main_ineq}`), Vasicek-measure integral identity, CDF properties of $\tilde{F}_{a,b,\varrho}$, and factor-model witness (`Section 2.2`) |
| `Papers.arxiv_2303_06148.BetaBinomialEquiv` | Binomial–incomplete-Beta equivalence (`Proposition 1`), Clopper–Pearson upper bounds, Vasicek–binomial mixture representations (`Proposition 2`, `Note 2`), systematic upper bounds, joint tail probability identities (`Proposition 3`), and independent-variable non-vacuity witness (`Sections 2–4`) |
| `Papers.arxiv_2303_06148.Equicorrelation` | Equicorrelation matrix $R$, positive definiteness, determinant, explicit inverse $R^{-1}$, quadratic form, and identification of $\varphi_R$ (`\eqref{m_density}`) with `TauCeti.Probability.multivariateGaussianPDFReal` (`Sections 3–4`) |
| `Papers.arxiv_2303_06148.MultivariateCopula` | Zero-default ($k = 0$) integral/expectation forms, equicorrelated Gaussian factor moments/variances/covariances, Gaussian copula identity via `ProbabilityTheory.multivariateGaussianCDF` (`Corollary 1`), complement symmetry, and MGF/PGF of the Vasicek–binomial law (`Sections 3–4`) |
| `Papers.arxiv_2303_06148.Examples` | Method of conservatism, monotonicity of Clopper–Pearson bounds, strict antitonicity of `plutoTascheUpperBound` in the mixture quantile, and worked examples with Grade C/D upper-bound reversal (`Section 5`) |
| `Papers.arxiv_2303_06148.Errata` | Machine-checked counterexamples for typographical discrepancies in `arXiv:2303.06148v1` (`Sections 1, 2.2, 4, 5`) |
| `PaperLib.Probability.Distributions.BetaNormal` | General four-parameter Beta–Normal probability measure, PDF, CDF, derivative, strict monotonicity, and Gaussian specialization |

## Key Formalized Statements

| Source Location | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1 (`\eqref{binom_m}`, `\eqref{binom_d}`, `\eqref{bin_ineq}`, `\eqref{p_est_no_syst}`) | `binomPMF_eq_binomial_singleton`, `binomCDF_eq_binomial_Iic`, `sum_bernoulli_hasLaw_binomial`, `binomCDF_ge_iff`, `binomCDF_zero_ge_iff`, `le_clopperPearsonUpperBound_iff` |
| Section 2.2 (`\eqref{log_return}`, `\eqref{log_r_rand}`, `\eqref{rho}`, `\eqref{D}`, `\eqref{PD0}`, `\eqref{main_ineq}`, `\eqref{dist_f}`) | `logReturn_eq_sub`, `logReturn_factor_hasLaw`, `standardizedFactor_algebra`, `standardizedFactor_hasLaw`, `standardizedFactor_variance_eq_one`, `standardizedFactor_cov_systematic`, `defaultIndicator_prob`, `defaultCount_prob_eq`, `defaultCount_prob_le`, `vasicekBinomialCDF_eq_integral_vasicekMeasure`, `continuousOn_plutoTaschePDCDF`, `strictMonoOn_plutoTaschePDCDF`, `exists_factorModel_witness` |
| Proposition 1 | `beta_cdf_symm`, `deriv_one_sub_binomCDF`, `binomCDF_eq_regularizedIncompleteBeta`, `regularizedIncompleteBeta_eq_binomCDF` |
| Proposition 2 (`\label{main_prop}`, `\eqref{eq:first}`, `\eqref{eq:second}`, `\eqref{p_est_syst}`) | `vasicekBinomialCDF_eq_integral_gaussian`, `vasicekBinomialCDF_eq_integral_unit`, `vasicekBinomialCDF_eq_plutoTascheMixCDF`, `vasicekBinomialCDF_ge_iff` |
| Note 2 (Section 3) | `vasicekBinomialCDF_eq_integral_betaNormal`, `vasicekBinomialCDF_eq_integral_unit_betaNormal` |
| Proposition 3 (`\label{prop:dist_eq}`, `\eqref{n_and_bn}`, `\eqref{u_and_bn}`, `\eqref{u_and_b}`) | `vasicekBinomialCDF_eq_prob_normal_betaNormal`, `vasicekBinomialCDF_eq_prob_uniform_betaNormal`, `vasicekBinomialCDF_eq_prob_uniform_beta`, `exists_prop3_independent_witness` |
| Corollary 1 (`\label{corollary}`, `\eqref{c_first}`, `\eqref{c_second}`, `\eqref{m_density}`) | `vasicekBinomialCDF_zero_k_eq_integral`, `vasicekBinomialCDF_zero_k_eq_expectation`, `det_equicorrelationMatrix`, `inv_equicorrelationMatrix`, `equicorrelationMatrix_posDef`, `equicorrelationGaussianPDF_eq_matrix_form`, `equicorrelationGaussianPDF_eq_multivariateGaussianPDFReal`, `equicorrelationFactor_variance_eq_one`, `equicorrelationFactor_covariance_eq`, `vasicekBinomialCDF_zero_k_eq_copula` |
| Post-Corollary Identities (`\eqref{dist_bin_s1}`, Section 3) | `vasicekBinomialCDF_zero_k_symm`, `vasicekBinomialMGF_eq`, `vasicekBinomialMGF_eq_expectation`, `vasicekBinomialPGF_eq` |
| Section 5 (`\label{old_example}`, Tables 1 & 4) | `example1_suffix_params`, `example1_table1_γ_half_bounds`, `example1_table1_clopperPearson_half`, `example2_suffix_params`, `example2_table4_reversal`, `plutoTascheUpperBound_lt_iff_mixInvCDF_gt` |
