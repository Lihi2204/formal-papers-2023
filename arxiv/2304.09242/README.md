# A Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear Decomposition

Formalization in Lean 4 of the mathematical definitions, lemmas, propositions, and theorems from:

- **Authors**: Zhili Xiao, Shantanu Chakrabartty
- **Title**: *A Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear Decomposition*
- **Source**: `arXiv:2304.09242v1` (submitted 2023-04-18, updated 2023-10-31; `template.tex`)
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `template.tex` of Zhili Xiao and Shantanu Chakrabartty, *"A Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear Decomposition"*, `arXiv:2304.09242v1`.

1. **Lemma 2.1 prefactor (`template.tex`, Eq. `(12)`, line 276)**
   - **Paper statement**:
     $$g(R) = \frac{1}{2\sqrt{\pi}} \sum_{l=1}^L \int_0^R \left[ \frac{w_l}{\sqrt{1 + \rho}} \exp\left(-\frac{\alpha_l^2}{4(1 + \rho)}\right) + \frac{w_l}{\sqrt{1 - \rho}} \exp\left(-\frac{\alpha_l^2}{4(1 - \rho)}\right) \right] d\rho.$$
   - **Note**: The prefactor is $\frac{1}{\sqrt{\pi}}$, not $\frac{1}{2\sqrt{\pi}}$. Since $\frac{d^2}{du^2}|u| = 2\delta(u)$, differentiating $h(x + y) = \frac{1}{2}\sum_{l=1}^L w_l(|x + y - \alpha_l| + |x + y + \alpha_l|)$ yields $\delta(x + y - \alpha_l) + \delta(x + y + \alpha_l)$ without the extra $\frac{1}{2}$ factor written in Eqs. `(15a)`–`(15b)`. The paper's own subsequent Eqs. `(16a)`–`(16b)`, `(17)`, `(18)`, `(20)`, and `(22)` use the corrected $\frac{1}{\sqrt{\pi}}$ prefactor.
   - **Counterexample**: For $L = 1, w_1 = 1, \alpha_1 = 0$, $f(x, y) = |x + y| - |x - y|$ has $\mathbb{E}[f(X, Y)] = \frac{2}{\sqrt{\pi}}(\sqrt{1 + R} - \sqrt{1 - R})$ (at $R = 1$, $g_{L1}(1) = \frac{2\sqrt{2}}{\sqrt{\pi}}$), whereas Eq. `(12)` evaluates to $\frac{1}{\sqrt{\pi}}(\sqrt{1 + R} - \sqrt{1 - R})$ ($\frac{\sqrt{2}}{\sqrt{\pi}}$ at $R = 1$). Formalized in `erratum_lemma1_prefactor_counterexample` ([`Papers/arxiv_2304_09242/Errata.lean`](Papers/arxiv_2304_09242/Errata.lean)).
   - **Amended formalization**: `pwlExpectedOutput` and `integral_pwlCorrelator_eq` in [`Papers/arxiv_2304_09242/ExpectedCorrelators.lean`](Papers/arxiv_2304_09242/ExpectedCorrelators.lean).

2. **Example 2 breakpoint grid (`template.tex`, line 350)**
   - **Paper statement**: "$w_l = 1/L, \alpha_l = c/L, l = 1, \dots, L$ and $c, L \to \infty$".
   - **Note**: Approximating $x^2 / (2c)$ on $[-c, c]$ by a uniform Riemann sum requires linearly spaced breakpoints $\alpha_l = \frac{c l}{L}$ (or $\frac{c(l+1)}{L}$ for 0-indexed $l \in \{0, \dots, L-1\}$), rather than constant $\alpha_l = c/L$ independent of $l$.
   - **Counterexample**: With constant $\alpha_l = c/L$ and $w_l = 1/L$, for $c = 4, L = 8$, and $(x, y) = (1, 1)$ (satisfying $|1| + |1| \le 4$), the mixture correlator evaluates to $\frac{3}{2} \neq \frac{1}{2} = \frac{(1 + 1)^2 - (1 - 1)^2}{2 \cdot 4}$ (and converges as $L \to \infty$ to $|x + y| - |x - y| = 2 \neq \frac{1}{2}$). Formalized in `erratum_example2_constant_offset_counterexample` ([`Papers/arxiv_2304_09242/Errata.lean`](Papers/arxiv_2304_09242/Errata.lean)).
   - **Amended formalization**: `l2GridOffsets`, `tendsto_pwlCorrelator_l2Grid` in [`Papers/arxiv_2304_09242/Correlators.lean`](Papers/arxiv_2304_09242/Correlators.lean), and `tendsto_pwlExpectedDeriv_l2Grid` in [`Papers/arxiv_2304_09242/ExpectedCorrelators.lean`](Papers/arxiv_2304_09242/ExpectedCorrelators.lean).

3. **Margin-propagation basis offset (`template.tex`, Eqs. `(24)`–`(25)`, lines 380–386)**
   - **Paper statement**: $(x - z)_+ + (-x - z)_+ = \gamma$, $h(x) = z$ ($\gamma \ge 0$), followed by "equivalent to `(9)` with $L = 1$ and $\alpha_1 = 0.5\gamma$".
   - **Note**: The unique solution to $(x - z)_+ + (-x - z)_+ = \gamma$ for $\gamma \ge 0$ is $z = \max(|x|, \frac{1}{2}\gamma) - \gamma$, whereas Eq. `(9)` with $L = 1, w_1 = 1, \alpha_1 = \frac{1}{2}\gamma$ equals $\max(|x|, \frac{1}{2}\gamma)$. Thus the basis function $h(x)$ differs from Eq. `(9)` by the constant additive shift $-\gamma$. Because this additive constant cancels in the difference $f(x, y) = h(x + y) - h(x - y)$, the resulting margin-propagation correlator $f_{\text{MP},\gamma}(x, y)$ does equal the piecewise-linear correlator from Eqs. `(8)`–`(9)` with $L = 1, w_1 = 1$, and $\alpha_1 = 0.5\gamma$.
   - **Counterexample**: At $\gamma = 2$ and $x = 0$, the unique solution to $(0 - z)_+ + (0 - z)_+ = 2$ is $z = \max(|0|, 1) - 2 = -1$, whereas Eq. `(9)` evaluates to $\frac{1}{2}(|0 - 1| + |0 + 1|) = 1 \neq -1$. Formalized in `erratum_mp_offset_counterexample` ([`Papers/arxiv_2304_09242/Errata.lean`](Papers/arxiv_2304_09242/Errata.lean)).
   - **Amended formalization**: `mp_equation_iff` and `mpCorrelator_eq_pwlCorrelator` in [`Papers/arxiv_2304_09242/Correlators.lean`](Papers/arxiv_2304_09242/Correlators.lean).

4. **Huber function branch domain (`template.tex`, Eq. `(26)`, lines 388–394)**
   - **Paper statement**: $h(x) = 0.5 x^2 / \delta$ for $x < \delta$ and $|x| - \frac{1}{2}\delta$ for $x \ge \delta$ ($\delta > 0$).
   - **Note**: The quadratic branch applies on $|x| < \delta$ (two-sided), not $x < \delta$ (one-sided); for $x \le -\delta$, $0.5 x^2 / \delta$ grows quadratically rather than linearly and breaks the even symmetry $h(-x) = h(x)$ required for $f(x, y) = h(x + y) - h(x - y)$ to be an odd correlation kernel.
   - **Counterexample**: At $\delta = 1$ and $x = -2$, $0.5(-2)^2 / 1 = 2 \neq \frac{3}{2} = |-2| - \frac{1}{2}$. Formalized in `erratum_huber_onesided_counterexample` ([`Papers/arxiv_2304_09242/Errata.lean`](Papers/arxiv_2304_09242/Errata.lean)).
   - **Amended formalization**: `huberBasis` and `huberCorrelator` in [`Papers/arxiv_2304_09242/Correlators.lean`](Papers/arxiv_2304_09242/Correlators.lean).

5. **Walsh–Hadamard transform non-DC row formula (`template.tex`, Lemma 3.2, Eqs. `(30)` and `(31)`, lines 441–447 and 458–464)**
   - **Paper statement**: For $n \neq 1$, Eq. `(30)` writes $h_n(x_1, \dots, x_n) = \frac{1}{\sqrt{N}}(\sum_{n=1}^{N/2} x_n - \sum_{n=1}^{N/2} x_n)$ and Eq. `(31)` writes $x_n' = \frac{1}{\sqrt{2}}\sqrt{\frac{N}{2}}(\bar{x}_{N/2} - \bar{y}_{N/2})$.
   - **Note**: In Eq. `(30)`, subtracting two sums over the identical index range $1, \dots, N/2$ identically vanishes instead of summing over the $N/2$ indices where the $n$-th Hadamard row equals $+1$ minus the $N/2$ indices where it equals $-1$. In Eq. `(31)`, $\bar{y}_{N/2}$ appears in place of the sample mean of $\mathbf{x}$ over the $-1$ support of the $n$-th Hadamard row.
   - **Counterexample**: For $N = 2$ ($j = 1$), the second row ($n = 2$, 0-indexed `i = 1`) of the normalized Sylvester–Hadamard matrix $H_2 = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ maps $(1, 0)$ to $\frac{1}{\sqrt{2}}(1 - 0) = \frac{1}{\sqrt{2}} \neq 0$. Formalized in `erratum_wht_identical_sum_counterexample` ([`Papers/arxiv_2304_09242/Errata.lean`](Papers/arxiv_2304_09242/Errata.lean)).
   - **Amended formalization**: `card_sylvesterMatrix_row_pos_neg`, `whtMatrix_mulVec_of_ne_zero`, and `tendstoInDistribution_whtPair` in [`Papers/arxiv_2304_09242/WalshHadamardCLT.lean`](Papers/arxiv_2304_09242/WalshHadamardCLT.lean).

6. **Cramér–Rao bound intermediate expression (`template.tex`, Eq. `(36)`, line 501)**
   - **Paper statement**: $\sigma^2(\hat{R}) \ge \frac{1}{I(R)} = \frac{(1 - R^2)^2}{N(1 + R^2)}$, where $I(R) = \frac{1 + R^2}{(1 - R^2)^2}$ is the single-sample Fisher information defined in Eq. `(35)` (line 497).
   - **Note**: For $N$ i.i.d. sample pairs, the total Fisher information is $N I(R)$ (as noted in prose on line 499), so the intermediate reciprocal is $\frac{1}{N I(R)} = \frac{(1 - R^2)^2}{N(1 + R^2)}$ rather than $\frac{1}{I(R)}$.
   - **Counterexample**: For $N = 2$ and $R = 0$, $1 / I(0) = 1 \neq \frac{1}{2} = (1 - 0^2)^2 / (2(1 + 0^2))$. Formalized in `erratum_crb_single_sample_fisher_counterexample` ([`Papers/arxiv_2304_09242/Errata.lean`](Papers/arxiv_2304_09242/Errata.lean)).
   - **Amended formalization**: `toReal_fisherInfo_pi_bivariateNormalLaw` and `cramerRao_bivariateNormal_corr` in [`Papers/arxiv_2304_09242/CramerRao.lean`](Papers/arxiv_2304_09242/CramerRao.lean).

7. **LSE small-$a$ Taylor expansion constant (`template.tex`, Eq. `(42)`, Section 4.2)**
   - **Paper statement**: $h(x) \approx \frac{1}{a}(\log(2) + \frac{1}{2}(ax)^2 + \dots) \approx \frac{1}{a} + \frac{1}{2} a x^2$.
   - **Note**: Distributing $\frac{1}{a}$ across the expansion $\log(2 + (ax)^2 + \dots) = \log 2 + \frac{1}{2}(ax)^2 + O((ax)^4)$ yields the leading constant $a^{-1}\log 2$ rather than $a^{-1}$ (i.e., $h(x) = a^{-1}\log 2 + \frac{1}{2} a x^2 + O(a^3 x^4)$ as $a \to 0^+$). Because the constant term $a^{-1}\log 2$ cancels in the difference $f_{\text{LSE}, a}(x, y) = h(x + y) - h(x - y)$, the small-$a$ limit of the normalized LSE correlator is unaffected: $f_{\text{LSE}, a}(x, y) / a \to \frac{1}{2}((x + y)^2 - (x - y)^2) = 2xy$ as $a \to 0^+$.
   - **Formalization**: `lseBasis`, `lseCorrelator`, and `tendsto_lseCorrelator_div_nhdsGT_zero` in [`Papers/arxiv_2304_09242/Correlators.lean`](Papers/arxiv_2304_09242/Correlators.lean).

## Source & Attribution

- **Paper**: Zhili Xiao, Shantanu Chakrabartty, *"A Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear Decomposition"*, `arXiv:2304.09242` (v1), <https://arxiv.org/abs/2304.09242>.
- **Original License**: Copyright (c) 2023 the author(s), licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>), provided without warranties (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Formalization Notice**: This Lean 4 formalization is an AI-generated adapted work translating and proving the mathematical definitions, lemmas, propositions, and theorems of `arXiv:2304.09242v1` in Lean 4; no endorsement by the original authors is implied.

## Scope & Overview

This formalization covers all mathematical definitions, analytical formulas, and theorem proofs across Sections 1–4 of `arXiv:2304.09242v1`:

1. **Correlator Definitions, SLLN Consistency, and PWL Decomposition** (Sections 1–2):
   - Empirical correlator $\hat{R}_N = \frac{1}{N}\sum_{n=1}^N x_n y_n$ and its difference-of-squares decomposition $\frac{1}{4N}\sum_{n=1}^N ((x_n + y_n)^2 - (x_n - y_n)^2)$, non-linear empirical correlators $\hat{g}_N = \frac{1}{N}\sum_{n=1}^N f(x_n, y_n)$, almost-sure convergence via the strong law of large numbers, and consistency of calibrated estimators $g^{-1}(\hat{g}_N)$.
   - Reduction to zero-mean unit-variance variables via $\mathbb{E}[XY] = \mathbb{E}[(X - \mu_x)(Y - \mu_y)] + \mu_x \mu_y$ and identification of $\mathbb{E}[XY]$ with `ProbabilityTheory.pearsonCorr`.
   - Piecewise-linear (PWL) mixture representation $f(x, y) = h(x + y) - h(x - y)$ with $h(x) = \frac{1}{2}\sum_{l=1}^L w_l (|x - \alpha_l| + |x + \alpha_l|)$, and exact specializations/limits for linear rectifier ($L_1$), quadratic ($L_2$), margin-propagation (MP), Huber, and log-sum-exponential (LSE) correlators.
2. **Price's Theorem and Bivariate Gaussian Model** (Section 2, Section 4.2):
   - Standard bivariate normal law `bivariateNormalLaw R` (`ProbabilityTheory.multivariateGaussian 0 (corrMatrix R)`), density `bivariateNormalPDF R`, Cholesky/linear mixing representation $(S_1, R S_1 + \sqrt{1 - R^2} S_2)$, marginal laws of $X + Y$ and $X - Y$, and Price's theorem $\frac{\partial}{\partial R} \mathbb{E}[F(X, Y)] = \mathbb{E}[\partial_x \partial_y F(X, Y)]$ for $C^2$ functions of exponential growth.
3. **Expected Cross-Correlator Outputs** (Section 2, Section 4.2):
   - **Lemma 2.1**: Exact derivative $\frac{\partial g}{\partial R}$ and integral formula $g(R) = \mathbb{E}[f(X, Y)]$ for PWL mixture correlators.
   - **Example 1**: Closed-form $L_1$ expected response $g_{L1}(R) = \frac{2}{\sqrt{\pi}}(\sqrt{1 + R} - \sqrt{1 - R})$ and exact quartic polynomial inverse $R^2 = \frac{\pi}{4} y^2 - \frac{\pi^2}{64} y^4$.
   - **Example 2**: Riemann-sum convergence of the $L_2$ grid derivative to $\frac{2}{c}$ as $L, c \to \infty$ and exact quadratic expectation $\frac{2}{c} R$.
   - **Huber Ordering**: Fubini integral representation of the expected Huber correlator and the inequality $g_{\text{Huber}}(R) \le g_{L1}(R)$ for $R \in [0, 1]$.
4. **Extension to Non-Gaussian Distributions via Walsh–Hadamard Transform** (Section 3):
   - **Lemma 3.1**: Inner-product preservation $\frac{1}{N}\langle \Phi(\mathbf{x}), \Phi(\mathbf{y})\rangle = \frac{1}{N}\langle \mathbf{x}, \mathbf{y}\rangle \to R$ under orthogonal/isometric embeddings.
   - **Lemma 3.2**: Sylvester–Hadamard Walsh–Hadamard transform (WHT) matrices, row-sum structure ($n = 1$ vs. $n \neq 1$), multivariate Central Limit Theorem convergence (`MeasureTheory.TendstoInDistribution`) of transformed pairs $(x'_{j, i_j}, y'_{j, i_j})$ to $\mathcal{N}(0, \Sigma)$, and asymptotic convergence of $\mathbb{E}[f(x'_{j, i_j}, y'_{j, i_j})]$ to the Gaussian expected output $g(R)$.
5. **Fisher Information, Cramér–Rao Bound, SNR Scaling, and Empirical Variance** (Section 4):
   - **Lemma 4.1**: Log-likelihood differentiation, quadratic-mean score regularity (`InformationTheory.HasScoreAt`), single-sample Fisher information $I(R) = \frac{1 + R^2}{(1 - R^2)^2}$, $N$-sample tensorized Fisher information $N I(R)$, and unbiased estimator variance lower bound $\mathrm{Var}(\hat{R}) \ge \frac{(1 - R^2)^2}{N(1 + R^2)}$.
   - **SNR Doubling Rule**: $\mathrm{SNR}(\bar{\sigma}) = 20 \log_{10}(1/\bar{\sigma})$ increases by $10 \log_{10} 2 > 3\text{ dB}$ when $N$ doubles ($\bar{\sigma} \mapsto \bar{\sigma}/\sqrt{2}$).
   - **Non-Gaussian Empirical Variance**: Exact variance $\mathrm{Var}(XY) = 1 + R^2$ for the standard bivariate normal distribution versus $\mathrm{Var}(XY) = 1 - \frac{1}{5} R^2$ for the symmetric jointly uniform distribution.

Monte-Carlo simulation plots (Figures 3–7) and hardware implementation discussions (Section 5) are empirical/engineering commentary rather than mathematical theorems and are not formalized as numerical simulations.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2304_09242/Correlators.lean`](Papers/arxiv_2304_09242/Correlators.lean) | Sections 1–2 (`(1)`–`(10)`, `(19)`–`(27)`) | `empiricalCorrelator`, `empiricalCorrelator_eq_quarter_sub`, `empiricalCorrelator_tendsto_ae`, `empiricalNonlinearCorrelator_tendsto_ae`, `calibratedEstimator_tendsto_ae`, `pearsonCorr_eq_integral_mul_of_zero_mean_unit_var`, `pwlBasis`, `pwlCorrelator`, `l1Correlator`, `l1Inverse_l1ExpectedOutput`, `l2Correlator`, `tendsto_pwlCorrelator_l2Grid`, `mpCorrelator_eq_pwlCorrelator`, `huberCorrelator`, `tendsto_huberCorrelator_nhdsGT_zero`, `tendsto_mul_huberCorrelator_atTop`, `lseCorrelator`, `tendsto_lseCorrelator_atTop`, `tendsto_lseCorrelator_div_nhdsGT_zero` |
| [`Papers/arxiv_2304_09242/PricesTheorem.lean`](Papers/arxiv_2304_09242/PricesTheorem.lean) | Section 2 (`(11)`, `(13)`–`(14)`), Section 4.2 (`(37)`–`(39)`) | `corrMatrix`, `mixingMatrix`, `bivariateNormalLaw`, `bivariateNormalPDF`, `bivariateNormalLaw_eq_withDensity`, `bivariateNormalLaw_eq_map_gaussianReal_prod`, `hasLaw_linear_mixing`, `pearsonCorr_coords_bivariateNormalLaw`, `map_add_coords_bivariateNormalLaw`, `map_sub_coords_bivariateNormalLaw`, `integrable_of_exp_growth_bivariateNormalLaw`, `hasDerivAt_integral_bivariateNormalLaw` |
| [`Papers/arxiv_2304_09242/ExpectedCorrelators.lean`](Papers/arxiv_2304_09242/ExpectedCorrelators.lean) | Section 2 (`Lemma 2.1`, `Examples 1–2`), Section 4.2 | `pwlExpectedDeriv`, `pwlExpectedOutput`, `hasDerivAt_integral_pwlCorrelator`, `integral_pwlCorrelator_eq`, `integral_l1Correlator_eq`, `tendsto_pwlExpectedDeriv_l2Grid`, `tendsto_mul_l2FiniteRangeExpectedDeriv_atTop`, `integral_l2Correlator_eq`, `huberExpectedOutput`, `integral_huberCorrelator_eq`, `huberExpectedOutput_le_l1ExpectedOutput` |
| [`Papers/arxiv_2304_09242/WalshHadamardCLT.lean`](Papers/arxiv_2304_09242/WalshHadamardCLT.lean) | Section 3 (`Lemma 3.1`, `Lemma 3.2`) | `inner_mulVec_of_transpose_mul_eq_one`, `isometric_embedding_slln`, `whtMatrix`, `whtMatrix_two_eq`, `whtMatrix_mulVec_zero`, `card_sylvesterMatrix_row_pos_neg`, `whtMatrix_mulVec_of_ne_zero`, `tendstoInDistribution_whtPair`, `tendsto_integral_pwlCorrelator_whtPair` |
| [`Papers/arxiv_2304_09242/CramerRao.lean`](Papers/arxiv_2304_09242/CramerRao.lean) | Section 4 (`Lemma 4.1`, `(32)`–`(44)`) | `bivariateNormalLogLik`, `bivariateNormalCorrScoreFun`, `integral_neg_secondDeriv_bivariateNormalLogLik_eq`, `hasScoreAt_bivariateNormalLaw`, `toReal_fisherInfo_bivariateNormalLaw`, `toReal_fisherInfo_pi_bivariateNormalLaw`, `cramerRao_bivariateNormal_corr`, `correlatorSNR`, `correlatorSNR_div_sqrt_two`, `three_lt_ten_mul_logb_ten_two`, `variance_mul_coords_bivariateNormalLaw`, `correlatedUniformLaw`, `variance_mul_coords_correlatedUniformLaw` |
| [`Papers/arxiv_2304_09242/Errata.lean`](Papers/arxiv_2304_09242/Errata.lean) | Formalization notes counterexamples (`arXiv:2304.09242v1`) | `erratum_lemma1_prefactor_counterexample`, `erratum_example2_constant_offset_counterexample`, `erratum_mp_offset_counterexample`, `erratum_huber_onesided_counterexample`, `erratum_wht_identical_sum_counterexample`, `erratum_crb_single_sample_fisher_counterexample` |
| [`Papers/arxiv_2304_09242.lean`](Papers/arxiv_2304_09242/) | Umbrella export | Re-exports all six modules above |
