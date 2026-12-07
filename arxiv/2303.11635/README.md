# A Tail Estimate for Empirical Processes of Multivariate Gaussian under General Dependence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wen Huo and Yasutaka Shimizu, *"A tail estimate for empirical processes of multivariate Gaussian under general dependence"* ([`arXiv:2303.11635v1`](https://arxiv.org/abs/2303.11635), submitted March 21, 2023; manuscript dated March 20, 2023; MSC 2020: 60E15), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all definitions, Hermite polynomial identities, $L^2(P)$ increment bounds, generic chaining tail and expectation estimates, dyadic quantile bracketing lemmas, and asymptotic little-$o$ convergence rates in `main.tex` (`arXiv:2303.11635v1`):

- **Hermite polynomial foundations (Section 2 & Section 3, Appendix)**: Rodrigues derivative formula (`Definition 2.2`), exponential generating function (`Theorem 3.1`), Hilbert basis $\{H_k(t/\sigma) : k \ge 0\}$ of $L^2(\mathcal{N}(0, \sigma^2))$ (`Theorem 3.2`), and Mehler's bivariate Hermite expectation identity (`Theorem 3.3`).
- **Generic chaining under general Gaussian dependence (Section 2 & Section 4)**: Empirical process notation (`Definition 2.1`), entropy numbers (`Definition 2.3`), empirical process size (`Definition 2.4`), the $L^2(P)$ increment inequality (`Lemma 4.1`), the polynomial tail estimate (`Theorem 4.2`), and the expectation size bound (`Corollary 4.3`).
- **Half-line indicator classes and convergence rates (Section 5 & Abstract)**: Dyadic quantile grid chaining bound (`Lemma 5.1`), full-class quantile bracketing bound (`Lemma 5.2`), explicit polynomial-exponent and little-$o$ convergence rates (`Theorem 5.3` and the abstract $o(n^{-1/2 + \varepsilon})$ bound under linear correlation growth), plus a non-vacuity benchmark on a non-i.i.d. stationary 1-step moving-average Gaussian process.

Three mathematical discrepancies in `arXiv:2303.11635v1`—variance vs. standard-deviation scaling in Section 4, signed vs. absolute correlation sum in Lemma 4.1 under negative correlations, and the $L^2(\gamma)$ vs. $L^\infty$ covering radius of the proof's dyadic grid in Lemma 5.1 (whose existential statement holds at finer scale $\delta' = 2\delta^2$)—together with the regularity and separability hypotheses needed for Theorem 4.2 and Corollary 4.3 are documented with explicit compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Reference (`arXiv:2303.11635v1`) | Key Lean Declarations (`Papers.arxiv_2303_11635`) |
| :--- | :--- | :--- |
| [`Hermite.lean`](Papers/arxiv_2303_11635/Hermite.lean) | Def. 2.2, Thm. 3.1, Thm. 3.2, Thm. 3.3, Appendix | `normHermite_eq_rodrigues`, `hasSum_normHermite_generating`, `exp_eq_tsum_normHermite`, `scaledGaussianMeasure`, `scaledHermiteHilbertBasis`, `integral_normHermite_div_mul_scaledGaussianMeasure`, `integral_normHermite_bivariate_of_hasGaussianLaw`, `integral_normHermite_bivariate_multivariateGaussian` |
| [`EmpiricalProcess.lean`](Papers/arxiv_2303_11635/EmpiricalProcess.lean) | Def. 2.1, Def. 2.3, Def. 2.4, Lem. 4.1 | `empiricalExpectation_fin_eq_sum_range`, `l2Dist`, `entropyNumber_eq_sInf_card_eq`, `empiricalProcessSup`, `empiricalProcessSize`, `IsPointwiseMeasurable`, `corrEntry`, `signedCorrSum`, `absCorrSum`, `lpNorm_centered_empiricalExpectation_sub_le`, `lpNorm_empiricalExpectation_sub_le`, `lpNorm_empiricalExpectation_sub_le_of_nonneg_corr` |
| [`Chaining.lean`](Papers/arxiv_2303_11635/Chaining.lean) | Thm. 4.2, Cor. 4.3 | `closestInNet`, `chainingC1`, `netLinkCount`, `chainingC2`, `measureReal_empiricalProcessSup_ge_le`, `measureReal_empiricalProcessSup_finset_ge_le`, `integrable_empiricalProcessSup`, `empiricalProcessSize_le`, `empiricalProcessSize_finset_le`, `empiricalProcessSize_finset_le_of_finite_chain` |
| [`IndicatorGrid.lean`](Papers/arxiv_2303_11635/IndicatorGrid.lean) | Sec. 4 Remark, Lem. 5.1 | `centeredIndicator`, `indicatorClass`, `l2Dist_centeredIndicator_zero_eq_sqrt`, `l2Dist_centeredIndicator_eq_sqrt`, `instIsPointwiseMeasurableIndicatorClass`, `dyadicQuantile`, `dyadicGridFinset`, `empiricalProcessSize_dyadicGridFinset_le`, `exists_finset_indicator_chaining_bound` |
| [`Indicators.lean`](Papers/arxiv_2303_11635/Indicators.lean) | Lem. 5.2, Thm. 5.3, Abstract $o(n^{-1/2+\varepsilon})$ | `indicatorChainingConst`, `empiricalProcessSize_indicatorClass_le_of_le_half`, `empiricalProcessSize_indicatorClass_le_of_nonneg_corr`, `empiricalProcessSize_indicatorClass_le_rpow`, `tendsto_empiricalProcessSize_indicatorClass_div_rpow`, `tendsto_empiricalProcessSize_indicatorClass_div_nat_rpow` |
| [`Counterexamples.lean`](Papers/arxiv_2303_11635/Counterexamples.lean) | Sec. 4, Lem. 4.1, Thm. 4.2, Cor. 4.3, Lem. 5.1, Thm. 5.3 | `normHermite_div_variance_sq_integral_ne_one`, `bivariate_signed_corr_sum_lt_hermite2_variance`, `lemma4_1_signed_corr_counterexample`, `l2Dist_centeredIndicator_dyadicGridFinset_gt`, `ma1GaussianMeasure`, `ma1Process`, `covariance_ma1Process_zero_one`, `absCorrSum_ma1Process_le`, `measureReal_empiricalProcessSup_ge_le_ma1Process_witness`, `tendsto_empiricalProcessSize_ma1Process_div_nat_rpow` |

## Source & Attribution

- **Title**: *A tail estimate for empirical processes of multivariate Gaussian under general dependence*
- **Authors / Creators**: Wen Huo, Yasutaka Shimizu
- **Copyright Notice**: Copyright © 2023 Wen Huo and Yasutaka Shimizu
- **Source Preprint**: [`arXiv:2303.11635v1`](https://arxiv.org/abs/2303.11635) (`https://arxiv.org/abs/2303.11635`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [License Summary](https://creativecommons.org/licenses/by/4.0/) | [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind under CC BY 4.0 Section 5 ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`arXiv:2303.11635v1`).
- **Non-Endorsement Notice**: Neither the original authors nor their institutions endorse this formalization or any modifications made herein.

## Formalization Notes

This section records mathematical adjustments and explicit regularity hypotheses introduced when formalizing Wen Huo and Yasutaka Shimizu, *"A tail estimate for empirical processes of multivariate Gaussian under general dependence"* (`arXiv:2303.11635v1`, `main.tex`), together with compiling Lean 4 counterexamples in [`Counterexamples.lean`](Papers/arxiv_2303_11635/Counterexamples.lean) and the sharp repaired statements formalized in this directory.

### 1. Variance vs. Standard-Deviation Scaling in Section 4 (`arXiv:2303.11635v1`, lines 127–140)

- **Compiled statement**: Section 4 (line 127) fixes $\gamma$ as a centered Gaussian measure with variance $\sigma > 0$ ($\mathcal{N}(0, \sigma)$, consistent with the correlation ratio $d_{ij} = \sigma_{ij} / \sigma$ in Lemma 4.1, line 129), whereas the proof of Lemma 4.1 (lines 133–137) expands $f(X_i) - g(X_i)$ in the functions $H_k(X_i / \sigma)$ rather than $H_k(X_i / \sqrt{\sigma})$.
- **Counterexample**: For $\sigma = 4$ and $\gamma = \mathcal{N}(0, 4)$, dividing by the variance $\sigma = 4$ rather than the standard deviation $\sqrt{\sigma} = 2$ gives
  $$\int_{\mathbb{R}} \left(H_1\left(\frac{t}{4}\right)\right)^2 d\gamma(t) = \frac{1}{4} \ne 1,$$
  so $\{H_k(t/\sigma) : k \ge 0\}$ is not orthonormal in $L^2(\mathcal{N}(0, \sigma))$ when $\sigma \ne 1$. This is formalized in `Papers.arxiv_2303_11635.normHermite_div_variance_sq_integral_ne_one`.
- **Sharp repair**: Expanding in the orthonormal basis $\{H_k(t / \sqrt{\sigma}) : k \ge 0\}$ of $L^2(\mathcal{N}(0, \sigma))$ (`Papers.arxiv_2303_11635.scaledHermiteHilbertBasis` evaluated at scale $\sqrt{\sigma}$) restores exact $L^2(\gamma)$ isometry and aligns with Mehler's formula (`Theorem 3.3`, line 122), which yields $\mathbb{E}[H_k(X_i / \sqrt{\sigma}) H_l(X_j / \sqrt{\sigma})] = \delta_{k,l} d_{ij}^k$ with $d_{ij} = \sigma_{ij} / \sigma$.

### 2. Signed Correlation Sum $\Delta_n$ vs. Absolute Correlation Sum in Lemma 4.1 (`arXiv:2303.11635v1`, lines 128–142)

- **Compiled statement**: Lemma 4.1 (Section 4, lines 128–130) states that for all $f, g \in L^2(\gamma)$ with expectation $0$,
  $$\|\widehat{P_n}(f) - \widehat{P_n}(g)\|_2 \le \frac{\sqrt{\Delta_n}}{n} \|f - g\|_2, \qquad \Delta_n = \sum_{i,j=1}^n d_{ij}, \quad d_{ij} = \frac{\sigma_{ij}}{\sigma},$$
  and deduces line 139 from line 138 via $\sum_{k \ge 1} c_k^2 d_{ij}^k \le d_{ij} \sum_{k \ge 1} c_k^2$ without taking absolute values on $d_{ij}$ (and without assuming $d_{ij} \ge 0$ or $\Delta_n \ge 0$).
- **Counterexample**: When $d_{ij} < 0$, even powers $d_{ij}^{2m}$ remain positive while $d_{ij} < 0$. Taking $n = 2$, $\sigma = 1$, $Z = (X_1, X_2) \sim \mathcal{N}(0, \left(\begin{smallmatrix} 1 & -3/4 \\ -3/4 & 1 \end{smallmatrix}\right))$, and $f = H_2 \in L^2(\mathcal{N}(0, 1))$ ($\mathbb{E}[f] = 0$, $\|f\|_2^2 = 1$), we have $\Delta_2 = 1 - \frac{3}{4} - \frac{3}{4} + 1 = \frac{1}{2}$, so $\frac{\Delta_2}{2^2} \|f\|_2^2 = \frac{1}{8}$, whereas
  $$\mathbb{E}[\widehat{P_2}(f)^2] = \frac{1}{4}\left(1 + 2\left(-\frac{3}{4}\right)^2 + 1\right) = \frac{25}{32} > \frac{1}{8}.$$
  This is formalized in `Papers.arxiv_2303_11635.bivariate_signed_corr_sum_lt_hermite2_variance` and in full `IsGaussianProcess`/`signedCorrSum`/`lpNorm` operator form in `Papers.arxiv_2303_11635.lemma4_1_signed_corr_counterexample`.
- **Sharp repair**: Using $|d_{ij}|^k \le |d_{ij}|$ for $k \ge 1$ and $|d_{ij}| \le 1$, replacing $\Delta_n$ with the absolute correlation sum $\sum_{i,j=1}^n |d_{ij}|$ (`absCorrSum`) holds unconditionally for arbitrary correlation signs (`lpNorm_empiricalExpectation_sub_le`), and coincides with $\Delta_n$ (`signedCorrSum`) whenever all pairwise correlations satisfy $d_{ij} \ge 0$ (`lpNorm_empiricalExpectation_sub_le_of_nonneg_corr`).

### 3. Covering Radius of the Dyadic Quantile Grid $F_\delta$ in Lemma 5.1 (`arXiv:2303.11635v1`, lines 188–195)

- **Compiled statement and proof construction**: Lemma 5.1 (Section 5, lines 188–190) asserts that for sufficiently small $\delta > 0$, there exists a finite subset $F_\delta \subseteq F$ with $\mathbb{E}(\sup_{f \in F_\delta} |\widehat{P_n}(f)|) \le C(\log \frac{1}{\delta})^{3/2}\frac{\sqrt{\Delta_n}}{n}$ and $\sup_{f \in F} d(f, F_\delta) \le 2\delta$ in the $L^2(\gamma)$ metric $d$. The proof (line 193) constructs $F_\delta$ at dyadic resolution $\frac{1}{2^{m+1}} < \delta \le \frac{1}{2^m}$.
- **Counterexample for the proof's scale**: For two centered half-line indicators $f_x(t) = 1_{\{t \le x\}} - \Phi(x)$ and $f_y(t) = 1_{\{t \le y\}} - \Phi(y)$ with $|\Phi(x) - \Phi(y)| = \eta \in [0, 1]$, their exact $L^2(\gamma)$ distance is $d(f_x, f_y) = \sqrt{\eta(1 - \eta)}$ (`l2Dist_centeredIndicator_eq_sqrt`), which is of order $\sqrt{\eta}$ rather than $O(\eta)$ as $\eta \to 0^+$. Specifically, for any atomless probability measure $\gamma$ on $\mathbb{R}$ (such as $\mathcal{N}(0, 1)$) at $\delta = 1/16$ ($m = 4$), the centered half-line indicator at quantile $p = 1/32$ has $L^2(\gamma)$ distance at least $\sqrt{31/1024} \approx 0.1740 > 1/8 = 2\delta$ to every element of $\{0\} \cup F_\delta$, formalized in `Papers.arxiv_2303_11635.l2Dist_centeredIndicator_dyadicGridFinset_gt`.
- **Faithful Lemma 5.1 proof and Lemma 5.2 $L^\infty$ bracketing**: The literal existential statement of Lemma 5.1 holds with exact $L^2(\gamma)$ covering radius $2\delta$ (`exists_finset_indicator_chaining_bound`) by taking the finer dyadic scale $\delta' = 2\delta^2$ and absorbing $2^{3/2}$ into the universal constant $C$. Meanwhile, for Lemma 5.2 (`empiricalProcessSize_indicatorClass_le_of_le_half`), the dyadic quantile grid at resolution $\frac{1}{2^{m+1}} < \delta \le \frac{1}{2^m}$ brackets every $f_x \in F$ pointwise in $L^\infty$ between two grid elements $g_{\mathrm{lo}}, g_{\mathrm{hi}} \in \{0\} \cup F_\delta$ up to an additive constant $2^{-m} \le 2\delta$:
  $$g_{\mathrm{lo}}(t) - 2^{-m} \le f_x(t) \le g_{\mathrm{hi}}(t) + 2^{-m} \qquad \forall t \in \mathbb{R},$$
  which directly yields the $2\delta$ sup-norm transfer without requiring an $L^2(\gamma)$ radius bound at scale $2^{-m} \approx \delta$.

### 4. Regularity, Separability, and Near-Optimal Cover Hypotheses in Theorem 4.2 and Corollary 4.3 (`arXiv:2303.11635v1`, lines 146–179)

- **Context**: In Theorem 4.2 and Corollary 4.3 (Section 4, lines 146–179), controlling uncountable suprema over $F \subseteq L^2(\gamma)$ requires making standard measurability and separability hypotheses explicit in Lean: pointwise sequential separability (`IsPointwiseMeasurable`) so that the supremum over $F$ is realized on a countable subset, $L^2(\gamma)$ representative separation (`f =ᵐ[γ] g → f = g`) so that nearest-point projections are uniquely determined on the nets, and series summability of the chaining constants $C_1$ and $C_2$.
- **Formalization structure**: In [`Chaining.lean`](Papers/arxiv_2303_11635/Chaining.lean), `measureReal_empiricalProcessSup_ge_le` and `empiricalProcessSize_le` make these hypotheses explicit and chain backwards through near-optimal internal covers of sizes $|\pi_k| \le N_k$ rather than assuming that the fixed nets $\pi_k$ attain every entropy number simultaneously. For finite classes `S : Finset (ℝ → ℝ)`, the specializations `measureReal_empiricalProcessSup_finset_ge_le`, `empiricalProcessSize_finset_le`, and `empiricalProcessSize_finset_le_of_finite_chain` discharge pointwise measurability and compactness automatically.
