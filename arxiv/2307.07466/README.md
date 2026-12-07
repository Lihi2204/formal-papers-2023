# Comparing Scale Parameter Estimators for Gaussian Process Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum Likelihood

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2307.07466v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero imported megatheorems.

## Formalization Notes

### Statement Discrepancies and Formalization Notes for `arXiv:2307.07466v3`

This document records two boundary/partition statement discrepancies and four minor display notes encountered while formalizing Masha Naslidnyk, Motonobu Kanagawa, Toni Karvonen, and Maren Mahsereci, *"Comparing Scale Parameter Estimators for Gaussian Process Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum Likelihood"* (`arXiv:2307.07466v3`).

---

### 1. Statement Discrepancies

### 1.1 Rough Hölder Regime ($l = 0, 0 < \alpha < 1 / 2$) Under Mesh-Size Upper Bounds Alone

- **Source location**: Theorem 7 (Section 4.1), Theorem 8 (Section 4.1), Theorem 14 (Section 4.3), and their proofs in Section 7.2.
- **Observation**: All three deterministic Hölder theorems assume only the upper mesh-size bound $\|\mathcal{P}_N\| = \max_n \Delta x_n = \mathcal{O}(N^{-1})$ (without quasi-uniformity) and conclude $\mathcal{O}(N^{1 - 2\alpha})$ when $l = 0$ for all $0 < \alpha \le 1$. In Section 7.2, the proof bounds $\Delta x_n^{2\alpha - 1}$ above using $\Delta x_n \le \|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$. That step is monotone when $2\alpha - 1 \ge 0$ (i.e., $\alpha \ge 1 / 2$, and for all $l \ge 1$), whereas when $l = 0$ and $0 < \alpha < 1 / 2$ the exponent $2\alpha - 1$ is negative, so arbitrarily short subintervals make $\Delta x_n^{2\alpha - 1}$ arbitrarily large even while $\max_n \Delta x_n = \mathcal{O}(N^{-1})$.
- **Formalization in `Papers/arxiv_2307_07466/Deterministic.lean`**:
  1. **Unconditional theorems on the smooth range $l + \alpha \ge 1 / 2$**: `sigmaSqCV_isBigO_of_memHolderSpace`, `sigmaSqML_isBigO_of_memHolderSpace`, and `sigmaSqICV_isBigO_of_memHolderSpace` prove the exact stated bounds under $\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ alone whenever $l \ge 1$ or $\alpha \ge 1 / 2$.
  2. **Counterexamples for $l = 0, 0 < \alpha < 1 / 2$**: `exists_counterexample_sigmaSqCV_holder_lt_half`, `exists_counterexample_sigmaSqML_holder_lt_half`, and `exists_counterexample_sigmaSqICV_holder_lt_half` construct $f(x) = \max(x, 0)^\alpha \in C^{0, \alpha}([0, T])$ with $f(0) = 0$ and partitions $\mathcal{P}_N$ satisfying $\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ (placing three steps of length $\delta_N \asymp N^{-3 / (1 - 2\alpha)}$ near $0$ and equispaced steps on the remainder of $[0, T]$) along which $\hat{\sigma}_{\mathrm{ML}}^2$, $\hat{\sigma}_{\mathrm{ICV}}^2$, and $\hat{\sigma}_{\mathrm{CV}}^2$ grow at least as fast as $c N^2 \neq \mathcal{O}(N^{1 - 2\alpha})$.
  3. **Sharp quasi-uniform repair across all $l \ge 0, 0 < \alpha \le 1$**: `sigmaSqCV_isBigO_of_memHolderSpace_quasiUniform`, `sigmaSqML_isBigO_of_memHolderSpace_quasiUniform`, and `sigmaSqICV_isBigO_of_memHolderSpace_quasiUniform` establish the full stated rates across the entire smoothness range under `IsQuasiUniform P` (matching the quasi-uniform hypothesis already assumed in Theorems 11, 12, and 15).

### 1.2 Near-Node Blow-Up of $\sup_{x \in [0, T]} R^{\mathbb{E}}(x, N)$ for $l = 0, 0 < H < 1 / 2$

- **Source location**: Theorem 16 (Section 5), the interior cross-validation display in Section 5, and Section 7.5 (where the $l = 0$ case is left to the reader).
- **Observation**: On each open subinterval $(x_{n-1}, x_n)$ with $u = x - x_{n-1} > 0$ and $v = x_n - x > 0$, the normalized expected squared error under $f \sim \mathcal{GP}(0, k_{0, H})$ equals
  $$\frac{\mathbb{E}[(f(x) - m_N(x))^2]}{k_N(x)} = u^{2H - 1} + v^{2H - 1} - (u + v)^{2H - 1}.$$
  When $1 / 2 \le H < 1$, $2H - 1 \ge 0$ and the expression is bounded on $(x_{n-1}, x_n)$ by $2 \Delta x_{n-1}^{2H - 1}$, giving $\sup_{x \in [0, T]} R^{\mathbb{E}}(x, N) = \Theta(1)$ for CV, ML, and ICV. When $0 < H < 1 / 2$, however, $2H - 1 < 0$ and $u^{2H - 1} \to +\infty$ as $x \to x_{n-1}^+$ (or $v^{2H - 1} \to +\infty$ as $x \to x_n^-$), because the Brownian posterior variance $k_N(x) = u v / (u + v) \sim u$ vanishes linearly near grid nodes while the fractional Brownian mean-square interpolation error behaves like $u^{2H}$. Consequently, for fixed $N$, the set $\{R^{\mathbb{E}}(x, N) : x \in [0, T]\}$ is not bounded above when $l = 0$ and $0 < H < 1 / 2$.
  *(Note also a harmless boundary omission in Theorem 16, Section 5, which lists $H \in (0, 1/2)$ and $H \in (1/2, 1)$ for $l = 1$; at $H = 1 / 2$ both branches evaluate to $\Theta(1)$.)*
- **Formalization in `Papers/arxiv_2307_07466/CredibleIntervals.lean`**:
  1. **Full $[0, T]$ supremum rates on $l = 0, 1 / 2 \le H < 1$ and $l = 1, 0 < H < 1$**: `supExpectedRatioCV_isTheta`, `supExpectedRatioML_isTheta`, and `supExpectedRatioICV_isTheta` prove the exact $\Theta(\cdot)$ rates over all of $x \in [0, T]$ (including $l = 1, H = 1 / 2$).
  2. **Unboundedness for $l = 0, 0 < H < 1 / 2$**: `not_bddAbove_expectedRatio_of_hurst_lt_half` proves that for every partition of $[0, T]$, the image of $[0, T]$ under `normExpectedError` ($N \ge 1$), `expectedRatioML` ($N \ge 1$), `expectedRatioCV` ($N \ge 2$), and `expectedRatioICV` ($N \ge 3$) is not bounded above (`¬ BddAbove`).
  3. **Sharp $\delta$-interior $\Theta(1)$ repair across all $0 < H < 1$**: `supExpectedRatio_deltaInterior_isTheta` proves that on the $\delta$-shrunk subinterval union `deltaInterior (grid N) δ` $= \bigcup_n [x_{n-1} + \delta \Delta x_{n-1}, x_n - \delta \Delta x_{n-1}]$ for any $0 < \delta \le 1 / 2$, the supremum of $R_{\mathrm{CV}}^{\mathbb{E}}$, $R_{\mathrm{ML}}^{\mathbb{E}}$, and $R_{\mathrm{ICV}}^{\mathbb{E}}$ is $\Theta(1)$ across the entire Hurst range $0 < H < 1$.

---

### 2. Minor Display and Typographical Notes

1. **Section 7.3**: in the algebraic refactoring of $\mathbb{E}[\hat{\sigma}_{\mathrm{CV}}^2]$ for $l = 0$, the first boundary factor is printed as $(x_1 / \Delta x_1^{2H - 1} + 1)^{2H - 1}$ instead of $(x_1 / \Delta x_1 + 1)^{2H - 1}$; the subsequent step uses the intended ratio $x_1 / \Delta x_1$.
2. **Appendix A**: the middle expression for $\sum_{p=1}^N \hat{\sigma}_{\mathrm{CV}(p)}^2$ includes a stray factor $\frac{1}{N}$, which is omitted on the next line, leaving the final identity $\hat{\sigma}_{\mathrm{ML}}^2 = \frac{1}{N} \sum_{p=1}^N \hat{\sigma}_{\mathrm{CV}(p)}^2$ (`sigmaSqMLGeneral_eq_avg_sigmaSqLPO` in `LeavePOut.lean`) exact.
3. **Appendix B**: the displayed sums defining $V^2(f)$, $V_0^2(f)$, and $V_1^2(f)$ omit the boundary intervals $[0, x_1]$, $[0, x_2]$, and $[x_{2\lfloor(N-1)/2\rfloor + 1}, T]$. Under the boundary continuity assumptions $\lim_{x \to 0^+} f(x) = f(0) = 0$ and $\lim_{x \to T^-} f(x) = f(T)$ of Theorem 10, those boundary increments tend to $0$, so both conventions have the same limit (`tendsto_sigmaSqCV_equispaced_of_even_odd_quadVar` and `tendsto_sigmaSqCV_equispaced_of_quadVar` in `QuadraticVariation.lean`).
4. **Appendix C**: the displayed formula for $\hat{\sigma}_{\mathrm{CV}(p)}^2$ omits the $\frac{1}{p}$ inner average factor from the general leave-$p$-out formula, and the displayed formula for $I_{p, i, n}$ omits the exponent ${}^2$ on the numerator $[\Delta x_{p, i, n}^- (f_{\lceil p, i, n \rceil} - f_{p, i, n}) - \Delta x_{p, i, n}^+ (f_{p, i, n} - f_{\lfloor p, i, n \rfloor})]^2$. Both are restored in `bmLPOResidualTerm` and `sigmaSqLPO_bmKernel_eq_explicit` (`LeavePOut.lean`).

## Source & Attribution

- **Title**: *Comparing Scale Parameter Estimators for Gaussian Process Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum Likelihood*
- **Author(s)**: Masha Naslidnyk, Motonobu Kanagawa, Toni Karvonen, Maren Mahsereci
- **Copyright**: Copyright © 2023 Masha Naslidnyk, Motonobu Kanagawa, Toni Karvonen, Maren Mahsereci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.07466 (`arXiv:2307.07466v3`); DOI: https://doi.org/10.1137/23M1586884; SIAM/ASA Journal on Uncertainty Quantification (2025), 13(2), pp. 679--717
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all mathematical definitions, propositions, theorems, remarks, and appendix derivations in `arXiv:2307.07466v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Gaussian process interpolation and scale estimation (Section 2 & Appendix A)**: general kernel Gram matrices, simple-kriging posterior mean and covariance bridged to `ProbabilityTheory.simpleKrigingPredMean` and `ProbabilityTheory.simpleKrigingPredCov`, global optimality of the closed-form maximum-likelihood ($\hat{\sigma}_{\mathrm{ML}}^2$) and leave-one-out cross-validation ($\hat{\sigma}_{\mathrm{CV}}^2$) estimators over $(0, \infty)$, sequential predictive decomposition of $\hat{\sigma}_{\mathrm{ML}}^2$, and the exact combinatorial identity $\hat{\sigma}_{\mathrm{ML}}^2 = \frac{1}{N} \sum_{p=1}^N \hat{\sigma}_{\mathrm{CV}(p)}^2$ averaging all leave-$p$-out cross-validation estimators.
- **Explicit Brownian posterior and scale estimators (Section 3 & Appendix C)**: strict positive definiteness and explicit tridiagonal inverse of the Brownian Gram matrix $k_{\mathrm{BM}}(\mathbf{x}, \mathbf{x})$ for $0 < x_1 < \dots < x_N$, closed-form piecewise-linear posterior mean and piecewise-quadratic posterior covariance, and explicit finite-difference representations of $\hat{\sigma}_{\mathrm{CV}}^2$, $\hat{\sigma}_{\mathrm{ICV}}^2$, $\hat{\sigma}_{\mathrm{ML}}^2$, and $\hat{\sigma}_{\mathrm{CV}(p)}^2$.
- **Function spaces and Gaussian-process priors (Section 3.3–3.5)**: Hölder spaces $C^{l, \alpha}([0, T])$ with monotonicity and strict inclusion witnesses ($C^{l+1} \subsetneq C^{l, 1}$ and $C^{l, \alpha_1} \subsetneq C^{l, \alpha_2}$ for $\alpha_2 < \alpha_1$), fractional Brownian motion ($k_{0, H}$) and integrated fractional Brownian motion ($k_{1, H}$) kernels with explicit evaluation of the double integral and `ProbabilityTheory.IsCovarianceKernel` positive semidefiniteness for $H \in (0, 1]$, and vanishing quadratic variation for $f \in C^{l, \alpha}([0, T])$ whenever $l + \alpha > 1 / 2$.
- **Deterministic asymptotic rates and quadratic-variation limits (Section 4.1, Section 4.3, & Appendix B)**:
  - Unconditional $\mathcal{O}(\cdot)$ rates under $\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ across the entire smooth regime $l + \alpha \ge 1 / 2$, together with the exact Riemann-integral limit $N \hat{\sigma}_{\mathrm{ML}}^2 \to \int_0^T f'(x)^2\,\mathrm{d}x$ and tight $\Theta(N^{-1})$ ML rate for non-zero $f \in C^{l, \alpha}([0, T])$ ($l \ge 1, f(0) = 0$).
  - Sharp quasi-uniform repair across all $l \ge 0, 0 < \alpha \le 1$, paired with explicit clustered-partition counterexamples in the rough sub-regime $l = 0, 0 < \alpha < 1 / 2$ (documented in [Formalization Notes](#formalization-notes)).
  - Equispaced quadratic-variation limits $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{ML}}^2 = V^2(f) / T$ and $\lim_{N \to \infty} \hat{\sigma}_{\mathrm{CV}}^2 = V^2(f) / T$, as well as the Appendix B generalization to distinct even- and odd-subgrid quadratic variations.
- **Random setting and almost-sure consistency (Section 4.2 & Section 4.3)**: tight $\Theta(\cdot)$ expected rates on quasi-uniform grids for $\mathbb{E}[\hat{\sigma}_{\mathrm{CV}}^2]$, $\mathbb{E}[\hat{\sigma}_{\mathrm{ML}}^2]$, and $\mathbb{E}[\hat{\sigma}_{\mathrm{ICV}}^2]$ under $f \sim \mathcal{GP}(0, k_{l, H})$ ($l \in \{0, 1\}, 0 < H < 1$), and almost-sure consistency $\hat{\sigma}_{\mathrm{ML}}^2 \to \sigma_0^2$ and $\hat{\sigma}_{\mathrm{CV}}^2 \to \sigma_0^2$ on equispaced grids in the well-specified Brownian setting.
- **Credible intervals and calibration ratios (Section 5)**: asymptotic $\Theta(\cdot)$ rates of $\sup_{x \in [0, T]} R^{\mathbb{E}}(x, N)$ for CV, ML, and ICV throughout $l = 0, 1 / 2 \le H < 1$ and $l = 1, 0 < H < 1$; proof that $\{R^{\mathbb{E}}(x, N) : x \in [0, T]\}$ is unbounded near grid nodes when $l = 0, 0 < H < 1 / 2$, paired with a sharp $\delta$-interior $\Theta(1)$ repair across all $0 < H < 1$ (see [Formalization Notes](#formalization-notes)); and canonical probability-space realization witnesses.

*Out of formal scope*: the numerical plots and empirical Matérn experiments in Section 6 (except the smoothness indices $l[f], \alpha[f]$ in Eq. (22), which are formalized in `FunctionSpaces.lean`) and Appendix D are empirical illustrations rather than mathematical theorems.

## Module Structure & Source Correspondence

| Module | Paper Sections & Items | Principal Declarations (`Papers.arxiv_2307_07466.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (Eqs. (1), (3)–(9)), §3.2 (Eq. (10)) | `gpPostMean`, `gpPostCov`, `rkhsNormSqOn_insert_sub`, `sigmaSqMLGeneral`, `sigmaSqCVGeneral`, `sigmaSqICVGeneral`, `isMinOn_mlLoss_sigmaSqMLGeneral`, `isMinOn_looCVLoss_sigmaSqCVGeneral`, `sigmaSqMLGeneral_eq_sigmaSqMLSequential`, `IsIntervalPartition`, `IsQuasiUniform`, `stepSize_bounds_of_isQuasiUniformWith`, `equispacedPts` |
| `ExplicitPosterior.lean` | §3.1, §7.1 (explicit Brownian posterior & estimator formulas) | `posDef_gramMatrix_bmKernel`, `gramMatrix_bmKernel_inv_eq_bmGramInv`, `gpZeroPostMean_bmKernel_interval`, `gpZeroPostCov_bmKernel_same_interval`, `gpZeroPostCov_bmKernel_separated`, `sigmaSqCV_eq_explicit`, `sigmaSqICV_eq_cvInteriorSum`, `sigmaSqML_eq_explicit` |
| `LeavePOut.lean` | §2.2 (Remark 1), App. A, App. C | `sigmaSqLPO`, `sigmaSqLPO_one_eq_sigmaSqCVGeneral`, `sigmaSqMLGeneral_eq_avg_sigmaSqLPO`, `bmLPOResidualTerm`, `sigmaSqLPO_bmKernel_eq_explicit` |
| `FunctionSpaces.lean` | §3.3 (Definition 4), §3.4 (Eqs. (11)–(12)), §3.5 (Proposition 6), §6 (Eq. (22)) | `MemHolderSpace`, `memHolderSpace_mono`, `exists_memHolderSpace_one_not_contDiffOn_succ`, `exists_memHolderSpace_not_higher_exp`, `fbmKernel`, `ifbmKernel_eq_ifbmKernelExplicit`, `gpPriorKernel`, `isCovarianceKernel_gpPriorKernel`, `HasQuadraticVariation`, `hasQuadraticVariation_zero_of_memHolderSpace` |
| `Deterministic.lean` | §4.1 (Theorems 7–8, Remark 9), §4.3 (Theorem 14), §7.2, §7.4 | `sigmaSqCV_isBigO_of_memHolderSpace`, `sigmaSqCV_isBigO_of_memHolderSpace_quasiUniform`, `tendsto_mul_sigmaSqML_integral_deriv_sq`, `sigmaSqML_isTheta_inv_of_memHolderSpace`, `sigmaSqML_isBigO_of_memHolderSpace`, `sigmaSqML_isBigO_of_memHolderSpace_quasiUniform`, `sigmaSqICV_isBigO_of_memHolderSpace`, `sigmaSqICV_isBigO_of_memHolderSpace_quasiUniform`, `exists_counterexample_sigmaSq{CV,ML,ICV}_holder_lt_half` |
| `QuadraticVariation.lean` | §4.1 (Theorem 10, Eq. (17)), §7.2, App. B | `tendsto_sigmaSqML_equispaced_of_quadVar`, `tendsto_sigmaSqCV_equispaced_of_even_odd_quadVar`, `tendsto_sigmaSqCV_equispaced_of_quadVar` |
| `GPMoments.lean` | §7.3 | `integral_linear_comb_sq`, `integral_increment_sq_fbm`, `integral_left_boundary_sq_fbm`, `integral_weighted_diff_sq_fbm`, `integral_increment_sq_ifbm`, `integral_left_boundary_sq_ifbm`, `integral_weighted_diff_sq_ifbm` |
| `Random.lean` | §4.2 (Theorems 11–12), §4.3 (Theorem 15), §7.3, §7.4 | `expectedSigmaSqCV_isTheta_of_gpPrior`, `expectedSigmaSqML_isTheta_of_gpPrior`, `expectedSigmaSqICV_isTheta_of_gpPrior` |
| `Consistency.lean` | §4.2 (Proposition 13) | `ae_tendsto_sigmaSqML_equispaced_of_bm`, `ae_tendsto_sigmaSqCV_equispaced_of_bm`, `ae_tendsto_sigmaSqML_equispaced_of_bm_kernel`, `ae_tendsto_sigmaSqCV_equispaced_of_bm_kernel` |
| `CredibleIntervals.lean` | §5 (Eqs. (19), (21), Theorem 16), §7.5 | `credibleInterval`, `normExpectedError_subinterval_fbm`, `normExpectedError_subinterval_ifbm`, `supExpectedRatioCV_isTheta`, `supExpectedRatioML_isTheta`, `supExpectedRatioICV_isTheta`, `not_bddAbove_expectedRatio_of_hurst_lt_half`, `supExpectedRatio_deltaInterior_isTheta`, `exists_gpPrior_and_bm_realizations` |
