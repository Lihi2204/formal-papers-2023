# Identification and Validation of Periodic Autoregressive Model with Additive Noise: Finite-Variance Case (`arXiv:2308.11265v2`)

Lean 4 formalization of the mathematical definitions, structural identities, characteristic function factorizations, Gaussian and Gaussian-mixture residual distributions, BIC order/period selection criteria, empirical characteristic function goodness-of-fit test statistics, and modified errors-in-variables Yule–Walker estimators from Wojciech Żuławiński, Aleksandra Grzesiek, Radosław Zimroz, and Agnieszka Wyłomańska, *Identification and validation of periodic autoregressive model with additive noise: finite-variance case* (`arXiv:2308.11265v2`, 2023-10-02).

## Formalization Notes

The notes below record mathematical discrepancies identified when formalizing `main.tex` (`arXiv:2308.11265v2`).

### 1. Adjacent-Block Correlation of $T$-Dimensional Residual Vectors (Section 2, Eq. (6))

- **Source location**: `main.tex`, Section 2, Eq. (6) (lines 143–149), and Section 3 (line 172).
- **Compiled statement**: Following the definition of the $T$-dimensional residual blocks
  $$\mathbf{R}_n = [R_{nT+1}, \dots, R_{(n+1)T}],$$
  the source states that $\{\mathbf{R}_n\}$ is a sequence of $T$-dimensional i.i.d. random vectors satisfying $\mathbb{E}(\mathbf{R}_n \mathbf{R}_m') = 0$ for all $n \neq m$ (under the standing assumption $p < T$).
- **Mathematical analysis**: Each coordinate $R_t = \xi_t + Z_t - \sum_{j=1}^p \phi_j(t) Z_{t-j}$ depends on $\xi_t$ and $Z_{t-p}, \dots, Z_t$. Consequently:
  - Block $\mathbf{R}_n$ is measurable with respect to $\{\xi_{nT+1}, \dots, \xi_{(n+1)T}\}$ and $\{Z_{nT+1-p}, \dots, Z_{(n+1)T}\}$.
  - Block $\mathbf{R}_{n+1}$ is measurable with respect to $\{\xi_{(n+1)T+1}, \dots, \xi_{(n+2)T}\}$ and $\{Z_{(n+1)T+1-p}, \dots, Z_{(n+2)T}\}$.

  When $1 \le p < T$, the noise index sets of adjacent blocks $\mathbf{R}_n$ and $\mathbf{R}_{n+1}$ overlap on the $p$ variables $Z_{(n+1)T+1-p}, \dots, Z_{(n+1)T}$. Thus $\{\mathbf{R}_n\}_{n \in \mathbb{Z}}$ is identically distributed (`IsNoiseCorruptedPAR.identDistrib_residualVec`) and $1$-dependent (`IsNoiseCorruptedPAR.oneDependent_residualVec`), meaning that blocks at index distance $|n - m| \ge 2$ are independent (`IsNoiseCorruptedPAR.indepFun_residualVec_of_two_le_dist`) and satisfy $\mathbb{E}(\mathbf{R}_n \mathbf{R}_m') = 0$ (`IsNoiseCorruptedPAR.integral_residualVec_mul_of_two_le_dist`), whereas adjacent blocks ($m = n + 1$) have lag-$1$ cross-covariance
  $$\mathrm{Cov}((\mathbf{R}_n)_k, (\mathbf{R}_{n+1})_l) = \mathbb{E}[(\mathbf{R}_n)_k (\mathbf{R}_{n+1})_l] = \sigma_Z^2 \sum_{j=0}^p \phi_j(k+1)\,\phi_{j+T+l-k}(l+1)$$
  for $k, l \in \{0, \dots, T-1\}$, where $\phi_0(\cdot) = -1$ and $\phi_j(\cdot) = 0$ for $j > p$ (`IsNoiseCorruptedPAR.cov_residualVec_succ_eq`, `IsNoiseCorruptedPAR.integral_residualVec_succ_mul_eq`).

  In the special cases $p = 0$ (`IsNoiseCorruptedPAR.iIndepFun_residualVec_of_p_zero`) or $\sigma_Z^2 = 0$ (`IsNoiseCorruptedPAR.iIndepFun_residualVec_of_sigmaZSq_eq_zero`), the full blocks $\{\mathbf{R}_n\}$ are mutually independent. For general $1 \le p < T$, the even subsequence $\{\mathbf{R}_{2n}\}$, the odd subsequence $\{\mathbf{R}_{2n+1}\}$, and the trimmed $(T - p)$-dimensional blocks $[R_{nT+p+1}, \dots, R_{(n+1)T}]$ are mutually independent (`IsNoiseCorruptedPAR.iIndepFun_residualVec_even`, `IsNoiseCorruptedPAR.iIndepFun_residualVec_odd`, `IsNoiseCorruptedPAR.iIndepFun_trimmedResidualVec`).
- **Concrete counterexample**: In [`Papers/arxiv_2308_11265/Examples.lean`](Papers/arxiv_2308_11265/Examples.lean), on the product Rademacher probability space `exOmega` (`exMeasure`) with $p = 1 < T = 2$, periodic autoregressive coefficients $\phi_1(1) = 1/2$ and $\phi_1(2) = 0$, and i.i.d. zero-mean unit-variance innovations and additive noise ($\sigma_\xi^2 = \sigma_Z^2 = 1$), `ex_isNoiseCorruptedPAR` establishes all standing model hypotheses, while `ex_cov_residualVec_zero_one` and `ex_cov_residualVec_zero_one_ne_zero` prove
  $$\mathrm{Cov}((\mathbf{R}_0)_1, (\mathbf{R}_1)_0) = \mathrm{Cov}(R_2, R_3) = -\frac{1}{2} \neq 0.$$

## Source & Attribution

- **Title**: *Identification and validation of periodic autoregressive model with additive noise: finite-variance case*
- **Author(s)**: Wojciech Żuławiński, Aleksandra Grzesiek, Radosław Zimroz, Agnieszka Wyłomańska
- **Copyright**: Copyright © 2023 Wojciech Żuławiński, Aleksandra Grzesiek, Radosław Zimroz, Agnieszka Wyłomańska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11265 (`arXiv:2308.11265v2`); DOI: https://doi.org/10.1016/j.cam.2023.115131; Journal of Computational and Applied Mathematics 427 (2023), 115131
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All definitions, propositions, theorems, examples, and estimation equations in Sections 2–5 and Appendices A–D of `main.tex` (`arXiv:2308.11265v2`) are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including:
  - the finite-variance $\mathrm{PAR}(p)$ model with period $T$ and additive noise $Y_t = X_t + Z_t$, periodic correlation preservation, and minimal $KT$-period lifting when $p \ge T$ (Section 2);
  - the residual sequence $R_t$, $T$-dimensional residual blocks $\mathbf{R}_n$, trimmed $(T - p)$-dimensional blocks, the Appendix A matrix representation $\mathbf{R}_n = \bm{\xi}_n + \mathbf{Z}_n \mathbf{A}$, full column rank of $\mathbf{A}$, the residual covariance matrix $\mathbf{\Gamma}^R = \sigma_\xi^2 \mathbf{I}_T + \sigma_Z^2 \mathbf{A}'\mathbf{A}$, its entrywise formula $\gamma^R(k, l)$, and its positive definiteness (Section 2, Appendix A);
  - identical distribution of residual blocks $\mathbf{R}_n$, $1$-dependence when $p < T$, mutual independence of even/odd block subsequences and of trimmed $(T - p)$-dimensional blocks, mutual independence of full blocks when $p = 0$ or $\sigma_Z^2 = 0$, and the exact lag-$1$ cross-covariance between adjacent blocks $\mathbf{R}_n$ and $\mathbf{R}_{n+1}$ (Section 2; see `## Formalization Notes`);
  - Theorem 1 (`IsNoiseCorruptedPAR.charFun_residualVec_eq_paper`), giving the product formula for the characteristic function $\Phi_{\mathbf{R}_n}(t_1, \dots, t_T)$, the multivariate Gaussian law and density under Gaussian innovations and noise, and Example 1 ($T = 2, p = 1$) (Sections 2 and 4);
  - finite univariate Gaussian mixtures, centered two-component excess kurtosis, Example 2 ($T = 2, p = 1$ with two-component Gaussian mixture noise), and the Appendix C eight-component bivariate Gaussian mixture law and density (Section 4, Appendices B and C);
  - the block-residual Bayesian information criterion $\mathrm{BIC}(p^*, T)$, existence of optimal order $p^*_{\mathrm{opt}}$ and optimal pair $(p^*_{\mathrm{opt}}, T^*_{\mathrm{opt}})$, empirical characteristic function discrepancy statistic $D$, bootstrap $p$-value and rejection rule, signal-to-noise ratio $\mathrm{SNR}(t)$, simulation benchmark matrices $\Phi^{(1)}, \Phi^{(2)}, \Phi^{(3)}$ and $[-10, 10]^2$ grid, and population and empirical low-order and high-order Yule–Walker equations and modified errors-in-variables estimators (Sections 3, 4, 5, and Appendix D).
- **Numerical simulations**: Empirical Monte Carlo simulation runs, empirical boxplots/tables, and numerical inverse-FFT grid approximations reported in Section 5 are represented via their exact mathematical definitions, parameter values, and test statistics rather than floating-point pseudo-random sampling trajectories.

## Module Map

- [`Papers/arxiv_2308_11265.lean`](Papers/arxiv_2308_11265/): Top-level umbrella module exporting all submodules below.
- [`Papers/arxiv_2308_11265/Defs.lean`](Papers/arxiv_2308_11265/Defs.lean): Periodic coefficient predicates (`IsPeriodicCoeff`, `extCoeff`), periodic correlation (`IsPeriodicallyCorrelated`), pure and noise-corrupted $\mathrm{PAR}(p)$ models (`IsPAR`, `IsNoiseCorruptedPAR`, `minBlockMultiple`), residual blocks (`residual`, `residualVec`, `trimmedResidualVec`), and Appendix A matrix definitions (`residualMatrix`, `residualCovMatrix`, `residualCovEntry`).
- [`Papers/arxiv_2308_11265/ResidualMatrix.lean`](Papers/arxiv_2308_11265/ResidualMatrix.lean): Noise-innovation residual expansion, Appendix A matrix factorization $\mathbf{R}_n = \bm{\xi}_n + \mathbf{Z}_n \mathbf{A}$, agreement of $\mathbf{\Gamma}^R$ with $\gamma^R(k, l)$, full column rank of $\mathbf{A}$, positive definiteness of $\mathbf{\Gamma}^R$, and block mean/covariance identities.
- [`Papers/arxiv_2308_11265/ResidualDependence.lean`](Papers/arxiv_2308_11265/ResidualDependence.lean): Identical distribution of residual blocks $\mathbf{R}_n$, $1$-dependence for $p < T$, mutual independence of even/odd subsequences and trimmed $(T - p)$-dimensional blocks, independence in the $p = 0$ and $\sigma_Z^2 = 0$ regimes, and exact adjacent-block cross-covariance.
- [`Papers/arxiv_2308_11265/CharacteristicFunction.lean`](Papers/arxiv_2308_11265/CharacteristicFunction.lean): Theorem 1 characteristic function factorization (`charFun_residualVec_eq_matrix_prod`, `charFun_residualVec_eq_paper`), multivariate Gaussian residual law and Lebesgue density, and Example 1 ($T = 2, p = 1$).
- [`Papers/arxiv_2308_11265/GaussianMixture.lean`](Papers/arxiv_2308_11265/GaussianMixture.lean): Univariate Gaussian mixture measures/densities/characteristic functions, two-component excess kurtosis positivity, Example 2 ($T = 2, p = 1$), and the Appendix C eight-component bivariate Gaussian mixture law and density.
- [`Papers/arxiv_2308_11265/IdentificationAndEstimation.lean`](Papers/arxiv_2308_11265/IdentificationAndEstimation.lean): BIC order and period selection (`generalBIC`, `parResidualBIC`, `parGaussianResidualBIC`, `isOptimalOrder`, `isOptimalOrderPeriod`), empirical characteristic function discrepancy and bootstrap test (`empiricalBlockCharFun`, `cfDistanceStat`, `bootstrapPValue`, `rejectNullHypothesis`), simulation benchmark specifications (`simPhi1`, `simPhi2`, `simPhi3`, `signalToNoiseRatio`, `cfTestGrid2D`), and Appendix D Yule–Walker equations and estimators.
- [`Papers/arxiv_2308_11265/Examples.lean`](Papers/arxiv_2308_11265/Examples.lean): Explicit product Rademacher probability space (`exOmega`, `exMeasure`) instantiating a non-degenerate causal $\mathrm{PAR}(1)$ model with period $T = 2$ and proving $\mathrm{Cov}((\mathbf{R}_0)_1, (\mathbf{R}_1)_0) = -1/2 \neq 0$.
