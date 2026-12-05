# Confidence intervals in monotone regression (`arXiv:2303.17988v5`)

Lean 4 formalization of *Confidence intervals in monotone regression* by Piet Groeneboom and
Geurt Jongbloed (`arXiv:2303.17988v5`).

## Formalization Notes

All line and equation references below refer to the compiled LaTeX source
`SLSE.tex` in `arXiv:2303.17988v5`.

1. **Right-boundary SLSE quadratic Taylor extension (`SLSE.tex`, Section 2, eq. (2.7), line 200)**
   - **Compiled claim**: For $t \in [1 - h, 1]$, eq. (2.7) prints
     $$\widetilde{f}_{nh}(t) = \widetilde{f}_{nh}(h) + (t - (1 - h))\widetilde{f}_{nh}'(1 - h) + \tfrac{1}{2}(t - (1 - h))^2 \widetilde{f}_{n,h_0}''(1 - h_0),$$
     evaluating the leading constant term at $h$ rather than $1 - h$.
   - **Mathematical issue**: At $t = 1 - h$, the formula gives $\widetilde{f}_{nh}(h)$ instead of $\widetilde{f}_{nh}(1 - h)$, introducing a jump discontinuity whenever $\widetilde{f}_{nh}(h) \ne \widetilde{f}_{nh}(1 - h)$ (for instance, on any non-constant monotone sample).
   - **Lean witness & repair**: On the strictly increasing sample $x = (1/4, 3/4)$, $y = (0, 1)$ with the triweight kernel and $h = 1/10$, $h_0 = 1/4$, `Papers.arxiv_2303_17988.slseLiteralRight_ne_slseInterior_witness` proves that the literal expression evaluates to $0$ at $t = 1 - h$ while the interior SLSE evaluates to $1$. The formalized estimator `Papers.arxiv_2303_17988.slse` uses $\tilde{f}_{nh}(1 - h)$ at the right boundary, matching the left-boundary expansion at $h$ and preserving continuity on $[0, 1]$ (`Papers.arxiv_2303_17988.continuous_slse`).

2. **Bootstrap MSE bias–variance decomposition (`SLSE.tex`, Section 4, eq. (4.3), lines 522–525)**
   - **Compiled claim**: Eq. (4.3) decomposes $MSE_h^*(t) = \mathbb{E}^*\bigl[\{\tilde{f}_{nh}^*(t) - \tilde{f}_{nh_0}(t)\}^2 \mid (X_1, Y_1), \dots, (X_n, Y_n)\bigr]$ (eq. (4.2)) as
     $$MSE_h^*(t) = \mathbb{E}\!\left[\left\{\int K_h(t - x)\{\hat{f}_n^*(x) - \tilde{f}_{nh_0}(x)\}\,\mathrm{d}x\right\}^2 \Bigm| (X_1, Y_1), \dots, (X_n, Y_n)\right] + \mathbb{E}\!\left[\left\{\int K_h(t - x)\tilde{f}_{nh_0}(x)\,\mathrm{d}x - \tilde{f}_{nh_0}(t)\right\}^2 \Bigm| X_1, \dots, X_n\right].$$
   - **Mathematical issue**: Writing $\tilde{f}_{nh}^*(t) - \tilde{f}_{nh_0}(t) = A + B$ with $A = \int K_h(t - x)\{\hat{f}_n^*(x) - \tilde{f}_{nh_0}(x)\}\,\mathrm{d}x$ and $B = \int K_h(t - x)\tilde{f}_{nh_0}(x)\,\mathrm{d}x - \tilde{f}_{nh_0}(t)$ yields the exact three-term finite-sample identity $\mathbb{E}^*[A^2] + B^2 + 2 B\,\mathbb{E}^*[A]$. Because the isotonic least squares estimator $\hat{f}_n^*$ is nonlinear, $\mathbb{E}^*[A]$ is not identically zero in finite samples, so the cross term $2 B\,\mathbb{E}^*[A]$ can be strictly nonzero (while vanishing asymptotically, as reflected by the $\sim$ in the analogous MISE expansion eq. (4.8)).
   - **Lean witness & exact identity**: `Papers.arxiv_2303_17988.bootstrapMSE_eq_decomp` proves the exact three-term identity $\mathbb{E}^*[(A + B)^2] = \mathbb{E}^*[A^2] + B^2 + 2 B\,\mathbb{E}^*[A]$, and `Papers.arxiv_2303_17988.bootstrapMSE_ne_variance_plus_bias_witness` constructs a concrete finite-sample witness ($x = (2/5, 3/5)$, $y = (0, 1)$, triweight kernel, $h = 1/10$, $h_0 = 1/3$, $t = 9/20$) on which $2 B\,\mathbb{E}^*[A] < 0$, so `bootstrapMSE` differs from the two-term sum in eq. (4.3) in finite samples.

## Source & Attribution

- **Title**: *Confidence intervals in monotone regression*
- **Author(s)**: Piet Groeneboom, Geurt Jongbloed
- **Copyright**: Copyright © 2023 Piet Groeneboom, Geurt Jongbloed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17988 (`arXiv:2303.17988v5`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All mathematical definitions, lemmas, theorems, examples, and counterexample witnesses from the
compiled LaTeX source (`SLSE.tex`, `arXiv:2303.17988v5`) are
formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms. Numerical Monte Carlo simulation plots
and empirical Lake Mendota data plots (Figures 1–6) are outside the formal scope; the exact
algebraic rescaling and reversal transformations used for the Lake Mendota series in Section 5
are formalized in `VarianceAndBootstrap.lean`.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2303_17988.IsotonicRegression` | Section 1 | `cusum`, `blockAvg`, `isotonicOrdered`, `gcmCusum`, `isotonicStepFun`, GCM characterization & jump representation |
| `Papers.arxiv_2303_17988.KernelAnalysis` | Sections 1–2 | `scaledKernel`, `integratedKernel`, `triweightKernel`, `isSmoothSymmKernel_triweightKernel`, `asympBias`, `asympVar`, `asympMSE`, `optBandwidthConst`, `optBandwidthConst_example1` |
| `Papers.arxiv_2303_17988.EmpiricalBounds` | Sections 2, Appendix | Sub-Gaussian maximal bounds, empirical CDF deviation bounds, uniform density bounds on $[0, 1]$ |
| `Papers.arxiv_2303_17988.NadarayaWatson` | Sections 2–3 | `nadarayaWatsonEstimator`, `nwBetaSq`, `variance_nwEstimator_fixed_design`, `tendsto_prob_rpow_four_fifths_mul_nwVar`, `hktWeights`, `nwVarEst` |
| `Papers.arxiv_2303_17988.SLSE` | Section 2 | `slseInterior`, `slseInterior_eq_sum` (eq. (2.4)), `slseDeriv`, `slseDeriv2`, `slse` (eqs. (2.6)–(2.7)), `slseLiteralRight`, `slseLiteralRight_ne_slseInterior_witness` |
| `Papers.arxiv_2303_17988.IsotonicRates` | Appendix | Uniform $O_{\text{a.s.}}(n^{-1/3}(\log n)^{2/3})$ convergence of $\hat{f}_n$ and jump-block diameter bounds |
| `Papers.arxiv_2303_17988.RemainderBounds` | Section 2, Appendix | Piecewise constant projection $\bar{\psi}_{t,h}$ on LSE jump blocks and deterministic remainder bounds |
| `Papers.arxiv_2303_17988.AsymptoticLinearity` | Sections 2, 4, Appendix | `tendsto_rpow_two_fifths_mul_slse_remainder_ae`, `tendsto_uniform_slseDeriv2_ae`, `tendsto_prob_slseDeriv2` (Lemma 1) |
| `Papers.arxiv_2303_17988.BarPsiProjection` | Section 2, Appendix | Orthogonality and projection identities for $\bar{\psi}_{t,h}$ against $\hat{f}_n$ |
| `Papers.arxiv_2303_17988.ResidualVariance` | Section 3 | `tendsto_slseResidualVar_ae` ($\hat{\sigma}_{n,0}^2 \to \sigma_0^2$ almost surely) |
| `Papers.arxiv_2303_17988.AsymptoticNormality` | Sections 2–3, Appendix | `tendstoInDistribution_slse` (Theorem 1), `tendstoInDistribution_slse_studentized` (eq. (3.9)), `exists_example1_slse_asymptotic_witness` (Example 1) |
| `Papers.arxiv_2303_17988.BootstrapRates` | Section 3, Appendix | Sub-Gaussianity of empirical bootstrap residuals, pilot slope/Lipschitz bounds, uniform bootstrap LSE rates |
| `Papers.arxiv_2303_17988.VarianceAndBootstrap` | Sections 3–5 | `slseResidual`, `centeredResidual`, `slseResidualVar` (eq. (3.10)), `bootstrapSLSELaw`, `condSLSEMSE` (eq. (4.1)), `bootstrapMSE` (eq. (4.2)), `bootstrapMSE_eq_decomp`, `bootstrapMSE_ne_variance_plus_bias_witness`, `bootstrapMonteCarloMSE` (eq. (4.4)), `bootstrapMonteCarloMISE` (eq. (4.5)), `mendotaRescaleX`, `mendotaReverseY` |
| `Papers.arxiv_2303_17988.BootstrapHelpers` | Section 3, Appendix | `tendsto_ae_inv_mul_sum_psi_sq`, `tendsto_bootstrap_linear_clt`, `tendsto_bootstrap_bias_term`, `tendsto_bootstrap_rem_ub_zero` |
| `Papers.arxiv_2303_17988.BootstrapInner` | Appendix | `tendstoInDistribution_bootstrap_slse_cond` (deterministic-sample conditional bootstrap CLT) |
| `Papers.arxiv_2303_17988.BootstrapNormality` | Section 3, Appendix | `tendstoInDistribution_bootstrap_slse_ae` (Theorem 2), `tendstoInDistribution_bootstrapSLSELaw_ae` |
