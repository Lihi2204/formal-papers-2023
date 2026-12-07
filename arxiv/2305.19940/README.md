# Bayesian Design of Measurements for Magnetorelaxometry Imaging (`arXiv:2305.19940v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of the mathematical
models, Bayesian inference identities, optimization algorithms, and scaling properties in
*Bayesian design of measurements for magnetorelaxometry imaging* by Tapio Helin, Nuutti Hyvönen,
Jarno Maaninen, and Juha-Pekka Puska (`mrxi_opt.tex`, `arXiv:2305.19940v1`).

## Formalization Notes

Two display-equation notational discrepancies in the LaTeX source
`mrxi_opt.tex` (`arXiv:2305.19940v1`) are recorded below with
concrete counterexamples and the corresponding repaired Lean 4 theorems under standard Lean axioms.

---

### 1. Transpose on the Stacked Forward Matrix in the Batch Gaussian Posterior Mean

- **Source location**: `mrxi_opt.tex` (`arXiv:2305.19940v1`),
  Section 3.1 (*Gaussian prior*), unnumbered `align*` display at lines 276–279:
  ```latex
  \widehat{c}_k &= \widehat{c}_0 + \Gamma_0 \mathbf{K}(\mathbf{p}_k)^\top
    \big(\mathbf{K}(\mathbf{p}_k) \Gamma_0 \mathbf{K}(\mathbf{p}_k)^\top + \bm{\Gamma}_{{\rm noise},k} \big)^{-1}
    \big(\mathbf{y}_k - \mathbf{K}(\mathbf{p}_k)^\top \widehat{c}_0\big) \\
  &= \widehat{c}_{k-1} + \Gamma_{k-1} K(p_k)^\top
    \big(K(p_k) \Gamma_{k-1} K(p_k)^\top + \Gamma_{{\rm noise},k} \big)^{-1}
    (y_k - K(p_k) \widehat{c}_{k-1}),
  ```
- **Statement discrepancy & counterexample**: Because
  $\mathbf{K}(\mathbf{p}_k) \in \mathbb{R}^{k N_s \times N_c}$,
  $\widehat{c}_0 \in \mathbb{R}^{N_c}$, and $\mathbf{y}_k \in \mathbb{R}^{k N_s}$, the product
  $\mathbf{K}(\mathbf{p}_k)^\top \widehat{c}_0$ on line 277 has incompatible dimensions whenever
  $k N_s \neq N_c$. Even in the square single-activation case $k = 1$, $N_s = N_c = 2$ where
  $K^\top \widehat{c}_0$ is dimensionally well-defined, taking symmetric positive-definite
  $\Gamma_0 = \Gamma_{\mathrm{noise}, 1} = I_2$, upper-triangular
  $K = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, $\widehat{c}_0 = (1, 0)^\top$, and noiseless
  prior-mean observation $y_1 = K \widehat{c}_0 = (1, 0)^\top$ satisfies all standing assumptions of
  Section 3.1 and yields true posterior mean (and line-278 recursive mean)
  $\widehat{c}_1 = \widehat{c}_0$, whereas $y_1 - K^\top \widehat{c}_0 = (0, -1)^\top \neq 0$ and
  the invertible gain matrix $\Gamma_0 K^\top (K \Gamma_0 K^\top + \Gamma_{\mathrm{noise}, 1})^{-1}$
  maps $(0, -1)^\top$ to a nonzero vector, so line 277 disagrees with line 278.
- **Lean counterexample**:
  `Papers.arxiv_2305_19940.erratum_gaussian_posterior_mean_transpose_disproof` in
  `Papers/arxiv_2305_19940/TotalVariationPrior.lean`.
- **Formalized statement**: Replacing $\mathbf{K}(\mathbf{p}_k)^\top \widehat{c}_0$ on line 277 by
  $\mathbf{K}(\mathbf{p}_k) \widehat{c}_0$ restores general rectangular well-typedness and exact
  equality between the $k$-stage batch posterior mean, the $k$-step sequential recursive posterior
  mean, and the mean of the normalized Gaussian posterior measure:
  `ProbabilityTheory.seqBayesLinearPostMean_eq_stacked`
  (`PaperLib/Statistics/OptimalDesign/BayesianLinear.lean`) and
  `Papers.arxiv_2305_19940.mrxi_gaussianPostMean_batch_eq_seq` /
  `Papers.arxiv_2305_19940.mrxi_gaussianPosterior_measure_eq`
  (`Papers/arxiv_2305_19940/TotalVariationPrior.lean`).

---

### 2. Repeated `\tilde{\Psi}_{\rm D}(\xi)` on the Right-Hand Side of the Scaled Information Gain

- **Source location**: `mrxi_opt.tex` (`arXiv:2305.19940v1`),
  Section 6.1.1 (*Gaussian Test 1: a homogeneous disk*), unnumbered display equation at
  lines 517–519:
  ```latex
  \tilde{\Psi}_{\rm D}(\xi) = \frac{1}{2}\big( \log ( \det \Gamma_0) - \tilde{\Psi}_{\rm D}(\xi) \big)
  ```
- **Statement discrepancy & counterexample**: The right-hand side repeats
  $\tilde{\Psi}_{\mathrm{D}}(\xi)$ in place of the $D$-optimality objective
  $\Psi_{\mathrm{D}}(\xi) = \log(\det \Sigma(\xi))$ from Eq. (23). Any function $f$
  satisfying $f(\xi) = \frac{1}{2}(\log \det \Gamma_0 - f(\xi))$ is forced algebraically to equal
  the design-independent constant $\frac{1}{3} \log \det \Gamma_0$. On a two-pixel ($N_c = 2$) 2D
  circular MRXI configuration with Gaussian Test 1's parameters ($\rho = 1/2$, $\eta = 1$,
  $\gamma = 1$, $\ell = 3/20$, $N_s = 36$, $k = 10$) and distinct pixels in $B(0, \rho)$, one has
  $\frac{1}{3} \log \det \Gamma_0 < 0$ (since
  $\det \Gamma_0 = 1 - e^{-\|x_0 - x_1\|^2 / \ell^2} \in (0, 1)$), whereas the expected
  Kullback–Leibler information gain at $\xi = 0$ is strictly positive and varies strictly with $\xi$.
- **Lean counterexample**:
  `Papers.arxiv_2305_19940.erratum_self_referential_scaled_d_opt_iff_const` and
  `Papers.arxiv_2305_19940.erratum_scaled_d_optimal_self_reference_disproof` in
  `Papers/arxiv_2305_19940/CircularGeometry.lean`.
- **Formalized statement**: Replacing the right-hand $\tilde{\Psi}_{\mathrm{D}}(\xi)$ by
  $\Psi_{\mathrm{D}}(\xi) = \log(\det \Sigma(\xi))$ yields
  $\tilde{\Psi}_{\mathrm{D}}(\xi) = \frac{1}{2}(\log(\det \Gamma_0) - \Psi_{\mathrm{D}}(\xi))$,
  which is nonnegative, maximized precisely at $D$-optimal designs, and equal to the marginal
  expectation of the Kullback–Leibler divergence from the Gaussian posterior to the prior:
  `ProbabilityTheory.integral_toReal_klDiv_bayesLinearPost_eq_bayesExpectedInfoGain`
  (`PaperLib/Statistics/OptimalDesign/BayesianLinear.lean`) and
  `Papers.arxiv_2305_19940.integral_klDiv_eq_bayesExpectedInfoGain_circularPostCov` /
  `Papers.arxiv_2305_19940.isMinOn_bayesDOptCriterion_iff_isMaxOn_bayesExpectedInfoGain`
  (`Papers/arxiv_2305_19940/CircularGeometry.lean`).

## Source & Attribution

- **Title**: *Bayesian design of measurements for magnetorelaxometry imaging*
- **Author(s)**: Tapio Helin, Nuutti Hyvönen, Jarno Maaninen, Juha-Pekka Puska
- **Copyright**: Copyright © 2023 Tapio Helin, Nuutti Hyvönen, Jarno Maaninen, Juha-Pekka Puska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.19940v1 (`arXiv:2305.19940v1`); DOI: https://doi.org/10.1088/1361-6420/ad07fd; *Inverse Problems* **39** (2023), 125008.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all analytical models, Bayesian posterior identities, smoothed
  total-variation (TV) finite-element operators, lagged-diffusivity majorization–minimization
  convergence results, optimization routines (Algorithms 1–4), and two-dimensional circular
  experimental-design properties in Sections 1–6 of `mrxi_opt.tex` (noting two display-equation
  notational discrepancies in `## Formalization Notes`). Empirical MATLAB reconstruction plots in Section 6
  (Figures 1–9) are numerical illustrations rather than theorem statements; all mathematical
  objects, parameter regimes, regions of interest, reference configurations, and scaling laws
  underlying Section 6 are formalized in `CircularGeometry.lean` and `SequentialDesign.lean`.

## Module Overview

### Shared `PaperLib` Theory

- `PaperLib/Statistics/OptimalDesign/BayesianLinear.lean`: Domain-independent
  Chaloner–Verdinelli (1995) and Alexanderian–Gloor–Ghattas (2016) linear-Gaussian Bayesian optimal
  experimental design theory on `Matrix`, `EuclideanSpace ℝ nx`,
  `ProbabilityTheory.multivariateGaussian`, and `InformationTheory.klDiv`:
  - Posterior covariance `ProbabilityTheory.bayesLinearPostCov` and posterior mean
    `ProbabilityTheory.bayesLinearPostMean` / `ProbabilityTheory.bayesLinearPostMeanEuclid`,
    Sherman–Morrison–Woodbury precision forms, and Loewner and determinant monotonicity.
  - Exact equivalence between $k$-stage stacked batch conditioning and $k$-step sequential recursive
    Bayesian updating (`ProbabilityTheory.seqBayesLinearPostCov_eq_stacked`,
    `ProbabilityTheory.seqBayesLinearPostMean_eq_stacked`).
  - Measure-theoretic Gaussian Bayes' rule
    (`ProbabilityTheory.inv_univ_smul_withDensity_multivariateGaussian_bayesLinear`).
  - Expected weighted Bayes risk identity for $A$-optimality
    (`ProbabilityTheory.integral_norm_sq_bayesLinearPostMeanEuclid_eq_bayesAOptCriterion`) and
    expected Kullback–Leibler divergence identity for $D$-optimality
    (`ProbabilityTheory.integral_toReal_klDiv_bayesLinearPost_eq_bayesExpectedInfoGain`).
  - $C^n$ regularity in design parameters and sign-flip / signal-to-noise scaling invariances.

### Paper Modules (`Papers/arxiv_2305_19940/`, `namespace Papers.arxiv_2305_19940`)

- `DipoleBiotSavart.lean` (Sections 2.1–2.2): Nonnegative cone $L^2_+(\Omega)$ on
  `Lp ℝ 2 (volume.restrict Ω)` with guarded `EReal` essential-infimum characterization
  (`l2NonnegCone`, `mem_l2NonnegCone_iff_ereal_limsInf`), 3D Biot–Savart line-integral law
  (`biotSavartCoilField`, Eq. (2)), general-$d$ dipole operator (`dipoleTensor`) bridged to
  `Electromagnetism.dipoleKernel`, and quantitative non-asymptotic + `=O[𝓝[>] 0]`
  $O(\rho^4 / \|x - a\|^5)$ dipole expansion for arclength-parametrized circular activation coils
  (`norm_biotSavartCoilField_circularCoilLoop_sub_le`,
  `isBigO_biotSavartCoilField_circularCoilLoop_sub`, Eq. (3)).
- `MeasurementModel.lean` (Sections 2.2–2.3): Guarded Langevin function $\mathcal{L}(\tau)$ with
  global $|\mathcal{L}(\tau) - \tau/3| \le |\tau|^3 / 45$ and `=O[𝓝 0]` linearization bounds
  (`langevin`, `abs_langevin_sub_linear_le`, `isBigO_langevin_sub_linear`, Eq. (5)),
  MNP magnetization and superposition field, continuous MRXI kernel $\kappa_{\sigma,a,\alpha}$,
  exact source–sensor reciprocity (`mrxiKernel_swap`, `nondiscMeasurement_swap`), compactness
  (`IsCompactOperator`) of $\mathcal{K}_{\sigma,a,\alpha} : L^2(\Omega) \to L^2(D)$ on `Lp ℝ 2`
  both for bounded $\Omega$ in all dimensions $d$ and without boundedness of $\Omega$ for $d < 6$
  (`isCompactOperator_mrxiIntegralOp_of_isBounded`, `isCompactOperator_mrxiIntegralOp_of_lt_six`),
  and single/stacked pixel discretizations (`mrxiSingleMatrix`, `mrxiStackedMatrix`,
  Eq. (8) and Eq. (10)).
- `TotalVariationPrior.lean` (Sections 3.1–3.2): Bayesian Gibbs posterior potentials and densities
  (Eqs. (11)–(13)), MRXI Gaussian posterior batch/recursive/measure
  identities and data-independence (`mrxi_gaussianPostCov_batch_eq_seq`,
  `mrxi_gaussianPostMean_batch_eq_seq`, `mrxi_gaussianPosterior_measure_eq`,
  `mrxi_covMatrix_gaussianPosterior_data_indep`), Discrepancy 1 counterexample
  (`erratum_gaussian_posterior_mean_transpose_disproof`), smoothed TV integrand (Eq. (16)),
  and $W^{1,2}_0(\Omega)$ (`TauCeti.W1p0`) finite-element smoothed TV functional $\Phi_T(c)$ and
  elliptic diffusivity matrix $\Theta(c)$ (`smoothedTVPrior`, `laggedDiffMatrix`, Eq. (17)),
  proving $\nabla_c \Phi_T(c) = \Theta(c) c$ (`hasFDerivAt_smoothedTVPrior`) and strict positive
  definiteness `(Θ c).PosDef` (`posDef_laggedDiffMatrix`) via Poincaré's inequality on
  $W^{1,2}_0(\Omega)$.
- `LaggedDiffusivity.lean` (Section 3.2): Lagged diffusivity mean update (`laggedDiffStep`,
  Eq. (18)) and approximate Gaussian covariance (`laggedDiffApproxCov`,
  Eq. (19)), strict convexity and coercivity of the TV-MAP objective, unique
  global MAP minimizer existence and fixed-point equivalence
  (`existsUnique_tvMapObjective_minimizer`, `laggedDiffStep_eq_self_iff_minimizer`), half-quadratic
  majorization–minimization monotone descent (`tvMapObjective_laggedDiffStep_add_quad_le`), global
  convergence $\widehat{c}_k^{(j)} \to c_k^*$ (`tendsto_laggedDiffIter_of_minimizer`), and
  guaranteed finite termination of the relative stopping rule $\Delta\Phi \le \tau$ for all
  $\tau > 0$ (`exists_stopping_step_smoothedTVPrior`).
- `WolfeNewton.lean` (Section 4.2): Normalized gradient descent (`gradientDescentRun`,
  Algorithm 1), eigenvalue-modified Newton's method (`newtonModifiedHessian`,
  `newtonMethodRun`, Algorithm 2) with strict positive definiteness and descent proofs in
  both Hessian regimes (`newtonModifiedHessian_posDef_and_descent`), and inexact bisection line
  search under the weak Wolfe conditions (`wolfeBisection`, Algorithm 3) bridged to
  `Optimization.SatisfiesWeakWolfe` with guaranteed finite-iteration acceptance on $C^1$
  bounded-below objectives (`exists_wolfeBisectionAccepted_of_bddBelow`).
- `CircularGeometry.lean` (Sections 4.1 & 6): 2D circular disk $\Omega_\rho = B(0, \rho)$,
  equiangular sensor ring of radius $1.1\rho$, angular dipole parametrization, global real-analytic
  ($C^\omega$, hence $C^\infty$) smoothness, coordinatewise $2\pi$-periodicity, global minimum
  attainment on $[0, 2\pi]^{2k}$, orientation-reversal and `orientOutward` post-processing
  invariances, ROI diagonal projectors and expected $L^2$-error (Section 4.1, Eq. (22):
  `roiDiagMatrix`, `expectedL2ROIError`, `leftHalfDiskROI`), the amplitude and 2D spatial dilation
  scaling laws of Remark 6.1 in Section 6 (`circularPostCov_mul_omega_abs_eta`,
  `circularPostCov_spatial_dilation`), strict positive definiteness characterization of the
  squared-exponential Gaussian RBF prior covariance (Section 6.1, Eq. (24): `gaussianRBFCov`,
  `posDef_gaussianRBFCov_iff`), and Discrepancy 2 counterexample
  (`erratum_scaled_d_optimal_self_reference_disproof`).
- `SequentialDesign.lean` (Sections 1.2, 4.1, 5 & Synthesis): General Bayesian OED expected utility
  (`bayesianExpectedUtility`, Eq. (1)) and its negative quadratic-loss
  ($A$-optimality) and KL log-likelihood-ratio ($D$-optimality) equivalences
  (`isBayesianOptimalDesign_neg_quadLoss_iff`, `isBayesianOptimalDesign_llr_iff`), explicit
  precision-form directional derivatives of $\Psi_{\mathrm{A}}$ and $\Psi_{\mathrm{D}}$
  (`hasDerivAt_bayesAOptCriterion_line`, `hasDerivAt_bayesDOptCriterion_line`), $M \times M$
  exhaustive grid search (`exhaustiveGridSearch`), complete Algorithm 4
  (`edgePromotingSequentialDesign`) across GD, Newton, exhaustive,
  and reference modes with `PosDef` covariance and $\Delta\Phi \le \tau$ inner-loop termination, and
  the unified cross-paper intended-domain non-vacuity theorem
  `mrxi_joint_intended_domain_nonvacuity` on Section 6's benchmark parameters.

## Statement & Notational Discrepancies

See `## Formalization Notes` for formalization notes on two display-equation notational
discrepancies in `mrxi_opt.tex` (lines 277 and 518), together with compiling counterexamples and
amended theorems.
