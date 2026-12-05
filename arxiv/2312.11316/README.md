# Physics Informed Neural Networks for an Inverse Problem in Peridynamic Models

Formalization in Lean 4 (with standard axioms) of the mathematical formulation, radial basis function inverse physics-informed neural network (RBF-iPINN) architecture, loss functionals, quadratic learning rate scheduler, analytical benchmark micromodulus kernels, and inverse identifiability and universal approximation properties from `arXiv:2312.11316v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in `peridynamicPinn.tex` (`arXiv:2312.11316v1`), together with formal Lean 4 counterexamples and amended formulations.

### 1. Sign of the Nonlocal Integral Operator in the Peridynamic Wave Equation

- **Source location**: `peridynamicPinn.tex`, Section 1 (*Introduction to the peridynamic inverse problem*), Eq. (1.1) (line 189) and Eq. (1.5) (line 223), `arXiv:2312.11316v1`.
- **Note**: The preprint states the governing equation of motion as
  $$\partial_{tt}\theta(x, t) = \int_{\mathbb{R}} C(|x - y|)[\theta(x, t) - \theta(y, t)]\,dy$$
  for a nonnegative even kernel $C \ge 0$ satisfying $\int_{\mathbb{R}} (1 - \cos(k\xi)) C(\xi)\,d\xi > 0$ ($k \ne 0$), and remarks that as the horizon $\delta \to 0$ this equation reduces to the classical wave equation $\partial_{tt}\theta - \partial_{xx}\theta = 0$ with dispersive oscillatory solutions. However, for $C \ge 0$, the integral operator
  $$(\mathcal{L}_C u)(x) := \int_{\mathbb{R}} C(|x - y|)[u(x) - u(y)]\,dy$$
  (`peridynamicOp C u x`) is positive semidefinite on $L^2(\mathbb{R})$,
  $$\int_{\mathbb{R}} u(x) (\mathcal{L}_C u)(x)\,dx = \frac{1}{2} \iint_{\mathbb{R}^2} C(|x - y|) (u(x) - u(y))^2\,dx\,dy \ge 0$$
  (`integral_mul_peridynamicOp_nonneg`), acts on cosine waves with positive eigenvalue $+\omega(k)^2$ (`peridynamicOp_cos`), and reduces in the short-range limit to $-\partial_{xx} u$. Consequently, $\partial_{tt}\theta = +\mathcal{L}_C \theta$ (`IsPeridynamicSolution`) reduces to the elliptic equation $\partial_{tt}\theta + \partial_{xx}\theta = 0$ and admits no dispersive standing-wave solutions $\cos(kx)\cos(\omega(k)t)$ for $k \ne 0$.
- **Lean counterexample**: `not_isPeridynamicSolution_standingWave` and `exists_isAdmissibleMicromodulus_not_isPeridynamicSolution_standingWave` in [PeridynamicModel.lean](Papers/arxiv_2312_11316/PeridynamicModel.lean), as well as the third component of `ex3GaussianKernel_inverse_synthesis` in [InverseSynthesis.lean](Papers/arxiv_2312_11316/InverseSynthesis.lean).
- **Formalized statement**: Reversing the sign inside the integral yields the physical linear peridynamic wave equation
  $$\partial_{tt}\theta(x, t) = \int_{\mathbb{R}} C(|x - y|)[\theta(y, t) - \theta(x, t)]\,dy = -(\mathcal{L}_C \theta(\cdot, t))(x)$$
  (`IsPeridynamicWaveSolution`), for which $-\mathcal{L}_C$ is negative semidefinite (`integral_mul_neg_peridynamicOp_nonpos`) and every dispersive standing wave $x, t \mapsto \cos(kx)\cos(\omega(k)t)$ with $\omega(k) = \sqrt{\int_{\mathbb{R}} (1 - \cos(k\xi)) C(\xi)\,d\xi}$ is an exact solution (`isPeridynamicWaveSolution_standingWave`, `isPeridynamicWaveSolution_ex3StandingWave`).

### 2. Logical Implication Direction Between Finite Horizon and Asymptotic Decay

- **Source location**: `peridynamicPinn.tex`, Section 1 (*Introduction to the peridynamic inverse problem*), lines 220–225 following Eq. (1.5), `arXiv:2312.11316v1`.
- **Note**: After restricting the kernel support to $[-\delta, \delta]$ for a finite-horizon material (`HasFiniteHorizon C δ`), the preprint states: *"Of course, such condition is less restrictive than Eq. (1.4)"* (Section 1, Eq. (1.4)), referring to the asymptotic decay condition $\lim_{\xi \to \pm\infty} C(\xi) = 0$ (`HasAsymptoticDecay C`). In fact, finite horizon is strictly *more* restrictive than asymptotic decay: vanishing outside $[-\delta, \delta]$ implies $C(\xi) = 0$ for all $|\xi| > \delta$ and therefore $\lim_{\xi \to \pm\infty} C(\xi) = 0$, whereas asymptotic decay at $\pm\infty$ does not imply compact support (for instance, the Gaussian kernel $C^*(x) = \frac{4}{\sqrt{\pi}} e^{-x^2}$ in Section 4, Example 4.3 of the same preprint decays to $0$ as $x \to \pm\infty$ while remaining strictly positive everywhere on $\mathbb{R}$).
- **Lean counterexample**: `exists_isAdmissibleMicromodulus_not_hasFiniteHorizon` in [PeridynamicModel.lean](Papers/arxiv_2312_11316/PeridynamicModel.lean) (using $C(\xi) = (1 + \xi^2)^{-1}$) and `ex3GaussianKernel_not_hasFiniteHorizon` in [BenchmarkKernels.lean](Papers/arxiv_2312_11316/BenchmarkKernels.lean) (using $C^*(\xi) = \frac{4}{\sqrt{\pi}} e^{-\xi^2}$).
- **Formalized statement**: Every finite-horizon kernel satisfies asymptotic decay at $\pm\infty$ (`hasAsymptoticDecay_of_hasFiniteHorizon` in [PeridynamicModel.lean](Papers/arxiv_2312_11316/PeridynamicModel.lean)), while the converse fails.

## Source & Attribution

- **Title**: *Physics Informed Neural Networks for an Inverse Problem in Peridynamic Models*
- **Author(s)**: Fabio Vito Difonzo, Luciano Lopez, Sabrina Francesca Pellegrino
- **Copyright**: Copyright © 2023 Fabio Vito Difonzo, Luciano Lopez, Sabrina Francesca Pellegrino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.11316 (`arXiv:2312.11316v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, operators, neural network architectures, regularizers, learning rate schedules, benchmark kernels, inverse identifiability theorems, and universal approximation results in `arXiv:2312.11316v1`:

- **Nonlocal peridynamic wave formulation (Section 1 & Section 4)**: The linear peridynamic operator $\mathcal{L}_C u(x) = \int_{\mathbb{R}} C(|x - y|)[u(x) - u(y)]\,dy$, kernel admissibility predicates (integrability, nonnegativity, evenness from Newton's third law, dispersive positivity, asymptotic decay at $\pm\infty$, and compact horizon $[-\delta, \delta]$), localization to $B_\delta(x)$, convolution representation, Fourier mode action and standing-wave dispersion relations, total force conservation, nonlocal Dirichlet energy identities, and uniform spatial grid interaction bandwidth bounds $|i - j| < \delta / h$.
- **Serialized RBF-iPINN architecture (Section 2.1, Section 3.1–3.2, Figure 1 & Figure 2)**: Layerwise feedforward neural network realizations, inverse quadratic and multiquadric radial basis function (RBF) activations with positivity, global bounds, smoothness, convexity, V-cone bounds, and slant asymptotes, the two-branch serialized `RbfIpinnNet` combining a `20`-neuron RBF layer + `8 × 20` ReLU hidden chain for $C(x)$ with a concatenated `(C(x), t)` `8 × 20` logistic sigmoid chain for $\theta(x, t)$ (`6442` total trainable parameters in `paperDefaultRbfIpinn`), architectural kernel evenness, and $C^2$/$C^\infty$ time regularity.
- **Physics-informed loss functionals, regularization & learning rate schedule (Section 3.2–3.4)**: Composite weighted loss combining $\ell_2$ PDE residual loss, $\ell_2$ (and Example 4.3 supremum $\ell_\infty$) observational data loss, and $\ell_1$ kernel symmetry loss, bridge to mean-squared PINN data loss, norm comparison inequalities, architectural vanishing of symmetry loss, global optimality (`IsMinOn`) of exact symmetric wave solutions, $\ell_1/\ell_2$ kernel weight regularizers, and monotonicity and range bounds for the quadratic epoch learning rate scheduler.
- **Analytical benchmark kernels & end-to-end synthesis (Section 4)**: Full admissibility, total integrals, discrete grid bandwidths, and exact standing-wave solutions for the V-shaped interior kernel (Example 4.1), boundary-concentrated V-shaped kernel (Example 4.2), and Gaussian kernel (Example 4.3), together with Fourier-analytic inverse uniqueness of continuous even admissible kernels from dispersive wave spectra, non-uniqueness without kernel evenness, architectural spatial reflection invariance of $\theta(x, t)$, and compact-set Cybenko universal approximation on $[-10, 10] \times [0, 20]$.

Empirical TensorFlow/Keras ADAM stochastic gradient descent optimization trajectories and numerical training plots in Section 4 are outside the scope of static mathematical proof. Two statement discrepancies identified in Section 1 of `arXiv:2312.11316v1` are formally documented with counterexamples and repairs in `## Formalization Notes`.

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [Papers/arxiv-2312.11316.lean](Papers/arxiv_2312_11316/) | All | Top-level umbrella re-exporting all formalization modules |
| [PeridynamicModel.lean](Papers/arxiv_2312_11316/PeridynamicModel.lean) | Section 1, Section 4 | `peridynamicOp`, `IsPeridynamicWaveSolution`, `IsAdmissibleMicromodulus`, `peridynamicOp_eq_sub_convolution`, `isPeridynamicWaveSolution_standingWave`, `integral_mul_peridynamicOp_eq_energy`, `uniformGrid_dist_lt_iff_int` |
| [RbfNetwork.lean](Papers/arxiv_2312_11316/RbfNetwork.lean) | Section 2.1, Section 3.1–3.2, Figs. 1–2 | `IsRadialAbout`, `invQuadRbf`, `multiquadricRbf`, `LayerwiseChain`, `RbfKernelBranch`, `RbfIpinnNet`, `RbfIpinnNet.IsPaperArch`, `paperDefaultRbfIpinn`, `paperDefaultRbfIpinn_paramCount` |
| [LossAndScheduler.lean](Papers/arxiv_2312_11316/LossAndScheduler.lean) | Section 3.2–3.4, Example 4.3 | `totalIpinnLoss`, `pdeLoss`, `dataLossL2`, `dataLossSup`, `kernelSymLoss`, `solSymLoss`, `isMinOn_totalIpinnLoss_of_exact`, `kernelL1L2Reg`, `quadLearningRate`, `defaultQuadLearningRate`, `ex3QuadLearningRate` |
| [BenchmarkKernels.lean](Papers/arxiv_2312_11316/BenchmarkKernels.lean) | Section 4 (Examples 4.1–4.3) | `ex1TruncatedKernel`, `ex2DomainKernel`, `gaussianParamKernel`, `ex3GaussianKernel`, `ex3StandingWave`, `isAdmissibleMicromodulus_ex3GaussianKernel`, `isPeridynamicWaveSolution_ex3StandingWave` |
| [InverseSynthesis.lean](Papers/arxiv_2312_11316/InverseSynthesis.lean) | Sections 1, 3, 4 (Synthesis) | `eq_at_continuousAt_of_dispersiveIntegral_eq`, `eq_of_isAdmissibleMicromodulus_of_continuous_of_standingWave`, `exists_distinct_nonneg_finiteHorizon_same_dispersiveIntegral`, `exists_rbfIpinn_evalSol_approx_rect`, `ex3GaussianKernel_inverse_synthesis` |
