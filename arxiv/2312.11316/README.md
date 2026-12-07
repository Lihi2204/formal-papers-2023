# Physics Informed Neural Networks for an Inverse Problem in Peridynamic Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard Lean axioms) of the mathematical formulation, radial basis function inverse physics-informed neural network (RBF-iPINN) architecture, loss functionals, quadratic learning rate scheduler, and analytical benchmark micromodulus kernels from `arXiv:2312.11316v1`, together with supporting Fourier-analytic inverse identifiability and Cybenko universal approximation theorems substantiating the preprint's informal remarks and citations.

## Formalization Notes

The notes below record mathematical statement discrepancies and modeling clarifications identified in `peridynamicPinn.tex` (`arXiv:2312.11316v1`), together with formal Lean 4 counterexamples, witnesses, and amended formulations.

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

### 3. Compact-Support Truncation of Benchmark Examples 4.1 and 4.2

- **Source location**: `peridynamicPinn.tex`, Section 4 (*Numerical Simulations*), lines 527, 545–579 (Examples 4.1–4.2), `arXiv:2312.11316v1`.
- **Note**: The preprint presents Example 4.1 ($C(x) = \frac{3}{5}|x|$, $\delta = 10$) and Example 4.2 ($C(x)$ piecewise linear on the boundary layer near $\pm 10$, $\delta = 1$) on the bounded computational domain $x \in [-10, 10]$ while stating that the kernel is compactly supported on $[-\delta, \delta]$ (line 527). Extending the raw piecewise expressions `ex1VKernel` and `ex2BoundaryVKernel δ` literally to all of $\mathbb{R}$ yields non-integrable functions (`not_integrable_ex1VKernel`, `not_integrable_ex2BoundaryVKernel` in [BenchmarkKernels.lean](Papers/arxiv_2312_11316/BenchmarkKernels.lean)). For global Lebesgue integrability on $\mathbb{R}$ (`MeasureTheory.Integrable` in `IsAdmissibleMicromodulus`), `ex1TruncatedKernel δ` truncates `ex1VKernel` to $[-\delta, \delta]$ (matching $x \in [-10, 10]$ at $\delta = 10$), and `ex2DomainKernel δ` truncates `ex2BoundaryVKernel δ` to $[-10, 10]$. On $[-10, 10]$, `ex2DomainKernel δ` vanishes on the interior $|x| \le 10 - \delta$ (`ex2DomainKernel_eq_zero_of_abs_le`), so on $\mathbb{R}$ its support radius around $0$ is `10` (`ex2DomainKernel_hasFiniteHorizon`, `ex2DomainKernel_not_hasFiniteHorizon_one`) while $\delta = 1$ serves as the boundary-collar width and the discrete grid interaction radius (`ex2_grid_bandwidth`).

### 4. RBF-iPINN Architecture (Section 3.2 vs. Figure 2) and Parameter Nonnegativity

- **Source location**: `peridynamicPinn.tex`, Section 3 (line 299), Section 3.2 (line 375), and Figure 2 (lines 508–513), `arXiv:2312.11316v1`.
- **Note**: Section 3.2 prose specifies a single RBF-activated first layer followed by $8$ ReLU hidden layers of $20$ neurons for $C(x)$, whose output is concatenated with $t$ and fed into $8$ sigmoid hidden layers of $20$ neurons for $\theta(x, t)$, whereas Figure 2 also labels the first hidden layer of the second subnetwork as an RBF layer. The formalization (`RbfIpinnNet` in [RbfNetwork.lean](Papers/arxiv_2312_11316/RbfNetwork.lean)) follows the Section 3.2 prose, matching time smoothness (`contDiff_evalSol_in_time`) and sigmoid universal approximation. In addition, line 299 enforces kernel nonnegativity by taking all trainable parameters nonnegative: `paperDefaultRbfIpinn` uses paired opposite-sign weights $\pm(j+1)$ in `paperRbfLayer` so `evalKernel` is even for *every* activation $\sigma_{\mathrm{rbf}} : \mathbb{R} \to \mathbb{R}$, while `paperNonnegRbfIpinn` (via `eval_even_of_radial_paired_biases`) provides an all-nonnegative-parameter witness (`paperNonnegRbfIpinn_isNonneg`) that yields an even kernel for any radial activation centered at $\mu = 1$ (`paperNonnegRbfIpinn_evalKernel_even_of_isRadialAbout`).

### 5. Supporting Identifiability and Universal Approximation Theorems

- **Source location**: `peridynamicPinn.tex`, Section 1 (lines 229–230) and Section 2.1 (line 248), `arXiv:2312.11316v1`.
- **Note**: The source preprint is an applied numerical/PDE paper and contains no formal theorem environments. The Fourier-analytic inverse uniqueness theorems (`eq_at_continuousAt_of_dispersiveIntegral_eq`, `eq_of_isAdmissibleMicromodulus_of_continuous_of_standingWave`, `exists_distinct_nonneg_finiteHorizon_same_dispersiveIntegral`) and the single-hidden-layer (`solChain.hiddenLength = 1`) Cybenko universal approximation theorems (`exists_sigmoid_solChain_approx_compact`, `exists_rbfIpinn_evalSol_approx_rect`, `exists_paperArch_kernelBranch_rbfIpinn_approx_ex3StandingWave`) in [InverseSynthesis.lean](Papers/arxiv_2312_11316/InverseSynthesis.lean) are supporting mathematical results proved in Lean 4 to substantiate the preprint's informal uniqueness remarks and citation of Cybenko (1989).

## Source & Attribution

- **Title**: *Physics Informed Neural Networks for an Inverse Problem in Peridynamic Models*
- **Author(s)**: Fabio Vito Difonzo, Luciano Lopez, Sabrina Francesca Pellegrino
- **Copyright**: Copyright © 2023 Fabio Vito Difonzo, Luciano Lopez, Sabrina Francesca Pellegrino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.11316 (`arXiv:2312.11316v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, operators, neural network architectures, regularizers, learning rate schedules, and analytical benchmark kernels in `arXiv:2312.11316v1`, together with supporting inverse identifiability and universal approximation theorems proved in Lean 4:

- **Nonlocal peridynamic wave formulation (Section 1 & Section 4)**: The linear peridynamic operator $\mathcal{L}_C u(x) = \int_{\mathbb{R}} C(|x - y|)[u(x) - u(y)]\,dy$, kernel admissibility predicates (integrability, nonnegativity, evenness from Newton's third law, dispersive positivity, asymptotic decay at $\pm\infty$, and compact horizon $[-\delta, \delta]$), localization to $B_\delta(x)$, convolution representation, Fourier mode action and standing-wave dispersion relations, total force conservation, nonlocal Dirichlet energy identities, and uniform spatial grid interaction bandwidth bounds $|i - j| < \delta / h$.
- **Serialized RBF-iPINN architecture (Section 2.1, Section 3.1–3.2, Figure 1 & Figure 2)**: Layerwise feedforward neural network realizations, inverse quadratic and multiquadric radial basis function (RBF) activations with positivity, global bounds, smoothness, convexity, V-cone bounds, and slant asymptotes, the two-branch serialized `RbfIpinnNet` combining a `20`-neuron RBF layer + `8 × 20` ReLU hidden chain for $C(x)$ with a concatenated `(C(x), t)` `8 × 20` logistic sigmoid chain for $\theta(x, t)$ (`6442` total trainable parameters in both `paperDefaultRbfIpinn` and `paperNonnegRbfIpinn`), architectural kernel evenness, and $C^2$/$C^\infty$ time regularity.
- **Physics-informed loss functionals, regularization & learning rate schedule (Section 3.2–3.4)**: Composite weighted loss combining $\ell_2$ PDE residual loss, $\ell_2$ (and Example 4.3 supremum $\ell_\infty$) observational data loss, and $\ell_1$ kernel symmetry loss, bridge to mean-squared PINN data loss, norm comparison inequalities, architectural vanishing of symmetry loss, global optimality (`IsMinOn`) of exact symmetric wave solutions, $\ell_1/\ell_2$ kernel weight regularizers, and monotonicity and range bounds for the quadratic epoch learning rate scheduler.
- **Analytical benchmark kernels & supporting synthesis (Section 4 & supporting theory)**: Full admissibility, total integrals, discrete grid bandwidths, and exact standing-wave solutions for the V-shaped interior kernel (Example 4.1), boundary-concentrated V-shaped kernel (Example 4.2), and Gaussian kernel (Example 4.3), together with supporting Fourier-analytic inverse uniqueness of continuous even admissible kernels from dispersive wave spectra, non-uniqueness without kernel evenness, architectural spatial reflection invariance of $\theta(x, t)$, and compact-set Cybenko universal approximation on $[-10, 10] \times [0, 20]$.

Empirical TensorFlow/Keras ADAM stochastic gradient descent optimization trajectories and numerical training plots in Section 4 are outside the scope of static mathematical proof. Statement discrepancies and modeling conventions relative to `arXiv:2312.11316v1` are formally documented with counterexamples, witnesses, and notes in `## Formalization Notes`.

## Module Structure

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| [PeridynamicModel.lean](Papers/arxiv_2312_11316/PeridynamicModel.lean) | Section 1, Section 4 | `peridynamicOp`, `IsPeridynamicWaveSolution`, `IsAdmissibleMicromodulus`, `peridynamicOp_eq_sub_convolution`, `isPeridynamicWaveSolution_standingWave`, `integral_mul_peridynamicOp_eq_energy`, `uniformGrid_dist_lt_iff_int` |
| [RbfNetwork.lean](Papers/arxiv_2312_11316/RbfNetwork.lean) | Section 2.1, Section 3.1–3.2, Figs. 1–2 | `IsRadialAbout`, `invQuadRbf`, `multiquadricRbf`, `LayerwiseChain`, `RbfKernelBranch`, `RbfIpinnNet`, `RbfIpinnNet.IsPaperArch`, `paperDefaultRbfIpinn`, `paperNonnegRbfIpinn`, `paperDefaultRbfIpinn_paramCount` |
| [LossAndScheduler.lean](Papers/arxiv_2312_11316/LossAndScheduler.lean) | Section 3.2–3.4, Example 4.3 | `totalIpinnLoss`, `pdeLoss`, `dataLossL2`, `dataLossSup`, `kernelSymLoss`, `solSymLoss`, `isMinOn_totalIpinnLoss_of_exact`, `kernelL1L2Reg`, `quadLearningRate`, `defaultQuadLearningRate`, `ex3QuadLearningRate` |
| [BenchmarkKernels.lean](Papers/arxiv_2312_11316/BenchmarkKernels.lean) | Section 4 (Examples 4.1–4.3) | `ex1TruncatedKernel`, `ex2DomainKernel`, `gaussianParamKernel`, `ex3GaussianKernel`, `ex3StandingWave`, `isAdmissibleMicromodulus_ex3GaussianKernel`, `isPeridynamicWaveSolution_ex3StandingWave` |
| [InverseSynthesis.lean](Papers/arxiv_2312_11316/InverseSynthesis.lean) | Sections 1, 3, 4 (Supporting Synthesis) | `eq_at_continuousAt_of_dispersiveIntegral_eq`, `eq_of_isAdmissibleMicromodulus_of_continuous_of_standingWave`, `exists_distinct_nonneg_finiteHorizon_same_dispersiveIntegral`, `exists_rbfIpinn_evalSol_approx_rect`, `ex3GaussianKernel_inverse_synthesis` |
