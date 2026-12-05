# Bridging Algorithmic Information Theory and Machine Learning: A New Approach to Kernel Learning (`arXiv:2311.12624v1`)

## Formalization Notes

The notes below record the three compiled-source mathematical discrepancies identified while formalizing Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *"Bridging Algorithmic Information Theory and Machine Learning: A New Approach to Kernel Learning"* (`arXiv:2311.12624v1`, `main_accepted_29032024_arxiv.tex`), together with their compiling Lean 4 counterexamples and amended statements.

---

### 1. Appendix A, Example (6): Squared-Distance Triangular Kernel

- **Source location**: `main_accepted_29032024_arxiv.tex` (`arXiv:2311.12624v1`), Appendix A, Example (6), line 480.
- **Source Statement**: Lists the function
  $$K(x, y) = \max\left\{0,\, 1 - \frac{\|x - y\|_2^2}{\sigma^2}\right\}, \qquad \sigma > 0,$$
  as an example of a reproducing kernel on a compact domain $\mathcal{X} \subset \mathbb{R}^n$.
- **Note**: With the squared Euclidean distance $\|x - y\|_2^2$ inside $\max\{0, 1 - \cdot\}$, $K$ is not positive semidefinite even in dimension $n = 1$ on a compact interval. Taking $n = 1$, $\mathcal{X} = \overline{B}(0, 1) \subset \mathbb{R}^1$, $\sigma = 1$, and the three nodes $x_1 = 0$, $x_2 = 1/2$, $x_3 = 1$, the Gram matrix is
  $$M = \begin{pmatrix} 1 & 3/4 & 0 \\ 3/4 & 1 & 3/4 \\ 0 & 3/4 & 1 \end{pmatrix}.$$
  For $c = (2, -3, 2)^\top$, the quadratic form evaluates to
  $$\sum_{i,j=1}^3 c_i c_j K(x_i, x_j) = 4(1) + 9(1) + 4(1) - 12(3/4) - 12(3/4) + 0 = -1 < 0,$$
  violating Proposition A.1(iii).
- **Formalized Counterexamples & Repairs** ([`KernelExamples.lean`](Papers/arxiv_2311_12624/KernelExamples.lean)):
  - **Counterexamples**: [`not_posSemidef_paperTriangularKernel_finOne_on_closedBall`](Papers/arxiv_2311_12624/KernelExamples.lean) (restricted to the compact ball $\overline{B}(0, 1) \subset \mathbb{R}^1$) and [`not_posSemidef_paperTriangularKernel_finOne`](Papers/arxiv_2311_12624/KernelExamples.lean) (on $\mathbb{R}^1$).
  - **Repair 1 (1D triangular tent kernel)**: Replacing $\|x - y\|_2^2 / \sigma^2$ with $|x - y| / \sigma$ gives $K_1(x, y) = \max\{0, 1 - |x - y| / \sigma\}$ ($\sigma > 0$), which is both positive semidefinite and strictly positive definite on $\mathbb{R}^1$ and on every subset $S \subseteq \mathbb{R}^1$ ([`posSemidef_tentKernel_finOne`](Papers/arxiv_2311_12624/KernelExamples.lean), [`isStrictlyPosDef_tentKernel_finOne`](Papers/arxiv_2311_12624/KernelExamples.lean), [`isStrictlyPosDef_tentKernel_finOne_on`](Papers/arxiv_2311_12624/KernelExamples.lean)).
  - **Repair 2 ($n$-dimensional compactly supported radial kernel)**: On $\mathbb{R}^n$ for arbitrary $n$, the radial ball-overlap kernel $K_{\mathrm{ball}}(x, y) = \mathrm{vol}(B(x, r) \cap B(y, r))$ ($r > 0$) is compactly supported, positive semidefinite, and strictly positive definite ([`posSemidef_ballOverlapKernel`](Papers/arxiv_2311_12624/KernelExamples.lean), [`isStrictlyPosDef_ballOverlapKernel`](Papers/arxiv_2311_12624/KernelExamples.lean)).

---

### 2. Appendix A, Example (7): Radial Locally Periodic Kernel in Dimension $n \ge 2$

- **Source location**: `main_accepted_29032024_arxiv.tex` (`arXiv:2311.12624v1`), Appendix A, Example (7), line 481.
- **Source Statement**: Lists the radial function
  $$K(x, y) = \sigma^2 \exp\!\left(-\frac{2 \sin^2(\pi \|x - y\|_2 / p)}{\ell^2}\right) \exp\!\left(-\frac{\|x - y\|_2^2}{\ell^2}\right), \qquad \sigma, \ell, p > 0,$$
  as a reproducing kernel on a compact domain $\mathcal{X} \subset \mathbb{R}^n$.
- **Note**: While $K$ is a valid reproducing kernel for $n = 1$, composing the periodic factor $\exp(-2 \sin^2(\pi r / p) / \ell^2)$ with the Euclidean norm $r = \|x - y\|_2$ fails positive semidefiniteness in dimensions $n \ge 2$. For $n = 2$ on the compact unit disk $\mathcal{X} = \overline{B}(0, 1) \subset \mathbb{R}^2$ with $\sigma = 1$, $\ell = 2$, $p = 1$, consider the five points $x_1 = (0, 0)$, $x_2 = (1, 0)$, $x_3 = (-1, 0)$, $x_4 = (0, 1)$, $x_5 = (0, -1)$ and weights $c = (-3, 1, 1, 1, 1)^\top$:
  - Diagonal entries ($5$ terms): $K(x_i, x_i) = 1$, contributing $9 + 1 + 1 + 1 + 1 = 13$.
  - Center-to-axis pairs ($8$ ordered pairs, distance $1$): $\sin(\pi) = 0$, giving $K(x_1, x_j) = \mathrm{e}^{-1/4}$ and contribution $-24\mathrm{e}^{-1/4}$.
  - Opposite-axis pairs ($4$ ordered pairs, distance $2$): $\sin(2\pi) = 0$, giving $K(x_2, x_3) = K(x_4, x_5) = \mathrm{e}^{-1}$ and contribution $4\mathrm{e}^{-1}$.
  - Adjacent-axis pairs ($8$ ordered pairs, distance $\sqrt{2}$): $\sin^2(\pi \sqrt{2}) > 3/4$, giving $K(x_2, x_4) = \mathrm{e}^{-(1 + \sin^2(\pi \sqrt{2}))/2} < \mathrm{e}^{-7/8}$.
  Combining these bounds yields
  $$\sum_{i,j=1}^5 c_i c_j K(x_i, x_j) < 13 - 24\mathrm{e}^{-1/4} + 4\mathrm{e}^{-1} + 8\mathrm{e}^{-7/8} < -0.45 < 0.$$
- **Formalized Counterexamples & Repairs** ([`KernelExamples.lean`](Papers/arxiv_2311_12624/KernelExamples.lean)):
  - **Counterexamples**: [`not_posSemidef_paperLocallyPeriodicKernel_finTwo_on_closedBall`](Papers/arxiv_2311_12624/KernelExamples.lean) (on $\overline{B}(0, 1) \subset \mathbb{R}^2$) and [`not_posSemidef_paperLocallyPeriodicKernel_finTwo`](Papers/arxiv_2311_12624/KernelExamples.lean) (on $\mathbb{R}^2$).
  - **Repair 1 (Dimension $n = 1$)**: Restricting to $n = 1$ ($\mathcal{X} \subseteq \mathbb{R}^1$) for any $\sigma, \ell, p \in \mathbb{R}$ (in particular $\sigma, \ell, p > 0$), $K$ is positive semidefinite, and for $\sigma, \ell > 0$ it is strictly positive definite ([`posSemidef_paperLocallyPeriodicKernel_finOne`](Papers/arxiv_2311_12624/KernelExamples.lean), [`isStrictlyPosDef_paperLocallyPeriodicKernel_finOne`](Papers/arxiv_2311_12624/KernelExamples.lean)).
  - **Repair 2 (Coordinatewise tensor-product kernel on $\mathbb{R}^n$)**: Taking the coordinatewise product
    $$K_{\mathrm{prod}}(x, y) = \prod_{k=1}^n \sigma_k^2 \exp\!\left(-\frac{2 \sin^2(\pi (x_k - y_k) / p_k)}{\ell_k^2}\right) \exp\!\left(-\frac{(x_k - y_k)^2}{\ell_k^2}\right)$$
    yields a positive semidefinite kernel on $\mathbb{R}^n$ for all $n$ (and strictly positive definite whenever $\sigma_k, \ell_k > 0$) ([`posSemidef_productLocallyPeriodicKernel`](Papers/arxiv_2311_12624/KernelExamples.lean), [`isStrictlyPosDef_productLocallyPeriodicKernel`](Papers/arxiv_2311_12624/KernelExamples.lean)).

---

### 3. Section 2: Gaussian Process Posterior Mean

- **Source location**: `main_accepted_29032024_arxiv.tex` (`arXiv:2311.12624v1`), Section 2, line 191.
- **Source Statement**: States that the optimal recovery $v^*(x) = \sum_{i=1}^N c_i K(x, x_i)$ can be represented as a Gaussian process
  $$u^*(x) \sim GP(K(x, x), \sigma(x))$$
  with mean $K(x, x)$ and variance $\sigma^2$ given by Eq. (7).
- **Note**: When a centered Gaussian process $\xi \sim \mathcal{GP}(0, K)$ is conditioned on the observations $\xi(X^f) = Y^f$ (as written in the unnumbered display equation at line 202, $v = \mathbb{E}[\xi \mid \xi(X_v) = f(X_v)]$), the conditional mean at $x$ is the RKHS / simple-Kriging predictor
  $$v^*(x) = K(x, X^f) K(X^f, X^f)^{-1} Y^f = \sum_{i=1}^N c_i K(x, x_i),$$
  which depends linearly on the observed values $Y^f$ rather than equaling the prior marginal variance $K(x, x)$. For example, with the Gaussian kernel $K(x, y) = \exp(-(x - y)^2)$ on $\mathbb{R}^1$, $N = 1$, $x_1 = 0$, and $y_1 = 2$, the conditional mean at $x = 0$ is $v^*(0) = 2 \ne 1 = K(0, 0)$.
- **Formalized Counterexample & Repair** ([`KernelFlows.lean`](Papers/arxiv_2311_12624/KernelFlows.lean)):
  - **Counterexample**: [`section2_gp_mean_counterexample`](Papers/arxiv_2311_12624/KernelFlows.lean), proving that for $K(x, y) = \exp(-(x - y)^2)$ on $\mathbb{R}^1$ with $x_1 = 0$ and $y_1 = 2$, the conditional GP mean at $0$ equals $2 \ne 1 = K(0, 0)$.
  - **Formalization**: [`section2_gp_posterior_repaired`](Papers/arxiv_2311_12624/KernelFlows.lean), proving that for any reproducing kernel $K$ with invertible nodal Gram matrix $K(X^f, X^f)$, the centered GP conditional distribution given $\xi(X^f) = Y^f$ has conditional mean $v^*(x) = K(x, X^f) K(X^f, X^f)^{-1} Y^f$ and conditional variance $\sigma^2(x) = K(x, x) - K(x, X^f) K(X^f, X^f)^{-1} K(X^f, x) \ge 0$ (strictly positive whenever the $(N + 1) \times (N + 1)$ bordered Gram matrix is positive definite).

## Source & Attribution

- **Title**: *Bridging Algorithmic Information Theory and Machine Learning: A New Approach to Kernel Learning*
- **Author(s)**: Boumediene Hamzi, Marcus Hutter, Houman Owhadi
- **Copyright**: Copyright © 2023 Boumediene Hamzi, Marcus Hutter, Houman Owhadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12624 (`arXiv:2311.12624v1`); DOI: https://doi.org/10.13140/RG.2.2.36344.01285 10.1016/j.physd.2024.134153; Physica D: Nonlinear Phenomena, 2024, 134153
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the compiled mathematical content of Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *"Bridging Algorithmic Information Theory and Machine Learning: A New Approach to Kernel Learning"* (`arXiv:2311.12624v1`, `main_accepted_29032024_arxiv.tex`).

### Formalization Boundaries & Conventions

- **Compiled TeX Scope**: Only active compiled mathematical text in `main_accepted_29032024_arxiv.tex` (up to `\end{document}`, excluding `%`-commented and `\iffalse...\fi` blocks) is formalized.
- **Exact Gaussian Log-Density Normalization**: Where Section 2 writes heuristic proportionalities $\|x\|_K^2 \sim -2 \log p(X = x)$ between RKHS norms and Gaussian log-densities, [`KernelFlows.lean`](Papers/arxiv_2311_12624/KernelFlows.lean) formalizes the exact multivariate Gaussian log-density identities including the explicit $-\frac{d}{2}\log(2\pi) - \frac{1}{2}\log\det \Sigma$ normalization constants, bridges them to `TauCeti.Probability.multivariateGaussianPDFReal`, `EuclideanSpace.gaussianCondMean`, and `Matrix.gaussianCondCov`, and proves the exact mode-normalized log-likelihood ratio equality for Kernel Flows.
- **Asymptotic Constants & Laplace Integrals**: Where Section 3 states asymptotic complexity penalties ($O(d)$ / $O(1)$) and Laplace approximations, [`MdlAndAit.lean`](Papers/arxiv_2311_12624/MdlAndAit.lean) establishes explicit uniform constant bounds for prefix-free Kolmogorov complexity, an explicit $\frac{d}{2}\log n + O(d)$ parameter-grid quantization bound at step size $\delta = c/\sqrt{n}$, and the exact $d$-dimensional multivariate Gaussian Laplace integral identity showing how $-\frac{1}{2}\log\det H$ cancels against the Jeffreys prior.
- **Source Discrepancies & Repairs**: Three statements in `arXiv:2311.12624v1` (Appendix A Examples (6) and (7), and the Section 2 Gaussian process posterior mean formula) require side conditions or structural modifications; compiling counterexamples and amended theorems are formalized in [`KernelExamples.lean`](Papers/arxiv_2311_12624/KernelExamples.lean) and [`KernelFlows.lean`](Papers/arxiv_2311_12624/KernelFlows.lean) and documented in `## Formalization Notes`.
- **Conjectures**: The concluding remark in Section 5 conjecturing that optimal subsample cardinalities correspond to covering numbers is left as an open mathematical remark and is not asserted as a theorem.

## Module-to-Section Mapping

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2311_12624.lean`](Papers/arxiv_2311_12624/) | Umbrella | Re-exports all six modules under `namespace Papers.arxiv_2311_12624`. |
| [`ReproducingKernels.lean`](Papers/arxiv_2311_12624/ReproducingKernels.lean) | Appendix A & Section 2 | Classical RKHS definition (`IsClassicalRKHS`, Definition A.1) and equivalence with Mathlib's `RKHS`; Proposition A.1 (uniqueness, symmetry, positive semidefiniteness, kernel inner product); variational RKHS norm `rkhs_norm_sq_eq_sSup`; Theorem A.1 (Moore–Aronszajn existence and Riesz converse); Theorem A.2 (feature space realization `thm4_featureSpace_realization_on_subset` and infinite-dimensionality for strictly positive-definite kernels). |
| [`KernelExamples.lean`](Papers/arxiv_2311_12624/KernelExamples.lean) | Appendix A, Examples (1)--(7) | Positive semidefiniteness and strict positive definiteness (or failure thereof) for constant, linear, polynomial, Laplace (via $\int_0^\infty \mathrm{e}^{-s^2 - a^2/(4s^2)}\,\mathrm{d}s = \frac{\sqrt{\pi}}{2}\mathrm{e}^{-a}$), and Gaussian kernels on $\mathbb{R}^n$, plus counterexamples and repairs for Examples (6) and (7). |
| [`OptimalRecovery.lean`](Papers/arxiv_2311_12624/OptimalRecovery.lean) | Section 2 (Eqs. (1), (3), (4)) | Optimal recovery minimax relative error game (`optimalRecoveryQ_minimax_game`, `minimaxRelError_eq_one_of_ne_zero`), quadratic operator representation (`optimalRecoveryQ_min_norm`, `optimalRecoveryQ_best_approx`), dual variational norm (`quadDual_norm_sq_eq_sSup`), classical representer theorem (`rkhsInterpolant`), bidirectional Riesz/Banach-RKHS bridge (`isClassicalRKHS_of_quadDual`), and concrete 2D Gaussian witness (`euclideanTwoOptimalRecoveryWitness`). |
| [`KernelFlows.lean`](Papers/arxiv_2311_12624/KernelFlows.lean) | Section 2 | Kernel Flows relative error $\rho$, Kriging variance (Eq. (7)), bridges to `ProbabilityTheory.simpleKrigingVar` and `RKHS.powerFunction` (`sqrt_krigingVariance_eq_powerFunction`), pointwise error estimate (Eq. (8)), nested-subset Schur-complement log-likelihood ratio identities bridged to `TauCeti.Probability`, and GP posterior mean counterexample and repair. |
| [`MdlAndAit.lean`](Papers/arxiv_2311_12624/MdlAndAit.lean) | Section 3 & Appendix B | Prefix-free Kolmogorov complexity incompressibility and periodic-string compression, conditional compression bounds, two-part MDL (Eq. (9)), Solomonoff–MDL Bayesian mixture dominance (`marginalLikelihood_eq_integral_mapParameterObjective`), parametric MDL (Eq. (10)) via $\delta = c/\sqrt{n}$ quantization, refined MDL Fisher integral, exact multivariate Gaussian Laplace integral and Jeffreys prior cancellation (Eq. (11), `neg_log_marginalLikelihood_laplace_jeffreys_eq`), and RML vs. MDL log-loss / squared-error equivalence. |
| [`SparseKernelFlows.lean`](Papers/arxiv_2311_12624/SparseKernelFlows.lean) | Section 4 | Parameterized kernel mixtures $K_{\beta,\theta} = \sum_{i=1}^m \theta_i^2 k_i(\cdot,\cdot;\beta)$, combinatorial MDL Kernel Flows (Eq. (13)), exact equality with $\rho = \|v^b - v^c\|^2 / \|v^b\|^2 \in [0, 1]$, degree-0 scale invariance, $2^m - 1$ nonempty support decomposition with $\frac{1}{2}\log N$ lower bound, Sparse Kernel Flows $L_1$ surrogate (Eq. (14)), $L_1$ convexity vs. $\ell_0$ non-convexity, $\ell_1$-vs-$\ell_0$ bounds, unit-sphere attainment, and a 2D two-kernel witness. |
