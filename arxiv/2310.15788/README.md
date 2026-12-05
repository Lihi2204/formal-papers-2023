# qPOTS: Efficient Batch Multiobjective Bayesian Optimization via Pareto Optimal Thompson Sampling (`arXiv:2310.15788`)

Lean 4 (`v4.36.0`) formalization (verified under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the mathematical formulation, Gaussian process posterior regression identities, Nyström approximation properties, high-probability convergence bounds, and Pareto frontier stability results in Ashwin Renganathan and Kade Carlson (*qPOTS: Efficient Batch Multiobjective Bayesian Optimization via Pareto Optimal Thompson Sampling*, `arXiv:2310.15788`).

## Formalization Notes

All references below are to the compiled LaTeX source in
`preprint.tex` (the AISTATS 2025 accepted revision of
`arXiv:2310.15788`). Where applicable, statement discrepancies are accompanied by compiling Lean 4
counterexamples on smooth Gaussian-process and Euclidean carriers in
[`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean) (built on [`KernelProcesses.lean`](Papers/arxiv_2310_15788/KernelProcesses.lean))
and amended theorems in [`PosteriorAnalysis.lean`](Papers/arxiv_2310_15788/PosteriorAnalysis.lean),
[`GaussianBand.lean`](Papers/arxiv_2310_15788/GaussianBand.lean), or [`Convergence.lean`](Papers/arxiv_2310_15788/Convergence.lean).

---

### 1. Positivity and Feasibility-Nonemptiness Hypotheses for Indicator-Filtered Constrained Pareto Sets (Section 2.4, Eq. (8))

- **Source location**: `preprint.tex`, Section 2.4, Eq. (8) (lines 348–354).
- **Note**:
  Eq. (8) defines the constrained posterior Pareto set by multiplying the objective vector
  $\{Y_1(\mathbf{x}, \omega), \ldots, Y_K(\mathbf{x}, \omega)\}$ by the $0$–$1$ joint feasibility
  indicator $\mathbbm{1}_{\{\bigcap_i Y_{k+i \in \mathcal{E}}(\mathbf{x}) = 0\}} \times \mathbbm{1}_{\{\bigcap_i Y_{k+i \in \mathcal{I}}(\mathbf{x}) \ge 0\}}$
  and taking the unconstrained Pareto set over $\mathcal{X}$. To ensure that this indicator-filtered
  Pareto set coincides exactly with the Pareto set restricted to the feasible region
  `feasibleSet X eqCons ineqCons`, our equivalence theorem
  `Papers.arxiv_2310_15788.paretoSet_constrainedObj_eq_paretoSet_feasibleSet`
  ([`Defs.lean`](Papers/arxiv_2310_15788/Defs.lean)) explicitly assumes:
  1. **Strict positivity on feasible points (`0 < f x k`)**: infeasible points are mapped by the
     indicator product to the zero vector $\mathbf{0} \in \mathbb{R}^K$; without `0 < f x k` on
     feasible points, an infeasible point at $\mathbf{0}$ can fail to be dominated by (or can even
     dominate) a feasible point with non-positive coordinates.
  2. **Nonemptiness of the feasible set (`(feasibleSet X eqCons ineqCons).Nonempty`)**: if no point
     in $\mathcal{X}$ is feasible, the indicator-filtered objective is identically $\mathbf{0}$ on
     $\mathcal{X}$, making every point of $\mathcal{X}$ Pareto optimal for `constrainedObj` while
     the feasible Pareto set is empty.
  The companion lemma `Papers.arxiv_2310_15788.paretoSet_constrainedObj_add_const`
  ([`Defs.lean`](Papers/arxiv_2310_15788/Defs.lean)) shows that shifting objectives by a constant before indicator
  filtering recovers the same equivalence whenever the objectives are bounded below on the
  feasible set.

---

### 2. Posterior Covariance Expression and Nyström Block Order (Section 2.5, Eq. (9))

- **Source location**: `preprint.tex`, Section 2.5, lines
  393–411 (unnumbered display at lines 394–398 and Eq. (9), lines 404–411).
- **Note**:
  1. At lines 394 and 398, the posterior covariance matrix is written as
     $\Sigma(X) = k(X, X_n) k(X_n, X_n)^{-1} k(X_n, X)$, omitting the prior covariance term
     $k(X, X)$ present in Eq. (2) (line 217:
     $\sigma_n^2(\mathbf{x}) = k(\mathbf{x}, \mathbf{x}) - \mathbf{k}_n^\top [\mathbf{K}_n + \tau^2 \mathbf{I}]^{-1} \mathbf{k}_n$).
     At an observed site $\mathbf{x}_1$ with noiseless observations and unit prior variance,
     $k(\mathbf{x}_1, \mathbf{x}_1) k(\mathbf{x}_1, \mathbf{x}_1)^{-1} k(\mathbf{x}_1, \mathbf{x}_1) = 1$,
     whereas the noiseless posterior variance is $0$.
  2. After defining $\Sigma_{mN} = \Sigma_{Nm}^\top \in \mathbb{R}^{m \times N}$ as the $m$
     landmark rows of $\Sigma_{NN}$ (line 403), Eq. (9) (lines 406–411) writes
     $\Sigma_{NN} \approx \Sigma_{mN} \Sigma_{mm}^{-1} \Sigma_{mN}^\top = (\Sigma_{mN} \Sigma_{mm}^{-1/2})(\Sigma_{mN} \Sigma_{mm}^{-1/2})^\top$.
     When $m \neq N$, the matrix product $\Sigma_{mN} \Sigma_{mm}^{-1}$ has incompatible inner
     dimensions ($m \times N$ times $m \times m$); the intended Nyström approximation uses
     $\Sigma_{Nm} = \Sigma_{mN}^\top \in \mathbb{R}^{N \times m}$, namely
     $\Sigma_{NN} \approx \Sigma_{Nm} \Sigma_{mm}^{-1} \Sigma_{Nm}^\top = (\Sigma_{Nm} \Sigma_{mm}^{-1/2})(\Sigma_{Nm} \Sigma_{mm}^{-1/2})^\top$.
     Even when $m = N = 2$, $\Sigma_{mN} \Sigma_{mm}^{-1} \Sigma_{mN}^\top$ and
     $\Sigma_{Nm} \Sigma_{mm}^{-1} \Sigma_{Nm}^\top$ disagree whenever $\Sigma_{Nm}$ is not
     symmetric.
- **Lean counterexamples**:
  - `Papers.arxiv_2310_15788.reparam_missing_prior_ne_posteriorCov`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)) on the unit-variance squared-exponential
    kernel `Papers.arxiv_2310_15788.sqExpKernel 1`.
  - `Papers.arxiv_2310_15788.nystrom_asymmetric_order_ne`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)) on a positive-semidefinite $4 \times 4$ block
    covariance matrix generated by `Papers.arxiv_2310_15788.cosKernel` with positive definite
    $2 \times 2$ landmark block $\Sigma_{mm} = I_2$.
- **Amended formalization**:
  - `Papers.arxiv_2310_15788.gpPosteriorCov` ([`GPPosterior.lean`](Papers/arxiv_2310_15788/GPPosterior.lean)) and
    `Papers.arxiv_2310_15788.isCovarianceKernel_gpPosteriorCov`
    ([`PosteriorAnalysis.lean`](Papers/arxiv_2310_15788/PosteriorAnalysis.lean)) formalize the full posterior covariance
    kernel $k_n(x, x') = k(x, x') - \mathbf{k}_n(x)^\top (K_n + \tau^2 I)^{-1} \mathbf{k}_n(x')$.
  - `Papers.arxiv_2310_15788.nystromFactor` ($B = \Sigma_{Nm} \Sigma_{mm}^{-1/2}$),
    `Papers.arxiv_2310_15788.nystromApprox`
    ($\tilde{\Sigma}_{NN} = \Sigma_{Nm} \Sigma_{mm}^{-1} \Sigma_{Nm}^\top$),
    `Papers.arxiv_2310_15788.nystromFactor_mul_transpose`,
    `Papers.arxiv_2310_15788.nystromApprox_posSemidef`, and
    `Papers.arxiv_2310_15788.sub_nystromApprox_posSemidef`
    ([`PosteriorAnalysis.lean`](Papers/arxiv_2310_15788/PosteriorAnalysis.lean)) establish the exact factorization and
    Schur-complement Loewner dominance $\Sigma_{NN} - \tilde{\Sigma}_{NN} \succeq 0$.

---

### 3. Uniform Posterior Variance Convergence Under Maximin Pareto-Set Selection (Section 3 & Section 6, Lemma 3.3 / Lemma 6.3)

- **Source location**: `preprint.tex`, Section 3, Lemma 3.3 (lines 457–460), and Section 6 (Proofs,
  Section 6.1), Lemma 6.3 (lines 667–677).
- **Note**:
  Lemma 3.3 (restated as Lemma 6.3 in Section 6.1) states that under Assumption 3.2, if
  $\{\mathbf{x}_i\}$ is selected via `qPOTS` according to Eq. (6) (with $q = 1$), then
  $\lim_{n \to \infty} \sup_{\mathbf{x} \in \mathcal{X}} \sigma_n^2(\mathbf{x}) = 0$.
  Two steps in the argument require additional hypotheses:
  1. Line 671 asserts that because `qPOTS` uses the maximin criterion (Eq. (6)), the same
     acquisition is never chosen more than once unless the posterior uncertainty vanishes almost
     everywhere. However, Eq. (6) maximizes minimum distance over the posterior sample-path Pareto
     set $X^*$ rather than over all of $\mathcal{X}$. When $X^*$ is a singleton consisting of an
     already-observed site, Eq. (6) must re-select that site even when the posterior variance is
     strictly positive on the remainder of $\mathcal{X}$.
  2. Even when all acquired sites $\{\mathbf{x}_i\}_{i \ge 1}$ are pairwise distinct with strictly
     positive definite noiseless Gram matrices $K_n$, restricting acquisitions to posterior Pareto
     sets $X^*_n$ does not guarantee that $\{\mathbf{x}_i\}$ is dense in $\mathcal{X}$; if all
     selected sites remain in a proper subinterval while the kernel carries an independent smooth
     component supported away from that subinterval, $\sup_{\mathbf{x} \in \mathcal{X}} \sigma_n^2(\mathbf{x})$
     remains bounded away from $0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2310_15788.qPOTS_reselects_observed_site_witness`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)): on compact $[0, 1] \subset \mathbb{R}^1$ with
    the $C^\infty$ stationary Gaussian process `Papers.arxiv_2310_15788.cosGP` (satisfying
    Assumption 3.2 for all $L > 0$), after observing $x_1 = 0$ ($y_1 = 1$), the noiseless posterior
    variance is strictly positive on $(0, 1]$, yet under the exact noiseless Matheron GP posterior
    `Papers.arxiv_2310_15788.matheronPosterior` on `stdGauss2D`, with probability at least $1/2$
    the posterior sample path has singleton Pareto set $\{0\}$, forcing every
    `Papers.arxiv_2310_15788.IsMaximinSelection` to re-select $0$.
  - `Papers.arxiv_2310_15788.lemma33_counterexample_cosGP_posterior`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)): on the compact continuum
    $[0, 1] \subset \mathbb{R}^1$ with `Papers.arxiv_2310_15788.cosKernel` and observation noise
    variance $\tau^2 = 1$ (Eq. (2)), along $x_i = 0$ ($y_i = 1$), every regularized Gram matrix
    $K_n + I$ is positive definite and at every step $n$ the exact $C^\infty$-path GP posterior
    `Papers.arxiv_2310_15788.cosPosteriorGP` selects $x_{n+1} = 0$ via
    `Papers.arxiv_2310_15788.IsMaximinSelection` over `paretoSet X` with GP posterior probability
    at least $1/4$, yet $\sup_{\mathbf{x} \in \mathcal{X}} \sigma_n^2(\mathbf{x}) \ge \sin^2(1) > 0$
    for all $n$, so the supremum posterior variance never converges to $0$.
  - `Papers.arxiv_2310_15788.lemma33_counterexample_pareto_confinement`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)): on compact $[0, 121] \subset \mathbb{R}^1$
    with the unit-variance $C^\infty$ covariance kernel
    `Papers.arxiv_2310_15788.localHybridKernel` (whose canonical Gaussian process satisfies
    Assumption 3.2 for all $L > 0$), the pairwise distinct dyadic sequence
    $x_i = 2^{-(i+1)} \in [0, 1]$ (`Papers.arxiv_2310_15788.dyadicSiteSeq`) has strictly positive
    definite noiseless Gram matrices $K_n$ for all $n$, and under the exact noiseless Matheron
    conditional GP posterior `Papers.arxiv_2310_15788.hybridPosteriorGP` at zero observations,
    `Papers.arxiv_2310_15788.IsMaximinSelection` over `paretoSet (candSet n)` selects each fresh
    distinct site $x_{n+1}$ with conditional GP posterior probability at least $1/4$, yet
    $\sigma_n^2(121) = 1$ for all $n$, so $\sup_{\mathbf{x} \in \mathcal{X}} \sigma_n^2(\mathbf{x})$
    does not converge to $0$.
- **Amended formalization**:
  - `Papers.arxiv_2310_15788.tendsto_sSup_gpPosteriorVar_zero`
    ([`PosteriorAnalysis.lean`](Papers/arxiv_2310_15788/PosteriorAnalysis.lean)) proves that on any nonempty compact
    domain $\mathcal{X}$ with a jointly continuous covariance kernel $k$ satisfying $k(x, x) > 0$
    on $\mathcal{X}$, noiseless observations ($\tau^2 = 0$), positive definite prefix Gram
    matrices $K_n$, and a **dense** observation sequence
    ($\mathcal{X} \subseteq \overline{\{\mathbf{x}_i\}}$),
    $\lim_{n \to \infty} \sup_{\mathbf{x} \in \mathcal{X}} \sigma_n^2(\mathbf{x}) = 0$.
  - `Papers.arxiv_2310_15788.IsMaximinSelection.not_mem_of_exists_not_mem` and
    `Papers.arxiv_2310_15788.IsSequentialMaximinBatch.injective_and_disjoint`
    ([`Acquisition.lean`](Papers/arxiv_2310_15788/Acquisition.lean)) formalize the exact freshness condition under which
    maximin selection avoids duplicate sites.

---

### 4. High-Probability Convergence Constants and Finite-Discretization Threshold (Section 3 & Section 6, Theorem 3.4 / Theorem 6.4)

- **Source location**: `preprint.tex`, Section 3, Theorem 3.4 (lines 470–475), and Section 6
  (Proofs), Theorem 6.4 (lines 681–743, specifically Eqs. (10)–(11) at lines 688–700, Eq. (14) at
  line 720, Eq. (15) at lines 725–730, and lines 726–742).
- **Note**:
  1. **Two-sided Gaussian tail factor (Eq. (11), line 698)**: Eq. (10) (lines 688–694) proves the
     one-sided bound $\mathbb{P}(r > c) \le \frac{1}{2} e^{-c^2/2}$ for $r \sim \mathcal{N}(0, 1)$,
     $c > 0$. Eq. (11) applies this bound with the factor $\frac{1}{2}$ to the two-sided event
     $|f(\mathbf{x}_i) - \mu_{n-1}(\mathbf{x}_i)| > a_n \sigma_{n-1}(\mathbf{x}_i)$, whereas the
     two-sided bound carries factor $1$ (i.e. $e^{-c^2/2}$).
  2. **Scaling formula $a_n$ (lines 472 and 682)**: The statement writes
     $a_n = \sqrt{2 \log(b_n |\tilde{\mathcal{X}}|) / \delta}$ with $1/\delta$ outside the
     logarithm (and without the factor $2 K$ for the two-sided bound and $K$-objective union bound),
     which does not satisfy the identity used in Eq. (11). The corrected multiobjective scale is
     $a_n = \sqrt{2 \log(2 K b_n |\tilde{\mathcal{X}}| / \delta)}$.
  3. **Arbitrary $\varepsilon \ge 0$ on a fixed finite discretization $\tilde{\mathcal{X}}$ (lines
     472–474, Eq. (14) at line 720, and lines 725–732)**: Theorem 3.4 (restated as Theorem 6.4)
     quantifies over any $\varepsilon \ge 0$ while evaluating the oracles on a fixed finite
     discretization $\tilde{\mathcal{X}}$ ($|\tilde{\mathcal{X}}| < \infty$). In the proof (line
     732), $\varepsilon$ is instead specialized to the discretization error
     $\sqrt{2 \log(2/\delta)} \|\mathbf{x} - \tilde{\mathbf{x}}\|$ (and moving $\forall \mathbf{x} \in \mathcal{X}$
     inside the probability in Eq. (15) requires a uniform sample-path Lipschitz bound rather than
     the pointwise marginal bound of Assumption 3.2 / Eq. (14), while passing to $n \to \infty$ at
     line 730 requires $a_n \sigma_{n-1}(\tilde{\mathbf{x}}) \to 0$). At $\varepsilon = 0$ on a
     nontrivial interval with a finite grid $\tilde{\mathcal{X}}$, the stated high-probability
     inequality
     $\mathbb{P}[\forall \mathbf{x} \in \mathcal{X},\, \lim_{n \to \infty} \|\mathbf{f}(\mathbf{x}) - \mathbf{Y}^{n-1}(\cdot)\|_\infty \le 0] > 1 - \delta$
     fails.
- **Lean counterexamples**:
  - `Papers.arxiv_2310_15788.two_sided_gaussian_gt_half_exp_witness`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)): for $c = 1/4 > 0$ under `gaussianReal 0 1`,
    $\frac{1}{2} e^{-c^2/2} < \mathbb{P}(|Z| > c)$.
  - `Papers.arxiv_2310_15788.an_literal_formula_mismatch`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)): for $\delta = 1/2$, $|\tilde{\mathcal{X}}| = 1$,
    $b_2 = 4$, the literal formula for $a_n$ fails the Eq. (11) equality ($1/32 \neq 1/16$).
  - `Papers.arxiv_2310_15788.thm34_counterexample_eps_zero_finite_grid`
    ([`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean)): on compact $[0, 1] \subset \mathbb{R}^1$ with
    the $C^\infty$ stationary Gaussian process `Papers.arxiv_2310_15788.cosGP`, $\delta = 1/2$,
    $\varepsilon = 0$, and finite grid $\tilde{\mathcal{X}} = \{0\}$, the high-probability
    convergence event has probability $0$ (not $> 1/2$) under both nearest-grid and continuum
    posterior-mean evaluations.
- **Amended formalization**:
  - `Papers.arxiv_2310_15788.prob_gt_le_half_exp_of_hasGaussianLaw_std` and
    `Papers.arxiv_2310_15788.prob_abs_gt_le_exp_of_hasGaussianLaw`
    ([`GaussianBand.lean`](Papers/arxiv_2310_15788/GaussianBand.lean)) prove the sharp one-sided and two-sided Gaussian
    tail bounds.
  - `Papers.arxiv_2310_15788.gridScaleFactor`,
    `Papers.arxiv_2310_15788.prob_forall_grid_abs_sub_le_ge`
    ([`GaussianBand.lean`](Papers/arxiv_2310_15788/GaussianBand.lean)),
    `Papers.arxiv_2310_15788.prob_forall_gpPosteriorMean_nearest_grid_le_ge`,
    `Papers.arxiv_2310_15788.prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge`,
    `Papers.arxiv_2310_15788.prob_eventually_gpPosteriorMean_grid_evaluated_linf_le_ge`,
    `Papers.arxiv_2310_15788.prob_eventually_sample_path_grid_linf_le_ge`, and
    `Papers.arxiv_2310_15788.prob_eventually_uniform_linf_le_ge`
    ([`Convergence.lean`](Papers/arxiv_2310_15788/Convergence.lean)) establish the finite-sample simultaneous confidence
    band and asymptotic high-probability $\ell^\infty$ convergence for $\varepsilon > L h$ (resp.
    $\varepsilon > (L + L') h$) under a uniform sample-path Lipschitz tail bound and the
    $a_n \sigma_n \to 0$ decay condition (discharged automatically when all grid points are
    evaluated noiselessly).

## Source & Attribution

- **Title**: *qPOTS: Efficient Batch Multiobjective Bayesian Optimization via Pareto Optimal Thompson Sampling*
- **Authors**: Ashwin Renganathan and Kade Carlson (also listed as `Kade E. Carlson` in arXiv metadata)
- **Copyright**: Copyright © 2023–2025 Ashwin Renganathan and Kade Carlson (retained under the Creative Commons license; initial arXiv submission dated 2023-10-24, staged LaTeX source is the AISTATS 2025 accepted revision)
- **Source**: [https://arxiv.org/abs/2310.15788](https://arxiv.org/abs/2310.15788) (`arXiv:2310.15788`; staged source: `preprint.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2310_15788.lean`, `Papers/arxiv_2310_15788/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint, translating the mathematical definitions, theorem statements, and proofs into Lean 4 and supplying sharp repaired versions, explicit hypotheses, and counterexamples for the formalization notes documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, regression formulas, and theoretical claims in Sections 1–3 and Section 6 (Proofs) of `preprint.tex` (constrained multiobjective maximization, Pareto sets and frontiers, Lebesgue hypervolume indicator, sequential maximin batch acquisition, GP posterior mean/variance/covariance kernel, Nyström square-root factorization and Schur Loewner dominance, uniform posterior variance convergence, Gaussian tail bounds, simultaneous discrete-grid confidence bands, high-probability $\ell^\infty$ posterior convergence, and Pareto frontier stability).
- **Out-of-scope empirical sections**: Numerical benchmarks, synthetic/real-world test functions, NSGA-II population/generation studies, and runtime comparisons in Section 4 and the empirical appendix sections (Section 7 onward) are computational experiments and are not formalized.
- **Statement discrepancies and hypotheses**: Explicit positivity/nonemptiness hypotheses for Eq. (8) and three compiled-source statement discrepancies (Section 2.5 Eq. (9) Nyström/reparameterization formulas, Lemma 3.3 / Lemma 6.3 under `qPOTS` maximin Pareto-set selection, and Theorem 3.4 / Theorem 6.4's Gaussian constant, $a_n$ expression, and $\varepsilon = 0$ finite-grid claim) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview

Umbrella export: [`Papers/arxiv_2310_15788.lean`](Papers/arxiv_2310_15788/) (`namespace Papers.arxiv_2310_15788`).

| Module | Source section (`preprint.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2310_15788/Defs.lean) | Section 1 (Eq. (1)), Section 2.4 (Eq. (8)) | `feasibleSet`, `feasibilityIndicator`, `constrainedObj`, `ParetoDominates`, `paretoSet`, `paretoFrontier`, `paretoSet_iff_isEfficient`, `mem_paretoSet_iff_mem_paretoFrontier`, `paretoSet_constrainedObj_eq_paretoSet_feasibleSet`, `paretoSet_constrainedObj_add_const` |
| [`Acquisition.lean`](Papers/arxiv_2310_15788/Acquisition.lean) | Section 2.2, Section 2.3 (Eq. (6)) | `dominatedRegion`, `hypervolume`, `hypervolume_mono`, `hypervolume_insert_of_dominated`, `minDistToSet`, `IsMaximinSelection`, `IsSequentialMaximinBatch`, `IsSequentialMaximinBatch.injective_and_disjoint`, `exists_nontrivial_pareto_and_maximin_witness` |
| [`GPPosterior.lean`](Papers/arxiv_2310_15788/GPPosterior.lean) | Section 2.1 (Eq. (2)), Section 3 (Lemma 3.3) | `kernelGramMatrix`, `kernelCrossVec`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorCov`, `gpPosteriorVar_nonneg`, `gpPosteriorVar_at_site_zero`, `gpPosteriorVar_pos_of_posDef_snoc`, `gpPosteriorVar_le_single_site`, `gpPosteriorVar_le_quadForm`, `gpPosteriorVar_le_of_embedding` |
| [`PosteriorAnalysis.lean`](Papers/arxiv_2310_15788/PosteriorAnalysis.lean) | Section 2.1 (Eq. (2)), Section 2.5 (Eq. (9)), Section 3 & Section 6 (Lemma 3.3 / Lemma 6.3) | `reparamFactor`, `reparamFactor_mul_transpose`, `covariance_reparamDraw`, `nystromFactor`, `nystromApprox`, `nystromFactor_mul_transpose`, `sub_nystromApprox_posSemidef`, `isCovarianceKernel_gpPosteriorCov`, `hasGaussianLaw_sub_gpPosteriorMean`, `integral_sub_gpPosteriorMean`, `variance_sub_gpPosteriorMean_le`, `variance_sub_gpPosteriorMean_zero`, `variance_sub_gpPosteriorMean_noisy`, `matheronPosterior`, `isGaussianProcess_matheronPosterior`, `covariance_matheronPosterior`, `matheronPosteriorNoisy`, `isGaussianProcess_matheronPosteriorNoisy`, `covariance_matheronPosteriorNoisy`, `tendsto_sSup_gpPosteriorVar_zero` |
| [`GaussianBand.lean`](Papers/arxiv_2310_15788/GaussianBand.lean) | Section 3 & Section 6 (Eqs. (10)–(13)) | `prob_gt_le_half_exp_of_hasGaussianLaw_std`, `prob_abs_gt_le_exp_of_hasGaussianLaw`, `gridScaleFactor`, `measure_compl_grid_abs_sub_le`, `prob_forall_grid_abs_sub_le_ge` |
| [`Convergence.lean`](Papers/arxiv_2310_15788/Convergence.lean) | Section 3 & Section 6 (Assumption 3.2, Theorem 3.4 / Theorem 6.4, Pareto frontier stability) | `linfObjDist`, `prob_eventually_nearest_grid_linf_le_ge`, `prob_eventually_sample_path_grid_linf_le_ge`, `prob_eventually_uniform_linf_le_ge`, `prob_forall_gpPosteriorMean_nearest_grid_le_ge`, `prob_eventually_gpPosteriorMean_nearest_grid_linf_le_ge`, `prob_eventually_gpPosteriorMean_grid_evaluated_linf_le_ge`, `not_paretoDominates_add_two_mul_of_mem_paretoSet`, `hausdorffEDist_image_le_of_linf_le`, `dominatedRegion_paretoFrontier_subset_shift` |
| [`KernelProcesses.lean`](Papers/arxiv_2310_15788/KernelProcesses.lean) | Section 3 (Assumption 3.2) | `sqExpKernel`, `isCovarianceKernel_sqExp`, `posDef_kernelGramMatrix_sqExp`, `cosKernel`, `contDiff_uncurry_cosKernel`, `stdGauss2D`, `cosGP`, `isGaussianProcess_cosGP`, `cosGP_ass_lipschitz`, `smoothStep`, `contDiff_smoothStep`, `localHybridKernel`, `contDiff_uncurry_localHybridKernel`, `gpPosteriorVar_localHybridKernel_eq_one`, `gpPosteriorCov_localHybridKernel_eq_zero` |
| [`Counterexamples.lean`](Papers/arxiv_2310_15788/Counterexamples.lean) | Discrepancy witnesses for Section 2.5 (Eq. (9)), Lemma 3.3 / Lemma 6.3, and Theorem 3.4 / Theorem 6.4 | `reparam_missing_prior_ne_posteriorCov`, `nystrom_asymmetric_order_ne`, `qPOTS_reselects_observed_site_witness`, `cosPosteriorGP`, `lemma33_counterexample_cosGP_posterior`, `dyadicSiteSeq`, `hybridPosteriorGP`, `lemma33_counterexample_pareto_confinement`, `two_sided_gaussian_gt_half_exp_witness`, `an_literal_formula_mismatch`, `thm34_counterexample_eps_zero_finite_grid` |
| [`Examples.lean`](Papers/arxiv_2310_15788/Examples.lean) | Concrete intended-domain non-vacuity benchmarks on $[0, 1] \subset \mathbb{R}^1$ | `unitIntervalSet`, `denseGridSeq`, `exists_unitInterval_sqExp_variance_convergence_witness`, `biObjLaw`, `biObjKernel`, `biObjGP`, `exists_biObjective_gp_convergence_and_pareto_witness` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2310_15788
lake exe axioms --module Papers.arxiv_2310_15788
```
