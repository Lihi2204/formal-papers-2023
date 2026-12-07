# Nonparametric Mixed-Effects MLE for Discrete-Time Abstract Parabolic Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of all mathematical definitions, propositions,
theorems, and analytical applications in *A Nonparametric, Mixed Effect, Maximum Likelihood
Estimator for the Distribution of Random Parameters in Discrete-Time Abstract Parabolic Systems
with Application to the Transdermal Transport of Alcohol* (`arXiv:2304.12327v1`, 2023) by Lernik
Asserian, Susan E. Luczak, and I. G. Rosen.

All proofs—including the Lévy–Prokhorov weak-convergence framework, Carathéodory measurable
argmax selection, Kiefer–Wolfowitz strong consistency of the nonparametric MLE, Dunford–Hankel
analytic semigroups for abstract parabolic Gelfand triples, Galerkin convergence, verification of
assumptions **A1–A3**, and the 1D transdermal alcohol diffusion PDE with linear spline
approximations—are verified under standard Lean axioms with zero megatheorem axioms.

## Source & Attribution

- **Title**: *A Nonparametric, Mixed Effect, Maximum Likelihood Estimator for the Distribution of Random Parameters in Discrete-Time Abstract Parabolic Systems with Application to the Transdermal Transport of Alcohol*
- **Author(s)**: Lernik Asserian, Susan E. Luczak, I. G. Rosen
- **Copyright**: Copyright © 2023 Lernik Asserian, Susan E. Luczak, I. G. Rosen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12327 (`arXiv:2304.12327v1`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2304_12327` across the modules under
`Papers/arxiv_2304_12327/`:

- **`ProhorovFramework.lean`** (Section 2): Lévy–Prokhorov metric $\rho$ on $\mathcal{P}(Q)$,
  metrization of weak convergence (`tendsto_prohorovDist_iff_tendsto`), multivariate CDF
  characterization (`tendsto_prohorovDist_iff_tendsto_paramCdf`), Dirac embedding
  ($\rho(\delta_{q_1}, \delta_{q_2}) = \min(d(q_1, q_2), 1)$), separability, Cauchy sequences,
  completeness, compactness, simplex and rational Dirac mixtures, and Carathéodory measurable
  argmax selection (`exists_measurable_argmax_probabilityMeasure`).
- **`Errata.lean`** (Sections 2, 4, 5): Concrete counterexamples on genuine carriers and sharp
  repaired statements for four discrepancies identified in `main.tex`
  (detailed in `## Formalization Notes` below).
- **`MixedEffectsModel.lean`** (Sections 3, 4, 5): Discrete-time mixed-effects trajectories,
  observation densities $f_i$, subject and joint likelihoods $\mathcal{L}_i$,
  $\mathcal{L}_{\mathbf{n}, m}$, approximating likelihoods $\mathcal{L}_{\mathbf{n}, m}^N$, the
  `logsumexp` identity (`log_approxJointLikelihood_eq_logsumexp`, Eq. (15)), Section 4
  Theorem 1 (`exists_measurable_mle`), Section 5 assumptions **A1–A3**
  (`ApproxLikelihoodAssumptions`), Section 5 Theorem 3 (`exists_approx_mle`,
  `exists_subseq_tendsto_mle`), and a joint non-vacuity witness on
  `ParamBox`.
- **`EstimationConsistency.lean`** (Section 4): Direct proof of Section 4 Theorem 2
  (`kiefer_wolfowitz_mle_consistency`, `kiefer_wolfowitz_measurable_mle_consistency`) establishing
  strong consistency ($\rho(P_{\mathbf{n}, m}, P_0) \to 0$ almost surely) and convergence in
  probability of the nonparametric MLE for general nonnegative continuous-in-parameter kernels
  ($f \ge 0$) under i.i.d. subject observations, multivariate CDF identifiability, and the
  Kiefer–Wolfowitz local integrability condition, together with a non-degenerate joint-hypothesis
  witness (`witness_kiefer_wolfowitz_consistency`).
- **`ParabolicForm.lean`** (Section 6): Gelfand triple $V \hookrightarrow H \hookrightarrow V^*$,
  bounded/coercive/Lipschitz sesquilinear form family **B1–B3** (`ParabolicFormFamily`), uniform
  subspace Lax–Milgram resolvents, and sectorial part operators.
- **`ParabolicSemigroup.lean`** (Section 6): Dunford–Hankel analytic semigroups on closed
  subspaces and $V$, smoothing bounds, and uniform parameter Lipschitz estimates.
- **`DiscreteParabolic.lean`** (Section 6): Sampled-time operators
  $(\hat{\mathbf{A}}(\mathbf{q}), \hat{\mathbf{B}}(\mathbf{q}), \hat{\mathbf{C}}(\mathbf{q}))$
  and discrete-time parabolic trajectories $x_k(\mathbf{q})$, $y_k(\mathbf{q})$.
- **`ParabolicGalerkin.lean`** (Section 6): Approximation subspaces **C1** (`ApproxSubspaces`),
  $H$-orthogonal and antidual projections $\pi^N$, and finite-dimensional Galerkin discrete
  systems $x_k^N(\mathbf{q})$, $y_k^N(\mathbf{q})$.
- **`GalerkinConvergence.lean`** (Section 6): Céa estimates, uniform zero-resolvent convergence,
  and pointwise convergence $\hat{\mathbf{A}}^N(\mathbf{q}) \pi^N v \to \hat{\mathbf{A}}(\mathbf{q}) v$.
- **`ParabolicConvergence.lean`** (Section 6): Equicontinuity and uniform convergence
  $x_k^N(\mathbf{q}) \to x_k(\mathbf{q})$ in $V$ and $y_k^N(\mathbf{q}) \to y_k(\mathbf{q})$ in
  $\mathbb{R}$ over compact $Q$ and finite horizons $k \in \{1, \dots, K\}$
  (`tendstoUniformly_galerkinState`, `tendstoUniformly_galerkinOutput`,
  `tendstoUniformly_galerkinState_and_output_finset`), verification of **A1–A3**
  (`parabolic_approxLikelihoodAssumptions`), and instantiations of Theorems 1 and 3
  (`parabolic_exists_measurable_mle`, `parabolic_exists_approx_mle_and_convergence`).
- **`TransdermalSystem.lean`** (Section 7): Weak formulation of the 1D transdermal alcohol
  diffusion PDE on $H = L^2(0, 1; \mathbb{C})$ and $V = H^1(0, 1; \mathbb{C})$, verification of
  **B1–B3** (`transdermalFormFamily`, `transdermalParamBoxFamily`) on compact subsets
  $Q \subseteq (0, \infty) \times (0, \infty)$ under any $L^p$ metric ($1 \le p \le \infty$),
  joint non-vacuity on `ParamBoxLp` (`transdermal_joint_nonvacuity`), and Section 7
  discrepancy/sample statistics.
- **`TransdermalSplines.lean`** (Section 7): Uniform-mesh linear spline subspaces
  $V^N \le H^1(0, 1; \mathbb{C})$ and verification of approximation property **C1**
  (`exists_tendsto_transdermalSpline`).
- **`TransdermalApplication.lean`** (Section 7): Packaging of `transdermalApproxSubspaces` and
  end-to-end verification of uniform spline-Galerkin convergence
  (`transdermal_galerkin_convergence`), **A1–A3** (`transdermal_approxLikelihoodAssumptions`),
  Theorems 1 and 3 (`transdermal_exists_measurable_mle`,
  `transdermal_exists_approx_mle_and_convergence`), and an unconditional witness on `ParamBoxLp`
  (`transdermal_paramBox_end_to_end_witness`).

## Formalization Notes

Four minor mathematical discrepancies in `main.tex`
(`arXiv:2304.12327v1`) were identified during formalization. Each is documented with an explicit
counterexample on canonical carriers and a sharp repair in `Papers/arxiv_2304_12327/Errata.lean`,
and all downstream results are proved under the repaired formulations:

1. **Section 2 (`main.tex`, lines 238–248, Prohorov metric neighborhood)**: The set
   $B_\epsilon(P) = \{ \tilde{P} \mid |\int_Q f \, d\tilde{P} - \int_Q f \, dP| < \epsilon \text{ for all } f \in C_b(Q) \}$
   quantifies over all bounded continuous functions without a uniform norm bound and is equated
   with $\rho(P, \tilde{P}) < \epsilon$ (line 245). Scaling $f$ by arbitrarily large constants
   forces $B_\epsilon(P) = \{P\}$, collapsing every neighborhood to a singleton.
   - *Counterexample*: `Papers.arxiv_2304_12327.unboundedCbNeighborhood_eq_singleton` and
     `Papers.arxiv_2304_12327.counterexample_prohorov_cb_neighborhood`.
   - *Repair*: Standard metrization of weak convergence via the Lévy–Prokhorov metric
     `Papers.arxiv_2304_12327.tendsto_levyProkhorovDist_iff_tendsto_integral_bcf` and
     `Papers.arxiv_2304_12327.tendsto_prohorovDist_iff_tendsto`.

2. **Section 4, Theorem 2 (`main.tex`, lines 367–378, non-i.i.d. subject inputs)**: Theorem 2
   states product-CDF identifiability across subjects $i = 1, \dots, m$ (lines 370–372) and
   concludes $\rho(P_{\mathbf{n}, m}, P_0) \to 0$ a.s. as $m \to \infty$ by invoking Kiefer and
   Wolfowitz (1956), which requires i.i.d. observations. Without homogeneity across subjects
   (e.g., identical subject design $(n_i, \phi_{0,i}, u_i)$), setting $u_{0,i} = 0$ for all
   $i \ge 1$ while keeping subject $i = 0$ informative satisfies the literal hypotheses of
   Theorem 2 for every $m \ge 1$, yet every global maximizer concentrates at a single Dirac atom
   at Lévy–Prokhorov distance $1/2$ from $P_0$ almost surely.
   - *Counterexample*: `Papers.arxiv_2304_12327.counterexample_theorem2_non_iid_inconsistency`
     and `Papers.arxiv_2304_12327.counterexample_theorem2_ae_all_maximizers`.
   - *Repair*: Strong consistency and convergence in probability under i.i.d. subject
     observations in `Papers.arxiv_2304_12327.kiefer_wolfowitz_mle_consistency` and
     `Papers.arxiv_2304_12327.kiefer_wolfowitz_measurable_mle_consistency`.

3. **Section 2 (`main.tex`, line 272) and Section 5 (`main.tex`, lines 399–403 and 434,
   optimization domain for $\hat{P}_{\mathbf{n}, m, M}^N$)**: Restricting the weights in
   $\mathcal{P}_M(Q)$ to rational values $p_j \in [0, 1] \cap \mathbb{Q}$ (line 272) makes
   $\mathcal{P}_M(Q)$ non-compact, so a continuous likelihood need not attain its maximum on
   $\mathcal{P}_M(Q)$ (for a concrete two-node likelihood on `ParamBox`, the unique maximizer
   over the closed real simplex is $p^* = (9 - \sqrt{39})/6 \notin \mathbb{Q}$). Likewise,
   writing $p_j \in \mathbb{R}^+ = (0, \infty)$ in $\widetilde{\mathbb{R}^M}$ (line 434) excludes
   boundary maximizers such as $(1, 0)$.
   - *Counterexamples*: `Papers.arxiv_2304_12327.counterexample_rational_PM_no_maximizer` and
     `Papers.arxiv_2304_12327.counterexample_open_simplex_boundary_maximizer`.
   - *Repair*: Optimization over the compact closed real simplex `realSimplex M` /
     `diracMixtureSet nodes` (`Papers.arxiv_2304_12327.exists_approx_mle`), retaining dense
     rational mixtures `prefixRationalDiracMixtures` for the approximation argument in
     `Papers.arxiv_2304_12327.exists_subseq_tendsto_mle`.

4. **Section 5, Proof of Theorem 3 (`main.tex`, Eq. (14), line 414 and line 420)**:
   The proof writes $\mathcal{L}_{\mathbf{n}, m}^N(\hat{P}_{\mathbf{n}, m, M}^N; \hat{\mathbf{y}}) \le \mathcal{L}_{\mathbf{n}, m}^N(P_M; \hat{\mathbf{y}})$
   and passes to the limit $\mathcal{L}_{\mathbf{n}, m}(\hat{P}_{\mathbf{n}, m}; \hat{\mathbf{y}}) \le \mathcal{L}_{\mathbf{n}, m}(P; \hat{\mathbf{y}})$
   for a *maximizer*, reversing the required $\ge$ inequalities (a carryover from the
   least-squares minimization setting in Banks and Thompson (2012)).
   - *Counterexample*: `Papers.arxiv_2304_12327.counterexample_theorem3_reversed_inequality`.
   - *Repair*: `Papers.arxiv_2304_12327.maximizer_satisfies_ge_not_le` and
     `Papers.arxiv_2304_12327.asymptotic_maximizer_ge_of_tendsto`, used in
     `Papers.arxiv_2304_12327.exists_subseq_tendsto_mle`.

Subsections 7.1–7.2 (`main.tex`, lines 566–765) consist of MATLAB (`FMINCON`) numerical
simulations and empirical human-subject biosensor tables/plots (SCRAM CAM and WrisTAS7); their
statistical discrepancy and sample covariance formulas are formalized in
`TransdermalSystem.lean`, while the empirical datasets and plots carry no additional theorems.
