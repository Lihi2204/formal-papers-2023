# Approximate Filtering via Discrete Dual Processes (`arXiv:2310.00599`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo
Ruggiero, *Approximate filtering via discrete dual processes* (*Stochastic Processes and their
Applications*, `2024-02-01`, DOI `10.1016/j.spa.2023.104268`, `arXiv:2310.00599`), verified in full
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms
and zero `sorry`s.

## Source & Attribution

- **Title**: *Approximate filtering via discrete dual processes*
- **Author(s)**: Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, Matteo Ruggiero
- **Copyright**: Copyright © 2024 Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, Matteo Ruggiero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.00599 (`arXiv:2310.00599v2`); DOI: https://doi.org/10.1016/j.spa.2023.104268; *Stochastic Processes and their Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Formalized content**: Covers all mathematical definitions, structural hypotheses, propositions,
  corollaries, algorithm soundness, generator/semigroup dualities, ergodic limits, Taylor scaling
  estimates, and genuine-carrier model instantiations in Sections 2–5 of
  `23.11.25_proofs.tex`, together with the dual-space empirical
  particle predictive estimator and unbiasedness theorems in Section 6 (lines 987–1014) and the
  pure-death dual comparison discussed in Section 6.
* **Outside scope**: Empirical Julia simulation benchmarks, Monte Carlo runtime comparisons, and
  numerical experiment plots in Section 6 (Figures 1–4 of the preprint) are empirical evaluations
  and are not formalized.
* **Statement discrepancies**: Four statement/display discrepancies in `23.11.25_proofs.tex` are
  documented with compiling genuine-carrier counterexamples and verified repairs in
  [Formalization Notes](#formalization-notes) (`Counterexamples.lean`). Minor display typos
  ($\mathrm{d}x'$ vs $\mathrm{d}x$ in the propagation operator Equation (3) at L249,
  $\hat{w}_{\mathbf{n},\theta}$ vs $\hat{w}_{\mathbf{m},\theta}$ in the update operation Equation
  (8) at L306, and $\vartheta_i$ vs $\vartheta_{i|0:i-1}$ in Algorithm 1 at L477) are normalized
  silently in the formalization.

## Module Map (`Papers/arxiv_2310_00599/`)

| Module | Mathematical Content | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2310_00599/Defs.lean) | Filtering/propagation operators, parameter recursions, Assumptions 1–4, Jansen–Kurt bridge | `updateOp`, `propOp`, `IsReversibleSignalDensity`, `IsConjugateDualityFamily`, `IsIntegrableConjugateDualityFamily`, `IsDiscreteDualProcess`, `IsDualityProductStable`, `jansenKurt_semigroup_duality_of_continuousOn` |
| [GeneralFiltering.lean](Papers/arxiv_2310_00599/GeneralFiltering.lean) | Countable-mixture propagation & Bayes update closure, finite-support closure, dual particle estimator | `dualityMixture`, `propWeights`, `updateRawWeights`, `pushedUpdateWeights`, `prop_prop_and_update`, `propOp_sum_dualityFamilyDensity_eq_sum_biUnion`, `dualParticleMixture_pred_unbiased` |
| [RecursiveFiltering.lean](Papers/arxiv_2310_00599/RecursiveFiltering.lean) | Recursive HMM predictive/filtering densities, exact recursions, Algorithm 1 soundness | `hmmPredDensity`, `hmmFilterDensity`, `forwardPredWeights`, `forwardWeights`, `cor_recursive_filtering`, `hmmFilterDensity_eq_dualityMixture`, `filteringAlg`, `filteringAlg_sound` |
| [CostToGo.lean](Papers/arxiv_2310_00599/CostToGo.lean) | Joint HMM trajectory density, cost-to-go likelihood, backward dual weights, normalizing constant factorization | `hmmTrajectoryDensity`, `costToGo`, `hmmSmoothDensity`, `backwardWeights`, `smoothingWeights`, `costToGo_eq_tsum_backwardWeights`, `integral_costToGo_mul_hmmFilterDensity` |
| [Smoothing.lean](Papers/arxiv_2310_00599/Smoothing.lean) | Trajectory Fubini marginalizations on `Measure.pi` and joint marginal smoothing mixture theorem | `integral_hmmTrajectoryDensity_prefix`, `hmmFilterDensity_eq_trajectoryMarginal`, `hmmSmoothDensity_eq_trajectoryMarginal`, `prop_smoothing` |
| [CIRTransition.lean](Papers/arxiv_2310_00599/CIRTransition.lean) | CIR diffusion generator, Gamma prior, Poisson–Gamma kernel, B&D generator duality, Tavaré transition law, semigroup duality | `cirGenerator`, `cirPriorDensity`, `cirTransitionDensity`, `cir_isReversibleSignalDensity`, `cirDualityFun`, `cirBDTransitionProb`, `prop_cir_duality`, `cir_isDiscreteDualProcess` |
| [CIRFiltering.lean](Papers/arxiv_2310_00599/CIRFiltering.lean) | CIR Poisson–Gamma Bayesian conjugacy, product stability, unconditional CIR filtering, algorithm soundness, smoothing | `cirPoissonEmission`, `cirPoissonSampleEmission`, `cir_isIntegrableConjugateDualityFamily`, `cir_isDualityProductStable`, `cir_propOp_gammaPDFReal`, `cir_hmmFilterDensity_eq_gamma_mixture`, `cir_filteringAlg_sound`, `cir_hmmSmoothDensity_eq_gamma_mixture` |
| [CIRErgodic.lean](Papers/arxiv_2310_00599/CIRErgodic.lean) | CIR embedded jump chain mean reversion, stationary Negative Binomial limit, PR14 pure-death dual and $L^1$ ergodicity | `cirEmbeddedUpProb_lt_downProb_iff`, `tendsto_cirBDTransitionProb_atTop`, `cir_stationary_sampleMean`, `cirPR14ThetaFlow`, `cir_pr14_isDiscreteDualProcess`, `tendsto_l1_propOp_gammaPDFReal_cirPriorDensity` |
| [WFDuality.lean](Papers/arxiv_2310_00599/WFDuality.lean) | Wright–Fisher simplex generator, Dirichlet measure bridge, Moran finite-slice semigroup, WF–Moran generator duality, slice kernels | `wfSimplex`, `wfDirichletDensity`, `withDensity_wfDirichletDensity_eq_dirichletMeasure`, `wfGenerator`, `moranGenerator`, `moranTransitionProb`, `wf_generator_duality`, `wfSliceKernel` |
| [WFTransition.lean](Papers/arxiv_2310_00599/WFTransition.lean) | Kingman coalescent entrance law from $\infty$, Wright–Fisher transition density, Dirichlet reversibility | `kingmanBlockDeathRate`, `kingmanEntranceCDF`, `kingmanEntranceProb`, `wfTransitionDensity`, `wf_isReversibleSignalDensity` |
| [WFSliceMoments.lean](Papers/arxiv_2310_00599/WFSliceMoments.lean) | Multinomial-Dirichlet slice moments, Kingman–Moran generator intertwining, $m \to \infty$ moment convergence | `wfSliceMomentCoeff`, `wfSliceMoment`, `kingmanDeathRate_mul_sub_wfSliceMoment`, `tendsto_wfSliceMoment` |
| [WFSemigroupDuality.lean](Papers/arxiv_2310_00599/WFSemigroupDuality.lean) | WF–Moran semigroup expectation duality, finite-slice Dirichlet propagation, $L^1$ ergodic convergence | `kingmanMomentSum`, `prop_wf_duality`, `wf_isDiscreteDualProcess`, `wf_propOp_dirichletDensity`, `tendsto_l1_wf_propOp_dirichletDensity`, `tendsto_l1_moranMixture_dirichletDensity` |
| [WFMoranRescaling.lean](Papers/arxiv_2310_00599/WFMoranRescaling.lean) | Spatially rescaled Moran generator, quantitative $O(\lvert\mathbf{n}\rvert^{-1})$ $C^3$ Taylor bound, uniform $C^2$ WF limit | `rescaledMoranPoint`, `rescaledMoranGenerator`, `exists_rescaledMoranGenerator_taylor_bound`, `tendsto_rescaledMoranGenerator_sub_wfGenerator`, `rescaledMoranGenerator_unscaled_limit_gap` |
| [WFModel.lean](Papers/arxiv_2310_00599/WFModel.lean) | WF categorical/multinomial conjugacy, product stability, unconditional finite-slice filtering, algorithm soundness, smoothing | `wfCategoricalEmission`, `wfMultinomialEmission`, `wf_categorical_isConjugateDualityFamily`, `wf_isDualityProductStable`, `wf_categorical_transition_hmmFilterDensity_eq`, `wf_multinomial_transition_filteringAlg_sound`, `wf_categorical_hmmSmoothDensity_eq_dirichlet_mixture` |
| [Counterexamples.lean](Papers/arxiv_2310_00599/Counterexamples.lean) | Genuine-carrier counterexamples for the four compiled statement discrepancies | `erratum_L299_propWeights_and_density_mismatch`, `erratum_L605_cirBirthRate_neg`, `erratum_L605_cirDualityFun_unbounded_at_boundary`, `erratum_L863_two_wfGenerator_ne`, `erratum_L911_rescaledMoranGenerator_ne_wfGenerator` |

## Upstream Dependencies

* **Mathlib**: `MeasureTheory`, `ProbabilityTheory.Distributions.{Binomial,Gamma,Poisson.Basic}`,
  `Analysis.Calculus.{Deriv,FDeriv,MeanValue}`, `Analysis.SpecialFunctions.{ExpDeriv,Gamma,Pow}`,
  `Analysis.PSeries`, `Data.Nat.Choose.Multinomial`.
* **TauCeti**: `TauCeti.Probability.Distributions.{Gamma,NegativeBinomial,Dirichlet,Categorical,Multinomial,DirichletMultinomial}`,
  `TauCeti.Analysis.{Calculus.Taylor.Basic,SpecialFunctions.Gamma.Basic}`.
* **PaperLib**: `PaperLib.Probability.Diffusion.Generator`,
  `PaperLib.Probability.InteractingParticleSystem.JumpGenerator`.

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing Guillaume Kon
Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate filtering via discrete
dual processes* (`arXiv:2310.00599`, *Stochastic Processes and their Applications*, `2024-02-01`,
DOI `10.1016/j.spa.2023.104268`) from `23.11.25_proofs.tex`. Each item is repaired in the
formalization and accompanied by a genuine-carrier counterexample theorem in
`Papers/arxiv_2310_00599/Counterexamples.lean` verified under standard Lean axioms.

### Statement Discrepancies

### 1. Weight Index Typo in Equation (7) (L299)

* **Compiled source location**: `23.11.25_proofs.tex`, Proposition 2.1, Equation (7) at lines
  297–301.
* **Statement discrepancy**: The displayed formula writes
  $$w'_{\mathbf{n}}(t) = \sum_{\mathbf{m} \in \mathcal{M}} w_{\mathbf{n}} p_{\mathbf{m}, \mathbf{n}}(t; \theta),$$
  using the fixed target weight $w_{\mathbf{n}}$ rather than the source weight $w_{\mathbf{m}}$.
  The proof at line 341 and the recursive prediction formula in Corollary 3.1 at line 424 both use
  $w_{\mathbf{m}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)$.
* **Counterexample**: `erratum_L299_propWeights_and_density_mismatch` in
  `Papers/arxiv_2310_00599/Counterexamples.lean` exhibits a genuine Cox–Ingersoll–Ross (CIR) HMM
  ($\delta = 2$, $\gamma = 1$, $\sigma = 1$, $\Delta = 1$, $\theta = 2 \ge \gamma/\sigma^2$) with
  normalized weights $w_m = \mathbf{1}_{m = 0}$, where the literal unshifted formula
  `literalL299PropWeights` gives weight `0` at $n = 1$ (whereas `propWeights` is strictly positive)
  and produces a mixture density at $x = 0$ strictly exceeding $\psi_\Delta(\nu)(0)$.
* **Repair**: `propWeights` in `Papers/arxiv_2310_00599/GeneralFiltering.lean` uses the intended
  summand $w_{\mathbf{m}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)$, verified in
  `propOp_dualityMixture` and `prop_prop_and_update`.

### 2. Missing Parameter Condition $\theta \ge \gamma / \sigma^2$ in Proposition 4.1 (CIR Duality, L604–610)

* **Compiled source location**: `23.11.25_proofs.tex`, Section 4, Proposition 4.1 at lines 604–610.
* **Statement discrepancy**: Proposition 4.1 states that the linear birth-and-death process with
  rates $\lambda_m = 2\sigma^2(\delta/2 + m)(\theta - \gamma/\sigma^2)$ and
  $\mu_m = 2\sigma^2 \theta m$ is dual to the CIR diffusion with duality function
  $h(x, m, \theta)$, without stating the lower bound $\theta \ge \gamma / \sigma^2$ (note that the
  prior rate is $\gamma / \sigma^2$, so filtering updates starting from the prior always satisfy
  $\theta \ge \gamma / \sigma^2$). When $\theta < \gamma / \sigma^2$, the birth rates $\lambda_m$
  are negative; moreover, at the boundary $\theta = \gamma / \sigma^2$, $x \mapsto h(x, m, \theta)$
  grows as $x^m$ on $[0, \infty)$ for $m \ge 1$ and is unbounded, so the bounded-observable
  assumption cited via Proposition 1.2 of Jansen and Kurt (2014) does not hold directly there.
* **Counterexamples**:
  * `erratum_L605_cirBirthRate_neg` and `erratum_L605_cirBirthRate_witness` in
    `Papers/arxiv_2310_00599/Counterexamples.lean` prove $\lambda_m < 0$ whenever
    $\theta < \gamma / \sigma^2$, with an explicit witness at
    $(\delta, \gamma, \sigma, \theta, m) = (2, 1, 1, 1/2, 0)$ where $\lambda_0 = -1 < 0$.
  * `erratum_L605_cirDualityFun_unbounded_at_boundary` proves that at $\theta = \gamma / \sigma^2$,
    $x \mapsto h(x, m, \gamma/\sigma^2)$ is unbounded above on $[0, \infty)$ for all $m \ge 1$.
* **Repair**: `prop_cir_duality` and `cir_isDiscreteDualProcess` in
  `Papers/arxiv_2310_00599/CIRTransition.lean` assume $\theta \ge \gamma / \sigma^2$ (`CIRParam`)
  and prove semigroup duality directly from the Tavaré representation and Gamma–Poisson moment
  integrals (covering the boundary $\theta = \gamma / \sigma^2$ as well), while
  `cir_generator_duality` isolates the algebraic generator identity for all $\theta > 0$ and
  `CIRStrictParam` ($\theta > \gamma / \sigma^2$) gives uniformly bounded duality functions.

### 3. Missing Coordinate Factor $x_i$ in the Proof Expansion of $2\mathcal{A}$ (Proposition 5.1, L860–863)

* **Compiled source location**: `23.11.25_proofs.tex`, Section 5, proof of Proposition 5.1 at lines
  860–863.
* **Statement discrepancy**: Expanding
  $\sum_{i=1}^K \bigl(\alpha_i (1 - x_i) - x_i \sum_{j \ne i} \alpha_j\bigr) \partial_{x_i}$,
  line 863 writes $-\sum_{1 \le i \ne j \le K} \alpha_j \partial_{x_i}$ in place of
  $-\sum_{1 \le i \ne j \le K} \alpha_j x_i \partial_{x_i}$ (the factor $x_i$ is present in line 858
  and in the subsequent line 871, so the proposition statement itself is unaffected).
* **Counterexample**: `erratum_L863_two_wfGenerator_ne` in
  `Papers/arxiv_2310_00599/Counterexamples.lean` evaluates both expressions on `wfSimplex 2` at
  $\alpha = (1, 1)$, $x = (1/2, 1/2)$, and $f(z) = z_0$, proving `2 * wfGenerator α f x = 0`
  whereas `literalL863TwoWFGenerator α f x = -1/2`.
* **Repair**: `wf_generator_duality` in `Papers/arxiv_2310_00599/WFDuality.lean` uses the exact
  Wright–Fisher generator `wfGenerator` (`ProbabilityTheory.multivariateDiffusionGenerator`) and
  proves $2\mathcal{A} h(\cdot, \mathbf{n})(x) = 2\mathcal{B} h(x, \cdot)(\mathbf{n})$ cleanly.

### 4. Missing $1/2$ Prefactor in the Rescaled Moran Generator Limit (L911–914)

* **Compiled source location**: `23.11.25_proofs.tex`, Section 5, lines 910–914.
* **Statement discrepancy**: Defining the spatially rescaled Moran generator by
  $$\mathcal{C}_{|\mathbf{n}|} f(\mathbf{x}) = \sum_{1 \le i \ne j \le K} \frac{n_i}{|\mathbf{n}|} \frac{\alpha_j + n_j}{|\mathbf{n}|} \left[ f\!\left(\mathbf{x} - \frac{\mathbf{e}_i}{|\mathbf{n}|} + \frac{\mathbf{e}_j}{|\mathbf{n}|}\right) - f(\mathbf{x}) \right]$$
  without the $1/2$ prefactor of the Moran generator display (line 835), line 914 writes
  $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f = \mathcal{A} f + O(|\mathbf{n}|^{-1})$ with
  $\mathcal{A}$ as in the Wright–Fisher generator display (line 812, which carries the $1/2$
  prefactor). Because
  $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f(x_{\mathbf{n}}) = 2 \mathcal{B}(m \mapsto f(x_m))(\mathbf{n})$,
  the true limit of $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f$ is $2 \mathcal{A} f$, whereas
  $\frac{1}{2} |\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f = \mathcal{A} f + O(|\mathbf{n}|^{-1})$.
* **Counterexample**: `erratum_L911_rescaledMoranGenerator_ne_wfGenerator` in
  `Papers/arxiv_2310_00599/Counterexamples.lean` takes $\alpha = (3, 1)$, $f(z) = z_0$, and the
  diagonal sequence $n_k = (k + 1, k + 1)$ on `wfSimplex 2`, proving
  $|\mathbf{n}_k|^2 \mathcal{C}_{|\mathbf{n}_k|} f(x_{n_k}) = 1$ and
  $\mathcal{A} f(x_{n_k}) = 1/2$ for every $k \in \mathbb{N}$ (hence difference $1/2 \not\to 0$).
* **Repair**: `Papers/arxiv_2310_00599/WFMoranRescaling.lean` proves both the quantitative
  $O(|\mathbf{n}|^{-1})$ Taylor bound (`exists_rescaledMoranGenerator_taylor_bound`) and uniform
  $C^2$ convergence (`tendsto_rescaledMoranGenerator_sub_wfGenerator`) with the corrected $1/2$
  prefactor $\frac{1}{2}|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f \to \mathcal{A} f$, alongside
  `rescaledMoranGenerator_unscaled_limit_gap` proving
  $|\mathbf{n}|^2 \mathcal{C}_{|\mathbf{n}|} f \to 2 \mathcal{A} f$.
