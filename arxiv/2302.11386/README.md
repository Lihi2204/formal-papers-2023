# Entropy Minimization for Optimization of Expensive, Unimodal Functions (`arXiv:2302.11386v1`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the Sampled Belief Entropy Search (SBES) framework by Xiaohe Luo and Warren B. Powell (`arXiv:2302.11386v1`).

## Formalization Notes

The notes below record three statement discrepancies encountered while formalizing `main.tex` (`arXiv:2302.11386v1`, Xiaohe Luo and Warren B. Powell, *Entropy Minimization for Optimization of Expensive, Unimodal Functions*), together with compiling counterexamples on genuine Gaussian unimodal families and amended theorem statements.

### 1. Section 2.2.2 (line 216): Reversed Inequalities in Truth-Table Justification

- **Source location**: `main.tex`, Section 2.2.2 (Probability of Correct Region Assignment, line 216).
- **Source statement**: In the remark justifying the second truth table, the text writes that the event `\{x^* \leq x_l\}` implies `\{f(x_l) \leq f(x_r)\}` and that `\{x_r \leq x^*\}` implies `\{f(x_r) \leq f(x_l)\}` (and also typesets `x_r \leq x^* \leq x_r` in the middle-region conditioning event).
- **Note**: For a strictly unimodal function `f` on `X` (`IsStrictUnimodalOn f X x^*`) with `x_l < x_r` and `x_l, x_r \in X`, both implications are reversed (which matches the entries of the second truth table itself): `x^* \leq x_l < x_r` implies `f(x_r) < f(x_l)`, and `x_l < x_r \leq x^*` implies `f(x_l) < f(x_r)`.
- **Compiling counterexamples** (`Papers/arxiv_2302_11386/UnimodalGaussianBelief.lean`):
  - `exists_strictUnimodal_le_left_not_f_left_le_right`: exhibits `f(x) = 1 - (x - 1/4)^2` on `X = [0, 1]` with `x^* = 1/4`, `x_l = 1/2`, `x_r = 3/4`, satisfying `x^* \leq x_l` and `\neg (f(x_l) \leq f(x_r))`.
  - `exists_strictUnimodal_ge_right_not_f_right_le_left`: exhibits `f(x) = 1 - (x - 3/4)^2` on `X = [0, 1]` with `x^* = 3/4`, `x_l = 1/4`, `x_r = 1/2`, satisfying `x_r \leq x^*` and `\neg (f(x_r) \leq f(x_l))`.
- **Amended statements** (`Papers/arxiv_2302_11386/UnimodalGaussianBelief.lean`): `IsStrictUnimodalOn.lt_of_le_left`, `IsStrictUnimodalOn.lt_of_le_right`, `measureReal_gt_eq_regionCorrectProb_of_le_left`, and `measureReal_le_eq_regionCorrectProb_of_ge_right`.

### 2. Section 4, Definition 4.2 (lines 460–464): Inequality Between the Two Displayed Formulas for Perfect Mutual Information

- **Source location**: `main.tex`, Section 4, Definition 4.2 (lines 460–464).
- **Source statement**: Definition 4.2 displays two expressions equated to `I^*(X^*; \hat{y}^{n+1} \mid S^n)`:
  1. `H(p(X^* \mid S^n)) - \mathbb{E}_{\hat{y}^{n+1} \mid S^n \sim p(\hat{y}^{n+1} \mid \theta^*)}[H(p(X^* \mid S^n, \hat{y}^{n+1}))]` (`perfectMIPost`, line 462), and
  2. `H(p(\hat{y}^{n+1} \mid S^n)) - \mathbb{E}_{X^* \mid S^n, \theta^*}[H(p(\hat{y}^{n+1} \mid S^n, X^*))]` (`perfectMICond`, line 463).
- **Note**: Both expressions vanish when `p^n_\theta = p^*_\theta` (`perfectMIPost_pure_self` and `perfectMICond_pure_self` in `Papers/arxiv_2302_11386/InformationMeasures.lean`), but they are distinct in general because the first expression averages the posterior entropy computed under the belief `p^n_\theta` against observations drawn from `\theta^*`, whereas the second expression subtracts the conditional observation entropy at `\theta^*` from the marginal observation entropy under `p^n_\theta`.
- **Compiling counterexample** (`Papers/arxiv_2302_11386/Counterexamples.lean`):
  - `exists_perfectMIPost_ne_perfectMICond`: exhibits a 3-curve strictly unimodal quadratic family `f_k(x) = 1 - (x - (k + 1)/4)^2` (`k \in \{0, 1, 2\}`) on `[0, 1]` with quantizer partition, uniform belief `PMF.uniformFintype (Fin 3)`, true parameter `k^* = 1`, Gaussian noise `\sigma = 1`, and query pair `(1/4, 3/4)`, for which `perfectMICond = 0 < perfectMIPost`.
- **Resolution**: Because the proof of Theorem 4.2 (Eqs. (4.6)–(4.9), `main.tex` lines 509–518) expands the second displayed formula explicitly, `perfectMICond` is used throughout `Papers/arxiv_2302_11386/TheoryBounds.lean`.

### 3. Section 4, Corollary 4.2.1 (lines 532–539): Failure of Zero-Clamping on `I^*(X^*; \hat{y}_{SBES}^{n+1} \mid S^n)`

- **Source location**: `main.tex`, Section 4, Corollary 4.2.1 (lines 532–539).
- **Source statement**: Corollary 4.2.1 states
  $$\max\left\{ I^*(X^*; \hat{y}_{\pi^*}^{n+1} \mid S^n) - 4\sqrt{2 D_{KL}(p^*_\theta \parallel p^n_\theta)},\ 0 \right\} \leq I^*(X^*; \hat{y}_{SBES}^{n+1} \mid S^n),$$
  invoking nonnegativity of mutual information to justify clamping the left-hand side at `0`.
- **Note**: Because `perfectMICond` (`I^*`) subtracts the conditional entropy under `\theta^*` from the marginal entropy under the belief `p^n_\theta`, it is a difference of entropies rather than a mutual information under a single joint law and can be strictly negative even when the SBES action achieves strictly positive predictive mutual information `\hat{I} > 0` and all standing assumptions hold.
- **Compiling counterexample** (`Papers/arxiv_2302_11386/Counterexamples.lean`):
  - `exists_perfectMICond_sbes_neg`: exhibits the 3-curve strictly unimodal quadratic family `f_k(x) = 1 - (x - (k + 1)/4)^2` (`k \in \{0, 1, 2\}`) on `[0, 1]` with quantizer partition, Bayesian-updated belief `pTheta` (from `uniformBelief (Fin 3)` after observing `y = 2` at `z = 0` with `\sigma = 1`), true index `k^* = 1`, and action set `S = \{(1/4, 3/4), (1/2, 1/2)\} \subseteq [0, 1]^2`. Here `a_{SBES} = (1/4, 3/4)` maximizes `predictiveMI` with `0 < predictiveMI`, yet `perfectMICond` at `a_{SBES}` is strictly negative while the clamped lower bound equals `0`.
- **Amended statements** (`Papers/arxiv_2302_11386/TheoryBounds.lean`):
  - `perfectMICond_sub_pinsker_le_sbes`: proves the unclamped lower bound `I^*(a_{Opt}) - 4\sqrt{2 D_{KL}(\delta_{k^*} \parallel p_\theta)} \leq I^*(a_{SBES})`.
  - `max_zero_perfectMICond_sub_le_predictiveMI_sbes`: proves the clamped lower bound `\max\{ I^*(a_{Opt}) - 2\sqrt{2 D_{KL}(\delta_{k^*} \parallel p_\theta)}, 0 \} \leq \hat{I}(a_{SBES})` for the nonnegative predictive mutual information `\hat{I}`.

## Source & Attribution

- **Title**: *Entropy Minimization for Optimization of Expensive, Unimodal Functions*
- **Author(s)**: Xiaohe Luo, Warren B. Powell
- **Copyright**: Copyright © 2023 Xiaohe Luo, Warren B. Powell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.11386 (`arXiv:2302.11386v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, modeling equations, algorithmic update rules, and theoretical results in Sections 2–4 of `main.tex` (`arXiv:2302.11386v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem Formulation & Unimodal Gaussian Model (Section 2.1–2.2.2)**: Strict and weak unimodality on `X ⊆ ℝ`, unimodal region-elimination lemmas, additive Gaussian noise `N(f(x), σ²)`, unbiasedness and homoscedasticity, the expected final-reward bound (Eq. (2.1)), probability of correct region assignment `g(x, y)` (Eq. (2.5)), middle-region probability `\bar{g}(x, y)` (Eq. (2.6)), both observation-vs-truth tables, and Bayesian weight updates for the sampled belief family (Eqs. (2.3)–(2.4)).
- **Posterior Belief Update via Bayes' Rule (Section 2.2.3 & Section 3.2 item 1)**: Normalizing constants `U_1` (Eq. (3.2)) and `U_0` (Eq. (3.4)), CDF integral identities on `(-∞, x_L]`, `(x_L, x_R)`, and `[x_R, ∞)`, explicit derivation of the piecewise posterior densities `P^{n+1}(x)` (Eqs. (3.1), (3.3)) from Bayes' theorem (Eq. (2.10)), unit-integral normalization, and posterior probability measure instances.
- **Analytical One-Step Surrogate Objective (Section 3.3.1 & Section 4)**: Base-2 differential entropy `H(p)` and Kullback–Leibler divergence `D_{KL}(p ‖ U_X)`, telescoping multi-step relative entropy increments (Eq. (3.7)), equivalence of relative-entropy maximization and differential-entropy minimization (Eq. (3.8)), closed-form analytical derivation of `\nu^n(h, z)` (Eq. (3.9)), nonpositivity (`\nu^n(h, z) ≤ 0`), and strict negativity (`\nu^n(h, z) < 0`) for informative queries.
- **Sequential Decision Process & Algorithm 1 (Section 3.1–3.3.2)**: State tuple `S^n`, single-step transition `sbesStep`, multi-step rollout `sbesTrajectory`, existence of surrogate minimizers `(h^n, z^n)` on finite candidate sets (Eq. (3.10)) and terminal maximizers `\bar{x}^N` on finite grids and compact intervals, plus concrete intended-domain witnesses on `[0, 1]`.
- **Information-Theoretic Error Bounds (Section 4)**: Quantizer partitions and the continuous-to-discrete expectation bridge (Eqs. (4.6)–(4.8)), predictive mutual information `\hat{I}` (Definition 4.1) and perfect mutual information `I^*` (Definition 4.2), SBES predictive mutual information optimality (Lemma 4.1), single-step `L¹` and Pinsker error bounds against the oracle policy (Theorem 4.2), and repaired one-step mutual information lower bounds (Corollary 4.2.1).
- **Numerical Experiments Boundary (Section 5)**: The noise ratio `\gamma = σ / |f_{\max} - f_{\min}|` (Eq. (5.1)) is formalized; the empirical benchmark tables and figures in Section 5 are numerical simulations outside the theorem scope.

Three minor statement discrepancies in `arXiv:2302.11386v1` (Section 2.2.2 prose inequalities, Definition 4.2 displayed-equation mismatch, and Corollary 4.2.1 zero-clamping of `I^*`) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2302_11386.lean`](Papers/arxiv_2302_11386/): Umbrella module re-exporting all submodules below.
- [`Papers/arxiv_2302_11386/Defs.lean`](Papers/arxiv_2302_11386/Defs.lean): `IsStrictUnimodalOn`, `noiseRatio`, `regionCorrectProb`, `middleRegionProb`, `regionLikelihoodOne`, `regionLikelihoodZero`, `sampledBeliefApprox`, `uniformBelief`, `bayesUpdateDenom`, `bayesUpdateWeights`, `curveCorrectProb`, `updatedCorrectProb`, `condThetaProb`, `updatedMiddleProb`, `sbesNormOne`, `sbesNormZero`, `sbesPosteriorDensityOne`, `sbesPosteriorDensityZero`, `sbesPosteriorMeasureOne`, `sbesPosteriorMeasureZero`, `diffEntropyBase2`, `klDivDensityBase2`, `sbesSurrogateObj`, and `SBESState`.
- [`Papers/arxiv_2302_11386/UnimodalGaussianBelief.lean`](Papers/arxiv_2302_11386/UnimodalGaussianBelief.lean): Unimodal elimination, Gaussian noise model properties, expected final-reward bound, region assignment truth tables, sampled-belief Bayesian weight bounds, and Section 2.2.2 counterexamples.
- [`Papers/arxiv_2302_11386/PosteriorUpdate.lean`](Papers/arxiv_2302_11386/PosteriorUpdate.lean): Normalizing constants `U_1` and `U_0`, CDF set integrals, Bayes' rule derivation of `sbesPosteriorDensityOne` and `sbesPosteriorDensityZero`, and posterior probability measure instances.
- [`Papers/arxiv_2302_11386/SurrogateObjective.lean`](Papers/arxiv_2302_11386/SurrogateObjective.lean): Base-2 differential and relative entropy identities, telescoping multi-step relative entropy sums, analytical derivation of `sbesSurrogateObj`, and nonpositivity / strict negativity theorems.
- [`Papers/arxiv_2302_11386/SequentialAlgorithm.lean`](Papers/arxiv_2302_11386/SequentialAlgorithm.lean): Sequential state transition `sbesStep`, existence of surrogate minimizers and terminal maximizers, multi-step rollout `sbesTrajectory`, and `[0, 1]` witnesses.
- [`Papers/arxiv_2302_11386/InformationMeasures.lean`](Papers/arxiv_2302_11386/InformationMeasures.lean): Quantizer partitions, joint parameter-observation laws, `gaussianComparisonKernel`, base-2 discrete entropies and KL divergence, `predictiveMI`, `perfectMICond`, and `perfectMIPost`.
- [`Papers/arxiv_2302_11386/TheoryBounds.lean`](Papers/arxiv_2302_11386/TheoryBounds.lean): Lemma 4.1 (`predictiveMI_le_sbes`), Theorem 4.2 (`abs_perfectMICond_sub_le_four_mul_prob_ne`, `abs_perfectMICond_sub_le_pinsker`, `abs_perfectMICond_sub_le_pinsker_bits`), amended Corollary 4.2.1 (`perfectMICond_sub_pinsker_le_sbes`, `max_zero_perfectMICond_sub_le_predictiveMI_sbes`), and joint `[0, 1]` witness.
- [`Papers/arxiv_2302_11386/Counterexamples.lean`](Papers/arxiv_2302_11386/Counterexamples.lean): Compiling counterexamples on 3-curve strictly unimodal Gaussian quadratic families for Definition 4.2 and Corollary 4.2.1.
