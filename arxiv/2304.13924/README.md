# Solving Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect

Lean 4 formalization of Wenxuan Liu and Zhihai Zhang, *Solving Data-Driven Newsvendor Pricing
Problems with Decision-Dependent Effect* (`arXiv:2304.13924v3`, `math.OC`, 2023).

## Source & Attribution

- **Title**: *Solving Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect*
- **Author(s)**: Wenxuan Liu, Zhihai Zhang
- **Copyright**: Copyright © 2023 Wenxuan Liu, Zhihai Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.13924 (`arXiv:2304.13924v3`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Formalized version**: `arXiv:2304.13924v3` (the latest version available on arXiv). Every
  theorem in `Papers.arxiv_2304_13924` is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s.
- **Theoretical coverage**: Every compiled definition, assumption, lemma, proposition, theorem, and
  corollary in Sections 2–3 and Appendices A–C of `arXiv:2304.13924v3` is formalized inside
  `namespace Papers.arxiv_2304_13924`. Sections 4–5 and Appendix D contain numerical experiments
  and empirical plots and are outside the scope of the theorem formalization. Note that v3 states
  the newsvendor objectives in cost-minimization form $l(p, q, D)$ and $l_a(p, q, D)$; the Lean
  model definitions in [`NewsvendorModel.lean`](Papers/arxiv_2304_13924/NewsvendorModel.lean) define the equivalent
  negated profit functions $\pi(p, q, D) = -l(p, q, D)$ (`newsvendorProfit`) and
  $\pi_a(p, q, D) = -l_a(p, q, D)$ (`priceAdjProfit`), and all convergence theorems cover both
  minimization and maximization forms.
- **Repaired statements**: Six statements or proof steps in `arXiv:2304.13924v3` require sharpened
  hypotheses, constants, or bounds to hold mathematically (detailed below under
  `## Formalization Notes` with compiling Lean 4 counterexamples in
  [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean) and sharp repaired theorems across the
  convergence modules). The commented-out draft corollary in `analysis.tex`
  (`coro::nonsmooth-pricing-convergence`) does not appear in the compiled paper and is excluded.

## Section-to-Module Mapping

| Source Section / Statement (`arXiv:2304.13924v3`) | Lean Module | Key Declarations (`Papers.arxiv_2304_13924`) |
|---|---|---|
| §2.1 Model, cost $l$ (negated profit $\pi$), kNN weight, NMIP (`eq::NMIP-model`); §2.2 Approximate gradient (`def::appr-grad`), AGD (Algorithm 1); App. A weights (KR, CART, RF); §3.3 price-adjustment cost $l_a$ (negated profit $\pi_a$) | [`NewsvendorModel.lean`](Papers/arxiv_2304_13924/NewsvendorModel.lean) | `newsvendorProfit`, `priceAdjProfit`, `profitSubgradSet`, `profitSubgradSelector`, `mem_concaveSuperdiff_newsvendorProfit_q_iff`, `knnWeight`, `knnWeight_eq_probabilityTheory_knnWeight_of_no_ties`, `gaussianKernel`, `cartWeight`, `rfWeight`, `nmipFeasible_canonical`, `nmip_equiv_knnApproxObj`, `approxGrad`, `agdDescentStep`, `agdAscentStep`, `agdAscentStepNonneg` |
| §3.1 Standing assumptions (`assum::switch-int`, `assum::eps-sensitive`), App. C Lemmas 8.1–8.2 (`lem::Kanto-Rubin`, `lem::eps-distribution-distance`) | [`WassersteinSensitivity.lean`](Papers/arxiv_2304_13924/WassersteinSensitivity.lean) | `IsEpsSensitive`, `kantorovich_rubinstein_abs_le`, `abs_integral_sub_integral_le_of_lipschitz`, `norm_integral_sub_integral_le_of_lipschitz`, `hasFDerivAt_integral_of_dominated_grad`, `hasFDerivAt_integral_mul_pdf` |
| §2.2 Propositions 2.1–2.2 (`prop::grad-converge`, `prop::fail-converge-grad`; App. C) | [`ApproxGradConvergence.lean`](Papers/arxiv_2304_13924/ApproxGradConvergence.lean) | `expected_grad_ne_grad_expected_of_leibniz`, `newsvendor_expected_grad_ne_grad_expected`, `polyBandwidth_props`, `nadarayaWatson_uniform_ae_tendsto`, `nadarayaWatson_sSup_ae_tendsto`, `newsvendorPriceComp_uniform_ae_tendsto`, `newsvendorCondCDF_uniform_ae_tendsto`, `newsvendorQtyComp_uniform_ae_tendsto`, `newsvendor_approxGrad_sSup_ae_tendsto`, `newsvendor_approxGrad_gaussian_poly_sSup_ae_tendsto` |
| §3.2 Theorem 3.1 (`theo::nece-cond`), Propositions 3.1–3.2 (`prop::converge-stationary`, `prop::converge-stationary-armijo`; App. B.2 Algorithm 2 & App. C) | [`NonconvexConvergence.lean`](Papers/arxiv_2304_13924/NonconvexConvergence.lean) | `necessary_condition_optimality_max`, `necessary_condition_optimality_min`, `IsArmijoBacktrackingStep`, `exists_armijoBacktrackingStep`, `converge_stationary_armijo`, `converge_stationary_armijo_of_lipschitzGrad`, `hasLipschitzGrad_expected_objective`, `diminishing_step_liminf_le`, `diminishing_step_liminf_le_pdf_bound`, `diminishing_step_stationary_of_tendsto`, `diminishing_step_stationary_of_zero_perturbation` |
| §3.3 Theorem 3.2 (`theo::convergence-convex`), Corollary 3.1 (`coro::price-only-converge`) | [`ConvexConvergence.lean`](Papers/arxiv_2304_13924/ConvexConvergence.lean) | `convergence_convex_projected`, `convergence_convex`, `convergence_concave`, `price_only_convergence`, `price_only_convergence_of_margin_le_one` |
| §3.3 Stable point (`eq::stable-point`), Theorem 3.3 (`theo::strconv-dist-stable`), Lemma 3.1 (`lem::stable-opt-distance`), Corollaries 3.2–3.3 (`coro::dist-opt`, `coro::price-adj-converge`) | [`StronglyConvexConvergence.lean`](Papers/arxiv_2304_13924/StronglyConvexConvergence.lean) | `IsStablePoint`, `inner_expectedGrad_sub_ge`, `norm_expectedGrad_sq_le`, `strconv_dist_stable_projected`, `strconv_dist_stable`, `strconv_dist_stable_asymp`, `stable_opt_distance`, `dist_opt_bound`, `price_adj_convergence`, `price_adj_convergence_unified` |
| Counterexamples & intended-domain joint non-vacuity witnesses | [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean) | `counterexample_profitSubgradQ_not_continuousAt`, `counterexample_prop_converge_stationary_limit_cycle`, `counterexample_prop_converge_stationary_scale_invariant`, `counterexample_armijo_sigma_zero_oscillates`, `counterexample_armijo_x_lipschitz_only_insufficient`, `counterexample_coro_price_only_missing_margin_factor`, `counterexample_strconv_hypotheses_unsatisfiable`, `counterexample_strconv_case2_impossible`, `counterexample_strconv_sqrt_step_false`, `counterexample_price_adj_grad_lip_formula_false`, `counterexample_price_adj_demand_lip_not_one`, `witness_necessary_condition_optimality`, `witness_price_only_convergence`, `witness_price_adj_convergence` |
| Additional joint non-vacuity witnesses (NMIP, Propositions 3.1–3.2, Corollary 3.3) | [`Witnesses.lean`](Papers/arxiv_2304_13924/Witnesses.lean) | `witness_nmip_equiv_knnApproxObj`, `witness_converge_stationary_armijo`, `witness_diminishing_step_liminf`, `witness_price_adj_convergence_unified` |

## Upstream Mathematical Structures Used

The formalization states its definitions and theorems directly on canonical library carriers:
- **1-Wasserstein distance, Kantorovich--Rubinstein duality, and performative optimization**:
  `TauCeti.wassersteinEDist`, `TauCeti.HasFiniteMoment`, `TauCeti.WassersteinSpace`,
  `TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one`,
  `Performative.IsEpsilonSensitive`, `Performative.IsPerformativeStableOn`, and
  `Performative.strongConvexOn_integral`.
- **Convexity, strong convexity, smoothness, subdifferentials, and Armijo line search**:
  `StrongConvexOn`, `TauCeti.HasLipschitzGrad`, `Optimization.hilbertSubdiff`,
  `Optimization.subdiffOn`, `Optimization.projSubgradStep`, and `Optimization.SatisfiesArmijo`.
- **Nonparametric kNN, kernel weights, and concentration**: `ProbabilityTheory.knnSet`,
  `ProbabilityTheory.knnFixedWeight`, `ProbabilityTheory.knnWeight`,
  `ProbabilityTheory.linearSmoother`, `ProbabilityTheory.nadarayaWatsonDenom`,
  `ProbabilityTheory.nadarayaWatsonWeight`, `ProbabilityTheory.nadarayaWatsonEstimator`,
  `ProbabilityTheory.HasSubgaussianMGF`, and `MeasureTheory.measure_limsup_atTop_eq_zero`
  (Borel--Cantelli).

## Formalization Notes

All entries below refer to the compiled source of `arXiv:2304.13924v3` (Wenxuan Liu and Zhihai
Zhang, *Solving Data-Driven Newsvendor Pricing Problems with Decision-Dependent Effect*, 2023).
Each entry records the compiled source location, the mathematical discrepancy under the standing
assumptions, the compiling Lean 4 counterexample in [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean),
and the sharp repaired theorem proved in this formalization.

### 1. Proof of Proposition 2.1 (`prop::grad-converge`, Section 2.2 and Appendix C)

- **Observation.** In the proof of Proposition 2.1 (Appendix C of `arXiv:2304.13924v3`), the
  authors assert that the newsvendor cost subgradient $\partial_{p,q}l(p, q, D)$ (equivalently, the
  negated profit subgradient $-\partial_{p,q}\pi(p, q, D)$) is equicontinuous. However, for any
  fixed $p > s$ and $D$, every selector from the $q$-component of $\partial_{p,q}l(p, q, D)$ equals
  $-(p - c)$ for $q < D$ and $c - s$ for $q > D$ (corresponding to $p - c$ and $s - c$ for profit
  $\pi = -l$), so it has a jump discontinuity of height $p - s > 0$ at $q = D$ and is not
  continuous (hence not equicontinuous) in $q$. In addition, the statement omits the choice of
  nonparametric weight scheme and bandwidth schedule as well as the almost-sure convergence mode,
  and the Appendix C proof writes that the marginal distribution of $D$ is independent of $p$
  conditioned on $z$ (whereas the model explicitly treats $f_D(p, z)$ as decision-dependent; the
  assumption needed from Bertsimas & Kallus is conditional ignorability of historical treatment
  assignment given covariates).
- **Lean 4 counterexample.** `Papers.arxiv_2304_13924.counterexample_profitSubgradQ_not_continuousAt`
  in [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean).
- **Repaired formalization.** [`ApproxGradConvergence.lean`](Papers/arxiv_2304_13924/ApproxGradConvergence.lean) proves
  uniform almost-sure consistency directly for Nadaraya--Watson kernel regression under explicit
  regularity and bandwidth conditions (`nadarayaWatson_uniform_ae_tendsto`,
  `nadarayaWatson_sSup_ae_tendsto`, `polyBandwidth_props`), handles the discontinuous $q$-component
  via a Glivenko--Cantelli monotonicity bracketing argument (`newsvendorCondCDF_uniform_ae_tendsto`,
  `newsvendorQtyComp_uniform_ae_tendsto`), and establishes uniform almost-sure convergence of the full
  newsvendor approximate gradient (`newsvendor_approxGrad_sSup_ae_tendsto`,
  `newsvendor_approxGrad_gaussian_poly_sSup_ae_tendsto`).

### 2. Proposition 3.1 (`prop::converge-stationary`, Section 3.2 and Appendix C)

- **Observation.** Proposition 3.1 (Section 3.2 of `arXiv:2304.13924v3`) asserts that under the
  standing smoothness, sensitivity, boundedness, and interchange-of-differentiation assumptions
  (`assum::switch-int`, `assum::eps-sensitive`, `assum::same-limit-range`, `assum::lip`,
  `assum::bound`), if the domain volume $S_\Omega$ is sufficiently small and $\eta^r \to 0$ with
  $\sum_r \eta^r = \infty$, then every limit point $\bar x$ of the exact diminishing-step AGD
  sequence satisfies $\mathbb{E}_{D \sim f_D(\bar x, \cdot)}[\nabla_x l(\bar x, D)] = 0$. This
  conclusion fails even for arbitrarily small $S_\Omega > 0$:
  1. In Step 2 of the Appendix C proof, the polarization identity drops the factor $1/2$ and does
     not account for points where $\nabla f = 0$ and $\nabla f - g = -g \ne 0$.
  2. The Appendix C proof remarks that rescaling the random parameter $v \mapsto \alpha v$
     ($\alpha > 0$) makes $S_\Omega$ arbitrarily small while keeping $L_5$ fixed, whereas the
     transformed density scales as $\alpha^{-1} f_v(x, \alpha^{-1} v)$, leaving the product
     $L_5 S_\Omega$ invariant.
  3. For every $\delta \in (0, 1/8]$, there is a smooth 2D problem on $\Omega = (0, \delta]$ and
     $X = \overline{B}(0, 2)$ whose bounds ($L_1 = 7$, $L_2 = 11$, $L_3 = 0$, $L_4 = 7$, $L_5 = 1$,
     and $1$-Wasserstein sensitivity $\epsilon = 1$) are independent of $\delta$, yet the
     diminishing-step AGD iterates ($\eta^r = \frac{1}{8(r+1)}$) rotate strictly inside the annulus
     $1 \le \|x\|^2 \le 2$ with every limit point satisfying
     $\|\mathbb{E}[\nabla_x l(\bar x, v)]\| \ge \delta / 2 > 0$.
  4. In Step 1 of the Appendix C proof, applying Lemma 8.2 (`lem::eps-distribution-distance`) to
     bound $\|\mathbb{E}_{f_D(x)}[\nabla_x l(x, D)] - \mathbb{E}_{f_D(y)}[\nabla_x l(x, D)]\| \le \epsilon L_2 \|x - y\|$
     uses $L_2$-Lipschitzness of $\nabla_x l(x, \cdot)$ in the random parameter, whereas Assumption
     `assum::lip`(b) only states Lipschitzness of $\nabla_x l(\cdot, D)$ in $x$ (though an
     alternative smoothness bound holds without $v$-Lipschitzness using boundedness of $\nabla_x l$
     and $L_5$).
- **Lean 4 counterexamples.** `Papers.arxiv_2304_13924.counterexample_prop_converge_stationary_scale_invariant`
  and `Papers.arxiv_2304_13924.counterexample_prop_converge_stationary_limit_cycle` in
  [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean).
- **Repaired formalization.** [`NonconvexConvergence.lean`](Papers/arxiv_2304_13924/NonconvexConvergence.lean) proves Step 1
  both with $v$-Lipschitz $\nabla_x l$ (`hasLipschitzGrad_expected_objective`) and without it
  (`hasLipschitzGrad_expected_objective_without_vLip`), and proves the sharp diminishing-step
  asymptotic bounds $\liminf_{r \to \infty} \|g(x^r)\| \le M$ for a uniform perturbation bound $M$
  (`diminishing_step_liminf_le`) and $\liminf_{r \to \infty} \|g(x^r)\| \le L_4 L_5 S_\Omega$
  (`diminishing_step_liminf_le_pdf_bound`). When the decision-dependent density-gradient
  perturbation vanishes, it proves $\|g(x^r)\| \to 0$ (`diminishing_step_tendsto_norm_grad_zero`)
  and exact stationarity $g(\bar x) = 0$ at a limit point $\bar x$
  (`diminishing_step_stationary_of_tendsto`, `diminishing_step_stationary_of_zero_perturbation`).

### 3. Proposition 3.2 (`prop::converge-stationary-armijo`, Section 3.2, Appendix B.2, and Appendix C)

- **Observation.** First, Algorithm 2 (Appendix B.2) and Section 3.2 of `arXiv:2304.13924v3` permit
  $\sigma = 0$ in Proposition 3.2; for $f(x) = x^2$ ($\epsilon = 0$) with $\alpha_0 = 1$,
  $\beta = 1/2$, $\sigma = 0$, and $x^0 = 1$, backtracking accepts $\eta^r = 1$ at every step and
  oscillates $x^r = (-1)^r$ with limit point $\bar x = 1$ satisfying $\|f'(1)\| = 2 > 0$. Second,
  the statement lists Assumption `assum::lip`(a) ($x$-Lipschitzness of $l(\cdot, v)$), whereas the
  Appendix C proof applies Lemma 8.2 (`lem::eps-distribution-distance`) to $l(x, \cdot)$ and
  therefore requires $L_1$-Lipschitzness in $v$ (together with continuity of $x \mapsto g(x)$ to
  pass to the limit along the subsequence).
- **Lean 4 counterexamples.** `Papers.arxiv_2304_13924.counterexample_armijo_sigma_zero_oscillates`
  and `Papers.arxiv_2304_13924.counterexample_armijo_x_lipschitz_only_insufficient` in
  [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean).
- **Repaired formalization.** [`NonconvexConvergence.lean`](Papers/arxiv_2304_13924/NonconvexConvergence.lean) proves
  finite termination of Armijo backtracking (`exists_armijoBacktrackingStep`) and the sharp
  subsequential limit-point bound $\|g(\bar x)\| \le \epsilon L_1 / (1 - \sigma)$ for $\sigma \in (0, 1)$
  under $L_1$-Lipschitzness in $v$ (`converge_stationary_armijo`,
  `converge_stationary_armijo_of_lipschitzGrad`).

### 4. Corollary 3.1 (`coro::price-only-converge`, Section 3.3 and Appendix C)

- **Observation.** In the proof of Corollary 3.1 (Appendix C of `arXiv:2304.13924v3`), the
  Lipschitz constant $L_2^c$ of the cost function $l(p, q, D) = -(p - c)q + (p - s)(q - D)^+$
  (equivalently, negated profit $-\pi(p, q, D)$) with respect to demand $D$ is set to $1$ rather
  than $p - s$. When $p^* - s > 1$, the stated bound without the factor $(p^* - s)$ fails: taking
  $s = 0$, $c = 1$, $q = 1$, $D_m = 1$, $\epsilon = 1$, $p^0 = 1000$, $p^* = 1001$, $\eta^0 = 1$,
  $k = 0$, and $D(p) = \delta_{\max(0, \min(1, 1 - |p - 1001|))}$ gives
  $f_p(p^0) - f_p(p^*) = 1001 > 2$ (equivalently, in profit maximization form,
  $\mathbb{E}[\pi(p^*)] - \mathbb{E}[\pi(p^0)] = 1001 > 2$).
- **Lean 4 counterexample.** `Papers.arxiv_2304_13924.counterexample_coro_price_only_missing_margin_factor`
  in [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean).
- **Repaired formalization.** [`ConvexConvergence.lean`](Papers/arxiv_2304_13924/ConvexConvergence.lean) proves
  `price_only_convergence` with the exact factor $(p^* - s)$ in the decision-dependent error term,
  along with `price_only_convergence_of_margin_le_one` recovering the original formula whenever
  $p^* - s \le 1$.

### 5. Theorem 3.3 (`theo::strconv-dist-stable`) and Corollary 3.2 (`coro::dist-opt`) (Section 3.3 and Appendix C)

- **Observation.** With $A = \gamma - \epsilon L_1^c$ and $B = L_1^c \sqrt{1 + \epsilon^2}$, the
  hypotheses $A \ge 2 B \ge 0$ and $4 B^2 \eta^2 - 2 A \eta + 1 = 0$ in Theorem 3.3 (Section 3.3 of
  `arXiv:2304.13924v3`) are unsatisfiable on every nontrivial real inner-product space: any
  $\gamma$-strongly convex function with $L_1^c$-Lipschitz gradient satisfies $\gamma \le L_1^c$, so
  $A = \gamma - \epsilon L_1^c \le L_1^c \le B$, forcing $A = B = 0$, which contradicts
  $4 B^2 \eta^2 - 2 A \eta + 1 = 0$. For the same reason, $A^2 \le B^2$ implies
  $1 - 2 \eta A + 2 \eta^2 B^2 \ge 1/2 > 0$ for all $\eta \in \mathbb{R}$, so Case 2 is vacuously
  empty. In addition, the Appendix C proof omits the cross term $2 \xi \|\mathbb{E}[\nabla_x l]\|$
  when expanding $\|G^N\|^2$, takes the square root of the one-step quadratic inequality in the
  reverse direction $\sqrt{a r^2 + 2 \delta r + \delta^2} \le \sqrt{a} r + \delta$ for
  $a \in (0, 1)$, and writes $\|x^1_N - x^*\|$ in place of $\|x^0_N - x_{PS}\|$.
- **Lean 4 counterexamples.** `Papers.arxiv_2304_13924.counterexample_strconv_hypotheses_unsatisfiable`,
  `Papers.arxiv_2304_13924.counterexample_strconv_case2_impossible`, and
  `Papers.arxiv_2304_13924.counterexample_strconv_sqrt_step_false` in
  [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean).
- **Repaired formalization.** [`StronglyConvexConvergence.lean`](Papers/arxiv_2304_13924/StronglyConvexConvergence.lean)
  splits the noisy iterate by the triangle inequality into the exact-gradient performative step plus
  the gradient-estimation error $\xi \eta$, proving the exact contraction bound
  $$\|x^{k+1} - x_{PS}\| \le C^{k+1}\|x^0 - x_{PS}\| + \xi\eta\frac{1 - C^{k+1}}{1 - C}$$
  with $C = \sqrt{1 - 2\eta A + 2\eta^2 B^2} < 1$ under the satisfiable, non-vacuous condition
  $A > 0$ and $0 < \eta < A / B^2$ (`strconv_dist_stable_projected`, `strconv_dist_stable_general`,
  `strconv_dist_stable`, `strconv_dist_stable_asymp`), together with `dist_opt_bound`
  (Corollary 3.2, `coro::dist-opt`).

### 6. Corollary 3.3 (`coro::price-adj-converge`, Section 3.3 and Appendix C)

- **Observation.** In addition to inheriting the $A \ge 2 B$ and initial-distance items from
  Theorem 3.3, Corollary 3.3 (Section 3.3 and Appendix C of `arXiv:2304.13924v3`) exhibits four
  constant discrepancies for the price-adjustment cost
  $l_a(p, q, D) = l(p, q, D) + \gamma (p - \tilde p)^2$ (equivalently, $-\pi_a(p, q, D)$):
  1. The statement sets $L_1^c = 2 \gamma (p - \tilde p)$ (and Appendix C writes
     $L_1^c \le 2\gamma |p_m - \tilde p|$), which vanishes at $p = \tilde p$; the true Lipschitz
     constants of $\nabla_p l_a(p, q, D) = -(D \wedge q) + 2\gamma(p - \tilde p)$ are
     $L_x = 2\gamma$ in $p$ and $L_v' = 1$ in $D$ (giving unified constant
     $L_1^c = \max(2\gamma, 1)$).
  2. The strong convexity modulus of $l_a$ in $p$ is $2\gamma$ (not merely $\gamma$, which is loose
     by a factor of $2$).
  3. The Lipschitz constant of $l_a(p, q, D)$ in $D$ is $p - s$ (so at $p^*$ the stable-to-optimal
     constant is $L_v = p^* - s$), whereas Appendix C sets $L_D = 1$.
  4. The Case 2 expression in Section 3.3 writes $(1 + \sqrt 2 \xi \eta)$ with misplaced
     parentheses instead of $(1 + \sqrt 2)\xi\eta$.
- **Lean 4 counterexamples.** `Papers.arxiv_2304_13924.counterexample_price_adj_grad_lip_formula_false`
  and `Papers.arxiv_2304_13924.counterexample_price_adj_demand_lip_not_one` in
  [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean).
- **Repaired formalization.** [`StronglyConvexConvergence.lean`](Papers/arxiv_2304_13924/StronglyConvexConvergence.lean)
  proves `price_adj_convergence` (using the sharp separated constants $\mu = 2\gamma$, $L_x = 2\gamma$,
  $L_v' = 1$, $L_v = p^* - s$) and `price_adj_convergence_unified` (with unified
  $L_1^c = \max(2\gamma, 1)$). Joint satisfiability of all hypotheses on concrete non-degenerate
  decision-dependent problems is witnessed by `witness_price_adj_convergence` in
  [`Counterexamples.lean`](Papers/arxiv_2304_13924/Counterexamples.lean) and `witness_price_adj_convergence_unified` in
  [`Witnesses.lean`](Papers/arxiv_2304_13924/Witnesses.lean).
