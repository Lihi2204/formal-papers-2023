# Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General Utilities (`arXiv:2305.17568v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`).

## Source & Attribution

- **Title**: *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General Utilities*
- **Author(s)**: Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, Javad Lavaei
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2305.17568 (`arXiv:2305.17568v1`); arXiv cs.LG, math.OC (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all formal definitions, assumptions, algorithms, lemmas, propositions, theorems, and remarks in Sections 2–4 and Appendices A–G of `arXiv:2305.17568v1`, together with the mathematical environment and problem formulations of Section 5 and Appendix H (`lineGraph`, `syntheticCMDP`, `syntheticSafeMARL`, `wirelessSafeMARL`). Empirical simulation experiments, training curves, and numerical plots in Section 5 and Appendix H are non-theorem experimental results and are outside the formal theorem scope.
- **Formalization notes and repairs**: Several statements and proof steps in `arXiv:2305.17568v1` require adjustment as written (Bellman flow RHS in Eq. (45), Lemma 3.5 for $\kappa \ge 1$, unnormalized occupancy scaling in Proposition F.1, omitted aggregation oscillation in Proposition F.4, intermediate concentration tail in the proof of Proposition G.1 in Appendix G.1, batch-dependent dual multiplier conditioning in Appendix G.1, and literal episode horizon $H = \log(1/\epsilon)$ in Theorem 4.6). Each discrepancy is documented in [Formalization Notes](#formalization-notes) with an explicit formal counterexample (where applicable) and the sharp repaired theorem.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2305_17568` across the modules under [`Papers/arxiv_2305_17568/`](Papers/arxiv_2305_17568/).

| Module | Contents |
| --- | --- |
| `MDPFormulation.lean` | Multi-agent CMDP (`MultiAgentCMDP`), factorized policies, $\kappa$-hop graph neighborhoods, global/local occupancy measures & polytopes, general utility problem (`SafeMARLProblem`), LP value identity (`standardCMDP_value_eq`), utility classes, synthetic/wireless models, and the Eq. (45) Bellman flow counterexample. |
| `ParameterizedPolicy.lean` | Hilbert-space product parameters (`GlobalParam`), local/global score functions, shadow rewards & shadow Q-functions (`Definition 3.1`), policy gradient theorem (`Lemma D.1`), and primal/dual Lagrangian gradient formulas. |
| `TruncatedPolicyGradient.lean` | Transition spatial correlation decay (`Assumption 3.2`), $\kappa$-hop policies (`Assumption 3.3`), occupancy approximation (`Proposition 3.4`), truncated shadow Q-functions & truncated policy gradients, complement cancellation ($\mathcal{T}_2 = 0$), and repaired `Lemma 3.5` under explicit `HasShadowQDecay`. |
| `ZeroHopDecayAndErratum.lean` | Unconditional $0$-hop shadow-Q decay via maximal coupling (`hasShadowQDecay_zero_of_transitionDecay`, `norm_truncatedPolicyGrad_sub_le_zero`) and the $3$-agent $\kappa = 1$ counterexample (`lemma_truncated_grad_kappa_one_erratum_counterexample`). |
| `TDSubroutineAndProps.lean` | Algorithm 2 asynchronous tabular TD(0) subroutine (`tdEvalSubroutine`), repaired and exact `Proposition F.4` (`prop_subroutine_complexity_repaired`, `prop_subroutine_complexity_exact`), $\kappa = 0$ aggregation counterexample (`prop_subroutine_complexity_erratum_counterexample`), and `Assumption 4.5` (`HasQEstimationAccuracy`). |
| `DualityAndProperties.lean` | `Assumptions 4.1–4.3`, FOSP metrics (`primalStationarityMetric`, `dualStationarityMetric`, `stationarityGap`, `IsEpsFOSP`), strong duality & dual boundedness (`lemma_boundedness_dual`, Lemma F.3), Lagrangian boundedness & Lipschitz properties (`lemma_properties_*`, Lemma F.5), and KKT equivalence (`lemma_kkt_equivalence`, Lemma F.6). |
| `DirectPolicySmoothness.lean` | Direct policy smoothness (`Proposition F.1`): unnormalized counterexample (`prop_smoothness_of_F_erratum_counterexample`), repaired unnormalized bound (`prop_smoothness_of_F_repaired`), and exact normalized bound (`prop_smoothness_of_F_normalized`). |
| `SoftmaxPolicySmoothness.lean` | General soft-max policy smoothness (`Proposition F.2`, `prop_F_theta_smooth_part1`–`part3`) and multi-agent factorized softmax verification of `Assumption 4.2` (`softmax_hasBoundedScoreAndSmoothUtilities`). |
| `EstimatorBounds.lean` | Algorithm 1 empirical estimators (`empiricalLocalOccupancy`, `empiricalShadowReward`, `empiricalDualGrad`, `empiricalPolicyGrad`), Hilbert-space McDiarmid concentration (`prob_empiricalMean_hilbert_norm_sq_le`), `Proposition G.1` (`prop_estimators`), and `Remarks G.2–G.3` (`estimator_exact_setting_error`). |
| `PrimalDualRecursion.lean` | Projected primal/dual updates (`primalUpdateStep`, `dualUpdateStep`), coordinatewise projection splitting, regularized dual sub-problems, and finite-horizon telescoping stationarity bounds (`exists_time_stationarityGap_le_of_grad_bound`). |
| `PrimalDualConvergence.lean` | Exact-setting convergence (`Theorem 4.4`: `thm_convergence_of_decay`, `thm_convergence_zero_hop`) and the literal episode-horizon erratum counterexample (`sample_complexity_literal_H_erratum_counterexample`). |
| `UniformDualConcentration.lean` | Uniform-in-dual single-batch concentration (`prop_estimators_uniform_dual`) resolving batch-dependent $\mu^{t+1}$ conditioning, plus $\mathcal{O}(\epsilon^2)$ / $\mathcal{O}(\epsilon)$ estimator error scalings (`estimatorEps_sample_bounds`). |
| `AlgorithmProcess.lean` | Explicit finite-product stochastic execution law for Algorithm 1 (`alg1Step`, `alg1BatchSeqPMF`, `alg1Iterates`) and multi-iteration high-probability union bound (`prob_alg1BatchSeqPMF_forall_good`). |
| `SampleComplexity.lean` | Schedule definitions (`alg1PrimalStep`, `alg1BatchSize`, `alg1EpisodeHorizon`), repaired sample-based convergence and $\widetilde{\mathcal{O}}(\epsilon^{-3.5})$ sample complexity (`Theorem 4.6`: `thm_sample_complexity_core`, `thm_sample_complexity`), and unconditional $0$-hop specialization (`thm_sample_complexity_zero_hop`). |
| `JointWitness.lean` | Concrete coupled $2$-agent non-vacuity witness (`exists_nontrivial_safeMARL_joint_witness`) simultaneously verifying Assumptions 3.2, 3.3 ($\kappa = 0$), 4.1–4.3, and 4.5 and discharging both `thm_convergence_zero_hop` and `thm_sample_complexity_zero_hop`. |

## Paper-to-Lean Theorem Correspondence

| Paper Result (`arXiv:2305.17568v1`) | Lean Declaration (`Papers.arxiv_2305_17568.*`) | Module |
| --- | --- | --- |
| Definition 3.1 | `shadowReward`, `shadowQValue` | `ParameterizedPolicy.lean` |
| Assumption 3.2 | `HasTransitionDecay` | `TruncatedPolicyGradient.lean` |
| Assumption 3.3 | `IsKHopPolicy`, `IsKHopParamPolicy` | `TruncatedPolicyGradient.lean` |
| Proposition 3.4 | `prop_khop_policy` | `TruncatedPolicyGradient.lean` |
| Lemma 3.5 | `norm_truncatedPolicyGrad_sub_le_of_decay`, `norm_truncatedPolicyGrad_sub_le_zero`, `lemma_truncated_grad_kappa_one_erratum_counterexample` | `TruncatedPolicyGradient.lean`, `ZeroHopDecayAndErratum.lean` |
| Algorithm 1 | `alg1Step`, `alg1BatchSeqPMF`, `alg1Iterates` | `AlgorithmProcess.lean` |
| Algorithm 2 | `tdEvalSubroutine` | `TDSubroutineAndProps.lean` |
| Assumptions 4.1–4.3 | `HasUtilityLipschitzGrad`, `HasBoundedScoreAndSmoothUtilities`, `HasDualInteriorBound` | `DualityAndProperties.lean` |
| Theorem 4.4 | `thm_convergence_of_decay`, `thm_convergence_zero_hop` | `PrimalDualConvergence.lean` |
| Assumption 4.5 | `HasQEstimationAccuracy` | `TDSubroutineAndProps.lean` |
| Theorem 4.6 | `thm_sample_complexity`, `thm_sample_complexity_zero_hop`, `sample_complexity_literal_H_erratum_counterexample` | `SampleComplexity.lean`, `PrimalDualConvergence.lean` |
| Lemma D.1 | `hasGradientAt_policyValue`, `gradient_policyValue_eq_discountedExpectation`, `hasSum_policyGradient_trajectoryQ`, `hasSum_policyGradient_reinforce` | `ParameterizedPolicy.lean` |
| Proposition F.1 | `prop_smoothness_of_F_repaired`, `prop_smoothness_of_F_normalized`, `prop_smoothness_of_F_erratum_counterexample` | `DirectPolicySmoothness.lean` |
| Proposition F.2 | `prop_F_theta_smooth_part1`, `prop_F_theta_smooth_part2`, `prop_F_theta_smooth_part3`, `softmax_hasBoundedScoreAndSmoothUtilities` | `SoftmaxPolicySmoothness.lean` |
| Lemma F.3 | `lemma_boundedness_dual` | `DualityAndProperties.lean` |
| Proposition F.4 | `prop_subroutine_complexity_repaired`, `prop_subroutine_complexity_exact`, `prop_subroutine_complexity_erratum_counterexample` | `TDSubroutineAndProps.lean` |
| Lemma F.5 | `lemma_properties_shadowReward_bound`, `lemma_properties_lagrangian_bound`, `lemma_properties_lagrangian_lipschitz` | `DualityAndProperties.lean` |
| Lemma F.6 | `lemma_kkt_equivalence`, `lemma_kkt_equivalence_of_mem_interior` | `DualityAndProperties.lean` |
| Proposition G.1 | `prop_estimators`, `prop_estimators_uniform_dual` | `EstimatorBounds.lean`, `UniformDualConcentration.lean` |
| Remarks G.2–G.3 | `estimator_exact_setting_error` | `EstimatorBounds.lean` |

## Formalization Notes

This section records mathematical discrepancies identified during the Lean 4 formalization of Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`), together with formal counterexamples and repaired statements.

---

### 1. Occupancy Polytope Bellman Flow Normalization (Appendix F, Eq. (45))

- **Source statement**: In Appendix F (Eq. (45)), the global occupancy polytope $\Lambda$ is written with Bellman flow constraint
  $$\sum_{a \in \mathcal{A}} \lambda(s, a) = (1 - \gamma)\,\rho(s) + \gamma \sum_{(s', a')} \mathbb{P}(s \mid s', a')\,\lambda(s', a'),$$
  which characterizes normalized occupancy measures of total mass $1$. However, Section 2 defines $\lambda^\pi$ without the $(1 - \gamma)$ factor, so $\sum_{s,a} \lambda^\pi(s,a) = (1 - \gamma)^{-1}$ and its Bellman flow equation has right-hand side $\rho(s) + \gamma \sum_{s',a'} \mathbb{P}(s \mid s', a') \lambda^\pi(s', a')$.
- **Counterexample**: `Papers.arxiv_2305_17568.occupancyPolytope_paper_eq_erratum_counterexample` (`MDPFormulation.lean`) constructs a $2$-agent binary CMDP with $\gamma = 1/2$ on which the $(1 - \gamma)\rho(s)$ flow identity fails for every factorized policy $\pi$.
- **Repair**: `occupancyPolytope` (`MDPFormulation.lean`) uses the consistent unnormalized flow right-hand side $\rho(s)$, which is satisfied by `globalOccupancy mdp π` for every policy and retains convexity and compactness (`convex_occupancyPolytope`, `isCompact_occupancyPolytope`).

---

### 2. Truncated Policy Gradient Error for $\kappa \ge 1$ (Section 3, Lemma 3.5; Appendix E.2)

- **Source statement**: Lemma 3.5 claims that Assumptions 3.2 and 3.3 alone imply exponential decay of shadow Q-functions and the policy-gradient truncation error bound
  $$\|\widehat{\nabla}_{\theta_i}\mathcal{L}(\theta, \mu) - \nabla_{\theta_i}\mathcal{L}(\theta, \mu)\|_2 \le \frac{(1 + \|\mu\|_\infty) M_\pi c_0 \phi_0^\kappa}{1 - \gamma}$$
  for all $\kappa \ge 0$, where $c_0 = 2\gamma\chi M_r / (2 - \gamma\chi)$ and $\phi_0 = e^{-\omega}$.
- **Mathematical discrepancy**: For $\kappa \ge 1$, decoupled transitions ($M_{ij} = 0$ for all $i \ne j$) satisfy Assumption 3.2 for arbitrarily large $\omega > 0$ (making $\phi_0 = e^{-\omega}$ arbitrarily small), while a $\kappa$-hop policy allows agent $j$'s action to depend on neighbors at distance $\kappa$ and thus propagate state dependence past distance $\kappa$ across multiple steps.
- **Counterexample**: `Papers.arxiv_2305_17568.lemma_truncated_grad_kappa_one_erratum_counterexample` (`ZeroHopDecayAndErratum.lean`) constructs a $3$-agent binary CMDP on `lineGraph 3` with decoupled transitions ($M_{ij} = 0$ for $i \ne j$), satisfying Assumptions 3.2 and 3.3 at $\kappa = 1$, for which the exact truncation error strictly exceeds the claimed bound at $\theta = 0$.
- **Repair**:
  - For $\kappa = 0$, the claim holds unconditionally from Assumptions 3.2 and 3.3 alone: proved via maximal coupling in `hasShadowQDecay_zero_of_transitionDecay` and `norm_truncatedPolicyGrad_sub_le_zero` (`ZeroHopDecayAndErratum.lean`), yielding unconditional $0$-hop versions of Theorems 4.4 and 4.6 (`thm_convergence_zero_hop`, `thm_sample_complexity_zero_hop`).
  - For general $\kappa \ge 0$, assuming explicit shadow-Q spatial correlation decay (`HasShadowQDecay`) yields the sharp truncation bound `norm_truncatedPolicyGrad_sub_le_of_decay` (`TruncatedPolicyGradient.lean`) and the general-$\kappa$ convergence and sample-complexity theorems (`thm_convergence_of_decay`, `thm_sample_complexity`).

---

### 3. Direct Policy Smoothness Scaling (Appendix F, Proposition F.1)

- **Source statement**: Proposition F.1 states that $f(\lambda^\pi)$ is $\ell_F$-smooth with respect to direct policy $\pi$ with
  $$\ell_F = \frac{4\ell_{f,1}\gamma|\mathcal{A}| + \ell_{f,2}|\mathcal{A}|^{3/2}}{(1 - \gamma)^2}.$$
  This formula corresponds to the normalized occupancy measure $(1 - \gamma)\lambda^\pi$; for the paper's unnormalized $\lambda^\pi$ of total mass $(1 - \gamma)^{-1}$, the derivative scales by $(1 - \gamma)^{-1}$ and the smoothness constant scales with higher powers of $(1 - \gamma)^{-1}$.
- **Counterexample**: `Papers.arxiv_2305_17568.prop_smoothness_of_F_erratum_counterexample` (`DirectPolicySmoothness.lean`) constructs a $2$-state, $2$-action MDP with a linear utility on which the unnormalized direct policy gradient violates the stated $\ell_F$ Lipschitz bound.
- **Repair**: `prop_smoothness_of_F_repaired` establishes the exact unnormalized smoothness bound, and `prop_smoothness_of_F_normalized` proves the paper's exact constant $\ell_F$ for the normalized occupancy measure $(1 - \gamma)\lambda^\pi$ (`DirectPolicySmoothness.lean`).

---

### 4. Omitted State-Aggregation Oscillation in TD(0) Subroutine Complexity (Appendix F, Proposition F.4)

- **Source statement**: Proposition F.4 states that under the $k_0$-step geometric exploration condition alone, the asynchronous tabular TD(0) iterates of Algorithm 2 satisfy
  $$\|\widetilde{Q}_i^K - \widehat{Q}_i^{\pi_\theta}\|_\infty \le \frac{C_i}{\sqrt{K + k_1}} + \frac{C_i'}{K + k_1}$$
  with probability at least $1 - \delta$, where $C_i$ contains $|\mathcal{N}_i^\kappa|\log(|\mathcal{S}_i||\mathcal{A}_i|)$.
- **Mathematical discrepancy**: Asynchronous TD(0) projected onto the $\kappa$-hop coordinates $(s_{\mathcal{N}_i^\kappa}, a_{\mathcal{N}_i^\kappa})$ converges to the fixed point of the aggregated Bellman operator rather than to the fixed-complement truncation $\widehat{Q}_i^{\pi_\theta}$; the difference persists as $K \to \infty$ unless controlled by the oscillation $\varepsilon_{\mathrm{osc}} = \sup_{s,a}|\widehat{Q}_i^\pi(s_{\mathcal{N}_i^\kappa}, a_{\mathcal{N}_i^\kappa}) - Q_i^\pi(s, a)|$. Additionally, for heterogeneous local state/action spaces, the log-cardinality of the local table is $\log|\mathcal{S}_{\mathcal{N}_i^\kappa} \times \mathcal{A}_{\mathcal{N}_i^\kappa}|$ rather than $|\mathcal{N}_i^\kappa|\log(|\mathcal{S}_i||\mathcal{A}_i|)$.
- **Counterexample**: `Papers.arxiv_2305_17568.prop_subroutine_complexity_erratum_counterexample` (`TDSubroutineAndProps.lean`) constructs a $2$-agent binary CMDP with $\kappa = 0$ satisfying the $k_0$-step geometric exploration condition ($k_0 = 2$, $\sigma = 1/8$) in which the projected TD(0) fixed point satisfies $Q_{\mathrm{proj}}^\star(0, 0) = 1/4$ while $\widehat{Q}_0^\pi(0, 0) = 1/8$, refuting the stated $\ell_\infty$ convergence bound for large $K$.
- **Repair**: `prop_subroutine_complexity_repaired` proves the sharp high-probability bound with the additional term $\frac{1 + \gamma}{1 - \sqrt{\gamma}}\varepsilon_{\mathrm{osc}}$ and exact neighborhood table cardinality $\log|\mathcal{S}_{\mathcal{N}_i^\kappa} \times \mathcal{A}_{\mathcal{N}_i^\kappa}|$, and `prop_subroutine_complexity_exact` recovers the stated bound when $\varepsilon_{\mathrm{osc}} = 0$ (`TDSubroutineAndProps.lean`).

---

### 5. Intermediate Concentration Tail Bound (Appendix G.1, Proof of Proposition G.1)

- **Source statement**: In the proof of Proposition G.1 (Appendix G.1), the intermediate tail bound
  $$\mathbb{P}\!\left(\|\widetilde{\lambda}_i^t - \mathbb{E}[\widetilde{\lambda}_i^t \mid \mathcal{F}^{t-1}]\|_2^2 \ge \epsilon\right) \le \exp\!\left(-\frac{2 + (1 - \gamma)^2 \epsilon B}{8}\right)$$
  is cited from Kohler & Lucchi (2017, Lemma 18). At $\epsilon = 0$, the left-hand side is $1$ while the right-hand side is $e^{-1/4} < 1$, so the intermediate inequality does not hold for all $\epsilon \ge 0$.
- **Repair**: The subsequent specialization at $\epsilon = (2 - 8\log\delta_0)/((1 - \gamma)^2 B)$ for $\delta_0 \in (0, 1)$ is nevertheless valid; in `EstimatorBounds.lean` (`prob_empiricalMean_hilbert_norm_sq_le`), this exact high-probability concentration bound is proved directly from McDiarmid's bounded-differences inequality without invoking the erroneous intermediate tail formula.

---

### 6. Batch-Dependent Dual Multiplier Conditioning (Appendix G.1, Proof of Proposition G.1)

- **Source statement**: In the proof of Proposition G.1 (Appendix G.1), concentration is applied to the term $\mathcal{T}_2$ conditioned on $\mathcal{F}^{t-1}$ as if $\mu^{t+1}$ were $\mathcal{F}^{t-1}$-measurable. However, in Algorithm 1, $\mu^{t+1}$ is computed from the empirical dual gradient using the same trajectory batch $\mathcal{B}^t$ used to form the empirical policy gradient, so $\mu^{t+1}$ depends on $\mathcal{B}^t$.
- **Repair**: `prop_estimators_uniform_dual` (`UniformDualConcentration.lean`) repairs the concentration step by decomposing the empirical policy gradient linearly in $\mu' \in \mathcal{U} = [0, \overline{\mu}]^n$ and applying a union bound over agents $j \in \mathcal{N}_i^\kappa$, establishing concentration simultaneously for all $\mu' \in \mathcal{U}$ and hence validly for the batch-dependent iterate $\mu^{t+1} \in \mathcal{U}$.

---

### 7. Episode Horizon $H = \log(1/\epsilon)$ in Theorem 4.6 (Section 4, Theorem 4.6; Appendix G)

- **Source statement**: Theorem 4.6 sets literal episode length $H = \log(1/\epsilon)$ and its proof (Appendix G) uses $\gamma^{2H} = \mathcal{O}(\epsilon^2)$ (and $\mathcal{O}(\epsilon)$).
- **Mathematical discrepancy**: For $H = \lceil \log(1/\epsilon) \rceil$, $\gamma^{2H} \asymp \epsilon^{-2\log\gamma}$, which decays strictly slower than both $\epsilon^2$ and $\epsilon$ whenever $-2\log\gamma < 1$, i.e., $\gamma > e^{-1/2} \approx 0.6065$.
- **Counterexample**: `Papers.arxiv_2305_17568.sample_complexity_literal_H_erratum_counterexample` (`PrimalDualConvergence.lean`) proves that at $\gamma = 9/10$, for every constant $C > 0$ there exists $\epsilon \in (0, 1)$ with $\gamma^{2\lceil\log(1/\epsilon)\rceil} > C\epsilon$ (and hence also $> C\epsilon^2$).
- **Repair**: Setting $H = \lceil \log(1/\epsilon)/(1 - \gamma) \rceil + 1$ (`alg1EpisodeHorizon`, `SampleComplexity.lean`) guarantees $\gamma^{2H} \le \epsilon^2$ (`discount_pow_two_mul_le_sq`, `PrimalDualConvergence.lean`) while preserving $H = \mathcal{O}(\log(1/\epsilon))$ and the $\widetilde{\mathcal{O}}(\epsilon^{-3.5})$ total sample complexity of Theorem 4.6 (`thm_sample_complexity`, `thm_sample_complexity_zero_hop`).

---

### Minor Typographical Slips in the Compiled Source

- Section 3 (Proposition 3.4): writes $\phi^k$ instead of $\phi^\kappa$ (consistent with the proof in Appendix E.1).
- Appendix F (Lemma F.5): writes $[0, \overline{u}]^n$ instead of $[0, \overline{\mu}]^n$.
- Appendix F (Lemma F.6): writes "$u^\star$ is in the interior of $\mathcal{U}$" instead of $\mu^\star$ (and the proof only requires $\mu^\star \in [0, \overline{\mu}]^n$ with $\mu_i^\star < \overline{\mu}$ for all $i$).
- Appendix G (Proposition G.1): writes $\{\widetilde{\nabla}_\mu\mathcal{L}(\theta^t, \mu^t)\}_{\in \mathcal{N}}$ instead of $\{\widetilde{\nabla}_{\mu_i}\mathcal{L}(\theta^t, \mu^t)\}_{i \in \mathcal{N}}$.
- Appendix G.1 (proof of Proposition G.1): writes $\|\widetilde{Q}_{g_j}^t - \widehat{Q}_{g_j}^{\pi_{\theta^t}}\|_2$ instead of the $\ell_\infty$ norm $\|\cdot\|_\infty$.
