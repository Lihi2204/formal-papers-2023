# Scenario Approach for Parametric Markov Models (`arXiv:2304.08330`)

Lean 4 formalization of the theoretical framework, scenario-approach sample-complexity theorem, and
PAC polynomial verification lemmas from Ying Liu, Andrea Turrini, Moritz Hahn, Bai Xue, and Lijun
Zhang, *"Scenario Approach for Parametric Markov Models"* (`arXiv:2304.08330`).

All theoretical definitions, assumptions, equations, Theorem 1, and Lemmas 1–4 in Sections 2–3 and
the Appendix (`main.tex`) are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, including a
self-contained proof of Theorem 1 (Campi–Garatti–Prandini sample complexity) and a sharp repair
paired with compiling counterexamples for the volume-factor discrepancy in Lemma 4 (Eq. (8)).
Experimental benchmarks and empirical plots in Section 4 (`sec:experiments`) are outside the formal
proof scope.

## Source & Attribution

- **Title**: *Scenario Approach for Parametric Markov Models*
- **Author(s)**: Ying Liu, Andrea Turrini, Moritz Hahn, Bai Xue, Lijun Zhang
- **Copyright**: Copyright © 2023 Ying Liu, Andrea Turrini, Moritz Hahn, Bai Xue, Lijun Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.08330 (`arXiv:2304.08330`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2304_08330` and are exported via the umbrella
module `Papers/arxiv_2304_08330.lean`:

- `Papers/arxiv_2304_08330/Models.lean`: Section 2 — DTMCs (bridged to
  `Cslib.Probability.MarkovChain` and `TauCeti.Probability.markovChainLaw`), reward structures and
  DTMRMs, cumulative reachability rewards, PRCTL/PCTL syntax and semantics, parameter boxes and
  uniform measures, parametric rational functions, pDTMCs/pDTMRMs, and Assumption 1 (graph
  preservation).
- `Papers/arxiv_2304_08330/ScenarioDefs.lean`: Section 3.2 — exact and scenario convex optimization
  problems (Eqs. (1)–(2)), violation probability, and the Radon-partition support-cardinality bound.
- `Papers/arxiv_2304_08330/ScenarioMoments.lean`: Shifted integer Beta integrals, the
  Beta-to-binomial tail identity, the Campi–Garatti moment-measure tail inequality (via
  `TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`), and the Chernoff sample-complexity
  bound.
- `Papers/arxiv_2304_08330/ScenarioPerturbed.lean`: Strictly convex coercive slack perturbation,
  Borel measurability of scenario optimizers, almost-sure non-degeneracy, and the exact
  support-partition tail identity for perturbed scenario programs.
- `Papers/arxiv_2304_08330/ScenarioApproach.lean`: Unconditional proof of Theorem 1
  (`scenario_pac_sample_bound`) via `δ → 0⁺` convergence, Fatou's lemma, radius exhaustion, and the
  Chernoff sample bound.
- `Papers/arxiv_2304_08330/PACAnalysis.lean`: Sections 3.1, 3.3, and 3.4 — PAC approximations
  (Definition 5), monomial count `C(n + d, n)` and polynomial LP synthesis (Eqs. (3)–(4)), safe
  regions and zero-degree approximation (Definition 7, Eq. (5), Lemma 1), linear PAC safety and
  counterexample certification (Lemma 2), `L_p` near-margin bounds (Definition 8, Eq. (6),
  Lemma 3), and expected-reward threshold bounds (Definition 9, Eqs. (7)–(8), repaired Lemma 4,
  unit-volume specialization, and disproof counterexamples).
- `Papers/arxiv_2304_08330/Witnesses.lean`: Concrete non-degenerate intended-domain joint
  non-vacuity witnesses for Definitions 1–4, Assumption 1 (4-state, 2-parameter pDTMRM on
  `[0.01, 0.09] × [0.25, 0.8]`), Theorem 1, and Lemmas 1–4.

## Correspondence with `arXiv:2304.08330`

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2304_08330.*`) |
| :--- | :--- |
| Definition 1 (`def:dtmc`, L291–305) | `DTMC`, `DTMC.underlyingGraph`, `DTMC.toMarkovChain`, `DTMC.pathMeasure`, `DTMC.pathMeasure_cylinder` |
| Definition 2 (`def:DTMRM`, L320–347) | `RewardStructure`, `stepCountReward`, `DTMRM`, `DTMRM.cumRewardRV`, `DTMRM.expCumReward` |
| PRCTL syntax & semantics (L350–376) | `ComparisonOp`, `StateFormula`, `PathFormula`, `StateFormula.IsPCTL`, `satState`, `satPath`, `probQuery`, `rewQuery` |
| Parameters & rational functions (L381–387) | `ParameterDomain`, `ParameterDomain.boxSet`, `ParameterDomain.volume`, `ParameterDomain.uniformMeasure`, `ParametricRatFun` |
| Definition 3 (`def:pdtmc`, L389–392) | `ParametricDTMC` |
| Definition 4 (`def:pdtmcInstantiation`, L394–400) | `ParametricDTMC.IsValidEval`, `ParametricDTMC.instantiate`, `ParametricDTMRM`, `ParametricDTMRM.probFun`, `ParametricDTMRM.rewFun` |
| Assumption 1 (`asmt:sameGraph`, L403–406) | `ParametricDTMC.IsGraphPreserving`, `ParametricDTMC.IsGraphPreserving.underlyingGraph_eq`, `ParametricDTMC.IsGraphPreserving.reachable_iff` |
| Definition 5 (`def:PACmodel`, L432–440) | `IsPACApprox` |
| Definition 6 & Eqs. (1)–(2) (`def:scenarioApproach`, L453–476) | `linObj`, `IsExactFeasible`, `IsExactOpt`, `IsScenarioFeasible`, `IsScenarioOpt`, `IsUniqueScenarioOpt`, `violationProb` |
| Theorem 1 (`thm:PACnumberOfSamples`, L485–492) | `scenario_pac_sample_bound` |
| Monomial count & Eqs. (3)–(4) (L513–543) | `MonomialIdx`, `card_monomialIdx`, `card_monomialIdx_eq_choose_deg`, `polyOfCoeffs`, `totalDegree_polyOfCoeffs_le`, `polyLPDomain`, `polyLPObj`, `polyLPConstraint`, `polynomial_scenario_isPACApprox` |
| Definition 7 & Eq. (5) (`def:safe region`, `eq:SafeRegion`, L553–570) | `IsSafePoint`, `IsSafeRegion`, `sampleMax`, `zero_approximation_opt_unique` |
| Lemma 1 (`lem:zeroApproximation`, L572–576) | `zero_approximation_safe`, `zero_approximation_unsafe_witness` |
| Lemma 2 (`lem:linearApproximation`, L589–594) | `linear_approximation_safe`, `linear_approximation_counterexample` |
| Definition 8 (`def:fluctuations`, L630–633) | `lpNormOn`, `IsNearInLp` |
| Lemma 3 & Eq. (6) (`lem:nearMargin`, `eq:polyUpperbound`, L635–647) | `polyUpperBound`, `near_margin_lp_bound` |
| Definition 9 & Eq. (7) (`def:fluctuationsAboveRewardLevel`, L676–683) | `ReachesRewardLevel` |
| Lemma 4 & Eq. (8) (`lem:RewardModel`, `eq:lowerboundofrewardmodel`, L686–696) | `polyMarginMax`, `reward_model_lower_bound` (sharp repair), `reward_model_literal_of_volume_one`, `reward_model_literal_counterexample_small_vol`, `reward_model_literal_counterexample_large_vol`, `not_reward_model_literal` |

## Formalization Notes

### Volume factor in Lemma 4 (`lem:RewardModel`, Eq. (8), `main.tex:686-696`, `arXiv:2304.08330`)

In `arXiv:2304.08330`, Eq. (8) of Lemma 4 (`main.tex:693`, proof at `main.tex:979-1003`) states the
sufficient condition for $\int_X f(v)\,dP(v) > \rho$ as
$$\int_X (\tilde{f}(v) - \lambda)\,dP(v) - \varepsilon \cdot |X| \cdot \max_{v \in X}(\tilde{f}(v) - \lambda) > \rho,$$
where $P$ is a probability measure over $X$ ($P(X) = 1$) and $|X| = \int_X 1\,dv$ is the Lebesgue
volume of the parameter box $X$. In the proof (`main.tex:991-1000`), the integral over the
violation region $X_2$ with $P(X_2) \le \varepsilon$ is bounded by
$\int_{X_2} (\tilde{f}(v) - \lambda)\,dP(v) \le P(X_2) \cdot \max_{v \in X}(\tilde{f}(v) - \lambda) \le \varepsilon \cdot \max_{v \in X}(\tilde{f}(v) - \lambda)$
(when the maximum is nonnegative), without an additional factor of $|X|$. Including $|X|$ causes
literal Eq. (8) to fail whenever $|X| \neq 1$:

- **Small volume ($|X| < 1$, positive maximum)**:
  `Papers.arxiv_2304_08330.reward_model_literal_counterexample_small_vol` exhibits
  $X = [0, 1/10]$ ($|X| = 1/10$), the standing uniform measure $P = \mathrm{Unif}(X)$, the
  nonnegative polynomial $f(v) = 1 - 100 v_0^2 \in [0, 1]$, $\tilde{f} \equiv 1$, $\lambda = 1/4$,
  $\varepsilon = \eta = 1/2$, and $\rho = 7/10$. All hypotheses of Definition 9 and Lemma 4 hold,
  and the left-hand side of literal Eq. (8) evaluates to $3/4 - (1/2)(1/10)(3/4) = 57/80 > 7/10$,
  yet $\int_X f\,dP = 2/3 < 7/10$.
- **Large volume ($|X| > 1$, negative maximum)**:
  `Papers.arxiv_2304_08330.reward_model_literal_counterexample_large_vol` exhibits
  $X = [0, 10]$ ($|X| = 10$), $P = \mathrm{Unif}(X)$, $f \equiv 0$, $\tilde{f} \equiv 0$,
  $\lambda = 1$, $\varepsilon = \eta = 1/2$, and $\rho = 1$. Literal Eq. (8) evaluates to
  $-1 - (1/2)(10)(-1) = 4 > 1$, yet $\int_X f\,dP = 0$.
- **Direct disproof**: `Papers.arxiv_2304_08330.not_reward_model_literal` refutes the literal
  Eq. (8) implication directly under standard Lean axioms even when restricted to positive-volume
  boxes, the standing uniform distribution, nonnegative integrable functions, and nonnegative
  thresholds.
- **Sharp repair and unit-volume corollary**:
  `Papers.arxiv_2304_08330.reward_model_lower_bound` removes the spurious $|X|$ factor,
  establishing that
  $$\int_X (\tilde{f}(v) - \lambda)\,dP(v) - \varepsilon \cdot \max_{v \in X}(\tilde{f}(v) - \lambda) > \rho \implies \int_X f(v)\,dP(v) > \rho$$
  holds with confidence at least $1 - \eta$ for every probability measure $P$ supported on $X$,
  every $\varepsilon \in (0, 1]$, and both signs of $\max_{v \in X}(\tilde{f}(v) - \lambda)$.
  `Papers.arxiv_2304_08330.reward_model_literal_of_volume_one` recovers literal Eq. (8) verbatim
  whenever $|X| = 1$.

## Upstream Libraries Reused

- **Cslib**: `Cslib.Probability.MarkovChain` (`MarkovChain`, `DTMC.toMarkovChain`).
- **TauCeti**:
  - `TauCeti.Probability.Kernel.PMF` (`ProbabilityTheory.Kernel.ofPMF`)
  - `TauCeti.Probability.Process.MarkovChain` (`TauCeti.Probability.markovChainLaw`,
    `TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton`)
  - `TauCeti.MeasureTheory.Measure.Moments.CompactSupport`
    (`TauCeti.Measure.ext_of_forall_integral_pow_eq_of_support`)
  - `TauCeti.MeasureTheory.Constructions.Pi`
    (`MeasureTheory.Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm`)
  - `TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport`
    (`MeasureTheory.Measure.exists_subset_measure_eq_of_nullSingleton`)
- **Mathlib**: multivariate polynomials (`MvPolynomial`), Lebesgue and Bochner integration,
  `eLpNorm` triangle inequality (`eLpNorm_add_le`), product probability measures (`Measure.pi`),
  compactness and convex analysis.
