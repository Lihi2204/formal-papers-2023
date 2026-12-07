module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gokberk Yaylali, Dionysios S. Kalogerias,
   "Stochastic Resource Allocation via Dual Tail Waterfilling", arXiv:2312.01251 (v2),
   https://arxiv.org/abs/2312.01251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01251.Formulation
public import Papers.arxiv_2312_01251.OptimalPolicy
public import Papers.arxiv_2312_01251.Interchangeability
public import Papers.arxiv_2312_01251.Duality
public import Papers.arxiv_2312_01251.OptimalVaR
public import Papers.arxiv_2312_01251.CoupledVaRSubproblem
public import Papers.arxiv_2312_01251.DualDescent
public import Papers.arxiv_2312_01251.SpecializationsAndNetwork

/-!
# Stochastic Resource Allocation via Dual Tail Waterfilling (`arXiv:2312.01251v2`)

This module is the top-level entry point for the Lean 4 formalization of:

* **Authors**: Gokberk Yaylali and Dionysios S. Kalogerias
* **Title**: *Stochastic Resource Allocation via Dual Tail Waterfilling*
* **Source**: `arXiv:2312.01251v2` (https://arxiv.org/abs/2312.01251)

All definitions, lemmas, propositions, theorems, repairs, and counterexamples in this
formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2312_01251`. Several claims in the source preprint are refuted on
their intended domains (disproofs under all standing hypotheses for Theorem 2 on the
re-optimized coupled $t$-subproblem, Eq. (31), and Eq. (33); boundary/exponent repairs for
Eq. (25) and Eq. (37)); see `Papers/arxiv-2312.01251/README.md` (`## Refuted Key Results` and
`## Formalization Notes`).

## Section-to-Module Mapping

* **Section II — Problem Formulation** (`Papers.«arxiv-2312.01251».Formulation`):
  - Instantaneous link transmission rate `instRate` and concavity `concaveOn_instRate`.
  - Upper-tail cost and lower-tail reward CV@R (`cvarCost`, `cvarReward`), bridged to
    `ProbabilityTheory.rvExpectedShortfall`, `ProbabilityTheory.rvTailCVaR`, and
    `ProbabilityTheory.IsCoherentRiskMeasure`, including $\alpha \to 0^+$ $\mathrm{ess\,sup}$ limits
    (Eq. (4)).
  - Joint implicit/explicit primal problems (`IsPrimalFeasibleCVaR`, `IsPrimalFeasibleExplicit`),
    Lagrangian (`lagrangian`), dual function (`dualFunction`), dual optimal value
    (`dualOptimalValue`), pointwise weak duality (`primal_le_lagrangian`), and separable algebraic
    decomposition (`policySubproblemObj`, `lagrangian_eq_separable`, `separableDualObjective`).
* **Section III-A — Theorem 1: CV@R-Optimal Policy** (`Papers.«arxiv-2312.01251».OptimalPolicy`):
  - Heaviside step subgradient analysis (`heavisideStepWith`, `policySubgradient`,
    `maxSubgradientAtZero`), **Theorem 1** (`isMaxOn_policySubproblemObj_optimalPolicyFormula`,
    `isMaxOn_policySubproblemObj_optimalPolicy`, `eq_optimalPolicyFormula_of_isMaxOn`), and
    risk-neutral waterfilling recovery (`riskNeutralPolicy`,
    `eventually_optimalPolicyFormula_one_eq_riskNeutralPolicy`).
* **Eq. (10) Interchangeability Principle** (`Papers.«arxiv-2312.01251».Interchangeability`):
  - Global extension to $h = 0$ (`isMaxOn_policySubproblemObj_optimalPolicyFormula_all`),
    unconditional finite-measure integrability, full interchangeability equality
    `dualFunction_eq_sSup_separableDualObjective`, `bddAbove_t_subproblem_of_mem_Ioo`, and
    decoupled additive decomposition (`dualFunction_eq_add_sSup_subproblems`).
* **Section II — Convexity & Slater Strong Duality** (`Papers.«arxiv-2312.01251».Duality`):
  - Joint feasibility convexity (`convex_isPrimalFeasibleCVaR`, `convex_isPrimalFeasibleExplicit`),
    dual domain/function convexity (`convex_dualDomain`, `convexOn_dualFunction`), and Slater
    strong duality (`HasPrimalSlaterCVaR`, `exists_dual_attainment_of_slater`,
    `primalOptimalValueCVaR_eq_dualOptimalValue_of_slater`, bridging
    `PaperLib.Optimization.Convex.SlaterDuality`).
* **Section III-B — Optimal VaR, Outage CDF & Fixed-Policy Optimality**
  (`Papers.«arxiv-2312.01251».OptimalVaR`):
  - Closed-form optimal VaR (`optimalVaRFromQuantile`, `optimalVaR`) and canonical Rayleigh quantile
    bridge on `ProbabilityTheory.rayleighMeasure` (`optimalVaR_rayleighMeasure_eq`).
  - Eq. (25) outage CDF boundary counterexample (`rateOutageCdfFormula_ne_cdf_at_max_rayleigh`)
    and repaired all-$r$ identity (`rateOutageCdfFormulaRepaired`,
    `cdf_map_instRate_optimalPolicyFormula_eq_repaired`).
  - Fixed-policy uncapped waterfilling Theorem 2 optimality (`varSubgradient`,
    `exists_varSubgradient_cdf_eq_zero_optimalVaR`,
    `isMaxOn_fixedWaterfillingSubproblemObj_optimalVaR`).
* **Section III-B — Coupled VaR Subproblem & Theorem 2 Refutation**
  (`Papers.arxiv_2312_01251.CoupledVaRSubproblem`):
  - Joint concavity (`concaveOn_policySubproblemObj_prod`, `concaveOn_coupledVarSubproblemObj`),
    exact repaired envelope supergradient (`coupledVarSubgradient`,
    `coupledVarSubgradient_of_pos_eq`), standing non-vacuity
    (`standingHypotheses_theorem2_nonvacuous`), and universal refutation of Theorem 2 on
    `coupledVarSubproblemObj` (`coupledVarSubproblemObj_lt_at_optimalVaR_example`,
    `not_theorem2_optimalVaR_isMaxOn_coupledVarSubproblemObj`), plus `IsOptimalRiskErgodicRate`.
* **Section III-C & Algorithm 1 — Dual Descent & Refutations**
  (`Papers.arxiv_2312_01251.DualDescent`):
  - Stochastic dual subgradients (`dualSubgradientLambda`, `dualSubgradientMu`), projected updates
    (`dualUpdateLambda`, `dualUpdateMu`), expectation unbiasedness (`integral_dualSubgradientMu_eq`,
    `integral_dualSubgradientLambda_joint_eq`), and Algorithm 1 step operator (`dtwStep`).
  - Repaired convex subgradient theorem (`repaired_dualFunction_subgradient_of_isMaxOn`), standing
    non-vacuity (`standingHypotheses_dtw_nonvacuous`), and universal refutations of Eq. (31)
    (`not_dtwDualSurrogate_inf_eq_dualOptimalValue`) and Eq. (33)
    (`not_integral_dualSubgradient_subgradient_dtwDualSurrogate`,
    `not_integral_dualSubgradient_subgradient_dualFunction`).
* **Sections III-D & IV — Utilities, Weibull Fading & 3-Terminal Network**
  (`Papers.arxiv_2312_01251.SpecializationsAndNetwork`):
  - Sumrate (`sumrateUtility`) and proportional fairness (`propFairnessUtility`) concavity and
    rate optimality (`isOptimalRiskErgodicRate_propFairness`).
  - Weibull fading specialization (`optimalVaR_weibullMeasure_eq`), Eq. (37) disproof
    (`optimalVaR_weibullMeasure_ne_displayed_of_kappa_one`), and Section IV Table I 3-terminal
    Rayleigh network joint non-vacuity (`table1_rayleigh_network_joint_nonvacuity`).
-/

@[expose] public section

namespace Papers.arxiv_2312_01251

end Papers.arxiv_2312_01251
