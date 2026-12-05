# `arxiv-2302.10408`: Scenario-based Optimization Models for Power Grid Resilience to Extreme Flooding Events

Lean 4 (`v4.36.0`, `module` system) formalization of Ashutosh Shukla, Erhan Kutanoglu, and John J. Hasenbein, *Scenario-based Optimization Models for Power Grid Resilience to Extreme Flooding Events*, `arXiv:2302.10408` (`v1`, submitted 2023-02-20).

## Source & Attribution

- **Title**: *Scenario-based Optimization Models for Power Grid Resilience to Extreme Flooding Events*
- **Author(s)**: Ashutosh Shukla, Erhan Kutanoglu, John J. Hasenbein
- **Copyright**: Copyright © 2023 Ashutosh Shukla, Erhan Kutanoglu, John J. Hasenbein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10408 (`arXiv:2302.10408`, submitted 2023-02-20 / `v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, formulations, theorems, non-vacuity witnesses, and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms or imported megatheorems. All declarations live strictly inside `namespace Papers.arxiv_2302_10408`.

- **Formalized mathematical content**: All mathematical optimization formulations (`SO`, `RO`, epigraph reformulation, `EV`, `WS`, `TDM_SO`, `TDM_RO`, and minimum zero-shed budget), big-$M$ equivalences and tightening bounds, relatively complete recourse, second-stage existence by compactness, multi-year scaling invariance, analytical inequalities (`WS <= SO <= EEV`, `SO <= RO`, `EVPI >= 0`, `VSS >= 0`, `TDM_SO <= TDM_RO`, and uncertain-probability bounds), equality characterizations, budget antitonicity and convergence at zero/high budgets, parametric $\omega$-monotonicity and the quick-rule budget decomposition, a concrete multi-bus/multi-substation/multi-scenario strict-separation witness (`joint_strict_witness`), and four compiling counterexamples documented in [Formalization Notes](#formalization-notes).
- **Empirical content outside scope**: The numerical Texas Gulf Coast case study in Section 4 (`case.tex`) and empirical MIP-gap / runtime / Gurobi solution plots in Section 5 (`results.tex`)—including NOAA SLOSH/MEOW storm-surge map generation, EEQV reduction of the ACTIVSg2000 grid (`1250 -> 362` substations, `2000 -> 663` buses), HIFLD coordinate remapping, and numerical figures—are empirical case-study data rather than general mathematical theorems and are not formalized.

## Canonical Upstream Carriers Reused

- `PaperLib.Optimization.StochasticProgramming.Basic`: `Optimization.IsProbWeights`, `Optimization.recourseObjective`, `Optimization.recourseOptVal`, `Optimization.waitAndSeeVal`, `Optimization.evpi`, `Optimization.scenarioExpectation`, `Optimization.mvpObjective`, `Optimization.IsMVPOptimal`, `Optimization.expectedValueProblemVal`, `Optimization.eevVal`, `Optimization.vss`, `Optimization.twoStageObjective`, `Optimization.waitAndSeeWithCostVal`, and generic stochastic-programming bounds (`waitAndSeeVal_le_recourseOptVal`, `evpi_nonneg`, `recourseOptVal_le_eevVal`, `vss_nonneg`, `recourseOptVal_antitone`, `waitAndSeeWithCostVal_le_sInf_twoStageObjective`).
- `PaperLib.Optimization.IntegerProgramming.BlockFixing`: `Optimization.IsBinary`.
- `PaperLib.Optimization.Benders.Basic`: `Optimization.sInf_eq_value_of_isMinOn`, `Optimization.csInf_le_csInf_of_relaxation`.
- `PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF`: `ElectricalNetwork.directedIncidenceMatrix`, `ElectricalNetwork.lineSusceptanceMatrix`, `ElectricalNetwork.sum_directedIncidenceMatrix_mulVec`, `ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2302_10408.lean](Papers/arxiv_2302_10408/) | Top-level module re-exporting all six submodules |
| [GridModel.lean](Papers/arxiv_2302_10408/GridModel.lean) | `SubstationGrid`, `IsValidGrid`, `HardeningPlan`, `PowerFlowDispatch`, big-$M$ & indicator recourse feasibility, incidence/susceptance matrix bridges |
| [RecourseAndBigM.lean](Papers/arxiv_2302_10408/RecourseAndBigM.lean) | Big-$M$ linking & phase-angle equivalences, sharpness of $W_i$ and $\min(H_i, W_i) + \tfrac{1}{2}$, tightening $H_i \mapsto \min(H_i, W_i)$, relatively complete recourse, second-stage attainment, zero-shed dispatch equivalence |
| [StochasticAndRobust.lean](Papers/arxiv_2302_10408/StochasticAndRobust.lean) | `SO` & `RO` attainment, epigraph reformulation, multi-year scaling invariance, $L_{\mathcal{SO}}^* \le L_{\mathcal{SO}}(x_{\mathcal{R}}) \le L_{\mathcal{RO}}(x_{\mathcal{R}})$ + equality characterizations, uncertain-probability hedging |
| [WaitAndSeeAndTDM.lean](Papers/arxiv_2302_10408/WaitAndSeeAndTDM.lean) | Wait-and-See (`wsOptVal`), Expected Value Problem (`evpOptVal`), `gridEvpi`, `gridVss`, tightening invariance of optima, `TDM_SO` and `TDM_RO` attainment, epigraph equivalence, `TDM_SO <= TDM_RO` |
| [BudgetAndParametric.lean](Papers/arxiv_2302_10408/BudgetAndParametric.lean) | Budget antitonicity, zero-budget collapse (`EVPI = VSS = 0` and SO/RO distribution coincidence), minimum zero-shed budget equivalence, high-budget zero shed, parametric $\omega$-monotonicity, quick-rule decomposition |
| [WitnessesAndErrata.lean](Papers/arxiv_2302_10408/WitnessesAndErrata.lean) | Joint non-degenerate strict-separation witness `joint_strict_witness` and four compiling counterexamples for [Formalization Notes](#formalization-notes) |

## Source Correspondence

| Compiled Source Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| `model.tex:65-109` (Notation: sets, parameters, variables) | `SubstationGrid`, `IsValidGrid`, `floodedSubstations`, `floodedSubstationFinset`, `maxFloodHeight`, `HardeningPlan`, `PowerFlowDispatch` | `GridModel` |
| `model.tex:118-124` (Eqs. (1a)–(1b), `SO` problem & objective) | `soObjective`, `soOptVal`, `exists_optimal_so` | `StochasticAndRobust` |
| `model.tex:130-136` (Eqs. (2a)–(2b), budget & hardening-cap constraints) | `hardeningCost`, `IsUnbudgetedHardening`, `IsFirstStageFeasible`, `unbudgetedHardeningSet`, `firstStageFeasibleSet`, `firstStageFeasibleSet_finite` | `GridModel` |
| `model.tex:140-183` (Eqs. (3a)–(3n), second-stage DC-OPF recourse) | `totalLoadShed`, `IsBigMLinkingFeasible`, `IsBaseDispatchFeasible`, `IsBigMDispatchFeasible`, `IsBigMRecourseFeasible`, `recourseBigMVal`, `exactBusOp`, `IsExactDispatchFeasible`, `IsIndicatorRecourseFeasible`, `recourseIndicatorVal`, `netOutflow_eq_neg_directedIncidenceMatrix_mulVec`, `sum_genPower_eq_sum_loadServed`, `branchFlow_eq_lineSusceptanceMatrix_mulVec` | `GridModel` |
| `model.tex:196-207` (Eqs. (4a)–(4b), (5), `RO` problem & epigraph reformulation) | `roObjective`, `roOptVal`, `exists_optimal_ro`, `IsROEpigraphFeasible`, `epigraphOptVal`, `roOptVal_eq_epigraphOptVal`, `isMinOn_roObjective_iff_epigraph` | `StochasticAndRobust` |
| `model.tex:211` (Relatively complete recourse & recourse bounds) | `zeroFlowDispatch_isIndicatorRecourseFeasible`, `relatively_complete_recourse_bigM`, `recourseIndicatorVal_nonneg`, `recourseIndicatorVal_le_sum_load`, `exists_optimal_recourseIndicator` | `RecourseAndBigM` |
| `model.tex:214-218` (Tightening $H_i \mapsto \min(H_i, W_i)$ & big-$M$ linking bounds) | `tightenGrid`, `tightenHardeningPlan`, `tightenHardeningPlan_isUnbudgetedHardening`, `hardeningCost_tightenHardeningPlan_le`, `recourseIndicatorVal_tightenHardeningPlan`, `isBigMLinkingFeasible_iff_eq_exactBusOp`, `not_isBigMLinkingFeasible_of_lt_maxFloodHeight`, `not_isBigMLinkingFeasible_of_lt_hardening_add_half` | `GridModel`, `RecourseAndBigM` |
| `model.tex:214-218` (Tightening invariance of `SO`, `RO`, `WS` optima) | `soOptVal_tightenGrid`, `roOptVal_tightenGrid`, `wsOptVal_tightenGrid` | `WaitAndSeeAndTDM` |
| `model.tex:219` (Phase-angle big-$M$ equivalence and $2\pi B_r \le F_r + 2\pi B_r$) | `isBigMDispatchFeasible_iff_isExactDispatchFeasible`, `isBigMRecourseFeasible_iff_isIndicatorRecourseFeasible`, `recourseBigMVal_eq_recourseIndicatorVal`, `two_pi_susceptance_le_thermalLimit_add`, `erratum_angle_bigM_not_minimal` | `RecourseAndBigM`, `WitnessesAndErrata` |
| `model.tex:224-235` (Eqs. (6)–(7), multi-year disaster cost & scaling invariance) | `dmSO`, `dmRO`, `isMinOn_smul_soObjective_iff`, `isMinOn_smul_roObjective_iff` | `StochasticAndRobust` |
| `model.tex:236-251` (Eqs. (8b), (8d), `SO`/`RO` inequality & tightest upper bound) | `soOptVal_le_soObjective`, `soOptVal_eq_soObjective_iff_isMinOn`, `soObjective_le_roObjective`, `soObjective_eq_roObjective_iff_forall_pos`, `soObjective_eq_roObjective_iff_all_equal`, `soOptVal_le_roOptVal`, `dmSO_le_dmRO`, `roOptVal_tightest_upper_bound`, `erratum_eq_equal_load_shed_requires_pos_prob` | `StochasticAndRobust`, `WitnessesAndErrata` |
| `model.tex:254-261` (Total disaster management `TDM_SO` & `TDM_RO`) | `tdmSOObjective`, `tdmSOVal`, `exists_optimal_tdmSO`, `waitAndSeeWithCostVal_le_tdmSOVal`, `tdmROObjective`, `IsTDMROEpigraphFeasible`, `tdmROVal`, `exists_optimal_tdmRO_plan`, `tdmROVal_eq_sInf_tdmROObjective`, `tdmSOVal_le_tdmROVal` | `WaitAndSeeAndTDM` |
| `results.tex:12` (Minimum zero-shed budget, `SO`/`RO` coincidence, high-budget zero shed) | `IsZeroShedDispatchFeasible`, `IsZeroShedPlan`, `minZeroShedBudget`, `recourseIndicatorVal_eq_zero_iff_exists_zeroShed`, `soOptVal_eq_zero_iff_exists_zeroShed`, `roOptVal_eq_zero_iff_exists_zeroShed`, `soOptVal_eq_zero_iff_roOptVal_eq_zero`, `sInf_zeroShedBudget_so_eq_minZeroShedBudget`, `sInf_zeroShedBudget_ro_eq_minZeroShedBudget`, `high_budget_zero_load_shed`, `maxFloodHardeningPlan_isZeroShedPlan` | `RecourseAndBigM`, `BudgetAndParametric` |
| `results.tex:12-28` (Budget antitonicity & warm-start feasibility monotonicity) | `firstStageFeasibleSet_mono`, `soOptVal_antitone`, `roOptVal_antitone`, `wsOptVal_antitone` | `GridModel`, `BudgetAndParametric` |
| `results.tex:54-65` (Eq. (11), Expected Value Problem, `WS`, `EVPI`, `VSS`) | `floodProfile`, `meanFloodScenario`, `gridRecourseProfile`, `wsOptVal`, `gridEvpi`, `evpOptVal`, `gridEevVal`, `gridVss`, `exists_optimal_evp`, `wsOptVal_le_soOptVal`, `gridEvpi_nonneg`, `soOptVal_le_gridEevVal`, `gridVss_nonneg`, `wsOptVal_le_soOptVal_le_gridEevVal`, `erratum_ev_fractional_mean_bigM_infeasible` | `WaitAndSeeAndTDM`, `WitnessesAndErrata` |
| `results.tex:69` (Zero-budget collapse of `WS`, `SO`, `EEV`, `EVPI`, `VSS`) | `zero_budget_convergence`, `height_eq_zero_of_budget_zero` | `BudgetAndParametric` |
| `results.tex:116` (Section 5.2, $\omega$-invariance, monotonicity, saturation, quick rule) | `tdmSO_omega_invariance`, `tdmSO_budget_eq_zero_at_omega_zero`, `tdmSO_budget_le_minZeroShedBudget`, `exists_omega_threshold_minZeroShedBudget`, `tdmSO_hardeningCost_mono_of_lt`, `tdmRO_hardeningCost_mono_of_lt`, `tdmSOVal_le_omega_mul_soOptVal_add_budget`, `tdmSOVal_eq_sInf_budget`, `tdmROVal_eq_sInf_budget`, `erratum_opti_budget_discrete_omega` | `BudgetAndParametric`, `WitnessesAndErrata` |
| `results.tex:135-138` (Section 5.3, hedging under shifting probabilities) | `roObjective_eq_sSup_soObjective`, `uncertain_prob_expected_shed_le_roOptVal`, `uncertain_prob_dm_cost_le_dmRO` | `StochasticAndRobust` |
| `results.tex:139-145` (Zero-budget coincidence of `SO` and `RO` load-shed distributions) | `zero_budget_so_ro_load_shed_coincide` | `BudgetAndParametric` |
| Joint non-vacuity across all standing hypotheses | `witnessGrid`, `witnessΔ`, `witnessProb`, `joint_strict_witness` (`0 < L_WS^* < L_SO^* < L_SO(\bar{x}) < L_RO^*`) | `WitnessesAndErrata` |

## Formalization Notes

Four minor edge-case statement discrepancies in `arXiv:2302.10408` were identified during formalization, verified with compiling counterexamples in `WitnessesAndErrata.lean`, and documented below:
1. `2 * \pi * B_r` already enforces exact phase-angle equivalence, so `F_r + 2 * \pi * B_r` is not minimal when `F_r > 0` (`model.tex:219`).
2. Equality `L_SO(x_R) = L_RO(x_R)` in Eq. (8d) requires `p_k > 0` for all `k` (`model.tex:251`).
3. Fractional mean flood levels `meanFloodScenario` render the big-$M$ linking constraints infeasible for all `(M_1, M_2)`, motivating exact indicator recourse in Eq. (11) (`results.tex:57`).
4. Discrete first-stage decisions preclude arbitrary intermediate real budget attainment and uniqueness of optimal `\omega` in `TDM_SO` (`results.tex:116`).

This section records these four minor statement discrepancies between the compiled TeX of Ashutosh Shukla, Erhan Kutanoglu, and John J. Hasenbein, *Scenario-based Optimization Models for Power Grid Resilience to Extreme Flooding Events* (`arXiv:2302.10408`, `v1`, submitted 2023-02-20), and their exact mathematical hypotheses, together with Lean 4 counterexamples compiled under standard Lean axioms in [WitnessesAndErrata.lean](Papers/arxiv_2302_10408/WitnessesAndErrata.lean).

### Summary

| # | Compiled source location | Informal claim | Formal discrepancy & repair | Lean counterexample |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `model.tex:219` (Eqs. (3j)–(3k), phase-angle constraints) | Smallest big-$M$ for phase-angle constraints is $F_r + 2\pi B_r$ | $2\pi B_r$ already gives exact equivalence whenever $B_r \ge 0$, so $F_r + 2\pi B_r$ is strictly larger than minimal whenever $F_r > 0$ | `erratum_angle_bigM_not_minimal` |
| 2 | `model.tex:251` (Eq. (8d), `SO`/`RO` equality) | $L_{\mathcal{SO}}(x_{\mathcal{R}}) = L_{\mathcal{RO}}(x_{\mathcal{R}})$ iff load shed is equal across all scenarios | Equality holds iff load shed equals $L_{\mathcal{RO}}(x_{\mathcal{R}})$ on scenarios with $p_k > 0$; zero-probability scenarios are unconstrained | `erratum_eq_equal_load_shed_requires_pos_prob` |
| 3 | `results.tex:57` (Eq. (11), Expected Value Problem) | Expected value problem $\min_{x \in \mathcal{X}} \mathcal{L}(x, \bar{k})$ evaluated using the second-stage recourse function at mean flood heights $\bar{\delta}_i$ | Big-$M$ linking constraints Eqs. (3b)–(3c) become infeasible for all $(M_1, M_2)$ when $0 < \bar{\delta}_i - x_i < 1/2$; exact indicator recourse stays well-posed | `erratum_ev_fractional_mean_bigM_infeasible` |
| 4 | `results.tex:116` (Section 5.2, optimal budget) | For every budget in $(0, I_{\text{zero}})$, a unique $\omega$ makes that budget `TDM_SO`-optimal | Discreteness of $(y, x)$ creates unattained intermediate budgets (violating existence) and non-degenerate intervals of optimal $\omega$ for realized discrete budgets (violating uniqueness) | `erratum_opti_budget_discrete_omega` |

---

### 1. Phase-angle big-$M$ minimality (`model.tex`, Section 3.6, line 219)

- **Source text (`model.tex:219`)**: "Finally, we can also tighten constraints (3j) and (3k). For both sets of constraints, the smallest value of $M$ is $F_r + 2 \pi B_r$."
- **Analysis**: In Eqs. (3j) and (3k),
  $$B_r(\alpha_{\lambda(r)} - \alpha_{\mu(r)}) - e_r \in [M(z_{\lambda(r)} + z_{\mu(r)} - 2), \, -M(z_{\lambda(r)} + z_{\mu(r)} - 2)].$$
  When $z_{\lambda(r)} = z_{\mu(r)} = 1$, the big-$M$ offset vanishes and exact DC Ohm's law $B_r(\alpha_{\lambda(r)} - \alpha_{\mu(r)}) = e_r$ is enforced regardless of $M$. When either endpoint bus is flooded ($z_{\lambda(r)} = 0$ or $z_{\mu(r)} = 0$), the branch capacity constraints (3h)–(3i) force $e_r = 0$, while Eq. (3m) gives $|\alpha_{\lambda(r)} - \alpha_{\mu(r)}| \le 2\pi$. Hence $|B_r(\alpha_{\lambda(r)} - \alpha_{\mu(r)}) - e_r| \le 2\pi B_r$ whenever $B_r \ge 0$, so any $M_r \ge 2\pi B_r$ already yields exact equivalence (`isBigMDispatchFeasible_iff_isExactDispatchFeasible` in [RecourseAndBigM.lean](Papers/arxiv_2302_10408/RecourseAndBigM.lean)). The paper's constant $F_r + 2\pi B_r$ is sufficient (`two_pi_susceptance_le_thermalLimit_add`), but strictly larger than minimal whenever $F_r > 0$.
- **Lean witness**: `erratum_angle_bigM_not_minimal` in [WitnessesAndErrata.lean](Papers/arxiv_2302_10408/WitnessesAndErrata.lean) exhibits a valid 2-bus, 1-branch grid with $B_0 = 1$, $F_0 = 1$, and `mAngle 0 = 2 * Real.pi < F_0 + 2 * Real.pi * B_0` for which `IsBigMDispatchFeasible` and `IsExactDispatchFeasible` coincide identically.

### 2. Positivity hypothesis in Eq. (8d) (`model.tex`, Section 3.6, line 251)

- **Source text (`model.tex:251`)**: "...with Equation (8b) holding at equality if and only if $x_{\mathcal{R}}$ is optimal for SO and Equation (8d) holding at equality if and only if load shed values are equal across all the scenarios."
- **Analysis**: Because $L_{\mathcal{SO}}(x_{\mathcal{R}}) = \sum_{k \in \mathcal{K}} p_k \mathcal{L}(x_{\mathcal{R}}, k)$ ignores any scenario $k$ carrying probability weight $p_k = 0$, equality $L_{\mathcal{SO}}(x_{\mathcal{R}}) = L_{\mathcal{RO}}(x_{\mathcal{R}})$ holds for general probability weights (`IsProbWeights p`) if and only if $\mathcal{L}(x_{\mathcal{R}}, k) = L_{\mathcal{RO}}(x_{\mathcal{R}})$ on the positive-probability support $\{k : p_k > 0\}$ (`soObjective_eq_roObjective_iff_forall_pos` in [StochasticAndRobust.lean](Papers/arxiv_2302_10408/StochasticAndRobust.lean)). Under the additional standing hypothesis $\forall k,\, p_k > 0$, this characterizes equality of load shed across all scenarios (`soObjective_eq_roObjective_iff_all_equal`). A parallel strict-positivity assumption is also required for the minimum zero-shed budget equivalence between `SO` and `RO` (`soOptVal_eq_zero_iff_roOptVal_eq_zero` in [BudgetAndParametric.lean](Papers/arxiv_2302_10408/BudgetAndParametric.lean), corresponding to `results.tex:12`).
- **Lean witness**: `erratum_eq_equal_load_shed_requires_pos_prob` in [WitnessesAndErrata.lean](Papers/arxiv_2302_10408/WitnessesAndErrata.lean) constructs a valid 1-substation, 1-bus, 2-scenario grid with $p = (1, 0)$ and $\Delta = (1, 0)$ where `soObjective = roObjective = 1` at the zero hardening plan, despite `gridRecourse 0 = 1` and `gridRecourse 1 = 0`.

### 3. Fractional mean flood heights in Eq. (11) (`results.tex`, Section 5.1, lines 54–57)

- **Source text (`results.tex:54–57`)**: Defines the expected-value problem $L_{\mathcal{EV}}^* = \min_{x \in \mathcal{X}} \mathcal{L}(x, \bar{k})$, where $\bar{k}$ replaces scenario flood heights with their mean $\bar{\delta}_i = \sum_{k \in \mathcal{K}} p_k \Delta_{ik}$ and $\mathcal{L}$ is the recourse function introduced in Section 3.4 (`model.tex:140–148`).
- **Analysis**: In Section 3.4, $\mathcal{L}(x, k)$ uses the big-$M$ linking constraints (3b) and (3c),
  $$(1 - z_j) M_1 \ge \delta_{\theta(j)} - x_{\theta(j)}, \qquad 2 z_j M_2 \ge 1 - 2(\delta_{\theta(j)} - x_{\theta(j)}),$$
  whose validity relies on $\delta_i - x_i \in \mathbb{Z}$ (`model.tex:214`). When $\delta_i = \bar{\delta}_i$ is fractional with $0 < \bar{\delta}_i - x_i < 1/2$, both right-hand sides are strictly positive simultaneously, so $z_j = 1$ violates the first inequality and $z_j = 0$ violates the second, rendering the big-$M$ constraints infeasible for every choice of $(M_1, M_2)$. Formalizing the second-stage recourse via exact threshold indicators (`IsIndicatorRecourseFeasible` in [GridModel.lean](Papers/arxiv_2302_10408/GridModel.lean)) preserves exact equality with big-$M$ recourse on all integer scenarios (`recourseBigMVal_eq_recourseIndicatorVal`) while keeping $\mathcal{L}(x, \bar{k})$ well-posed and feasible for arbitrary real mean flood profiles.
- **Lean witness**: `erratum_ev_fractional_mean_bigM_infeasible` in [WitnessesAndErrata.lean](Papers/arxiv_2302_10408/WitnessesAndErrata.lean) constructs a valid 1-substation, 2-scenario grid with $\Delta = (0, 1)$, $p = (3/4, 1/4)$, and $x = 0$, giving `meanFloodScenario = 1/4`, where no `(mLink1, mLink2, busOp)` with binary `busOp 0` satisfies both linking constraints while `IsIndicatorRecourseFeasible` holds.

### 4. Existence and uniqueness of $\omega$ for arbitrary budgets in `TDM_SO` (`results.tex`, Section 5.2, line 116)

- **Source text (`results.tex:116`)**: "It is further apparent that the optimal investment budget for substation hardening increases monotonically from 0 to \$71.35M with the increase in the value of $\omega$. Therefore, for any investment budget value between 0 and \$71.35M, there exists a unique $\omega$ for which the corresponding budget is optimal."
- **Analysis**: Optimal hardening expenditure in $TDM_{\mathcal{SO}}(\omega)$ indeed increases monotonically in $\omega$ (`tdmSO_hardeningCost_mono_of_lt` in [BudgetAndParametric.lean](Papers/arxiv_2302_10408/BudgetAndParametric.lean)). However, because first-stage decisions $(y, x)$ are discrete (`model.tex:59, 101–102`), only finitely many hardening budgets are feasible:
  1. *Existence*: any real budget $b \in (0, \text{minZeroShedBudget})$ not attained as `hardeningCost` of a discrete hardening plan cannot be optimal for any $\omega \ge 0$.
  2. *Uniqueness*: each realized optimal discrete plan minimizes the affine function $\omega \mapsto \omega \, L_{\mathcal{SO}}(x) + \text{cost}(x)$ across a closed interval $[\omega_-, \omega_+]$; when the lower-envelope slope switches strictly across distinct plans, that budget is optimal on a non-degenerate interval of positive length rather than at a single $\omega$.
- **Lean witness**: `erratum_opti_budget_discrete_omega` in [WitnessesAndErrata.lean](Papers/arxiv_2302_10408/WitnessesAndErrata.lean) constructs a valid 1-substation, 2-scenario grid with $f = 2$, $v = 1$, $H = 2$, $\Delta = (1, 2)$, $p = (5/6, 1/6)$, and `minZeroShedBudget = 4`, proving both that $1 \in (0, 4)$ is never attained as the cost of any $TDM_{\mathcal{SO}}$-optimal plan for any $\omega \ge 0$ and that `plan3` with interior cost $3 \in (0, 4)$ is $TDM_{\mathcal{SO}}$-optimal for every $\omega \in [4, 6]$.
