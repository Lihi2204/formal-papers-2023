module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Belyak, Steven A. Gabriel, Nikolay
   Khabarov, Fabricio Oliveira, "Renewable Energy Expansion under Taxes and Subsidies: A
   Transmission Operator's Perspective", arXiv:2302.10562v5, https://arxiv.org/abs/2302.10562v5,
   DOI: https://doi.org/10.1016/j.jclepro.2024.141955. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10562.BilevelMPEC

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Policy Comparative Statics, Uncongested Pricing, and Experimental Setups

Formalizes four analytical and applied extensions of the stochastic multi-period electricity
market and transmission expansion model (`arXiv:2302.10562v5`, Belyak, Gabriel, Khabarov, and
Oliveira):

1. **Connected-network uncongested uniform nodal pricing**: linking active transmission topology
   (`expandedLineGraph`) to lower-level KKT shadow prices and inverse-demand prices.
2. **VRE investment incentive comparative statics** (`Sections 2.1` and `4.3`): feasibility
   monotonicity, exact welfare difference formula, centralized and bi-level optimal welfare
   monotonicity, and revealed-preference VRE investment monotonicity under `applyVREIncentive`
   and percentage-scaled `applyVREIncentivePct`.
3. **Carbon-tax comparative statics** (`Sections 2.1`, `4.4`, `5`, and `Appendix D`): feasibility
   invariance, exact welfare difference formula, centralized and bi-level optimal welfare
   antitonicity, revealed-preference generation antitonicity under `withCarbonTax`, and Nordic
   emission-factor per-ton carbon tax scaling.
4. **Discrete upper-level enumeration and case-study setups** (`Section 4`, `Section 5`,
   `Appendix A`, and `Appendix D`): discrete grid lower bound on bi-level optimality,
   upper-triangular edge indexing and symmetric plans on `Fin 5` (`4^10 = 1,048,576` plans),
   Nordic cluster scenario weights, Nordic conventional CO2 emission factors and carbon tax
   rates, and the illustrative three-node system parameters with standing-predicate and existence
   proofs.

## Main declarations

- Uncongested pricing: `theta_eq_of_expandedLineGraph_reachable_uncongested`,
  `invDemandPrice_eq_of_expandedLineGraph_connected_uncongested`.
- VRE incentives: `isLowerFeasible_applyVREIncentive_mono`,
  `isCentralFeasible_applyVREIncentive_mono`, `centralWelfare_applyVREIncentive_diff`,
  `centralWelfare_applyVREIncentive_le`, `centralWelfare_le_of_vreIncentive_mono`,
  `upperWelfare_le_of_vreIncentive_mono`, `sum_vreIncentive_diff_vreExp_le`,
  `isLowerFeasible_applyVREIncentivePct_mono`, `isCentralFeasible_applyVREIncentivePct_mono`,
  `centralWelfare_applyVREIncentivePct_diff`, `upperWelfare_le_of_vreIncentivePct_mono`.
- Carbon taxes: `isLowerFeasible_withCarbonTax_iff`, `isCentralFeasible_withCarbonTax_iff`,
  `centralWelfare_withCarbonTax_diff`, `centralWelfare_le_of_carbonTax_anti`,
  `upperWelfare_le_of_carbonTax_anti`, `sum_prob_carbonTax_diff_convGen_antitone`,
  `sum_prob_carbonTax_diff_convGen_antitone_bilevel`,
  `expectedConvGen_le_of_uniform_carbonTax_lt`.
- Case studies and enumeration: `upperWelfare_grid_le_isBilevelOptimal`, `UpperEdgeIdx`,
  `symmetricPlanOfEdges`, `symmetricPlanOfEdges_def`, `symmetricPlanOfEdges_lineExp`,
  `isLineSymm_symmetricPlanOfEdges`, `lineExp_nonneg_symmetricPlanOfEdges`,
  `card_upperEdgeIdx_fin5`, `card_nordicDiscreteGrid`, `nordicClusterWeights`,
  `nordicClusterWeights_def`, `nordicClusterWeights_pos`, `isProbDist_nordicClusterWeights`,
  `nordicEmissionFactors`, `nordicEmissionFactors_def`, `nordicEmissionFactors_zero`,
  `nordicEmissionFactors_one`, `nordicEmissionFactors_two`, `nordicEmissionFactors_three`,
  `nordicEmissionFactors_pos`, `nordicCarbonTax`, `nordicCarbonTax_def`,
  `nordicCarbonTax_apply`, `nordicCarbonTax_nonneg`, `nordicCarbonTax_mono`,
  `nordicCarbonTax_low_lt_high`, `upperWelfare_le_of_nordicCarbonTax_mono`,
  `illustrativeThreeNodeParams`, `illustrativeThreeNodeParams_def`,
  `illustrativeThreeNodeParams_standing_and_optima`.

## Source correspondence

- `main.tex` (`arXiv:2302.10562v5`):
  - Section 2.1: carbon tax $D^e$ and percentage VRE
    investment incentive deduction $1 - \mathrm{INC}_n / 100$ on $I^r_{n,i}$.
  - Section 4, Table 1, Figure 1, Section 4.3, and
    Section 4.4.
  - Section 5, Table 3 (`\label{Tab: Nordic_case_input_parameters}`,
    carbon taxes 8 and 71 EUR/ton of CO2), and 5-node, 10-line discrete enumeration grid of size
    $4^{10} = 1,048,576$.
  - Appendix A, `\label{Tab: Nordic_case_cluster}`:
    Nordic scenario cluster weights $145/365$, $117/365$, $103/365$.
  - Appendix D: CO2 emission factors 0.50 OCGT, 0.34 CCGT, 0.99 coal,
    and 0.23 biomass tons/MWh.

## Formalization notes

None. All bi-level welfare and MPEC results in this module rely on the amended `upperWelfare` and
`IsLowerKKT` formulations from `MarketParams.lean`, `LowerLevelKKT.lean`, and `BilevelMPEC.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10562

/-! ### 1. Connected-Network Uncongested Uniform Nodal Pricing -/

section UncongestedPricing

variable {N S E R I : Type*} {nT : ℕ}
  [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]

/-- If every positively capacitated ordered edge `a < b` is strictly uncongested in scenario `s`
and period `t` at a lower-level KKT point, then any two nodes reachable in `expandedLineGraph`
share the same nodal power-balance shadow price. -/
theorem theta_eq_of_expandedLineGraph_reachable_uncongested
    {params : MarketParams N S E R I nT} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) {s : S} {t : Fin nT}
    (huncong : ∀ a b : N, a < b → 0 < lineTotalCap params u a b →
      -(params.hours t * lineTotalCap params u a b) < vars.flow s t a b ∧
        vars.flow s t a b < params.hours t * lineTotalCap params u a b)
    {n m : N} (hreach : (expandedLineGraph params u).Reachable n m) :
    d.theta s t n = d.theta s t m :=
  eq_of_expandedLineGraph_reachable params u (d.theta s t)
    (fun a b hab hcap ↦
      have h := huncong a b hab hcap
      theta_eq_of_uncongested_lt_of_isLowerKKT hkkt hab h.1 h.2)
    hreach

/-- On a connected transmission network with strictly positive scenario weight, positive nodal
demands, and strictly uncongested active ordered edges, all nodes share a uniform inverse-demand
price. -/
theorem invDemandPrice_eq_of_expandedLineGraph_connected_uncongested
    {params : MarketParams N S E R I nT} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) (hconn : (expandedLineGraph params u).Connected)
    {s : S} {t : Fin nT} (hprob : 0 < params.prob s) (hq : ∀ k : N, 0 < vars.demand s t k)
    (huncong : ∀ a b : N, a < b → 0 < lineTotalCap params u a b →
      -(params.hours t * lineTotalCap params u a b) < vars.flow s t a b ∧
        vars.flow s t a b < params.hours t * lineTotalCap params u a b)
    (n m : N) :
    invDemandPrice params s t n (vars.demand s t n) =
      invDemandPrice params s t m (vars.demand s t m) := by
  rw [invDemandPrice_eq_theta_div_of_isLowerKKT_of_demand_pos hkkt hprob (hq n),
    invDemandPrice_eq_theta_div_of_isLowerKKT_of_demand_pos hkkt hprob (hq m),
    theta_eq_of_expandedLineGraph_reachable_uncongested hkkt huncong (hconn.preconnected n m)]

end UncongestedPricing

/-! ### 2. VRE Investment Incentive Comparative Statics -/

section VREIncentiveStatics

variable {N S E R I : Type*} {nT : ℕ}

/-- Monotonicity of lower-level feasibility under larger nodal VRE investment incentives when base
VRE investment costs are nonnegative. -/
theorem isLowerFeasible_applyVREIncentive_mono
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {δ₁ δ₂ : N → ℝ} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT}
    (hcost : ∀ n i r, 0 ≤ params.vreInvCost n i r) (hδ : ∀ n, δ₁ n ≤ δ₂ n)
    (h : IsLowerFeasible (applyVREIncentive δ₁ params) u vars) :
    IsLowerFeasible (applyVREIncentive δ₂ params) u vars := by
  refine ⟨fun i ↦ ?_, h.powerBalance, ?_, ?_, ?_, ?_, ?_, h.flowZeroTriangle, h.primalNonneg⟩
  · have hi := h.genBudgetFeas i
    simp only [applyVREIncentive_vreInvCost, applyVREIncentive_convInvCost,
      applyVREIncentive_genBudget] at hi ⊢
    refine le_trans (add_le_add (Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (hδ n) 1) (hcost n i r))
        (h.primalNonneg.vreExp_nonneg n i r)) le_rfl) hi
  · simpa only [isVRECapBound_iff, applyVREIncentive_hours, applyVREIncentive_vreAvail,
      applyVREIncentive_vreInitCap] using h.vreCapBound
  · simpa only [isConvCapBound_iff, applyVREIncentive_hours,
      applyVREIncentive_convInitCap] using h.convCapBound
  · simpa only [isRampUpBound_iff, applyVREIncentive_hours, applyVREIncentive_rampUpRate,
      applyVREIncentive_convInitCap] using h.rampUpBound
  · simpa only [isRampDownBound_iff, applyVREIncentive_hours, applyVREIncentive_rampDownRate,
      applyVREIncentive_convInitCap] using h.rampDownBound
  · simpa only [isFlowBound_iff, lineTotalCap_def, applyVREIncentive_hours,
      applyVREIncentive_lineInitCap] using h.flowBound

/-- Monotonicity of joint centralized feasibility under larger nodal VRE investment incentives when
base VRE investment costs are nonnegative. -/
theorem isCentralFeasible_applyVREIncentive_mono
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {δ₁ δ₂ : N → ℝ} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT}
    (hcost : ∀ n i r, 0 ≤ params.vreInvCost n i r) (hδ : ∀ n, δ₁ n ≤ δ₂ n)
    (h : IsCentralFeasible (applyVREIncentive δ₁ params) u vars) :
    IsCentralFeasible (applyVREIncentive δ₂ params) u vars := by
  refine ⟨⟨h.upper.lineSymm, ?_, h.upper.lineExp_nonneg⟩,
    isLowerFeasible_applyVREIncentive_mono hcost hδ h.lower⟩
  simpa only [isTransmBudgetFeas_iff, applyVREIncentive_lineInvCost,
    applyVREIncentive_transmBudget] using h.upper.transmBudgetFeas

/-- Exact difference in centralized social welfare induced by changing the nodal VRE investment
incentive from `δ₁` to `δ₂`. -/
theorem centralWelfare_applyVREIncentive_diff
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (δ₁ δ₂ : N → ℝ) (params : MarketParams N S E R I nT)
    (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    centralWelfare (applyVREIncentive δ₂ params) u vars -
        centralWelfare (applyVREIncentive δ₁ params) u vars =
      ∑ n : N, ∑ i : I, ∑ r : R, (δ₂ n - δ₁ n) * params.vreInvCost n i r * vars.vreExp n i r := by
  simp only [centralWelfare_eq_lowerWelfare_sub_transmCost, lowerWelfare_def, convGenOpCost_def,
    genCapCost_def, transmCost_def, demandSurplus_def, applyVREIncentive_hours,
    applyVREIncentive_prob, applyVREIncentive_demandSlope, applyVREIncentive_demandIntercept,
    applyVREIncentive_convOpCost, applyVREIncentive_carbonTax, applyVREIncentive_vreMaintCost,
    applyVREIncentive_vreInitCap, applyVREIncentive_vreInvCost, applyVREIncentive_convMaintCost,
    applyVREIncentive_convInitCap, applyVREIncentive_convInvCost, applyVREIncentive_lineMaintCost,
    applyVREIncentive_lineInitCap, applyVREIncentive_lineInvCost]
  have hdiff :
      (∑ n : N, ∑ i : I, ((∑ r : R, (params.vreMaintCost n i r *
          (params.vreInitCap n i r + vars.vreExp n i r) +
          (1 - δ₁ n) * params.vreInvCost n i r * vars.vreExp n i r)) +
        ∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
          params.convInvCost n i e * vars.convExp n i e))) -
      (∑ n : N, ∑ i : I, ((∑ r : R, (params.vreMaintCost n i r *
          (params.vreInitCap n i r + vars.vreExp n i r) +
          (1 - δ₂ n) * params.vreInvCost n i r * vars.vreExp n i r)) +
        ∑ e : E, (params.convMaintCost n i e * (params.convInitCap n i e + vars.convExp n i e) +
          params.convInvCost n i e * vars.convExp n i e))) =
      ∑ n : N, ∑ i : I, ∑ r : R, (δ₂ n - δ₁ n) * params.vreInvCost n i r * vars.vreExp n i r := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : (∑ r : R, (params.vreMaintCost n i r *
          (params.vreInitCap n i r + vars.vreExp n i r) +
          (1 - δ₁ n) * params.vreInvCost n i r * vars.vreExp n i r)) -
        ∑ r : R, (params.vreMaintCost n i r * (params.vreInitCap n i r + vars.vreExp n i r) +
          (1 - δ₂ n) * params.vreInvCost n i r * vars.vreExp n i r) =
        ∑ r : R, (δ₂ n - δ₁ n) * params.vreInvCost n i r * vars.vreExp n i r := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  linarith

/-- Raising the VRE investment incentive pointwise from `δ₁` to `δ₂` does not decrease
`centralWelfare` for fixed nonnegative VRE capacity expansion decisions. -/
theorem centralWelfare_applyVREIncentive_le
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {δ₁ δ₂ : N → ℝ} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT}
    (hcost : ∀ n i r, 0 ≤ params.vreInvCost n i r) (hδ : ∀ n, δ₁ n ≤ δ₂ n)
    (hvre : ∀ n i r, 0 ≤ vars.vreExp n i r) :
    centralWelfare (applyVREIncentive δ₁ params) u vars ≤
      centralWelfare (applyVREIncentive δ₂ params) u vars := by
  have hnn : 0 ≤ ∑ n : N, ∑ i : I, ∑ r : R,
      (δ₂ n - δ₁ n) * params.vreInvCost n i r * vars.vreExp n i r :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (hδ n)) (hcost n i r)) (hvre n i r)
  linarith [centralWelfare_applyVREIncentive_diff δ₁ δ₂ params u vars]

/-- Optimal centralized social welfare is monotonically nondecreasing in nodal VRE investment
incentives when base VRE investment costs are nonnegative. -/
theorem centralWelfare_le_of_vreIncentive_mono
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {δ₁ δ₂ : N → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (hcost : ∀ n i r, 0 ≤ params.vreInvCost n i r) (hδ : ∀ n, δ₁ n ≤ δ₂ n)
    (h₁ : IsCentralFeasible (applyVREIncentive δ₁ params) u₁ vars₁)
    (h₂ : IsCentralOptimal (applyVREIncentive δ₂ params) u₂ vars₂) :
    centralWelfare (applyVREIncentive δ₁ params) u₁ vars₁ ≤
      centralWelfare (applyVREIncentive δ₂ params) u₂ vars₂ :=
  (centralWelfare_applyVREIncentive_le hcost hδ h₁.lower.primalNonneg.vreExp_nonneg).trans
    (h₂.le_of_feasible (isCentralFeasible_applyVREIncentive_mono hcost hδ h₁))

/-- Optimal bi-level social welfare is monotonically nondecreasing in nodal VRE investment
incentives `δ₁ ≤ δ₂ ≤ 1` under standing market assumptions. -/
theorem upperWelfare_le_of_vreIncentive_mono
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {δ₁ δ₂ : N → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hδ : ∀ n, δ₁ n ≤ δ₂ n) (hδ₂ : ∀ n, δ₂ n ≤ 1)
    (h₁ : IsBilevelFeasible (applyVREIncentive δ₁ params) u₁ vars₁)
    (h₂ : IsBilevelOptimal (applyVREIncentive δ₂ params) u₂ vars₂) :
    upperWelfare (applyVREIncentive δ₁ params) u₁ vars₁ ≤
      upperWelfare (applyVREIncentive δ₂ params) u₂ vars₂ := by
  have hc₂ : IsCentralOptimal (applyVREIncentive δ₂ params) u₂ vars₂ :=
    (isCentralOptimal_iff_isBilevelOptimal
      (by simpa [applyVREIncentive_prob] using hprob)
      (by simpa [hasPositiveHours_iff] using hhours)
      (by simpa [hasPosDemandSlope_iff] using hslope)
      (hcost.applyVREIncentive hδ₂)
      (by simpa [hasNonnegInitCaps_iff] using hcap)).mpr h₂
  rw [upperWelfare_eq_centralWelfare, upperWelfare_eq_centralWelfare]
  exact centralWelfare_le_of_vreIncentive_mono hcost.vreInvCost_nonneg hδ
    ⟨h₁.upper, h₁.lowerOptimal.feasible⟩ hc₂

/-- Revealed-preference VRE investment monotonicity: if a higher-incentive optimum `(u₂, vars₂)`
remains centrally feasible under the lower incentive `δ₁`, then incentive-weighted VRE investment
at `(u₁, vars₁)` is bounded above by that at `(u₂, vars₂)`. -/
theorem sum_vreIncentive_diff_vreExp_le
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {δ₁ δ₂ : N → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (hcost : ∀ n i r, 0 ≤ params.vreInvCost n i r) (hδ : ∀ n, δ₁ n ≤ δ₂ n)
    (h₁ : IsCentralOptimal (applyVREIncentive δ₁ params) u₁ vars₁)
    (h₂ : IsCentralOptimal (applyVREIncentive δ₂ params) u₂ vars₂)
    (h₂_feas₁ : IsCentralFeasible (applyVREIncentive δ₁ params) u₂ vars₂) :
    ∑ n : N, ∑ i : I, ∑ r : R,
        (δ₂ n - δ₁ n) * params.vreInvCost n i r * vars₁.vreExp n i r ≤
      ∑ n : N, ∑ i : I, ∑ r : R,
        (δ₂ n - δ₁ n) * params.vreInvCost n i r * vars₂.vreExp n i r := by
  have h12 := h₁.le_of_feasible h₂_feas₁
  have h21 := h₂.le_of_feasible (isCentralFeasible_applyVREIncentive_mono hcost hδ h₁.feasible)
  rw [← centralWelfare_applyVREIncentive_diff δ₁ δ₂ params u₁ vars₁,
    ← centralWelfare_applyVREIncentive_diff δ₁ δ₂ params u₂ vars₂]
  linarith

/-- Monotonicity of lower-level feasibility under larger percentage nodal VRE investment
incentives when base VRE investment costs are nonnegative. -/
theorem isLowerFeasible_applyVREIncentivePct_mono
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {incPct₁ incPct₂ : N → ℝ} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT}
    (hcost : ∀ n i r, 0 ≤ params.vreInvCost n i r) (hinc : ∀ n, incPct₁ n ≤ incPct₂ n)
    (h : IsLowerFeasible (applyVREIncentivePct incPct₁ params) u vars) :
    IsLowerFeasible (applyVREIncentivePct incPct₂ params) u vars :=
  isLowerFeasible_applyVREIncentive_mono hcost
    (fun n ↦ div_le_div_of_nonneg_right (hinc n) (by norm_num)) h

/-- Monotonicity of joint centralized feasibility under larger percentage nodal VRE investment
incentives when base VRE investment costs are nonnegative. -/
theorem isCentralFeasible_applyVREIncentivePct_mono
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {incPct₁ incPct₂ : N → ℝ} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT}
    (hcost : ∀ n i r, 0 ≤ params.vreInvCost n i r) (hinc : ∀ n, incPct₁ n ≤ incPct₂ n)
    (h : IsCentralFeasible (applyVREIncentivePct incPct₁ params) u vars) :
    IsCentralFeasible (applyVREIncentivePct incPct₂ params) u vars :=
  isCentralFeasible_applyVREIncentive_mono hcost
    (fun n ↦ div_le_div_of_nonneg_right (hinc n) (by norm_num)) h

/-- Exact difference in centralized social welfare induced by changing the percentage nodal VRE
investment incentive from `incPct₁` to `incPct₂`. -/
theorem centralWelfare_applyVREIncentivePct_diff
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (incPct₁ incPct₂ : N → ℝ) (params : MarketParams N S E R I nT)
    (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    centralWelfare (applyVREIncentivePct incPct₂ params) u vars -
        centralWelfare (applyVREIncentivePct incPct₁ params) u vars =
      ∑ n : N, ∑ i : I, ∑ r : R,
        ((incPct₂ n - incPct₁ n) / 100) * params.vreInvCost n i r * vars.vreExp n i r := by
  rw [applyVREIncentivePct_eq, applyVREIncentivePct_eq, centralWelfare_applyVREIncentive_diff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun r _ ↦ by ring

/-- Optimal bi-level social welfare is monotonically nondecreasing in percentage nodal VRE
investment incentives `incPct₁ ≤ incPct₂ ≤ 100` under standing market assumptions. -/
theorem upperWelfare_le_of_vreIncentivePct_mono
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {incPct₁ incPct₂ : N → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hinc : ∀ n, incPct₁ n ≤ incPct₂ n)
    (hinc₂ : ∀ n, incPct₂ n ≤ 100)
    (h₁ : IsBilevelFeasible (applyVREIncentivePct incPct₁ params) u₁ vars₁)
    (h₂ : IsBilevelOptimal (applyVREIncentivePct incPct₂ params) u₂ vars₂) :
    upperWelfare (applyVREIncentivePct incPct₁ params) u₁ vars₁ ≤
      upperWelfare (applyVREIncentivePct incPct₂ params) u₂ vars₂ :=
  upperWelfare_le_of_vreIncentive_mono hprob hhours hslope hcost hcap
    (fun n ↦ div_le_div_of_nonneg_right (hinc n) (by norm_num))
    (fun n ↦ div_le_one_of_le₀ (hinc₂ n) (by norm_num)) h₁ h₂

end VREIncentiveStatics

/-! ### 3. Carbon-Tax Comparative Statics -/

section CarbonTaxStatics

variable {N S E R I : Type*} {nT : ℕ}

/-- Updating the carbon tax leaves lower-level primal feasibility invariant. -/
theorem isLowerFeasible_withCarbonTax_iff
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (tax : E → ℝ) (params : MarketParams N S E R I nT) (u : TransmPlan N)
    (vars : MarketVars N S E R I nT) :
    IsLowerFeasible (withCarbonTax tax params) u vars ↔ IsLowerFeasible params u vars := by
  simp only [isLowerFeasible_iff, isGenBudgetFeas_iff, isPowerBalance_iff, isVRECapBound_iff,
    isConvCapBound_iff, isRampUpBound_iff, isRampDownBound_iff, isFlowBound_iff, lineTotalCap_def,
    isFlowZeroTriangle_iff, isPrimalNonneg_iff, withCarbonTax_vreInvCost,
    withCarbonTax_convInvCost, withCarbonTax_genBudget, withCarbonTax_hours,
    withCarbonTax_vreAvail, withCarbonTax_vreInitCap, withCarbonTax_convInitCap,
    withCarbonTax_rampUpRate, withCarbonTax_rampDownRate, withCarbonTax_lineInitCap]

/-- Updating the carbon tax leaves joint centralized feasibility invariant. -/
theorem isCentralFeasible_withCarbonTax_iff
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (tax : E → ℝ) (params : MarketParams N S E R I nT) (u : TransmPlan N)
    (vars : MarketVars N S E R I nT) :
    IsCentralFeasible (withCarbonTax tax params) u vars ↔ IsCentralFeasible params u vars := by
  simp only [isCentralFeasible_iff, isUpperFeasible_iff, isTransmBudgetFeas_iff,
    withCarbonTax_lineInvCost, withCarbonTax_transmBudget, isLowerFeasible_withCarbonTax_iff]

private lemma sum_ntsie_prob_convGen_eq
    [Fintype N] [Fintype S] [Fintype E] [Fintype I]
    (f : S → Fin nT → N → I → E → ℝ) :
    (∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E, f s t n i e) =
      ∑ e : E, ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, f s t n i e := by
  calc (∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E, f s t n i e)
      = ∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ e : E, ∑ i : I, f s t n i e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n : N, ∑ t : Fin nT, ∑ e : E, ∑ s : S, ∑ i : I, f s t n i e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n : N, ∑ e : E, ∑ t : Fin nT, ∑ s : S, ∑ i : I, f s t n i e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ e : E, ∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, f s t n i e := Finset.sum_comm
    _ = ∑ e : E, ∑ t : Fin nT, ∑ n : N, ∑ s : S, ∑ i : I, f s t n i e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ e : E, ∑ t : Fin nT, ∑ s : S, ∑ n : N, ∑ i : I, f s t n i e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ e : E, ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, f s t n i e :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Exact difference in centralized social welfare induced by changing the carbon tax from `tax₁`
to `tax₂`. -/
theorem centralWelfare_withCarbonTax_diff
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (tax₁ tax₂ : E → ℝ) (params : MarketParams N S E R I nT)
    (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    centralWelfare (withCarbonTax tax₁ params) u vars -
        centralWelfare (withCarbonTax tax₂ params) u vars =
      ∑ e : E, (tax₂ e - tax₁ e) *
        ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * vars.convGen s t n i e := by
  simp only [centralWelfare_eq_lowerWelfare_sub_transmCost, lowerWelfare_def, convGenOpCost_def,
    genCapCost_def, transmCost_def, demandSurplus_def, withCarbonTax_hours, withCarbonTax_prob,
    withCarbonTax_demandSlope, withCarbonTax_demandIntercept, withCarbonTax_convOpCost,
    withCarbonTax_carbonTax, withCarbonTax_vreMaintCost, withCarbonTax_vreInitCap,
    withCarbonTax_vreInvCost, withCarbonTax_convMaintCost, withCarbonTax_convInitCap,
    withCarbonTax_convInvCost, withCarbonTax_lineMaintCost, withCarbonTax_lineInitCap,
    withCarbonTax_lineInvCost]
  have hdiff :
      (∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
          ∑ i : I, ∑ e : E, (params.convOpCost n i e + tax₂ e) * vars.convGen s t n i e) -
        (∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
          ∑ i : I, ∑ e : E, (params.convOpCost n i e + tax₁ e) * vars.convGen s t n i e) =
        ∑ e : E, (tax₂ e - tax₁ e) *
          ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * vars.convGen s t n i e := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt :
        (∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E,
          (params.prob s * ((params.convOpCost n i e + tax₂ e) * vars.convGen s t n i e) -
            params.prob s * ((params.convOpCost n i e + tax₁ e) * vars.convGen s t n i e))) =
          ∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E,
            (tax₂ e - tax₁ e) * (params.prob s * vars.convGen s t n i e) := by
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun t _ ↦
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hpt, sum_ntsie_prob_convGen_eq
      (fun s t n i e ↦ (tax₂ e - tax₁ e) * (params.prob s * vars.convGen s t n i e))]
  linarith

/-- Optimal centralized social welfare is monotonically nonincreasing under componentwise higher
carbon taxes `tax₁ ≤ tax₂` when scenario weights are nonnegative. -/
theorem centralWelfare_le_of_carbonTax_anti
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {tax₁ tax₂ : E → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (htax : ∀ e : E, tax₁ e ≤ tax₂ e)
    (h₁ : IsCentralOptimal (withCarbonTax tax₁ params) u₁ vars₁)
    (h₂ : IsCentralFeasible (withCarbonTax tax₂ params) u₂ vars₂) :
    centralWelfare (withCarbonTax tax₂ params) u₂ vars₂ ≤
      centralWelfare (withCarbonTax tax₁ params) u₁ vars₁ := by
  have hdiff_nn : 0 ≤ ∑ e : E, (tax₂ e - tax₁ e) *
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * vars₂.convGen s t n i e :=
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (sub_nonneg.mpr (htax e))
      (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun n _ ↦
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hprob s)
          (h₂.lower.primalNonneg.convGen_nonneg s t n i e))
  have hle_diff : centralWelfare (withCarbonTax tax₂ params) u₂ vars₂ ≤
      centralWelfare (withCarbonTax tax₁ params) u₂ vars₂ := by
    linarith [centralWelfare_withCarbonTax_diff tax₁ tax₂ params u₂ vars₂]
  have hfeas₁ : IsCentralFeasible (withCarbonTax tax₁ params) u₂ vars₂ :=
    (isCentralFeasible_withCarbonTax_iff tax₁ params u₂ vars₂).mpr
      ((isCentralFeasible_withCarbonTax_iff tax₂ params u₂ vars₂).mp h₂)
  exact hle_diff.trans (h₁.le_of_feasible hfeas₁)

/-- Optimal bi-level social welfare is monotonically nonincreasing under componentwise higher
carbon taxes `tax₁ ≤ tax₂` under standing market assumptions. -/
theorem upperWelfare_le_of_carbonTax_anti
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {tax₁ tax₂ : E → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (htax : ∀ e : E, tax₁ e ≤ tax₂ e)
    (htax₁ : ∀ e : E, 0 ≤ tax₁ e)
    (h₁ : IsBilevelOptimal (withCarbonTax tax₁ params) u₁ vars₁)
    (h₂ : IsBilevelFeasible (withCarbonTax tax₂ params) u₂ vars₂) :
    upperWelfare (withCarbonTax tax₂ params) u₂ vars₂ ≤
      upperWelfare (withCarbonTax tax₁ params) u₁ vars₁ := by
  have hc₁ : IsCentralOptimal (withCarbonTax tax₁ params) u₁ vars₁ :=
    (isCentralOptimal_iff_isBilevelOptimal
      (by simpa [withCarbonTax_prob] using hprob)
      (by simpa [hasPositiveHours_iff] using hhours)
      (by simpa [hasPosDemandSlope_iff] using hslope)
      (hcost.withCarbonTax htax₁)
      (by simpa [hasNonnegInitCaps_iff] using hcap)).mpr h₁
  rw [upperWelfare_eq_centralWelfare, upperWelfare_eq_centralWelfare]
  exact centralWelfare_le_of_carbonTax_anti hprob htax hc₁ ⟨h₂.upper, h₂.lowerOptimal.feasible⟩

/-- Revealed-preference carbon-tax generation antitonicity across two centralized optima at
`tax₁` and `tax₂`. -/
theorem sum_prob_carbonTax_diff_convGen_antitone
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {tax₁ tax₂ : E → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (h₁ : IsCentralOptimal (withCarbonTax tax₁ params) u₁ vars₁)
    (h₂ : IsCentralOptimal (withCarbonTax tax₂ params) u₂ vars₂) :
    ∑ e : E, (tax₂ e - tax₁ e) *
        ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * vars₂.convGen s t n i e ≤
      ∑ e : E, (tax₂ e - tax₁ e) *
        ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * vars₁.convGen s t n i e := by
  have h12 := h₁.le_of_feasible ((isCentralFeasible_withCarbonTax_iff tax₁ params u₂ vars₂).mpr
    ((isCentralFeasible_withCarbonTax_iff tax₂ params u₂ vars₂).mp h₂.feasible))
  have h21 := h₂.le_of_feasible ((isCentralFeasible_withCarbonTax_iff tax₂ params u₁ vars₁).mpr
    ((isCentralFeasible_withCarbonTax_iff tax₁ params u₁ vars₁).mp h₁.feasible))
  rw [← centralWelfare_withCarbonTax_diff tax₁ tax₂ params u₂ vars₂,
    ← centralWelfare_withCarbonTax_diff tax₁ tax₂ params u₁ vars₁]
  linarith

/-- Revealed-preference carbon-tax generation antitonicity across two bi-level optima at
nonnegative carbon taxes `tax₁` and `tax₂` under standing market assumptions. -/
theorem sum_prob_carbonTax_diff_convGen_antitone_bilevel
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {tax₁ tax₂ : E → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (htax₁ : ∀ e : E, 0 ≤ tax₁ e)
    (htax₂ : ∀ e : E, 0 ≤ tax₂ e)
    (h₁ : IsBilevelOptimal (withCarbonTax tax₁ params) u₁ vars₁)
    (h₂ : IsBilevelOptimal (withCarbonTax tax₂ params) u₂ vars₂) :
    ∑ e : E, (tax₂ e - tax₁ e) *
        ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * vars₂.convGen s t n i e ≤
      ∑ e : E, (tax₂ e - tax₁ e) *
        ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * vars₁.convGen s t n i e := by
  have hc₁ : IsCentralOptimal (withCarbonTax tax₁ params) u₁ vars₁ :=
    (isCentralOptimal_iff_isBilevelOptimal
      (by simpa [withCarbonTax_prob] using hprob)
      (by simpa [hasPositiveHours_iff] using hhours)
      (by simpa [hasPosDemandSlope_iff] using hslope)
      (hcost.withCarbonTax htax₁)
      (by simpa [hasNonnegInitCaps_iff] using hcap)).mpr h₁
  have hc₂ : IsCentralOptimal (withCarbonTax tax₂ params) u₂ vars₂ :=
    (isCentralOptimal_iff_isBilevelOptimal
      (by simpa [withCarbonTax_prob] using hprob)
      (by simpa [hasPositiveHours_iff] using hhours)
      (by simpa [hasPosDemandSlope_iff] using hslope)
      (hcost.withCarbonTax htax₂)
      (by simpa [hasNonnegInitCaps_iff] using hcap)).mpr h₂
  exact sum_prob_carbonTax_diff_convGen_antitone hc₁ hc₂

/-- Under uniform carbon taxes `τ₁ < τ₂`, probability-weighted total conventional generation at a
centralized optimum for `τ₂` is at most that at a centralized optimum for `τ₁`. -/
theorem expectedConvGen_le_of_uniform_carbonTax_lt
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {τ₁ τ₂ : ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT} (hτ : τ₁ < τ₂)
    (h₁ : IsCentralOptimal (withCarbonTax (fun _ ↦ τ₁) params) u₁ vars₁)
    (h₂ : IsCentralOptimal (withCarbonTax (fun _ ↦ τ₂) params) u₂ vars₂) :
    ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, params.prob s * vars₂.convGen s t n i e ≤
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        params.prob s * vars₁.convGen s t n i e := by
  have hanti := sum_prob_carbonTax_diff_convGen_antitone h₁ h₂
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hanti
  have hpos : 0 < τ₂ - τ₁ := sub_pos.mpr hτ
  have hswap := le_of_mul_le_mul_left hanti hpos
  have hreord (v : MarketVars N S E R I nT) :
      (∑ e : E, ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, params.prob s * v.convGen s t n i e) =
        ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, params.prob s * v.convGen s t n i e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simpa only [hreord] using hswap

end CarbonTaxStatics

/-! ### 4. Discrete Enumeration Lower Bound and Case-Study Setups -/

section CaseStudies

/-- Any upper-level feasible discrete grid point `u₀` paired with a lower-level optimum `vars₀`
yields a valid lower bound on the optimal bi-level upper-level welfare. -/
theorem upperWelfare_grid_le_isBilevelOptimal
    {N S E R I : Type*} {nT : ℕ}
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {grid : Set (TransmPlan N)}
    (hgrid : ∀ u ∈ grid, IsUpperFeasible params u) {u₀ uStar : TransmPlan N}
    {vars₀ varsStar : MarketVars N S E R I nT} (hu₀ : u₀ ∈ grid)
    (hlow₀ : IsLowerOptimal params u₀ vars₀) (hstar : IsBilevelOptimal params uStar varsStar) :
    upperWelfare params u₀ vars₀ ≤ upperWelfare params uStar varsStar :=
  hstar.le_of_feasible ⟨hgrid u₀ hu₀, hlow₀⟩

/-- Undirected edge index type `{p : N × N // p.1 < p.2}` for symmetric transmission lines. -/
abbrev UpperEdgeIdx (N : Type*) [LinearOrder N] := {p : N × N // p.1 < p.2}

/-- Symmetric transmission expansion plan determined by capacities `w` on ordered edges
`n < m`, with zero expansion on self-loops. -/
def symmetricPlanOfEdges {N : Type*} [LinearOrder N] (w : UpperEdgeIdx N → ℝ) :
    TransmPlan N where
  lineExp n m :=
    if hnm : n < m then w ⟨(n, m), hnm⟩
    else if hmn : m < n then w ⟨(m, n), hmn⟩
    else 0

/-- Definitional characterization of `symmetricPlanOfEdges`. -/
theorem symmetricPlanOfEdges_def {N : Type*} [LinearOrder N] (w : UpperEdgeIdx N → ℝ) :
    symmetricPlanOfEdges w =
      ⟨fun n m ↦ if hnm : n < m then w ⟨(n, m), hnm⟩
        else if hmn : m < n then w ⟨(m, n), hmn⟩ else 0⟩ := rfl

/-- Line-wise evaluation of `symmetricPlanOfEdges`. -/
@[simp, grind =]
theorem symmetricPlanOfEdges_lineExp {N : Type*} [LinearOrder N] (w : UpperEdgeIdx N → ℝ)
    (n m : N) :
    (symmetricPlanOfEdges w).lineExp n m =
      if hnm : n < m then w ⟨(n, m), hnm⟩
      else if hmn : m < n then w ⟨(m, n), hmn⟩ else 0 := rfl

/-- Every transmission plan constructed from `symmetricPlanOfEdges` is symmetric. -/
theorem isLineSymm_symmetricPlanOfEdges {N : Type*} [LinearOrder N] (w : UpperEdgeIdx N → ℝ) :
    IsLineSymm (symmetricPlanOfEdges w) := by
  intro n m
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · simp [hlt, hlt.not_gt]
  · rfl
  · simp [hgt, hgt.not_gt]

/-- Nonnegative edge capacities yield nonnegative line expansions in `symmetricPlanOfEdges`. -/
theorem lineExp_nonneg_symmetricPlanOfEdges {N : Type*} [LinearOrder N]
    {w : UpperEdgeIdx N → ℝ} (hw : ∀ e, 0 ≤ w e) (n m : N) :
    0 ≤ (symmetricPlanOfEdges w).lineExp n m := by
  simp only [symmetricPlanOfEdges_lineExp]
  split_ifs
  · exact hw _
  · exact hw _
  · exact le_rfl

/-- A 5-node complete transmission graph has exactly `10` undirected transmission lines. -/
theorem card_upperEdgeIdx_fin5 : Fintype.card (UpperEdgeIdx (Fin 5)) = 10 := by
  rw [Fintype.card_subtype]
  decide

/-- The Nordic 5-node, 10-line, 4-level discrete enumeration grid contains `4^10 = 1,048,576`
transmission expansion plans. -/
theorem card_nordicDiscreteGrid :
    Fintype.card (UpperEdgeIdx (Fin 5) → Fin 4) = 1048576 := by
  rw [Fintype.card_fun, card_upperEdgeIdx_fin5, Fintype.card_fin]
  norm_num

/-- Scenario cluster weights for the 3 representative-day clusters in the Nordic case study. -/
noncomputable def nordicClusterWeights : Fin 3 → ℝ := ![145 / 365, 117 / 365, 103 / 365]

/-- Definitional characterization of `nordicClusterWeights`. -/
theorem nordicClusterWeights_def :
    nordicClusterWeights = ![145 / 365, 117 / 365, 103 / 365] := rfl

/-- Cluster 1 weight in `nordicClusterWeights`. -/
@[simp, grind =]
theorem nordicClusterWeights_zero : nordicClusterWeights 0 = 145 / 365 := rfl

/-- Cluster 2 weight in `nordicClusterWeights`. -/
@[simp, grind =]
theorem nordicClusterWeights_one : nordicClusterWeights 1 = 117 / 365 := rfl

/-- Cluster 3 weight in `nordicClusterWeights`. -/
@[simp, grind =]
theorem nordicClusterWeights_two : nordicClusterWeights 2 = 103 / 365 := rfl

/-- Every Nordic cluster weight is strictly positive. -/
theorem nordicClusterWeights_pos (s : Fin 3) : 0 < nordicClusterWeights s := by
  fin_cases s <;> norm_num

/-- The Nordic cluster weights form a probability distribution summing to `1`. -/
theorem isProbDist_nordicClusterWeights : IsProbDist nordicClusterWeights := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ (nordicClusterWeights_pos s).le, ?_⟩
  simp [Fin.sum_univ_three]
  norm_num

/-- CO2 emission factors (tons of CO2 per MWh) for the four conventional generation technologies
in the Nordic case study: Coal (`0.99`), CCGT (`0.34`), OCGT (`0.50`), and Biomass (`0.23`). -/
noncomputable def nordicEmissionFactors : Fin 4 → ℝ := ![99 / 100, 34 / 100, 1 / 2, 23 / 100]

/-- Definitional characterization of `nordicEmissionFactors`. -/
theorem nordicEmissionFactors_def :
    nordicEmissionFactors = ![99 / 100, 34 / 100, 1 / 2, 23 / 100] := rfl

/-- Coal CO2 emission factor in `nordicEmissionFactors` (tons/MWh). -/
@[simp, grind =]
theorem nordicEmissionFactors_zero : nordicEmissionFactors 0 = 99 / 100 := rfl

/-- CCGT CO2 emission factor in `nordicEmissionFactors` (tons/MWh). -/
@[simp, grind =]
theorem nordicEmissionFactors_one : nordicEmissionFactors 1 = 34 / 100 := rfl

/-- OCGT CO2 emission factor in `nordicEmissionFactors` (tons/MWh). -/
@[simp, grind =]
theorem nordicEmissionFactors_two : nordicEmissionFactors 2 = 1 / 2 := rfl

/-- Biomass CO2 emission factor in `nordicEmissionFactors` (tons/MWh). -/
@[simp, grind =]
theorem nordicEmissionFactors_three : nordicEmissionFactors 3 = 23 / 100 := rfl

/-- Every Nordic conventional CO2 emission factor is strictly positive. -/
theorem nordicEmissionFactors_pos (e : Fin 4) : 0 < nordicEmissionFactors e := by
  fin_cases e <;> norm_num

/-- Per-MWh carbon tax profile (EUR/MWh) induced by a per-ton CO2 tax `rate` (EUR/ton) across the
four conventional Nordic technologies (`nordicEmissionFactors`). -/
noncomputable def nordicCarbonTax (rate : ℝ) : Fin 4 → ℝ :=
  fun e ↦ rate * nordicEmissionFactors e

/-- Definitional characterization of `nordicCarbonTax`. -/
theorem nordicCarbonTax_def (rate : ℝ) :
    nordicCarbonTax rate = fun e ↦ rate * nordicEmissionFactors e := rfl

/-- Technology-wise evaluation of `nordicCarbonTax`. -/
@[simp, grind =]
theorem nordicCarbonTax_apply (rate : ℝ) (e : Fin 4) :
    nordicCarbonTax rate e = rate * nordicEmissionFactors e := rfl

/-- A nonnegative per-ton CO2 tax rate induces nonnegative per-MWh Nordic carbon taxes. -/
theorem nordicCarbonTax_nonneg {rate : ℝ} (hrate : 0 ≤ rate) (e : Fin 4) :
    0 ≤ nordicCarbonTax rate e :=
  mul_nonneg hrate (nordicEmissionFactors_pos e).le

/-- Per-MWh Nordic carbon taxes are monotonically nondecreasing in the per-ton CO2 tax rate. -/
theorem nordicCarbonTax_mono {rate₁ rate₂ : ℝ} (hrate : rate₁ ≤ rate₂) (e : Fin 4) :
    nordicCarbonTax rate₁ e ≤ nordicCarbonTax rate₂ e :=
  mul_le_mul_of_nonneg_right hrate (nordicEmissionFactors_pos e).le

/-- The Nordic high carbon tax rate (`71` EUR/ton) strictly dominates the low carbon tax rate
(`8` EUR/ton) for every conventional generation technology. -/
theorem nordicCarbonTax_low_lt_high (e : Fin 4) :
    nordicCarbonTax 8 e < nordicCarbonTax 71 e :=
  mul_lt_mul_of_pos_right (by norm_num) (nordicEmissionFactors_pos e)

/-- Optimal bi-level social welfare on a 4-technology Nordic conventional fleet is monotonically
nonincreasing in the per-ton CO2 carbon tax rate `0 ≤ rate₁ ≤ rate₂` under standing market
assumptions. -/
theorem upperWelfare_le_of_nordicCarbonTax_mono
    {N S R I : Type*} {nT : ℕ}
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype R] [Fintype I]
    {params : MarketParams N S (Fin 4) R I nT} {rate₁ rate₂ : ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S (Fin 4) R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hrate₁ : 0 ≤ rate₁) (hrate : rate₁ ≤ rate₂)
    (h₁ : IsBilevelOptimal (withCarbonTax (nordicCarbonTax rate₁) params) u₁ vars₁)
    (h₂ : IsBilevelFeasible (withCarbonTax (nordicCarbonTax rate₂) params) u₂ vars₂) :
    upperWelfare (withCarbonTax (nordicCarbonTax rate₂) params) u₂ vars₂ ≤
      upperWelfare (withCarbonTax (nordicCarbonTax rate₁) params) u₁ vars₁ :=
  upperWelfare_le_of_carbonTax_anti hprob hhours hslope hcost hcap
    (nordicCarbonTax_mono hrate) (nordicCarbonTax_nonneg hrate₁) h₁ h₂

/-- Illustrative three-node market parameters parameterized by transmission expansion budget
`teb`, generation expansion budgets `geb`, carbon tax `tax`, and VRE investment incentive `inc`.
Period durations, demand slopes/intercepts, VRE availabilities, and pre-installed capacities
match the illustrative three-node setup, while cost parameters and unit ramp rates are positive
illustrative constants. -/
noncomputable def illustrativeThreeNodeParams (teb : ℝ) (geb : Fin 2 → ℝ) (tax inc : ℝ) :
    MarketParams (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 2 :=
  applyVREIncentive (fun _ ↦ inc)
    (withCarbonTax (fun _ ↦ tax)
      (withBudgets teb geb
        { hours := fun _ ↦ 720
          prob := fun _ ↦ 1
          demandSlope := fun _ _ n ↦ if n = 2 then 3 / 400 else 1 / 25
          demandIntercept := fun _ _ n ↦ if n = 2 then 195 else 260
          genBudget := fun _ ↦ 0
          convMaintCost := fun _ _ _ ↦ 10
          convOpCost := fun _ _ _ ↦ 25
          convInitCap := fun n i _ ↦
            if n = 0 ∧ i = 1 then 8 else if (n = 1 ∧ i = 0) ∨ n = 2 then 5 else 0
          convInvCost := fun _ _ _ ↦ 50
          rampUpRate := fun _ _ _ ↦ 1
          rampDownRate := fun _ _ _ ↦ 1
          carbonTax := fun _ ↦ 0
          vreMaintCost := fun _ _ _ ↦ 5
          vreInitCap := fun n i _ ↦
            if n = 0 ∧ i = 0 then 15 else if n = 1 ∧ i = 1 then 8 else 0
          vreInvCost := fun _ _ _ ↦ 100
          vreAvail := fun _ _ n _ ↦
            if n = 0 then 1 / 2 else if n = 1 then 7 / 10 else 3 / 10
          lineInitCap := fun n m ↦ if n = m then 0 else 1
          lineMaintCost := fun _ _ ↦ 2
          lineInvCost := fun _ _ ↦ 20
          transmBudget := 0 }))

/-- Definitional characterization of `illustrativeThreeNodeParams`. -/
theorem illustrativeThreeNodeParams_def (teb : ℝ) (geb : Fin 2 → ℝ) (tax inc : ℝ) :
    illustrativeThreeNodeParams teb geb tax inc =
      applyVREIncentive (fun _ ↦ inc)
        (withCarbonTax (fun _ ↦ tax)
          (withBudgets teb geb
            ({ hours := fun _ ↦ 720
               prob := fun _ ↦ 1
               demandSlope := fun _ _ n ↦ if n = 2 then 3 / 400 else 1 / 25
               demandIntercept := fun _ _ n ↦ if n = 2 then 195 else 260
               genBudget := fun _ ↦ 0
               convMaintCost := fun _ _ _ ↦ 10
               convOpCost := fun _ _ _ ↦ 25
               convInitCap := fun n i _ ↦
                 if n = 0 ∧ i = 1 then 8 else if (n = 1 ∧ i = 0) ∨ n = 2 then 5 else 0
               convInvCost := fun _ _ _ ↦ 50
               rampUpRate := fun _ _ _ ↦ 1
               rampDownRate := fun _ _ _ ↦ 1
               carbonTax := fun _ ↦ 0
               vreMaintCost := fun _ _ _ ↦ 5
               vreInitCap := fun n i _ ↦
                 if n = 0 ∧ i = 0 then 15 else if n = 1 ∧ i = 1 then 8 else 0
               vreInvCost := fun _ _ _ ↦ 100
               vreAvail := fun _ _ n _ ↦
                 if n = 0 then 1 / 2 else if n = 1 then 7 / 10 else 3 / 10
               lineInitCap := fun n m ↦ if n = m then 0 else 1
               lineMaintCost := fun _ _ ↦ 2
               lineInvCost := fun _ _ ↦ 20
               transmBudget := 0 } :
              MarketParams (Fin 3) (Fin 1) (Fin 1) (Fin 1) (Fin 2) 2))) := rfl

section IllustrativeAccessors
variable (teb : ℝ) (geb : Fin 2 → ℝ) (tax inc : ℝ)
  (s : Fin 1) (t : Fin 2) (n m : Fin 3) (i : Fin 2) (e : Fin 1) (r : Fin 1)

/-- Period duration in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_hours :
    (illustrativeThreeNodeParams teb geb tax inc).hours t = 720 := rfl
/-- Scenario probability weight in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_prob :
    (illustrativeThreeNodeParams teb geb tax inc).prob s = 1 := rfl
/-- Inverse-demand slope in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_demandSlope :
    (illustrativeThreeNodeParams teb geb tax inc).demandSlope s t n =
      if n = 2 then 3 / 400 else 1 / 25 := rfl
/-- Inverse-demand intercept in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_demandIntercept :
    (illustrativeThreeNodeParams teb geb tax inc).demandIntercept s t n =
      if n = 2 then 195 else 260 := rfl
/-- Producer generation expansion budget in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_genBudget :
    (illustrativeThreeNodeParams teb geb tax inc).genBudget i = geb i := rfl
/-- Conventional maintenance cost in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_convMaintCost :
    (illustrativeThreeNodeParams teb geb tax inc).convMaintCost n i e = 10 := rfl
/-- Conventional operational cost in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_convOpCost :
    (illustrativeThreeNodeParams teb geb tax inc).convOpCost n i e = 25 := rfl
/-- Pre-installed conventional capacity in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_convInitCap :
    (illustrativeThreeNodeParams teb geb tax inc).convInitCap n i e =
      if n = 0 ∧ i = 1 then 8 else if (n = 1 ∧ i = 0) ∨ n = 2 then 5 else 0 := rfl
/-- Conventional investment cost in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_convInvCost :
    (illustrativeThreeNodeParams teb geb tax inc).convInvCost n i e = 50 := rfl
/-- Conventional ramp-up rate in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_rampUpRate :
    (illustrativeThreeNodeParams teb geb tax inc).rampUpRate n i e = 1 := rfl
/-- Conventional ramp-down rate in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_rampDownRate :
    (illustrativeThreeNodeParams teb geb tax inc).rampDownRate n i e = 1 := rfl
/-- Carbon tax in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_carbonTax :
    (illustrativeThreeNodeParams teb geb tax inc).carbonTax e = tax := rfl
/-- VRE maintenance cost in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_vreMaintCost :
    (illustrativeThreeNodeParams teb geb tax inc).vreMaintCost n i r = 5 := rfl
/-- Pre-installed VRE capacity in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_vreInitCap :
    (illustrativeThreeNodeParams teb geb tax inc).vreInitCap n i r =
      if n = 0 ∧ i = 0 then 15 else if n = 1 ∧ i = 1 then 8 else 0 := rfl
/-- Subsidized VRE investment cost in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_vreInvCost :
    (illustrativeThreeNodeParams teb geb tax inc).vreInvCost n i r = (1 - inc) * 100 := rfl
/-- Nodal VRE availability factor in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_vreAvail :
    (illustrativeThreeNodeParams teb geb tax inc).vreAvail s t n r =
      if n = 0 then 1 / 2 else if n = 1 then 7 / 10 else 3 / 10 := rfl
/-- Pre-installed transmission line capacity in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_lineInitCap :
    (illustrativeThreeNodeParams teb geb tax inc).lineInitCap n m =
      if n = m then 0 else 1 := rfl
/-- Transmission line maintenance cost in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_lineMaintCost :
    (illustrativeThreeNodeParams teb geb tax inc).lineMaintCost n m = 2 := rfl
/-- Transmission line investment cost in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_lineInvCost :
    (illustrativeThreeNodeParams teb geb tax inc).lineInvCost n m = 20 := rfl
/-- Transmission expansion budget in `illustrativeThreeNodeParams`. -/
@[simp, grind =] theorem illustrativeThreeNodeParams_transmBudget :
    (illustrativeThreeNodeParams teb geb tax inc).transmBudget = teb := rfl
end IllustrativeAccessors

/-- For any nonnegative budgets `teb`, `geb`, nonnegative carbon tax `tax`, and VRE incentive
`inc ≤ 1`, `illustrativeThreeNodeParams teb geb tax inc` satisfies all standing parameter
predicates, induces the complete 3-node transmission graph `⊤`, and admits joint centralized,
bi-level, and MPEC optimal solutions. -/
theorem illustrativeThreeNodeParams_standing_and_optima
    {teb : ℝ} {geb : Fin 2 → ℝ} {tax inc : ℝ}
    (hteb : 0 ≤ teb) (hgeb : ∀ i : Fin 2, 0 ≤ geb i) (htax : 0 ≤ tax) (hinc : inc ≤ 1) :
    let p := illustrativeThreeNodeParams teb geb tax inc
    HasPosProbs p ∧ HasPositiveHours p ∧ HasPosDemandSlope p ∧
      HasNonnegMarketCosts p ∧ HasNonnegInitCaps p ∧ HasSymmetricLines p ∧
      HasUnitIntervalVREAvail p ∧ HasNonnegRampRates p ∧ HasNonnegBudgets p ∧
      IsProbDist p.prob ∧ installedLineGraph p = ⊤ ∧
      ∃ u v d, IsCentralOptimal p u v ∧ IsBilevelOptimal p u v ∧ IsMPECOptimal p u v d := by
  intro p
  have hprob : HasPosProbs p := fun s ↦ by simp [p]
  have hhours : HasPositiveHours p := fun t ↦ by simp [p]
  have hslope : HasPosDemandSlope p := fun s t n ↦ by fin_cases n <;> norm_num [p]
  have hcost : HasNonnegMarketCosts p := by
    refine ⟨fun _ _ _ ↦ by norm_num [p], fun _ _ _ ↦ by norm_num [p],
      fun _ _ _ ↦ by norm_num [p], fun _ ↦ by simpa [p] using htax,
      fun _ _ _ ↦ by norm_num [p], fun n i r ↦ ?_,
      fun _ _ ↦ by norm_num [p], fun _ _ ↦ by norm_num [p]⟩
    simp only [p, illustrativeThreeNodeParams_vreInvCost]
    exact mul_nonneg (sub_nonneg.mpr hinc) (by norm_num)
  have hcap : HasNonnegInitCaps p := by
    refine ⟨fun n i _ ↦ ?_, fun n i _ ↦ ?_, fun n m ↦ ?_⟩
    · fin_cases n <;> fin_cases i <;> norm_num [p]
    · fin_cases n <;> fin_cases i <;> norm_num [p]
    · by_cases h : n = m <;> simp [p, h]
  have hsymm : HasSymmetricLines p := by
    refine ⟨fun n m ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    by_cases h : n = m <;> simp [p, h, eq_comm]
  have havail : HasUnitIntervalVREAvail p := fun s t n r ↦ by
    fin_cases n <;> simp [p] <;> norm_num
  have hramp : HasNonnegRampRates p := fun _ _ _ ↦ ⟨by norm_num [p], by norm_num [p]⟩
  have hbud : HasNonnegBudgets p := ⟨hteb, hgeb⟩
  have hdist : IsProbDist p.prob := ⟨fun s ↦ (hprob.pos s).le, by simp [p]⟩
  have htop : installedLineGraph p = ⊤ := by
    ext n m
    simp only [installedLineGraph_adj, SimpleGraph.top_adj, p,
      illustrativeThreeNodeParams_lineInitCap]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1.ne) (fun h2 ↦ h2.1.ne'), fun hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, by simp [hlt.ne]⟩
    · exact Or.inr ⟨hgt, by simp [hgt.ne]⟩
  obtain ⟨u, v, hcent⟩ :=
    exists_isCentralOptimal hprob.nonneg hhours hslope hcost hcap havail hramp hbud
  have hbi : IsBilevelOptimal p u v := isBilevelOptimal_of_isCentralOptimal hcent
  obtain ⟨d, hmpec⟩ :=
    (isBilevelOptimal_iff_exists_isMPECOptimal hprob.nonneg hhours
      hslope.hasNonnegDemandSlope).mp hbi
  exact ⟨hprob, hhours, hslope, hcost, hcap, hsymm, havail, hramp, hbud, hdist, htop,
    u, v, d, hcent, hbi, hmpec⟩

end CaseStudies

end Papers.arxiv_2302_10562
