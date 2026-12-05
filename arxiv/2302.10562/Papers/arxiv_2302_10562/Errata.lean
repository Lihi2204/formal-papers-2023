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

import Mathlib.Tactic.Linarith

/-!
# Literal Source Discrepancies and Counterexamples for `arXiv:2302.10562v5`

Formalizes the literal source formulas from Belyak, Gabriel, Khabarov, and Oliveira
(`arXiv:2302.10562v5`) and constructs five counterexamples on `MarketParams` instances satisfying
all ten standing assumptions (`IsStandingParams`), documenting the discrepancies addressed by the
amended formulations in `MarketParams.lean` and `LowerLevelKKT.lean`.

## Main declarations

- `IsStandingParams`, `isStandingParams_def`, `isStandingParams_iff`, and projections.
- Discrepancy 1 (`\eqref{ulm: objective}`, `main.tex` l. 354): `literalUpperWelfare`,
  `literalUpperWelfare_def`, `IsLiteralBilevelOptimal`, `isLiteralBilevelOptimal_def`,
  `isLiteralBilevelOptimal_iff`, `erratum1_literalUpperWelfare_diverges_from_central_fin2`.
- Discrepancy 2 (Sec. 3 `\label{sec: mppdc}`, `main.tex` ll. 376–380): `IsLiteralSignLowerStat`,
  `isLiteralSignLowerStat_def`, `isLiteralSignLowerStat_iff`,
  `erratum2_literal_plus_obj_grad_kkt_unsatisfiable`.
- Discrepancy 3 (Sec. 3 `stat_convGen`, `main.tex` l. 376): `IsNoNextRampLowerStat`,
  `isNoNextRampLowerStat_def`, `isNoNextRampLowerStat_iff`,
  `erratum3_no_next_ramp_kkt_unsatisfiable`.
- Discrepancy 4 (Sec. 3 `stat_demand` & complementarity, `main.tex` l. 378, ll. 390–393; App. C
  `Dual variables` table, ll. 958–977): `IsNoLamDemandLowerStat`, `isNoLamDemandLowerStat_def`,
  `isNoLamDemandLowerStat_iff`, `erratum4_no_lamDemand_kkt_unsatisfiable`.
- Discrepancy 5 (Sec. 3 `stat_flow`, `main.tex` ll. 381–382): `IsFlowGeOnlyLowerStat`,
  `isFlowGeOnlyLowerStat_def`, `isFlowGeOnlyLowerStat_iff`,
  `erratum5_flow_ge_only_kkt_not_sufficient`.

## Source correspondence & formalization notes

Source: `main.tex` (`arXiv:2302.10562v5`: Sec. 2.3
`\eqref{ulm: objective}` l. 354; Sec. 3 `\label{sec: mppdc}` ll. 376–382, 390–393; App. C
`Dual variables` table, ll. 958–977). Each theorem demonstrates how the literal source formula
diverges from the amended formulations in `MarketParams.lean` and `LowerLevelKKT.lean`: (1) missing
`/ T_t` in `\eqref{ulm: objective}`; (2) maximization-sign objective gradients paired with
`+\beta \nabla g - \lambda = 0`; (3) omitted period-`(t + 1)` adjoint ramping terms; (4) omitted
`lamDemand`; (5) flow stationarity restricted to `m ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10562

/-! ### 1. Standing Parameter Bundle and Counterexample Helpers -/

section StandingParams

variable {N S E R I : Type*} {nT : ℕ}

/-- Bundle of all ten standing parameter assumptions (`HasPosProbs` through `IsProbDist`). -/
def IsStandingParams [Fintype S] (params : MarketParams N S E R I nT) : Prop :=
  HasPosProbs params ∧ HasPositiveHours params ∧ HasPosDemandSlope params ∧
    HasNonnegMarketCosts params ∧ HasNonnegInitCaps params ∧ HasSymmetricLines params ∧
    HasUnitIntervalVREAvail params ∧ HasNonnegRampRates params ∧ HasNonnegBudgets params ∧
    IsProbDist params.prob

/-- Definitional unfolding of `IsStandingParams`. -/
theorem isStandingParams_def [Fintype S] (p : MarketParams N S E R I nT) :
    IsStandingParams p = (HasPosProbs p ∧ HasPositiveHours p ∧ HasPosDemandSlope p ∧
      HasNonnegMarketCosts p ∧ HasNonnegInitCaps p ∧ HasSymmetricLines p ∧
      HasUnitIntervalVREAvail p ∧ HasNonnegRampRates p ∧ HasNonnegBudgets p ∧
      IsProbDist p.prob) := rfl

/-- Characterization of `IsStandingParams` as a conjunction of all ten standing assumptions. -/
@[simp, grind =] theorem isStandingParams_iff [Fintype S] (p : MarketParams N S E R I nT) :
    IsStandingParams p ↔ HasPosProbs p ∧ HasPositiveHours p ∧ HasPosDemandSlope p ∧
      HasNonnegMarketCosts p ∧ HasNonnegInitCaps p ∧ HasSymmetricLines p ∧
      HasUnitIntervalVREAvail p ∧ HasNonnegRampRates p ∧ HasNonnegBudgets p ∧
      IsProbDist p.prob := Iff.rfl

section StandingParamsProj
variable [Fintype S] {p : MarketParams N S E R I nT}
/-- Extract `HasPosProbs` from `IsStandingParams`. -/
theorem IsStandingParams.posProbs (h : IsStandingParams p) : HasPosProbs p := h.1
/-- Extract `HasPositiveHours` from `IsStandingParams`. -/
theorem IsStandingParams.positiveHours (h : IsStandingParams p) : HasPositiveHours p := h.2.1
/-- Extract `HasPosDemandSlope` from `IsStandingParams`. -/
theorem IsStandingParams.posDemandSlope (h : IsStandingParams p) : HasPosDemandSlope p := h.2.2.1
/-- Extract `HasNonnegMarketCosts` from `IsStandingParams`. -/
theorem IsStandingParams.nonnegMarketCosts (h : IsStandingParams p) :
    HasNonnegMarketCosts p := h.2.2.2.1
/-- Extract `HasNonnegInitCaps` from `IsStandingParams`. -/
theorem IsStandingParams.nonnegInitCaps (h : IsStandingParams p) :
    HasNonnegInitCaps p := h.2.2.2.2.1
/-- Extract `HasSymmetricLines` from `IsStandingParams`. -/
theorem IsStandingParams.symmetricLines (h : IsStandingParams p) :
    HasSymmetricLines p := h.2.2.2.2.2.1
/-- Extract `HasUnitIntervalVREAvail` from `IsStandingParams`. -/
theorem IsStandingParams.unitIntervalVREAvail (h : IsStandingParams p) :
    HasUnitIntervalVREAvail p := h.2.2.2.2.2.2.1
/-- Extract `HasNonnegRampRates` from `IsStandingParams`. -/
theorem IsStandingParams.nonnegRampRates (h : IsStandingParams p) :
    HasNonnegRampRates p := h.2.2.2.2.2.2.2.1
/-- Extract `HasNonnegBudgets` from `IsStandingParams`. -/
theorem IsStandingParams.nonnegBudgets (h : IsStandingParams p) :
    HasNonnegBudgets p := h.2.2.2.2.2.2.2.2.1
/-- Extract `IsProbDist` from `IsStandingParams`. -/
theorem IsStandingParams.probDist (h : IsStandingParams p) : IsProbDist p.prob :=
  h.2.2.2.2.2.2.2.2.2
end StandingParamsProj

private def mkErrParams {N : Type*} {nT : ℕ} (hrs : ℝ) (dInt : Fin nT → N → ℝ)
    (gBud cMaint cOp : ℝ) (cInit : N → ℝ) (rUp vMaint lInit tBud : ℝ) :
    MarketParams N (Fin 1) (Fin 1) (Fin 1) (Fin 1) nT where
  hours := fun _ ↦ hrs; prob := fun _ ↦ 1; demandSlope := fun _ _ _ ↦ 1
  demandIntercept := fun _ t n ↦ dInt t n; genBudget := fun _ ↦ gBud
  convMaintCost := fun _ _ _ ↦ cMaint; convOpCost := fun _ _ _ ↦ cOp
  convInitCap := fun n _ _ ↦ cInit n; convInvCost := fun _ _ _ ↦ 1
  rampUpRate := fun _ _ _ ↦ rUp; rampDownRate := fun _ _ _ ↦ 1; carbonTax := fun _ ↦ 0
  vreMaintCost := fun _ _ _ ↦ vMaint; vreInitCap := fun _ _ _ ↦ 0; vreInvCost := fun _ _ _ ↦ 1
  vreAvail := fun _ _ _ _ ↦ 1; lineInitCap := fun _ _ ↦ lInit; lineMaintCost := fun _ _ ↦ 0
  lineInvCost := fun _ _ ↦ 1; transmBudget := tBud

private lemma mkErrParams_standing {N : Type*} {nT : ℕ} {hrs : ℝ} {dInt : Fin nT → N → ℝ}
    {gBud cMaint cOp : ℝ} {cInit : N → ℝ} {rUp vMaint lInit tBud : ℝ} (hhrs : 0 < hrs)
    (hgBud : 0 ≤ gBud) (hcMaint : 0 ≤ cMaint) (hcOp : 0 ≤ cOp) (hcInit : ∀ n, 0 ≤ cInit n)
    (hrUp : 0 ≤ rUp) (hvMaint : 0 ≤ vMaint) (hlInit : 0 ≤ lInit) (htBud : 0 ≤ tBud) :
    IsStandingParams (mkErrParams hrs dInt gBud cMaint cOp cInit rUp vMaint lInit tBud) := by
  refine ⟨fun _ ↦ by simp [mkErrParams], fun _ ↦ hhrs, fun _ _ _ ↦ by simp [mkErrParams],
    ⟨fun _ _ _ ↦ hcMaint, fun _ _ _ ↦ hcOp, fun _ _ _ ↦ by simp [mkErrParams],
      fun _ ↦ by simp [mkErrParams], fun _ _ _ ↦ hvMaint, fun _ _ _ ↦ by simp [mkErrParams],
      fun _ _ ↦ by simp [mkErrParams], fun _ _ ↦ by simp [mkErrParams]⟩,
    ⟨fun n _ _ ↦ hcInit n, fun _ _ _ ↦ by simp [mkErrParams], fun _ _ ↦ hlInit⟩,
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ _ _ _ ↦ by simp [mkErrParams],
    fun _ _ _ ↦ ⟨hrUp, by simp [mkErrParams]⟩, ⟨htBud, fun _ ↦ hgBud⟩,
    ⟨fun _ ↦ by simp [mkErrParams], by simp [mkErrParams]⟩⟩

private lemma fin2_zero_budget_vars_eq {hrs : ℝ} {dInt : Fin 1 → Fin 2 → ℝ}
    {cMaint cOp : ℝ} {cInit : Fin 2 → ℝ} {rUp vMaint lInit tBud : ℝ} (hcInit1 : cInit 1 = 0)
    {u : TransmPlan (Fin 2)} {vars : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1}
    (hl : IsLowerFeasible (mkErrParams hrs dInt 0 cMaint cOp cInit rUp vMaint lInit tBud) u vars) :
    vars.convExp 0 0 0 = 0 ∧ vars.convExp 1 0 0 = 0 ∧ vars.vreExp 0 0 0 = 0 ∧
      vars.vreExp 1 0 0 = 0 ∧ vars.vreGen 0 0 0 0 0 = 0 ∧ vars.vreGen 0 0 1 0 0 = 0 ∧
      vars.convGen 0 0 1 0 0 = 0 := by
  have hgb := hl.genBudgetFeas 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, mkErrParams, one_mul] at hgb
  have hce0_nn := hl.primalNonneg.convExp_nonneg 0 0 0
  have hce1_nn := hl.primalNonneg.convExp_nonneg 1 0 0
  have hve0_nn := hl.primalNonneg.vreExp_nonneg 0 0 0
  have hve1_nn := hl.primalNonneg.vreExp_nonneg 1 0 0
  have hce0 : vars.convExp 0 0 0 = 0 := by linarith
  have hce1 : vars.convExp 1 0 0 = 0 := by linarith
  have hve0 : vars.vreExp 0 0 0 = 0 := by linarith
  have hve1 : vars.vreExp 1 0 0 = 0 := by linarith
  have hv0 := hl.vreCapBound 0 0 0 0 0; have hv1 := hl.vreCapBound 0 0 1 0 0
  have hc1 := hl.convCapBound 0 0 1 0 0
  simp only [Fin.isValue, mkErrParams, hve0, hve1, hce1, hcInit1, add_zero, mul_zero,
    mul_one] at hv0 hv1 hc1
  exact ⟨hce0, hce1, hve0, hve1, le_antisymm hv0 (hl.primalNonneg.vreGen_nonneg 0 0 0 0 0),
    le_antisymm hv1 (hl.primalNonneg.vreGen_nonneg 0 0 1 0 0),
    le_antisymm hc1 (hl.primalNonneg.convGen_nonneg 0 0 1 0 0)⟩

private lemma isLowerFeasible_mkErrParams_fin2 {hrs : ℝ} {dInt : Fin 1 → Fin 2 → ℝ}
    {cMaint cOp : ℝ} {cInit : Fin 2 → ℝ} {rUp vMaint lInit tBud : ℝ}
    {u : TransmPlan (Fin 2)} {vars : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1}
    (hvre : vars.vreGen = 0) (hce : vars.convExp = 0) (hve : vars.vreExp = 0)
    (hbal0 : vars.demand 0 0 0 - vars.convGen 0 0 0 0 0 + vars.flow 0 0 0 1 = 0)
    (hbal1 : vars.demand 0 0 1 - vars.convGen 0 0 1 0 0 - vars.flow 0 0 0 1 = 0)
    (hcg0_nn : 0 ≤ vars.convGen 0 0 0 0 0) (hcg1_nn : 0 ≤ vars.convGen 0 0 1 0 0)
    (hcg0_ub : vars.convGen 0 0 0 0 0 ≤ hrs * cInit 0)
    (hcg1_ub : vars.convGen 0 0 1 0 0 ≤ hrs * cInit 1)
    (hq0_nn : 0 ≤ vars.demand 0 0 0) (hq1_nn : 0 ≤ vars.demand 0 0 1)
    (hf_tri : ∀ n m, m ≤ n → vars.flow 0 0 n m = 0)
    (hf_bnd : ∀ n m, -(hrs * (lInit + u.lineExp n m)) ≤ vars.flow 0 0 n m ∧
      vars.flow 0 0 n m ≤ hrs * (lInit + u.lineExp n m)) :
    IsLowerFeasible (mkErrParams hrs dInt 0 cMaint cOp cInit rUp vMaint lInit tBud) u vars := by
  refine ⟨fun i ↦ by fin_cases i; simp [mkErrParams, hce, hve], fun s t n ↦ ?_,
    fun _ _ _ _ _ ↦ by simp [mkErrParams, hvre, hve], fun s t n i e ↦ ?_,
    fun _ _ ht ↦ absurd ht (by omega), fun _ _ ht ↦ absurd ht (by omega), fun s t n m ↦ ?_,
    fun s t n m hmn ↦ by fin_cases s; fin_cases t; exact hf_tri n m hmn,
    ⟨fun _ _ _ ↦ by simp [hce], fun _ _ _ ↦ by simp [hve],
      fun s t n ↦ by fin_cases s; fin_cases t; fin_cases n <;> assumption,
      fun s t n i e ↦ by
        fin_cases s; fin_cases t; fin_cases n <;> fin_cases i <;> fin_cases e <;> assumption,
      fun _ _ _ _ _ ↦ by simp [hvre]⟩⟩
  · fin_cases s; fin_cases t; fin_cases n
    · simpa [netOutflow_eq_ite, Fin.sum_univ_two, hvre, hf_tri 0 0 le_rfl] using hbal0
    · simpa [netOutflow_eq_ite, Fin.sum_univ_two, hvre, hf_tri 1 0 (by decide),
        hf_tri 1 1 le_rfl, sub_eq_add_neg] using hbal1
  · fin_cases s; fin_cases t; fin_cases n <;> fin_cases i <;> fin_cases e <;>
      simpa [mkErrParams, hce] using by first | exact hcg0_ub | exact hcg1_ub
  · fin_cases s; fin_cases t; simpa [lineTotalCap_def, mkErrParams] using hf_bnd n m

end StandingParams

/-! ### 2. Erratum 1: Missing `/ T_t` Divisor in `\eqref{ulm: objective}` -/

section Erratum1

variable {N S E R I : Type*} {nT : ℕ}

/-- Literal upper-level objective from `\eqref{ulm: objective}` (`arXiv:2302.10562v5`, `main.tex`
line 354), omitting the `/ params.hours t` divisor in the quadratic consumer-surplus term. -/
noncomputable def literalUpperWelfare [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) : ℝ :=
  (∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s * (params.demandIntercept s t n *
    vars.demand s t n - (1 / 2 : ℝ) * params.demandSlope s t n * (vars.demand s t n) ^ 2)) -
    convGenOpCost params vars - genCapCost params vars - transmCost params u

/-- Definitional unfolding of `literalUpperWelfare`. -/
theorem literalUpperWelfare_def [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    literalUpperWelfare params u vars = (∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
      (params.demandIntercept s t n * vars.demand s t n - (1 / 2 : ℝ) * params.demandSlope s t n *
        (vars.demand s t n) ^ 2)) -
      convGenOpCost params vars - genCapCost params vars - transmCost params u := rfl

/-- Bi-level optimality evaluated using `literalUpperWelfare` over `IsBilevelFeasible`. -/
def IsLiteralBilevelOptimal [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R]
    [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : Prop :=
  IsBilevelFeasible p u v ∧
    ∀ u' v', IsBilevelFeasible p u' v' → literalUpperWelfare p u' v' ≤ literalUpperWelfare p u v

/-- Definitional unfolding of `IsLiteralBilevelOptimal`. -/
theorem isLiteralBilevelOptimal_def [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsLiteralBilevelOptimal p u v = (IsBilevelFeasible p u v ∧
      ∀ u' v', IsBilevelFeasible p u' v' →
        literalUpperWelfare p u' v' ≤ literalUpperWelfare p u v) := rfl

/-- Characterization of `IsLiteralBilevelOptimal`. -/
@[grind =] theorem isLiteralBilevelOptimal_iff [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsLiteralBilevelOptimal p u v ↔ IsBilevelFeasible p u v ∧
      ∀ u' v', IsBilevelFeasible p u' v' →
        literalUpperWelfare p u' v' ≤ literalUpperWelfare p u v := Iff.rfl

private def err1Params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 :=
  mkErrParams 10 (fun _ n ↦ if n = 0 then 0 else 20) 0 0 0 (fun n ↦ if n = 0 then 10 else 0)
    1 0 0 1000

private def err1UStar : TransmPlan (Fin 2) := ⟨fun n m ↦ if n = m then 0 else 10⟩

private def err1VarsStar : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 where
  convGen := fun _ _ n _ _ ↦ if n = 0 then 100 else 0; vreGen := 0
  demand := fun _ _ n ↦ if n = 0 then 0 else 100
  flow := fun _ _ n m ↦ if n = 0 ∧ m = 1 then 100 else 0; convExp := 0; vreExp := 0

private lemma err1Params_standing : IsStandingParams err1Params :=
  mkErrParams_standing (by norm_num) le_rfl le_rfl le_rfl
    (fun n ↦ by fin_cases n <;> norm_num) (by norm_num) le_rfl le_rfl (by norm_num)

private lemma err1_centralOptimal : IsCentralOptimal err1Params err1UStar err1VarsStar := by
  have hfeas : IsCentralFeasible err1Params err1UStar err1VarsStar := by
    refine ⟨⟨fun n m ↦ by fin_cases n <;> fin_cases m <;> simp [err1UStar], ?_,
        fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [err1UStar]⟩, ?_⟩
    · simp only [isTransmBudgetFeas_iff, Fin.sum_univ_two, Fin.isValue, err1Params, mkErrParams,
        err1UStar]; norm_num
    · exact isLowerFeasible_mkErrParams_fin2 rfl rfl rfl
        (by norm_num [err1VarsStar]) (by norm_num [err1VarsStar]) (by norm_num [err1VarsStar])
        (by norm_num [err1VarsStar]) (by norm_num [err1VarsStar]) (by norm_num [err1VarsStar])
        (by norm_num [err1VarsStar]) (by norm_num [err1VarsStar])
        (fun n m hmn ↦ by fin_cases n <;> fin_cases m <;> simp [err1VarsStar] at hmn ⊢)
        (fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [err1UStar, err1VarsStar])
  have hwStar : centralWelfare err1Params err1UStar err1VarsStar = 1490 := by
    simp only [centralWelfare_def, demandSurplus_def, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, err1Params, mkErrParams, err1UStar, err1VarsStar]; norm_num
  rw [isCentralOptimal_iff]; refine ⟨hfeas, fun u vars hc ↦ ?_⟩
  obtain ⟨hce0, hce1, hve0, hve1, hv0, hv1, hc1⟩ :=
    fin2_zero_budget_vars_eq (cInit := fun n ↦ if n = 0 then 10 else 0) rfl hc.lower
  have hc0 := hc.lower.convCapBound 0 0 0 0 0
  have hb0 := hc.lower.powerBalance 0 0 0; have hb1 := hc.lower.powerBalance 0 0 1
  simp only [Fin.sum_univ_one, Fin.isValue, netOutflow_eq_ite, Fin.sum_univ_two, err1Params,
    mkErrParams, hce0, hv0, hv1, hc1, ↓reduceIte, add_zero] at hc0 hb0 hb1
  norm_num at hb0 hb1
  have hfl_ub := (hc.lower.flowBound 0 0 0 1).2
  simp only [lineTotalCap_def, err1Params, mkErrParams, zero_add] at hfl_ub
  have hus := hc.upper.lineSymm 1 0
  have hcw : centralWelfare err1Params u vars = -(1 / 20 : ℝ) * (vars.demand 0 0 0) ^ 2 +
      (20 * vars.demand 0 0 1 - (1 / 20 : ℝ) * (vars.demand 0 0 1) ^ 2) -
      u.lineExp 0 1 - (1 / 2 : ℝ) * u.lineExp 0 0 - (1 / 2 : ℝ) * u.lineExp 1 1 := by
    simp only [centralWelfare_def, demandSurplus_def, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, err1Params, mkErrParams, hce0, hce1, hve0, hve1, hus]; norm_num; ring
  have hq0_nn := hc.lower.primalNonneg.demand_nonneg 0 0 0
  linarith [sq_nonneg (vars.demand 0 0 0), hc.upper.lineExp_nonneg 0 0,
    hc.upper.lineExp_nonneg 1 1, mul_nonneg (by linarith : 0 ≤ 100 - vars.demand 0 0 1)
      (by linarith : 0 ≤ 149 / 10 - vars.demand 0 0 1 / 20)]

/-- Demonstrates for Section 2.3 (`\eqref{ulm: objective}`, `arXiv:2302.10562v5`, `main.tex`
line 354) that omitting the `/ T_t` divisor in the upper-level quadratic demand term diverges from
centralized planning and reverses the comparison against `(0, 0)` on an `IsStandingParams`
instance. -/
theorem erratum1_literalUpperWelfare_diverges_from_central_fin2 :
    ∃ (params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1)
      (uStar : TransmPlan (Fin 2))
      (varsStar : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1),
      IsStandingParams params ∧ IsCentralOptimal params uStar varsStar ∧
      IsBilevelOptimal params uStar varsStar ∧
      literalUpperWelfare params uStar varsStar < literalUpperWelfare params 0 0 ∧
      ¬ IsLiteralBilevelOptimal params uStar varsStar := by
  have hcent := err1_centralOptimal; have hbi := isBilevelOptimal_of_isCentralOptimal hcent
  have hwStar : literalUpperWelfare err1Params err1UStar err1VarsStar = -3010 := by
    simp [literalUpperWelfare_def, convGenOpCost_def, genCapCost_def, transmCost_def,
      Fin.sum_univ_two, err1Params, mkErrParams, err1UStar, err1VarsStar]; norm_num
  have hw0 : literalUpperWelfare err1Params 0 0 = 0 := by
    simp [literalUpperWelfare_def, convGenOpCost_def, genCapCost_def, transmCost_def,
      err1Params, mkErrParams]
  have h0_lower : IsLowerOptimal err1Params 0 0 := by
    rw [isLowerOptimal_iff]
    refine ⟨isLowerFeasible_zero err1Params_standing.positiveHours
      err1Params_standing.nonnegInitCaps err1Params_standing.unitIntervalVREAvail
      err1Params_standing.nonnegRampRates err1Params_standing.nonnegBudgets (fun _ _ ↦ le_rfl),
      fun vars hv ↦ ?_⟩
    obtain ⟨hce0, hce1, hve0, hve1, _, hv1, hc1⟩ :=
      fin2_zero_budget_vars_eq (cInit := fun n ↦ if n = 0 then 10 else 0) rfl hv
    have hfl_lo := (hv.flowBound 0 0 0 1).1; have hfl_hi := (hv.flowBound 0 0 0 1).2
    simp only [lineTotalCap_zero, err1Params, mkErrParams] at hfl_lo hfl_hi
    have hfl : vars.flow 0 0 0 1 = 0 := by linarith
    have hb1 := hv.powerBalance 0 0 1
    simp only [Fin.sum_univ_one, Fin.isValue, netOutflow_eq_ite, Fin.sum_univ_two, hv1, hc1, hfl,
      add_zero] at hb1; norm_num at hb1
    have hq1 : vars.demand 0 0 1 = 0 := by linarith
    have hlw : lowerWelfare err1Params vars = -(1 / 20 : ℝ) * (vars.demand 0 0 0) ^ 2 := by
      simp only [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, err1Params, mkErrParams, hce0, hce1, hve0,
        hve1, hq1]; norm_num; ring
    have hlw0 : lowerWelfare err1Params 0 = 0 := by
      simp [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def,
        err1Params, mkErrParams]
    linarith [sq_nonneg (vars.demand 0 0 0)]
  have h0_bi : IsBilevelFeasible err1Params 0 0 := (isBilevelFeasible_iff _ _ _).mpr
    ⟨isUpperFeasible_zero err1Params_standing.nonnegBudgets.transmBudget_nonneg, h0_lower⟩
  refine ⟨err1Params, err1UStar, err1VarsStar, err1Params_standing, hcent, hbi, by linarith, ?_⟩
  rw [isLiteralBilevelOptimal_iff]; intro hlit; linarith [hlit.2 0 0 h0_bi]

end Erratum1

/-! ### 3. Erratum 2: Maximization-Sign Objective Gradients in Section 3 KKT Stationarity -/

section Erratum2

variable {N S E R I : Type*} {nT : ℕ}

/-- Literal Section 3 stationarity system (`\label{sec: mppdc}`, `arXiv:2302.10562v5`, `main.tex`
lines 376–380) pairing maximization-sign objective gradients `+\nabla \eqref{llm: objective}` with
`+\beta \nabla g - \lambda = 0`, contrasted with the amended system in `LowerLevelKKT.lean`. -/
def IsLiteralSignLowerStat [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : Prop :=
  (∀ s t n i e, -p.prob s * (p.convOpCost n i e + p.carbonTax e) - d.theta s t n +
      d.betaConvCap s t n i e + (if 0 < t.val then d.betaRampUp s t n i e -
        d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then -d.betaRampUp s
          ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e else 0) -
      d.lamConvGen s t n i e = 0) ∧
    (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
    (∀ s t n, p.prob s * invDemandPrice p s t n (v.demand s t n) + d.theta s t n -
      d.lamDemand s t n = 0) ∧
    (∀ n i e, -(p.convMaintCost n i e + p.convInvCost n i e) + d.betaGenBudget i * p.convInvCost
      n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
      (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
        d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
        p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
    (∀ n i r, -(p.vreMaintCost n i r + p.vreInvCost n i r) + d.betaGenBudget i * p.vreInvCost
      n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
      d.lamVREExp n i r = 0) ∧
    (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
      d.betaFlowLower s t n m = 0) ∧
    (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
      d.lamFlowZero s t n m = 0)

/-- Definitional unfolding of `IsLiteralSignLowerStat`. -/
theorem isLiteralSignLowerStat_def [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsLiteralSignLowerStat p v d = ((∀ s t n i e, -p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then
          -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
        else 0) - d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, p.prob s * invDemandPrice p s t n (v.demand s t n) + d.theta s t n -
        d.lamDemand s t n = 0) ∧
      (∀ n i e, -(p.convMaintCost n i e + p.convInvCost n i e) + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, -(p.vreMaintCost n i r + p.vreInvCost n i r) + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
        d.betaFlowLower s t n m = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0)) := rfl

/-- Characterization of `IsLiteralSignLowerStat`. -/
@[simp, grind =] theorem isLiteralSignLowerStat_iff [LinearOrder N] [Fintype S]
    (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsLiteralSignLowerStat p v d ↔ (∀ s t n i e, -p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then
          -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
        else 0) - d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, p.prob s * invDemandPrice p s t n (v.demand s t n) + d.theta s t n -
        d.lamDemand s t n = 0) ∧
      (∀ n i e, -(p.convMaintCost n i e + p.convInvCost n i e) + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, -(p.vreMaintCost n i r + p.vreInvCost n i r) + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
        d.betaFlowLower s t n m = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0) := Iff.rfl

private def err2Params : MarketParams (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 :=
  mkErrParams 1 (fun _ _ ↦ 1) 1 1 10 (fun _ ↦ 0) 1 1 0 0

private lemma err2Params_standing : IsStandingParams err2Params :=
  mkErrParams_standing one_pos zero_le_one zero_le_one (by norm_num)
    (fun _ ↦ le_rfl) zero_le_one zero_le_one le_rfl le_rfl

/-- Demonstrates for Section 3 (`\label{sec: mppdc}`, `arXiv:2302.10562v5`, `main.tex`
lines 376–380) that pairing maximization-sign objective gradients `+\nabla \eqref{llm: objective}`
with `+\beta \nabla g - \lambda = 0` yields an unsatisfiable KKT system at the true lower-level
optimum `0`. -/
theorem erratum2_literal_plus_obj_grad_kkt_unsatisfiable :
    ∃ (params : MarketParams (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1),
      IsStandingParams params ∧ IsLowerOptimal params 0 0 ∧
      ¬ ∃ d, IsLowerFeasible params 0 0 ∧ IsDualNonneg d ∧
        IsLowerCompSlack params 0 0 d ∧ IsLiteralSignLowerStat params 0 d := by
  have hopt : IsLowerOptimal err2Params 0 0 := by
    rw [isLowerOptimal_iff]
    refine ⟨isLowerFeasible_zero err2Params_standing.positiveHours
      err2Params_standing.nonnegInitCaps err2Params_standing.unitIntervalVREAvail
      err2Params_standing.nonnegRampRates err2Params_standing.nonnegBudgets (fun _ _ ↦ le_rfl),
      fun vars hv ↦ ?_⟩
    have hb := hv.powerBalance 0 0 0
    simp only [Fin.sum_univ_one, Fin.isValue, netOutflow_eq_ite, sub_self, add_zero] at hb
    have hvc := hv.vreCapBound 0 0 0 0 0; have hcc := hv.convCapBound 0 0 0 0 0
    simp only [Fin.isValue, err2Params, mkErrParams, one_mul, mul_one, zero_add] at hvc hcc
    have hlw : lowerWelfare err2Params vars = (vars.demand 0 0 0 - (1 / 2 : ℝ) *
        (vars.demand 0 0 0) ^ 2) - 10 * vars.convGen 0 0 0 0 0 -
        (2 * vars.vreExp 0 0 0 + 2 * vars.convExp 0 0 0) := by
      simp [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def, err2Params,
        mkErrParams]; ring
    have hlw0 : lowerWelfare err2Params 0 = 0 := by simp [lowerWelfare_def, demandSurplus_def,
      convGenOpCost_def, genCapCost_def, err2Params, mkErrParams]
    nlinarith [sq_nonneg (vars.demand 0 0 0), hv.primalNonneg.demand_nonneg 0 0 0,
      hv.primalNonneg.convGen_nonneg 0 0 0 0 0, hv.primalNonneg.convExp_nonneg 0 0 0,
      hv.primalNonneg.vreExp_nonneg 0 0 0]
  refine ⟨err2Params, err2Params_standing, hopt, ?_⟩
  rintro ⟨d, _, hnn, hcomp, hstat⟩
  have hgb := hcomp.comp_genBudget 0
  simp only [Fin.sum_univ_one, Fin.isValue, err2Params, mkErrParams, zero_vreExp, zero_convExp,
    mul_zero, add_zero, zero_sub, mul_neg, mul_one, neg_eq_zero] at hgb
  have hce := hstat.2.2.2.1 0 0 0
  simp only [Fin.sum_univ_one, Fin.isValue, err2Params, mkErrParams, hgb, zero_mul, add_zero,
    one_mul, Fin.val_zero, lt_self_iff_false, ↓reduceIte, sub_zero] at hce
  linarith [hnn.betaConvCap_nonneg 0 0 0 0 0, hnn.lamConvExp_nonneg 0 0 0]

end Erratum2

/-! ### 4. Erratum 3: Omitted Period-`(t + 1)` Adjoint Ramping Terms -/

section Erratum3

variable {N S E R I : Type*} {nT : ℕ}

/-- Literal Section 3 stationarity system (`arXiv:2302.10562v5`, `main.tex` line 376) omitting the
period-`(t + 1)` adjoint ramping terms in `stat_convGen` compared with the amended system in
`LowerLevelKKT.lean`. -/
def IsNoNextRampLowerStat [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : Prop :=
  (∀ s t n i e, p.prob s * (p.convOpCost n i e + p.carbonTax e) - d.theta s t n +
      d.betaConvCap s t n i e + (if 0 < t.val then d.betaRampUp s t n i e -
        d.betaRampDown s t n i e else 0) - d.lamConvGen s t n i e = 0) ∧
    (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
    (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n -
      d.lamDemand s t n = 0) ∧
    (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
      n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
      (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
        d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
        p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
    (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
      n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
      d.lamVREExp n i r = 0) ∧
    (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
      d.betaFlowLower s t n m = 0) ∧
    (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
      d.lamFlowZero s t n m = 0)

/-- Definitional unfolding of `IsNoNextRampLowerStat`. -/
theorem isNoNextRampLowerStat_def [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsNoNextRampLowerStat p v d = ((∀ s t n i e, p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) -
        d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n -
        d.lamDemand s t n = 0) ∧
      (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
        d.betaFlowLower s t n m = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0)) := rfl

/-- Characterization of `IsNoNextRampLowerStat`. -/
@[simp, grind =] theorem isNoNextRampLowerStat_iff [LinearOrder N] [Fintype S]
    (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsNoNextRampLowerStat p v d ↔ (∀ s t n i e, p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) -
        d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n -
        d.lamDemand s t n = 0) ∧
      (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
        d.betaFlowLower s t n m = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0) := Iff.rfl

private noncomputable def err3Params : MarketParams (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2 :=
  mkErrParams 1 (fun t _ ↦ if t = 0 then 1 else 20) 0 0 0 (fun _ ↦ 20) (1 / 4) 0 0 0

private def err3VarsStar : MarketVars (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2 where
  convGen := fun _ t _ _ _ ↦ if t = 0 then 8 else 13; vreGen := 0
  demand := fun _ t _ ↦ if t = 0 then 8 else 13; flow := 0; convExp := 0; vreExp := 0

private lemma err3Params_standing : IsStandingParams err3Params :=
  mkErrParams_standing one_pos le_rfl le_rfl le_rfl (fun _ ↦ by norm_num)
    (by norm_num) le_rfl le_rfl le_rfl

/-- Demonstrates for Section 3 (`\label{sec: mppdc}`, `arXiv:2302.10562v5`, `main.tex` line 376)
that omitting the period-`(t + 1)` adjoint ramping terms in `stat_convGen` renders the KKT system
unsatisfiable at the true lower-level optimum when the ramp-up constraint binds between periods
`0` and `1`. -/
theorem erratum3_no_next_ramp_kkt_unsatisfiable :
    ∃ (params : MarketParams (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2)
      (varsStar : MarketVars (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2),
      IsStandingParams params ∧ IsLowerOptimal params 0 varsStar ∧
      ¬ ∃ d, IsLowerFeasible params 0 varsStar ∧ IsDualNonneg d ∧
        IsLowerCompSlack params 0 varsStar d ∧ IsNoNextRampLowerStat params varsStar d := by
  have hfeasStar : IsLowerFeasible err3Params 0 err3VarsStar := by
    refine ⟨fun i ↦ by fin_cases i; simp [err3Params, mkErrParams, err3VarsStar],
      fun s t n ↦ ?_, fun s t n i r ↦ ?_, fun s t n i e ↦ ?_, fun s t ht n i e ↦ ?_,
      fun s t ht n i e ↦ ?_, fun s t n m ↦ ?_, fun _ _ _ _ _ ↦ rfl,
      ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl,
        fun _ t _ ↦ by fin_cases t <;> norm_num [err3VarsStar],
        fun _ t _ _ _ ↦ by fin_cases t <;> norm_num [err3VarsStar], fun _ _ _ _ _ ↦ le_rfl⟩⟩
    · fin_cases s; fin_cases t <;> fin_cases n <;> simp [netOutflow_eq_ite, err3VarsStar]
    · fin_cases s; fin_cases t <;> simp [err3Params, mkErrParams, err3VarsStar]
    · fin_cases s; fin_cases t <;> simp [err3Params, mkErrParams, err3VarsStar] <;> norm_num
    · fin_cases t <;> first
        | exact absurd ht (by decide) | (simp [err3Params, mkErrParams, err3VarsStar]; norm_num)
    · fin_cases t <;> first
        | exact absurd ht (by decide) | (simp [err3Params, mkErrParams, err3VarsStar]; norm_num)
    · simp [lineTotalCap_zero, err3Params, mkErrParams, err3VarsStar]
  have hopt : IsLowerOptimal err3Params 0 err3VarsStar := by
    rw [isLowerOptimal_iff]; refine ⟨hfeasStar, fun vars hv ↦ ?_⟩
    have hgb := hv.genBudgetFeas 0
    simp only [Fin.sum_univ_one, Fin.isValue, err3Params, mkErrParams] at hgb
    have hce : vars.convExp 0 0 0 = 0 := by
      linarith [hv.primalNonneg.convExp_nonneg 0 0 0, hv.primalNonneg.vreExp_nonneg 0 0 0]
    have hve : vars.vreExp 0 0 0 = 0 := by linarith [hv.primalNonneg.vreExp_nonneg 0 0 0]
    have hv0 := hv.vreCapBound 0 0 0 0 0; have hv1 := hv.vreCapBound 0 1 0 0 0
    simp only [Fin.isValue, err3Params, mkErrParams, hve, add_zero, mul_zero] at hv0 hv1
    have hvg0 := le_antisymm hv0 (hv.primalNonneg.vreGen_nonneg 0 0 0 0 0)
    have hvg1 := le_antisymm hv1 (hv.primalNonneg.vreGen_nonneg 0 1 0 0 0)
    have hb0 := hv.powerBalance 0 0 0; have hb1 := hv.powerBalance 0 1 0
    simp only [Fin.sum_univ_one, Fin.isValue, netOutflow_eq_ite, sub_self, add_zero,
      hvg0, hvg1] at hb0 hb1
    have hramp := hv.rampUpBound 0 ⟨1, by decide⟩ (by decide) 0 0 0
    simp only [Fin.isValue, err3Params, mkErrParams, hce, add_zero] at hramp; norm_num at hramp
    have hlw : lowerWelfare err3Params vars = (vars.demand 0 0 0 - (1 / 2 : ℝ) *
        (vars.demand 0 0 0) ^ 2) + (20 * vars.demand 0 1 0 - (1 / 2 : ℝ) *
        (vars.demand 0 1 0) ^ 2) := by
      simp only [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, err3Params, mkErrParams, hce, hve]
      norm_num
    have hlwStar : lowerWelfare err3Params err3VarsStar = 303 / 2 := by
      simp [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def,
        Fin.sum_univ_two, err3Params, mkErrParams, err3VarsStar]; norm_num
    nlinarith [sq_nonneg (vars.demand 0 0 0 - 8), sq_nonneg (vars.demand 0 1 0 - 13)]
  refine ⟨err3Params, err3VarsStar, err3Params_standing, hopt, ?_⟩
  rintro ⟨d, _, _, hcomp, hstat⟩
  have hcd := hcomp.comp_demand 0 0 0; have hcc := hcomp.comp_convCap 0 0 0 0 0
  have hcg := hcomp.comp_convGen 0 0 0 0 0
  simp only [Fin.isValue, err3Params, mkErrParams, err3VarsStar] at hcd hcc hcg
  have hlamd := (mul_eq_zero.mp hcd).resolve_right (by norm_num)
  have hbcc := (mul_eq_zero.mp hcc).resolve_right (by norm_num)
  have hlamcg := (mul_eq_zero.mp hcg).resolve_right (by norm_num)
  have hsd := hstat.2.2.1 0 0 0; have hscg := hstat.1 0 0 0 0 0
  simp only [Fin.isValue, invDemandPrice_def, err3Params, mkErrParams, err3VarsStar, ↓reduceIte,
    one_mul, div_one, hlamd, hbcc, hlamcg, Fin.val_zero, lt_self_iff_false, zero_add] at hsd hscg
  linarith

end Erratum3

/-! ### 5. Erratum 4: Omitted Demand Nonnegativity Multiplier `lamDemand` -/

section Erratum4

variable {N S E R I : Type*} {nT : ℕ}

/-- Literal Section 3 stationarity system (`arXiv:2302.10562v5`, `main.tex` line 378 and lines
390–393; Appendix C `Dual variables` table, lines 958–977) omitting the nonnegativity multiplier
`- d.lamDemand s t n` from demand stationarity `stat_demand`. -/
def IsNoLamDemandLowerStat [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : Prop :=
  (∀ s t n i e, p.prob s * (p.convOpCost n i e + p.carbonTax e) - d.theta s t n +
      d.betaConvCap s t n i e + (if 0 < t.val then d.betaRampUp s t n i e -
        d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then -d.betaRampUp s
          ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e else 0) -
      d.lamConvGen s t n i e = 0) ∧
    (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
    (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n = 0) ∧
    (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
      n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
      (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
        d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
        p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
    (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
      n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
      d.lamVREExp n i r = 0) ∧
    (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
      d.betaFlowLower s t n m = 0) ∧
    (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
      d.lamFlowZero s t n m = 0)

/-- Definitional unfolding of `IsNoLamDemandLowerStat`. -/
theorem isNoLamDemandLowerStat_def [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsNoLamDemandLowerStat p v d = ((∀ s t n i e, p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then
          -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
        else 0) - d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n = 0) ∧
      (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
        d.betaFlowLower s t n m = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0)) := rfl

/-- Characterization of `IsNoLamDemandLowerStat`. -/
@[simp, grind =] theorem isNoLamDemandLowerStat_iff [LinearOrder N] [Fintype S]
    (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsNoLamDemandLowerStat p v d ↔ (∀ s t n i e, p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then
          -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
        else 0) - d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n = 0) ∧
      (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, n < m → d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m -
        d.betaFlowLower s t n m = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0) := Iff.rfl

private def err4Params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 :=
  mkErrParams 1 (fun _ n ↦ if n = 0 then 1 else 100) 0 0 0 (fun n ↦ if n = 0 then 10 else 0)
    1 0 20 0

private def err4VarsStar : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 where
  convGen := fun _ _ n _ _ ↦ if n = 0 then 10 else 0; vreGen := 0
  demand := fun _ _ n ↦ if n = 0 then 0 else 10
  flow := fun _ _ n m ↦ if n = 0 ∧ m = 1 then 10 else 0; convExp := 0; vreExp := 0

private lemma err4Params_standing : IsStandingParams err4Params :=
  mkErrParams_standing one_pos le_rfl le_rfl le_rfl
    (fun n ↦ by fin_cases n <;> norm_num) zero_le_one le_rfl (by norm_num) le_rfl

/-- Demonstrates for Section 3 (`\label{sec: mppdc}`, `arXiv:2302.10562v5`, `main.tex` line 378
and lines 390–393) and the Appendix C `Dual variables` table (`main.tex` lines 958–977) that
omitting the demand nonnegativity multiplier `lamDemand` makes the KKT system unsatisfiable when
optimal nodal demand hits `0` at node `0`. -/
theorem erratum4_no_lamDemand_kkt_unsatisfiable :
    ∃ (params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1)
      (varsStar : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1),
      IsStandingParams params ∧ IsLowerOptimal params 0 varsStar ∧
      ¬ ∃ d, IsLowerFeasible params 0 varsStar ∧ IsDualNonneg d ∧
        IsLowerCompSlack params 0 varsStar d ∧ IsNoLamDemandLowerStat params varsStar d := by
  have hfeasStar : IsLowerFeasible err4Params 0 err4VarsStar :=
    isLowerFeasible_mkErrParams_fin2 rfl rfl rfl (by norm_num [err4VarsStar])
      (by norm_num [err4VarsStar]) (by norm_num [err4VarsStar]) (by norm_num [err4VarsStar])
      (by norm_num [err4VarsStar]) (by norm_num [err4VarsStar]) (by norm_num [err4VarsStar])
      (by norm_num [err4VarsStar])
      (fun n m hmn ↦ by fin_cases n <;> fin_cases m <;> simp [err4VarsStar] at hmn ⊢)
      (fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [err4VarsStar])
  have hopt : IsLowerOptimal err4Params 0 err4VarsStar := by
    rw [isLowerOptimal_iff]; refine ⟨hfeasStar, fun vars hv ↦ ?_⟩
    obtain ⟨hce0, hce1, hve0, hve1, hv0, hv1, hc1⟩ :=
      fin2_zero_budget_vars_eq (cInit := fun n ↦ if n = 0 then 10 else 0) rfl hv
    have hc0 := hv.convCapBound 0 0 0 0 0
    have hb0 := hv.powerBalance 0 0 0; have hb1 := hv.powerBalance 0 0 1
    simp only [Fin.sum_univ_one, Fin.isValue, netOutflow_eq_ite, Fin.sum_univ_two, err4Params,
      mkErrParams, hce0, hv0, hv1, hc1, ↓reduceIte, add_zero] at hc0 hb0 hb1
    norm_num at hb0 hb1
    have hlw : lowerWelfare err4Params vars = (vars.demand 0 0 0 - (1 / 2 : ℝ) *
        (vars.demand 0 0 0) ^ 2) + (100 * vars.demand 0 0 1 - (1 / 2 : ℝ) *
        (vars.demand 0 0 1) ^ 2) := by
      simp only [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, err4Params, mkErrParams, hce0, hce1, hve0,
        hve1]; norm_num
    have hlwStar : lowerWelfare err4Params err4VarsStar = 950 := by
      simp [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def,
        Fin.sum_univ_two, err4Params, mkErrParams, err4VarsStar]; norm_num
    nlinarith [sq_nonneg (vars.demand 0 0 0), sq_nonneg (vars.demand 0 0 1 - 10),
      hv.primalNonneg.demand_nonneg 0 0 0]
  refine ⟨err4Params, err4VarsStar, err4Params_standing, hopt, ?_⟩
  rintro ⟨d, _, _, hcomp, hstat⟩
  have hfu := hcomp.comp_flowUpper 0 0 0 1; have hfl := hcomp.comp_flowLower 0 0 0 1
  simp only [lineTotalCap_zero, Fin.isValue, err4Params, mkErrParams, err4VarsStar] at hfu hfl
  norm_num at hfu hfl
  have hsd0 := hstat.2.2.1 0 0 0; have hsd1 := hstat.2.2.1 0 0 1
  have hsfl := hstat.2.2.2.2.2.1 0 0 0 1 (by decide)
  simp only [Fin.isValue, invDemandPrice_def, err4Params, mkErrParams, err4VarsStar,
    ↓reduceIte] at hsd0 hsd1
  norm_num at hsd0 hsd1; linarith

end Erratum4

/-! ### 6. Erratum 5: Flow Stationarity Restricted to `m ≤ n` -/

section Erratum5

variable {N S E R I : Type*} {nT : ℕ}

/-- Literal Section 3 stationarity system (`arXiv:2302.10562v5`, `main.tex` lines 381–382) omitting
the `n < m` flow stationarity equation `stat_flow_lt` and retaining only the `m ≤ n` equation
`stat_flow_ge`. -/
def IsFlowGeOnlyLowerStat [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : Prop :=
  (∀ s t n i e, p.prob s * (p.convOpCost n i e + p.carbonTax e) - d.theta s t n +
      d.betaConvCap s t n i e + (if 0 < t.val then d.betaRampUp s t n i e -
        d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then -d.betaRampUp s
          ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e else 0) -
      d.lamConvGen s t n i e = 0) ∧
    (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
    (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n -
      d.lamDemand s t n = 0) ∧
    (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
      n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
      (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
        d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
        p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
    (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
      n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
      d.lamVREExp n i r = 0) ∧
    (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
      d.lamFlowZero s t n m = 0)

/-- Definitional unfolding of `IsFlowGeOnlyLowerStat`. -/
theorem isFlowGeOnlyLowerStat_def [LinearOrder N] [Fintype S] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsFlowGeOnlyLowerStat p v d = ((∀ s t n i e, p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then
          -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
        else 0) - d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n -
        d.lamDemand s t n = 0) ∧
      (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0)) := rfl

/-- Characterization of `IsFlowGeOnlyLowerStat`. -/
@[simp, grind =] theorem isFlowGeOnlyLowerStat_iff [LinearOrder N] [Fintype S]
    (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsFlowGeOnlyLowerStat p v d ↔ (∀ s t n i e, p.prob s * (p.convOpCost n i e +
        p.carbonTax e) - d.theta s t n + d.betaConvCap s t n i e + (if 0 < t.val then
          d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) + (if ht1 : t.val + 1 < nT then
          -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
        else 0) - d.lamConvGen s t n i e = 0) ∧
      (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
      (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) + d.theta s t n -
        d.lamDemand s t n = 0) ∧
      (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e + d.betaGenBudget i * p.convInvCost
        n i e - (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t * p.rampUpRate n i e *
          d.betaRampUp s t n i e else 0) - (∑ s : S, ∑ t : Fin nT, if 0 < t.val then p.hours t *
          p.rampDownRate n i e * d.betaRampDown s t n i e else 0) - d.lamConvExp n i e = 0) ∧
      (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r + d.betaGenBudget i * p.vreInvCost
        n i r - (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r = 0) ∧
      (∀ s t n m, m ≤ n → d.betaFlowUpper s t n m - d.betaFlowLower s t n m +
        d.lamFlowZero s t n m = 0) := Iff.rfl

private def err5Params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 :=
  mkErrParams 1 (fun _ n ↦ if n = 0 then 10 else 100) 0 1 0 (fun n ↦ if n = 0 then 10 else 0)
    1 1 5 0

private def err5VarsBad : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 where
  convGen := fun _ _ n _ _ ↦ if n = 0 then 10 else 0; vreGen := 0
  demand := fun _ _ n ↦ if n = 0 then 10 else 0; flow := 0; convExp := 0; vreExp := 0

private def err5VarsBetter : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 where
  convGen := fun _ _ n _ _ ↦ if n = 0 then 10 else 0; vreGen := 0; demand := fun _ _ _ ↦ 5
  flow := fun _ _ n m ↦ if n = 0 ∧ m = 1 then 5 else 0; convExp := 0; vreExp := 0

private def err5DBad : MarketDuals (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1 where
  theta := fun _ _ n ↦ if n = 0 then 0 else 100; betaGenBudget := fun _ ↦ 200
  betaVRECap := fun _ _ n _ _ ↦ if n = 1 then 100 else 0
  betaConvCap := fun _ _ n _ _ ↦ if n = 1 then 100 else 0
  betaRampUp := 0; betaRampDown := 0; betaFlowUpper := 0; betaFlowLower := 0; lamFlowZero := 0
  lamConvExp := fun n _ _ ↦ if n = 0 then 202 else 102
  lamVREExp := fun n _ _ ↦ if n = 0 then 202 else 102
  lamDemand := 0; lamConvGen := 0; lamVREGen := 0

private lemma err5Params_standing : IsStandingParams err5Params :=
  mkErrParams_standing one_pos le_rfl zero_le_one le_rfl
    (fun n ↦ by fin_cases n <;> norm_num) zero_le_one zero_le_one (by norm_num) le_rfl

/-- Demonstrates for Section 3 (`\label{sec: mppdc}`, `arXiv:2302.10562v5`, `main.tex`
lines 381–382) that restricting the flow stationarity equation `stat_flow` to `m ≤ n` omits the
`n < m` condition and loses KKT sufficiency, allowing a strictly suboptimal zero-flow dispatch to
satisfy all remaining KKT equations. -/
theorem erratum5_flow_ge_only_kkt_not_sufficient :
    ∃ (params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1)
      (varsBad : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1)
      (dBad : MarketDuals (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 1),
      IsStandingParams params ∧ IsLowerFeasible params 0 varsBad ∧ IsDualNonneg dBad ∧
      IsLowerCompSlack params 0 varsBad dBad ∧ IsFlowGeOnlyLowerStat params varsBad dBad ∧
      ¬ IsLowerOptimal params 0 varsBad := by
  have hfeasBad : IsLowerFeasible err5Params 0 err5VarsBad :=
    isLowerFeasible_mkErrParams_fin2 rfl rfl rfl (by norm_num [err5VarsBad])
      (by norm_num [err5VarsBad]) (by norm_num [err5VarsBad]) (by norm_num [err5VarsBad])
      (by norm_num [err5VarsBad]) (by norm_num [err5VarsBad]) (by norm_num [err5VarsBad])
      (by norm_num [err5VarsBad]) (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ ⟨by norm_num [err5VarsBad], by norm_num [err5VarsBad]⟩)
  have hnn : IsDualNonneg err5DBad :=
    ⟨fun _ ↦ by norm_num [err5DBad], fun _ _ n _ _ ↦ by fin_cases n <;> norm_num [err5DBad],
      fun _ _ n _ _ ↦ by fin_cases n <;> norm_num [err5DBad], fun _ _ _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl,
      fun n _ _ ↦ by fin_cases n <;> norm_num [err5DBad], fun n _ _ ↦ by
        fin_cases n <;> norm_num [err5DBad], fun _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl⟩
  have hcomp : IsLowerCompSlack err5Params 0 err5VarsBad err5DBad :=
    ⟨fun _ ↦ by simp [err5Params, mkErrParams, err5VarsBad, err5DBad],
      fun s t n i r ↦ by fin_cases n <;> simp [err5Params, mkErrParams, err5VarsBad, err5DBad],
      fun s t n i e ↦ by fin_cases n <;> simp [err5Params, mkErrParams, err5VarsBad, err5DBad],
      fun _ _ ht ↦ absurd ht (by omega), fun _ _ ht ↦ absurd ht (by omega),
      fun _ _ _ _ ↦ by simp [err5DBad], fun _ _ _ _ ↦ by simp [err5DBad],
      fun _ _ _ ↦ by simp [err5VarsBad], fun _ _ _ ↦ by simp [err5VarsBad],
      fun _ _ _ ↦ by simp [err5DBad], fun _ _ _ _ _ ↦ by simp [err5DBad],
      fun _ _ _ _ _ ↦ by simp [err5DBad]⟩
  have hstat : IsFlowGeOnlyLowerStat err5Params err5VarsBad err5DBad := by
    refine ⟨fun s t n i e ↦ ?_, fun s t n i r ↦ ?_, fun s t n ↦ ?_, fun n i e ↦ ?_,
      fun n i r ↦ ?_, fun s t n m _ ↦ by simp [err5DBad]⟩
    · fin_cases s; fin_cases t; fin_cases n <;> simp [err5Params, mkErrParams, err5DBad]
    · fin_cases s; fin_cases t; fin_cases n <;> simp [err5DBad]
    · fin_cases s; fin_cases t; fin_cases n <;>
        simp [invDemandPrice_def, err5Params, mkErrParams, err5VarsBad, err5DBad]
    · fin_cases n <;> simp [err5Params, mkErrParams, err5DBad] <;> norm_num
    · fin_cases n <;> simp [err5Params, mkErrParams, err5DBad] <;> norm_num
  have hfeasBetter : IsLowerFeasible err5Params 0 err5VarsBetter :=
    isLowerFeasible_mkErrParams_fin2 rfl rfl rfl (by norm_num [err5VarsBetter])
      (by norm_num [err5VarsBetter]) (by norm_num [err5VarsBetter]) (by norm_num [err5VarsBetter])
      (by norm_num [err5VarsBetter]) (by norm_num [err5VarsBetter]) (by norm_num [err5VarsBetter])
      (by norm_num [err5VarsBetter])
      (fun n m hmn ↦ by fin_cases n <;> fin_cases m <;> simp [err5VarsBetter] at hmn ⊢)
      (fun n m ↦ by fin_cases n <;> fin_cases m <;> norm_num [err5VarsBetter])
  have hwlt : lowerWelfare err5Params err5VarsBad < lowerWelfare err5Params err5VarsBetter := by
    simp [lowerWelfare_def, demandSurplus_def, convGenOpCost_def, genCapCost_def, Fin.sum_univ_two,
      err5Params, mkErrParams, err5VarsBad, err5VarsBetter]; norm_num
  refine ⟨err5Params, err5VarsBad, err5DBad, err5Params_standing, hfeasBad, hnn, hcomp, hstat, ?_⟩
  rw [isLowerOptimal_iff]; intro hopt; linarith [hopt.2 err5VarsBetter hfeasBetter]

end Erratum5

end Papers.arxiv_2302_10562
