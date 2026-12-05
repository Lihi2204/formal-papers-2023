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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2302_10562.MarketParams

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Tactic.Positivity

/-!
# Centralized Planning, Convexity, Existence, and Policy Monotonicity

Formalization of the single-level centralized transmission and generation capacity expansion
problem (`Section 2.1`) for the stochastic multi-period
electricity market model of Belyak, Gabriel, Khabarov, and Oliveira (`arXiv:2302.10562v5`).

## Main declarations

- Ramping and Section 2.1 feasibility/optimality predicates: `HasNonnegRampRates`, `IsLineSymm`,
  `IsTransmBudgetFeas`, `IsUpperFeasible`, `IsGenBudgetFeas`, `IsPowerBalance`, `IsVRECapBound`,
  `IsConvCapBound`, `IsRampUpBound`, `IsRampDownBound`, `IsFlowBound`, `IsFlowZeroTriangle`,
  `IsPrimalNonneg`, `IsLowerFeasible`, `IsCentralFeasible`, `IsCentralOptimal`.
- Conservation, convexity, concavity, and explicit upper bounds:
  `totalDemand_eq_totalGen_of_isLowerFeasible`, `vreShare_nonneg_of_isLowerFeasible`,
  `vreShare_le_one_of_isLowerFeasible`, `vreShare_pos_iff_of_isLowerFeasible`,
  `isUpperFeasible_zero`, `isPrimalNonneg_zero`, `isLowerFeasible_zero`, `isCentralFeasible_zero`,
  `convex_isUpperFeasible`, `convex_isLowerFeasible`, `convex_isCentralFeasible`,
  `lowerWelfare_combo_ge`, `centralWelfare_combo_ge`, `demandSurplus_le_sq_div`,
  `welfareUpperBound`, `lowerWelfare_le_upperBound`, `centralWelfare_le_upperBound`.
- Canonical coordinate equivalences and Frank–Wolfe attainment: `VarIdx`, `marketVarsEquiv`,
  `CentralIdx`, `centralEquiv`, `exists_isLowerMax_of_feasible`,
  `exists_isCentralOptimal_of_feasible`, `exists_isCentralOptimal`.
- Budget monotonicity, carbon-tax suppression, and two-node witness:
  `isUpperFeasible_withBudgets_mono`, `isLowerFeasible_withBudgets_mono`,
  `isCentralFeasible_withBudgets_mono`, `centralWelfare_withBudgets_eq`,
  `centralWelfare_le_of_budget_mono`, `sum_prob_carbonTax_convGen_le_of_isCentralOptimal`,
  `exists_central_optimal_and_expansion_gain_fin2`.

## Source correspondence

- `main.tex` (`arXiv:2302.10562v5`), Section 2.1:
  - `\eqref{slm: objective}` (`centralWelfare`, `IsCentralOptimal`).
  - `\eqref{slm: lines_invest_primal_feas_1}`–`\eqref{slm: l+_non-negativity}` (`IsLineSymm`,
    `IsTransmBudgetFeas`, `IsUpperFeasible`).
  - `\eqref{slm: gen_exp_budget}`–`\eqref{slm: gr+_non-negativity}` (`IsGenBudgetFeas`,
    `IsPrimalNonneg`).
  - `\eqref{slm: balance}`–`\eqref{slm: flow_primal_feas}` (`IsPowerBalance`, `IsVRECapBound`,
    `IsConvCapBound`, `IsRampUpBound`, `IsRampDownBound`, `IsFlowBound`, `IsFlowZeroTriangle`).
  - Section 2.2 (`\eqref{llm: objective}`): lower-level feasibility and maximization
    (`IsLowerFeasible`, `exists_isLowerMax_of_feasible`).

## Formalization notes

None. Discrete-time ramping constraints `\eqref{slm: ramp-up}`–`\eqref{slm: ramp-down}` carry a
quiet `0 < t.val` domain guard for the `t - 1` period index.
-/

@[expose] public section

namespace Papers.arxiv_2302_10562

/-! ### 1. Ramping Predicate and Section 2.1 Constraint Predicates -/

section PredProps
variable {N S E R I : Type*} {nT : ℕ}

/-- All conventional generation ramp-up and ramp-down rates are nonnegative. -/
def HasNonnegRampRates (params : MarketParams N S E R I nT) : Prop :=
  ∀ n i e, 0 ≤ params.rampUpRate n i e ∧ 0 ≤ params.rampDownRate n i e
theorem hasNonnegRampRates_def (p : MarketParams N S E R I nT) : HasNonnegRampRates p =
    ∀ n i e, 0 ≤ p.rampUpRate n i e ∧ 0 ≤ p.rampDownRate n i e := rfl
@[simp, grind =] theorem hasNonnegRampRates_iff (p : MarketParams N S E R I nT) :
    HasNonnegRampRates p ↔ ∀ n i e, 0 ≤ p.rampUpRate n i e ∧ 0 ≤ p.rampDownRate n i e := Iff.rfl
theorem HasNonnegRampRates.rampUpRate_nonneg {p : MarketParams N S E R I nT}
    (h : HasNonnegRampRates p) (n : N) (i : I) (e : E) : 0 ≤ p.rampUpRate n i e := (h n i e).1
theorem HasNonnegRampRates.rampDownRate_nonneg {p : MarketParams N S E R I nT}
    (h : HasNonnegRampRates p) (n : N) (i : I) (e : E) : 0 ≤ p.rampDownRate n i e := (h n i e).2
theorem hasNonnegRampRates_applyVREIncentive (δ : N → ℝ) (p : MarketParams N S E R I nT) :
    HasNonnegRampRates (applyVREIncentive δ p) ↔ HasNonnegRampRates p := by simp
theorem hasNonnegRampRates_withCarbonTax (tax : E → ℝ) (p : MarketParams N S E R I nT) :
    HasNonnegRampRates (withCarbonTax tax p) ↔ HasNonnegRampRates p := by simp
theorem hasNonnegRampRates_withBudgets (teb : ℝ) (geb : I → ℝ) (p : MarketParams N S E R I nT) :
    HasNonnegRampRates (withBudgets teb geb p) ↔ HasNonnegRampRates p := by simp

/-- Transmission capacity expansion symmetry $l^+_{n,m} = l^+_{m,n}$. -/
def IsLineSymm (u : TransmPlan N) : Prop := ∀ n m, u.lineExp n m = u.lineExp m n
theorem isLineSymm_def (u : TransmPlan N) :
    IsLineSymm u = ∀ n m, u.lineExp n m = u.lineExp m n := rfl
@[simp, grind =] theorem isLineSymm_iff (u : TransmPlan N) :
    IsLineSymm u ↔ ∀ n m, u.lineExp n m = u.lineExp m n := Iff.rfl

/-- Transmission investment budget feasibility $\sum_{n,m} I^l_{n,m} l^+_{n,m} \le K^{L+}$. -/
def IsTransmBudgetFeas [Fintype N] (params : MarketParams N S E R I nT) (u : TransmPlan N) :
    Prop := ∑ n : N, ∑ m : N, params.lineInvCost n m * u.lineExp n m ≤ params.transmBudget
theorem isTransmBudgetFeas_def [Fintype N] (p : MarketParams N S E R I nT) (u : TransmPlan N) :
    IsTransmBudgetFeas p u =
      (∑ n : N, ∑ m : N, p.lineInvCost n m * u.lineExp n m ≤ p.transmBudget) := rfl
@[simp, grind =] theorem isTransmBudgetFeas_iff [Fintype N] (p : MarketParams N S E R I nT)
    (u : TransmPlan N) : IsTransmBudgetFeas p u ↔
      ∑ n : N, ∑ m : N, p.lineInvCost n m * u.lineExp n m ≤ p.transmBudget := Iff.rfl

/-- Upper-level TSO transmission expansion feasibility: symmetry, budget, and nonnegativity. -/
def IsUpperFeasible [Fintype N] (params : MarketParams N S E R I nT) (u : TransmPlan N) : Prop :=
  IsLineSymm u ∧ IsTransmBudgetFeas params u ∧ ∀ n m, 0 ≤ u.lineExp n m
theorem isUpperFeasible_def [Fintype N] (p : MarketParams N S E R I nT) (u : TransmPlan N) :
    IsUpperFeasible p u = (IsLineSymm u ∧ IsTransmBudgetFeas p u ∧ ∀ n m, 0 ≤ u.lineExp n m) := rfl
@[simp, grind =] theorem isUpperFeasible_iff [Fintype N] (p : MarketParams N S E R I nT)
    (u : TransmPlan N) : IsUpperFeasible p u ↔
      IsLineSymm u ∧ IsTransmBudgetFeas p u ∧ ∀ n m, 0 ≤ u.lineExp n m := Iff.rfl
theorem IsUpperFeasible.lineSymm [Fintype N] {p : MarketParams N S E R I nT} {u : TransmPlan N}
    (h : IsUpperFeasible p u) : IsLineSymm u := h.1
theorem IsUpperFeasible.transmBudgetFeas [Fintype N] {p : MarketParams N S E R I nT}
    {u : TransmPlan N} (h : IsUpperFeasible p u) : IsTransmBudgetFeas p u := h.2.1
theorem IsUpperFeasible.lineExp_nonneg [Fintype N] {p : MarketParams N S E R I nT}
    {u : TransmPlan N} (h : IsUpperFeasible p u) (n m : N) : 0 ≤ u.lineExp n m := h.2.2 n m

/-- Producer generation capacity expansion budget feasibility. -/
def IsGenBudgetFeas [Fintype N] [Fintype E] [Fintype R] (params : MarketParams N S E R I nT)
    (vars : MarketVars N S E R I nT) : Prop := ∀ i : I,
  (∑ n : N, ∑ r : R, params.vreInvCost n i r * vars.vreExp n i r) +
    (∑ n : N, ∑ e : E, params.convInvCost n i e * vars.convExp n i e) ≤ params.genBudget i
theorem isGenBudgetFeas_def [Fintype N] [Fintype E] [Fintype R] (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) : IsGenBudgetFeas p v = ∀ i : I,
    (∑ n : N, ∑ r : R, p.vreInvCost n i r * v.vreExp n i r) +
      (∑ n : N, ∑ e : E, p.convInvCost n i e * v.convExp n i e) ≤ p.genBudget i := rfl
@[simp, grind =] theorem isGenBudgetFeas_iff [Fintype N] [Fintype E] [Fintype R]
    (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) :
    IsGenBudgetFeas p v ↔ ∀ i : I,
      (∑ n : N, ∑ r : R, p.vreInvCost n i r * v.vreExp n i r) +
        (∑ n : N, ∑ e : E, p.convInvCost n i e * v.convExp n i e) ≤ p.genBudget i := Iff.rfl

/-- Nodal power balance equation across every scenario, period, and node. -/
def IsPowerBalance [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (vars : MarketVars N S E R I nT) : Prop :=
  ∀ s : S, ∀ t : Fin nT, ∀ n : N, vars.demand s t n -
    ∑ i : I, ((∑ e : E, vars.convGen s t n i e) + ∑ r : R, vars.vreGen s t n i r) +
    netOutflow (vars.flow s t) n = 0
theorem isPowerBalance_def [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (v : MarketVars N S E R I nT) :
    IsPowerBalance v = ∀ s : S, ∀ t : Fin nT, ∀ n : N, v.demand s t n -
      ∑ i : I, ((∑ e : E, v.convGen s t n i e) + ∑ r : R, v.vreGen s t n i r) +
      netOutflow (v.flow s t) n = 0 := rfl
@[simp, grind =] theorem isPowerBalance_iff [Fintype N] [LinearOrder N] [Fintype E] [Fintype R]
    [Fintype I] (v : MarketVars N S E R I nT) : IsPowerBalance v ↔
      ∀ s : S, ∀ t : Fin nT, ∀ n : N, v.demand s t n -
        ∑ i : I, ((∑ e : E, v.convGen s t n i e) + ∑ r : R, v.vreGen s t n i r) +
        netOutflow (v.flow s t) n = 0 := Iff.rfl
/-- Rewritten power balance equating `demand + netOutflow` to total nodal generation. -/
theorem isPowerBalance_eq_add [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {vars : MarketVars N S E R I nT} (h : IsPowerBalance vars) (s : S) (t : Fin nT) (n : N) :
    vars.demand s t n + netOutflow (vars.flow s t) n =
      ∑ i : I, ((∑ e : E, vars.convGen s t n i e) + ∑ r : R, vars.vreGen s t n i r) := by
  linarith [h s t n]

/-- VRE generation upper bound by hours, availability factor, and installed plus added capacity. -/
def IsVRECapBound (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) : Prop :=
  ∀ s t n i r, vars.vreGen s t n i r ≤
    params.hours t * params.vreAvail s t n r * (params.vreInitCap n i r + vars.vreExp n i r)
theorem isVRECapBound_def (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) :
    IsVRECapBound p v = ∀ s t n i r, v.vreGen s t n i r ≤
      p.hours t * p.vreAvail s t n r * (p.vreInitCap n i r + v.vreExp n i r) := rfl
@[simp, grind =] theorem isVRECapBound_iff (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) : IsVRECapBound p v ↔ ∀ s t n i r,
      v.vreGen s t n i r ≤
        p.hours t * p.vreAvail s t n r * (p.vreInitCap n i r + v.vreExp n i r) := Iff.rfl

/-- Conventional generation upper bound by hours and installed plus added capacity. -/
def IsConvCapBound (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) : Prop :=
  ∀ s t n i e,
    vars.convGen s t n i e ≤ params.hours t * (params.convInitCap n i e + vars.convExp n i e)
theorem isConvCapBound_def (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) :
    IsConvCapBound p v = ∀ s t n i e,
      v.convGen s t n i e ≤ p.hours t * (p.convInitCap n i e + v.convExp n i e) := rfl
@[simp, grind =] theorem isConvCapBound_iff (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) : IsConvCapBound p v ↔ ∀ s t n i e,
      v.convGen s t n i e ≤ p.hours t * (p.convInitCap n i e + v.convExp n i e) := Iff.rfl

/-- Conventional generation discrete ramp-up bound for positive time indices `0 < t.val`. -/
def IsRampUpBound (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) : Prop :=
  ∀ s (t : Fin nT) (ht : 0 < t.val) n i e, vars.convGen s t n i e -
    vars.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e ≤
    params.hours t * params.rampUpRate n i e * (params.convInitCap n i e + vars.convExp n i e)
theorem isRampUpBound_def (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) :
    IsRampUpBound p v = ∀ s (t : Fin nT) (ht : 0 < t.val) n i e, v.convGen s t n i e -
      v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e ≤
      p.hours t * p.rampUpRate n i e * (p.convInitCap n i e + v.convExp n i e) := rfl
@[simp, grind =] theorem isRampUpBound_iff (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) : IsRampUpBound p v ↔
      ∀ s (t : Fin nT) (ht : 0 < t.val) n i e, v.convGen s t n i e -
        v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e ≤
        p.hours t * p.rampUpRate n i e * (p.convInitCap n i e + v.convExp n i e) := Iff.rfl

/-- Conventional generation discrete ramp-down bound for positive time indices `0 < t.val`. -/
def IsRampDownBound (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT) :
    Prop := ∀ s (t : Fin nT) (ht : 0 < t.val) n i e,
  vars.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
    vars.convGen s t n i e ≤
    params.hours t * params.rampDownRate n i e * (params.convInitCap n i e + vars.convExp n i e)
theorem isRampDownBound_def (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT) :
    IsRampDownBound p v = ∀ s (t : Fin nT) (ht : 0 < t.val) n i e,
      v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
        v.convGen s t n i e ≤
        p.hours t * p.rampDownRate n i e * (p.convInitCap n i e + v.convExp n i e) := rfl
@[simp, grind =] theorem isRampDownBound_iff (p : MarketParams N S E R I nT)
    (v : MarketVars N S E R I nT) : IsRampDownBound p v ↔
      ∀ s (t : Fin nT) (ht : 0 < t.val) n i e,
        v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
          v.convGen s t n i e ≤
          p.hours t * p.rampDownRate n i e * (p.convInitCap n i e + v.convExp n i e) := Iff.rfl

/-- Bidirectional transmission flow capacity bounds under expansion plan `u`. -/
def IsFlowBound (params : MarketParams N S E R I nT) (u : TransmPlan N)
    (vars : MarketVars N S E R I nT) : Prop := ∀ s t n m,
  -(params.hours t * lineTotalCap params u n m) ≤ vars.flow s t n m ∧
    vars.flow s t n m ≤ params.hours t * lineTotalCap params u n m
theorem isFlowBound_def (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsFlowBound p u v = ∀ s t n m,
      -(p.hours t * lineTotalCap p u n m) ≤ v.flow s t n m ∧
        v.flow s t n m ≤ p.hours t * lineTotalCap p u n m := rfl
@[simp, grind =] theorem isFlowBound_iff (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsFlowBound p u v ↔ ∀ s t n m,
      -(p.hours t * lineTotalCap p u n m) ≤ v.flow s t n m ∧
        v.flow s t n m ≤ p.hours t * lineTotalCap p u n m := Iff.rfl

/-- Lower-triangular flow-zeroing constraint $f_{s,t,n,m} = 0$ for $m \le n$. -/
def IsFlowZeroTriangle [LinearOrder N] (vars : MarketVars N S E R I nT) : Prop :=
  ∀ s t n m, m ≤ n → vars.flow s t n m = 0
theorem isFlowZeroTriangle_def [LinearOrder N] (v : MarketVars N S E R I nT) :
    IsFlowZeroTriangle v = ∀ s t n m, m ≤ n → v.flow s t n m = 0 := rfl
@[simp, grind =] theorem isFlowZeroTriangle_iff [LinearOrder N] (v : MarketVars N S E R I nT) :
    IsFlowZeroTriangle v ↔ ∀ s t n m, m ≤ n → v.flow s t n m = 0 := Iff.rfl

/-- Nonnegativity of all lower-level capacity expansions, demand, and generation variables. -/
def IsPrimalNonneg (vars : MarketVars N S E R I nT) : Prop :=
  (∀ n i e, 0 ≤ vars.convExp n i e) ∧ (∀ n i r, 0 ≤ vars.vreExp n i r) ∧
    (∀ s t n, 0 ≤ vars.demand s t n) ∧ (∀ s t n i e, 0 ≤ vars.convGen s t n i e) ∧
    (∀ s t n i r, 0 ≤ vars.vreGen s t n i r)
theorem isPrimalNonneg_def (v : MarketVars N S E R I nT) : IsPrimalNonneg v =
    ((∀ n i e, 0 ≤ v.convExp n i e) ∧ (∀ n i r, 0 ≤ v.vreExp n i r) ∧
      (∀ s t n, 0 ≤ v.demand s t n) ∧ (∀ s t n i e, 0 ≤ v.convGen s t n i e) ∧
      (∀ s t n i r, 0 ≤ v.vreGen s t n i r)) := rfl
@[simp, grind =] theorem isPrimalNonneg_iff (v : MarketVars N S E R I nT) : IsPrimalNonneg v ↔
    (∀ n i e, 0 ≤ v.convExp n i e) ∧ (∀ n i r, 0 ≤ v.vreExp n i r) ∧
      (∀ s t n, 0 ≤ v.demand s t n) ∧ (∀ s t n i e, 0 ≤ v.convGen s t n i e) ∧
      (∀ s t n i r, 0 ≤ v.vreGen s t n i r) := Iff.rfl
theorem IsPrimalNonneg.convExp_nonneg {v : MarketVars N S E R I nT} (h : IsPrimalNonneg v)
    (n : N) (i : I) (e : E) : 0 ≤ v.convExp n i e := h.1 n i e
theorem IsPrimalNonneg.vreExp_nonneg {v : MarketVars N S E R I nT} (h : IsPrimalNonneg v)
    (n : N) (i : I) (r : R) : 0 ≤ v.vreExp n i r := h.2.1 n i r
theorem IsPrimalNonneg.demand_nonneg {v : MarketVars N S E R I nT} (h : IsPrimalNonneg v)
    (s : S) (t : Fin nT) (n : N) : 0 ≤ v.demand s t n := h.2.2.1 s t n
theorem IsPrimalNonneg.convGen_nonneg {v : MarketVars N S E R I nT} (h : IsPrimalNonneg v)
    (s : S) (t : Fin nT) (n : N) (i : I) (e : E) : 0 ≤ v.convGen s t n i e := h.2.2.2.1 s t n i e
theorem IsPrimalNonneg.vreGen_nonneg {v : MarketVars N S E R I nT} (h : IsPrimalNonneg v)
    (s : S) (t : Fin nT) (n : N) (i : I) (r : R) : 0 ≤ v.vreGen s t n i r := h.2.2.2.2 s t n i r

/-- Full lower-level primal feasibility of `vars` given transmission expansion plan `u`. -/
def IsLowerFeasible [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    Prop :=
  IsGenBudgetFeas params vars ∧ IsPowerBalance vars ∧ IsVRECapBound params vars ∧
    IsConvCapBound params vars ∧ IsRampUpBound params vars ∧ IsRampDownBound params vars ∧
    IsFlowBound params u vars ∧ IsFlowZeroTriangle vars ∧ IsPrimalNonneg vars
theorem isLowerFeasible_def [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (p : MarketParams N S E R I nT) (u : TransmPlan N) (v : MarketVars N S E R I nT) :
    IsLowerFeasible p u v = (IsGenBudgetFeas p v ∧ IsPowerBalance v ∧ IsVRECapBound p v ∧
      IsConvCapBound p v ∧ IsRampUpBound p v ∧ IsRampDownBound p v ∧ IsFlowBound p u v ∧
      IsFlowZeroTriangle v ∧ IsPrimalNonneg v) := rfl
@[simp, grind =] theorem isLowerFeasible_iff [Fintype N] [LinearOrder N] [Fintype E] [Fintype R]
    [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N) (v : MarketVars N S E R I nT) :
    IsLowerFeasible p u v ↔ IsGenBudgetFeas p v ∧ IsPowerBalance v ∧ IsVRECapBound p v ∧
      IsConvCapBound p v ∧ IsRampUpBound p v ∧ IsRampDownBound p v ∧ IsFlowBound p u v ∧
      IsFlowZeroTriangle v ∧ IsPrimalNonneg v := Iff.rfl

section LowerProj
variable [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
  {p : MarketParams N S E R I nT} {u : TransmPlan N} {v : MarketVars N S E R I nT}
theorem IsLowerFeasible.genBudgetFeas (h : IsLowerFeasible p u v) : IsGenBudgetFeas p v := h.1
theorem IsLowerFeasible.powerBalance (h : IsLowerFeasible p u v) : IsPowerBalance v := h.2.1
theorem IsLowerFeasible.vreCapBound (h : IsLowerFeasible p u v) : IsVRECapBound p v := h.2.2.1
theorem IsLowerFeasible.convCapBound (h : IsLowerFeasible p u v) : IsConvCapBound p v := h.2.2.2.1
theorem IsLowerFeasible.rampUpBound (h : IsLowerFeasible p u v) : IsRampUpBound p v := h.2.2.2.2.1
theorem IsLowerFeasible.rampDownBound (h : IsLowerFeasible p u v) : IsRampDownBound p v :=
  h.2.2.2.2.2.1
theorem IsLowerFeasible.flowBound (h : IsLowerFeasible p u v) : IsFlowBound p u v :=
  h.2.2.2.2.2.2.1
theorem IsLowerFeasible.flowZeroTriangle (h : IsLowerFeasible p u v) : IsFlowZeroTriangle v :=
  h.2.2.2.2.2.2.2.1
theorem IsLowerFeasible.primalNonneg (h : IsLowerFeasible p u v) : IsPrimalNonneg v :=
  h.2.2.2.2.2.2.2.2
end LowerProj

/-- Joint primal feasibility for the centralized planning problem. -/
def IsCentralFeasible [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    Prop := IsUpperFeasible params u ∧ IsLowerFeasible params u vars
theorem isCentralFeasible_def [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (p : MarketParams N S E R I nT) (u : TransmPlan N) (v : MarketVars N S E R I nT) :
    IsCentralFeasible p u v = (IsUpperFeasible p u ∧ IsLowerFeasible p u v) := rfl
@[simp, grind =] theorem isCentralFeasible_iff [Fintype N] [LinearOrder N] [Fintype E] [Fintype R]
    [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N) (v : MarketVars N S E R I nT) :
    IsCentralFeasible p u v ↔ IsUpperFeasible p u ∧ IsLowerFeasible p u v := Iff.rfl
theorem IsCentralFeasible.upper [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {p : MarketParams N S E R I nT} {u : TransmPlan N} {v : MarketVars N S E R I nT}
    (h : IsCentralFeasible p u v) : IsUpperFeasible p u := h.1
theorem IsCentralFeasible.lower [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {p : MarketParams N S E R I nT} {u : TransmPlan N} {v : MarketVars N S E R I nT}
    (h : IsCentralFeasible p u v) : IsLowerFeasible p u v := h.2

/-- Global optimality of `(u, vars)` for the centralized planning problem. -/
def IsCentralOptimal [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    Prop := IsCentralFeasible params u vars ∧ ∀ u' vars',
  IsCentralFeasible params u' vars' → centralWelfare params u' vars' ≤ centralWelfare params u vars
theorem isCentralOptimal_def [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R]
    [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N) (v : MarketVars N S E R I nT) :
    IsCentralOptimal p u v = (IsCentralFeasible p u v ∧
      ∀ u' v', IsCentralFeasible p u' v' → centralWelfare p u' v' ≤ centralWelfare p u v) := rfl
@[grind =] theorem isCentralOptimal_iff [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsCentralOptimal p u v ↔ IsCentralFeasible p u v ∧
      ∀ u' v', IsCentralFeasible p u' v' → centralWelfare p u' v' ≤ centralWelfare p u v :=
  Iff.rfl
theorem IsCentralOptimal.feasible [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R]
    [Fintype I] {p : MarketParams N S E R I nT} {u : TransmPlan N} {v : MarketVars N S E R I nT}
    (h : IsCentralOptimal p u v) : IsCentralFeasible p u v := h.1
theorem IsCentralOptimal.le_of_feasible [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} (h : IsCentralOptimal p u v) {u' : TransmPlan N}
    {v' : MarketVars N S E R I nT} (h' : IsCentralFeasible p u' v') :
    centralWelfare p u' v' ≤ centralWelfare p u v := h.2 u' v' h'

end PredProps

/-! ### 2. Conservation, Convexity, Concavity, and Explicit Upper Bounds -/

section ConservationAndBounds

variable {N S E R I : Type*} {nT : ℕ}

/-- Total demand equals total generation across all scenarios, periods, and nodes for any
lower-level feasible dispatch `vars`. -/
theorem totalDemand_eq_totalGen_of_isLowerFeasible
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    (h : IsLowerFeasible params u vars) : totalDemand vars = totalGen vars := by
  rw [totalDemand_def, totalGen_def, totalConvGen_def, totalVREGen_def]
  have hst (s : S) (t : Fin nT) :
      ∑ n : N, vars.demand s t n =
        (∑ n : N, ∑ i : I, ∑ e : E, vars.convGen s t n i e) +
          ∑ n : N, ∑ i : I, ∑ r : R, vars.vreGen s t n i r := by
    have hsum : ∑ n : N, (vars.demand s t n + netOutflow (vars.flow s t) n) =
        ∑ n : N, ∑ i : I, ((∑ e : E, vars.convGen s t n i e) +
          ∑ r : R, vars.vreGen s t n i r) :=
      Finset.sum_congr rfl fun n _ ↦ isPowerBalance_eq_add h.powerBalance s t n
    rw [Finset.sum_add_distrib, sum_netOutflow_eq_zero, add_zero] at hsum
    simpa only [Finset.sum_add_distrib] using hsum
  simp only [hst, Finset.sum_add_distrib]

/-- VRE share is nonnegative for any lower-level feasible solution. -/
theorem vreShare_nonneg_of_isLowerFeasible
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    (h : IsLowerFeasible params u vars) : 0 ≤ vreShare vars :=
  vreShare_nonneg vars h.primalNonneg.convGen_nonneg h.primalNonneg.vreGen_nonneg

/-- VRE share is at most `1` for any lower-level feasible solution. -/
theorem vreShare_le_one_of_isLowerFeasible
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    (h : IsLowerFeasible params u vars) : vreShare vars ≤ 1 :=
  vreShare_le_one vars h.primalNonneg.convGen_nonneg h.primalNonneg.vreGen_nonneg

/-- For any lower-level feasible solution, `0 < vreShare vars` iff total VRE generation is
strictly positive. -/
theorem vreShare_pos_iff_of_isLowerFeasible
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    (h : IsLowerFeasible params u vars) : 0 < vreShare vars ↔ 0 < totalVREGen vars :=
  vreShare_pos_iff vars h.primalNonneg.convGen_nonneg h.primalNonneg.vreGen_nonneg

/-- The zero transmission plan `0` is upper-level feasible under a nonnegative budget. -/
theorem isUpperFeasible_zero [Fintype N] {params : MarketParams N S E R I nT}
    (hbud : 0 ≤ params.transmBudget) : IsUpperFeasible params (0 : TransmPlan N) :=
  ⟨fun _ _ ↦ rfl, by simpa using hbud, fun _ _ ↦ le_rfl⟩

/-- The zero variable vector `0` satisfies all lower-level nonnegativity constraints. -/
theorem isPrimalNonneg_zero : IsPrimalNonneg (0 : MarketVars N S E R I nT) :=
  ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl⟩

/-- The zero lower-level vector `0` is feasible whenever hours, initial capacities, VRE
availability, ramp rates, budgets, and transmission expansions are nonnegative. -/
theorem isLowerFeasible_zero
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N}
    (hhours : HasPositiveHours params) (hcap : HasNonnegInitCaps params)
    (havail : HasUnitIntervalVREAvail params) (hramp : HasNonnegRampRates params)
    (hbud : HasNonnegBudgets params) (hu : ∀ n m, 0 ≤ u.lineExp n m) :
    IsLowerFeasible params u (0 : MarketVars N S E R I nT) := by
  refine ⟨fun i ↦ ?_, fun _ _ n ↦ ?_, fun s t n i r ↦ ?_, fun s t n i e ↦ ?_,
    fun s t _ n i e ↦ ?_, fun s t _ n i e ↦ ?_, fun s t n m ↦ ?_, fun _ _ _ _ _ ↦ rfl,
    isPrimalNonneg_zero⟩
  · simpa using hbud.genBudget_nonneg i
  · change (0 : ℝ) - _ + netOutflow 0 n = 0; simp [netOutflow_zero]
  · have := (hhours.pos t).le; have := havail.nonneg s t n r; have := hcap.vreInitCap_nonneg n i r
    simpa using mul_nonneg (mul_nonneg ‹0 ≤ params.hours t› ‹0 ≤ params.vreAvail s t n r›)
      ‹0 ≤ params.vreInitCap n i r›
  · simpa using mul_nonneg (hhours.pos t).le (hcap.convInitCap_nonneg n i e)
  · simpa using mul_nonneg (mul_nonneg (hhours.pos t).le (hramp.rampUpRate_nonneg n i e))
      (hcap.convInitCap_nonneg n i e)
  · simpa using mul_nonneg (mul_nonneg (hhours.pos t).le (hramp.rampDownRate_nonneg n i e))
      (hcap.convInitCap_nonneg n i e)
  · have hl : 0 ≤ lineTotalCap params u n m := by
      rw [lineTotalCap_def]; exact add_nonneg (hcap.lineInitCap_nonneg n m) (hu n m)
    have hmul := mul_nonneg (hhours.pos t).le hl
    simp only [zero_flow, neg_nonpos]; exact ⟨hmul, hmul⟩

/-- `(0, 0)` is centrally feasible under standard nonnegativity assumptions. -/
theorem isCentralFeasible_zero
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT}
    (hhours : HasPositiveHours params) (hcap : HasNonnegInitCaps params)
    (havail : HasUnitIntervalVREAvail params) (hramp : HasNonnegRampRates params)
    (hbud : HasNonnegBudgets params) :
    IsCentralFeasible params (0 : TransmPlan N) (0 : MarketVars N S E R I nT) :=
  ⟨isUpperFeasible_zero hbud.transmBudget_nonneg,
    isLowerFeasible_zero hhours hcap havail hramp hbud (fun _ _ ↦ le_rfl)⟩

private lemma affine_combo_le {x y c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ c) (hy : y ≤ c) : a * x + b * y ≤ c := by
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    show a * c + b * c = c by rw [← add_mul, hab, one_mul]]

private lemma affine_combo_le_affine {x y r₁ r₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ r₁) (hy : y ≤ r₂) : a * x + b * y ≤ a * r₁ + b * r₂ :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma mul_add_combo {a b : ℝ} (hab : a + b = 1) (x c₀ y₁ y₂ : ℝ) :
    x * (c₀ + (a * y₁ + b * y₂)) = a * (x * (c₀ + y₁)) + b * (x * (c₀ + y₂)) := by
  calc x * (c₀ + (a * y₁ + b * y₂)) = x * ((a + b) * c₀ + (a * y₁ + b * y₂)) := by rw [hab, one_mul]
    _ = _ := by ring

private lemma capMaintInv_combo {a b : ℝ} (hab : a + b = 1) (m c₀ i₀ y₁ y₂ : ℝ) :
    m * (c₀ + (a * y₁ + b * y₂)) + i₀ * (a * y₁ + b * y₂) =
      a * (m * (c₀ + y₁) + i₀ * y₁) + b * (m * (c₀ + y₂) + i₀ * y₂) := by
  calc m * (c₀ + (a * y₁ + b * y₂)) + i₀ * (a * y₁ + b * y₂)
      = m * ((a + b) * c₀ + (a * y₁ + b * y₂)) + i₀ * (a * y₁ + b * y₂) := by rw [hab, one_mul]
    _ = _ := by ring

/-- The upper-level feasible set `{u | IsUpperFeasible params u}` is convex. -/
theorem convex_isUpperFeasible [Fintype N] (params : MarketParams N S E R I nT) :
    Convex ℝ {u : TransmPlan N | IsUpperFeasible params u} := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  refine ⟨fun n m ↦ by simp [hu₁.lineSymm n m, hu₂.lineSymm n m], ?_, fun n m ↦
    add_nonneg (mul_nonneg ha (hu₁.lineExp_nonneg n m)) (mul_nonneg hb (hu₂.lineExp_nonneg n m))⟩
  simp only [isTransmBudgetFeas_iff, add_lineExp, smul_lineExp, mul_add, mul_left_comm _ a,
    mul_left_comm _ b, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact affine_combo_le ha hb hab hu₁.transmBudgetFeas hu₂.transmBudgetFeas

private lemma isLowerFeasible_combo
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h₁ : IsLowerFeasible params u₁ vars₁)
    (h₂ : IsLowerFeasible params u₂ vars₂) :
    IsLowerFeasible params (a • u₁ + b • u₂) (a • vars₁ + b • vars₂) := by
  refine ⟨fun i ↦ ?_, fun s t n ↦ ?_, fun s t n i r ↦ ?_, fun s t n i e ↦ ?_,
    fun s t ht n i e ↦ ?_, fun s t ht n i e ↦ ?_, fun s t n m ↦ ?_, fun s t n m hmn ↦ ?_,
    ⟨fun n i e ↦ ?_, fun n i r ↦ ?_, fun s t n ↦ ?_, fun s t n i e ↦ ?_, fun s t n i r ↦ ?_⟩⟩
  · simp only [add_vreExp, smul_vreExp, add_convExp, smul_convExp, mul_add, mul_left_comm _ a,
      mul_left_comm _ b, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show a * ∑ x, ∑ x_1, params.vreInvCost x i x_1 * vars₁.vreExp x i x_1 +
        b * ∑ x, ∑ x_1, params.vreInvCost x i x_1 * vars₂.vreExp x i x_1 +
        (a * ∑ x, ∑ x_1, params.convInvCost x i x_1 * vars₁.convExp x i x_1 +
          b * ∑ x, ∑ x_1, params.convInvCost x i x_1 * vars₂.convExp x i x_1) =
        a * ((∑ n, ∑ r, params.vreInvCost n i r * vars₁.vreExp n i r) +
          ∑ n, ∑ e, params.convInvCost n i e * vars₁.convExp n i e) +
        b * ((∑ n, ∑ r, params.vreInvCost n i r * vars₂.vreExp n i r) +
          ∑ n, ∑ e, params.convInvCost n i e * vars₂.convExp n i e) by ring]
    exact affine_combo_le ha hb hab (h₁.genBudgetFeas i) (h₂.genBudgetFeas i)
  · have hflow : (a • vars₁ + b • vars₂).flow s t = a • vars₁.flow s t + b • vars₂.flow s t := rfl
    rw [hflow, netOutflow_add, netOutflow_smul, netOutflow_smul]
    simp only [add_demand, smul_demand, add_convGen, smul_convGen, add_vreGen, smul_vreGen,
      smul_eq_mul]
    have hbal : a * vars₁.demand s t n + b * vars₂.demand s t n -
        ∑ i : I, ((∑ e : E, (a * vars₁.convGen s t n i e + b * vars₂.convGen s t n i e)) +
          ∑ r : R, (a * vars₁.vreGen s t n i r + b * vars₂.vreGen s t n i r)) +
        (a * netOutflow (vars₁.flow s t) n + b * netOutflow (vars₂.flow s t) n) =
        a * (vars₁.demand s t n - ∑ i : I, ((∑ e : E, vars₁.convGen s t n i e) +
          ∑ r : R, vars₁.vreGen s t n i r) + netOutflow (vars₁.flow s t) n) +
        b * (vars₂.demand s t n - ∑ i : I, ((∑ e : E, vars₂.convGen s t n i e) +
          ∑ r : R, vars₂.vreGen s t n i r) + netOutflow (vars₂.flow s t) n) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hbal, h₁.powerBalance s t n, h₂.powerBalance s t n]; ring
  · simp only [add_vreGen, smul_vreGen, add_vreExp, smul_vreExp, mul_add_combo hab]
    exact affine_combo_le_affine ha hb (h₁.vreCapBound s t n i r) (h₂.vreCapBound s t n i r)
  · simp only [add_convGen, smul_convGen, add_convExp, smul_convExp, mul_add_combo hab]
    exact affine_combo_le_affine ha hb (h₁.convCapBound s t n i e) (h₂.convCapBound s t n i e)
  · simp only [add_convGen, smul_convGen, add_convExp, smul_convExp, mul_add_combo hab]
    linarith [affine_combo_le_affine ha hb (h₁.rampUpBound s t ht n i e)
      (h₂.rampUpBound s t ht n i e)]
  · simp only [add_convGen, smul_convGen, add_convExp, smul_convExp, mul_add_combo hab]
    linarith [affine_combo_le_affine ha hb (h₁.rampDownBound s t ht n i e)
      (h₂.rampDownBound s t ht n i e)]
  · simp only [add_flow, smul_flow, lineTotalCap_def, add_lineExp, smul_lineExp,
      mul_add_combo hab]
    have hneg : -(a * (params.hours t * lineTotalCap params u₁ n m) +
        b * (params.hours t * lineTotalCap params u₂ n m)) =
        -(a * (params.hours t * (params.lineInitCap n m + u₁.lineExp n m)) +
          b * (params.hours t * (params.lineInitCap n m + u₂.lineExp n m))) := by
      simp [lineTotalCap_def]
    have h1 := affine_combo_le_affine ha hb (h₁.flowBound s t n m).1 (h₂.flowBound s t n m).1
    exact ⟨by linarith [h1, hneg],
      by simpa only [lineTotalCap_def] using
        affine_combo_le_affine ha hb (h₁.flowBound s t n m).2 (h₂.flowBound s t n m).2⟩
  · simp [add_flow, smul_flow, h₁.flowZeroTriangle s t n m hmn,
      h₂.flowZeroTriangle s t n m hmn]
  · exact add_nonneg (mul_nonneg ha (h₁.primalNonneg.convExp_nonneg n i e))
      (mul_nonneg hb (h₂.primalNonneg.convExp_nonneg n i e))
  · exact add_nonneg (mul_nonneg ha (h₁.primalNonneg.vreExp_nonneg n i r))
      (mul_nonneg hb (h₂.primalNonneg.vreExp_nonneg n i r))
  · exact add_nonneg (mul_nonneg ha (h₁.primalNonneg.demand_nonneg s t n))
      (mul_nonneg hb (h₂.primalNonneg.demand_nonneg s t n))
  · exact add_nonneg (mul_nonneg ha (h₁.primalNonneg.convGen_nonneg s t n i e))
      (mul_nonneg hb (h₂.primalNonneg.convGen_nonneg s t n i e))
  · exact add_nonneg (mul_nonneg ha (h₁.primalNonneg.vreGen_nonneg s t n i r))
      (mul_nonneg hb (h₂.primalNonneg.vreGen_nonneg s t n i r))

/-- The lower-level feasible set `{vars | IsLowerFeasible params u vars}` is convex. -/
theorem convex_isLowerFeasible
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N) :
    Convex ℝ {vars : MarketVars N S E R I nT | IsLowerFeasible params u vars} := by
  intro vars₁ h₁ vars₂ h₂ a b ha hb hab
  have hu : a • u + b • u = u := by rw [← add_smul, hab, one_smul]
  simpa only [Set.mem_ofPred_eq, hu] using isLowerFeasible_combo params ha hb hab h₁ h₂

/-- The joint centralized feasible set `{p : TransmPlan N × MarketVars ... | IsCentralFeasible ...}`
is convex. -/
theorem convex_isCentralFeasible
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) :
    Convex ℝ {p : TransmPlan N × MarketVars N S E R I nT | IsCentralFeasible params p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  exact ⟨convex_isUpperFeasible params hp₁.1 hp₂.1 ha hb hab,
    isLowerFeasible_combo params ha hb hab hp₁.2 hp₂.2⟩

private lemma convGenOpCost_smul_add [Fintype N] [Fintype S] [Fintype E] [Fintype I]
    (params : MarketParams N S E R I nT) (a b : ℝ) (vars₁ vars₂ : MarketVars N S E R I nT) :
    convGenOpCost params (a • vars₁ + b • vars₂) =
      a * convGenOpCost params vars₁ + b * convGenOpCost params vars₂ := by
  simp only [convGenOpCost_def, add_convGen, smul_convGen, mul_add, mul_left_comm _ a,
    mul_left_comm _ b, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma genCapCost_smul_add [Fintype N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) {a b : ℝ} (hab : a + b = 1)
    (vars₁ vars₂ : MarketVars N S E R I nT) :
    genCapCost params (a • vars₁ + b • vars₂) =
      a * genCapCost params vars₁ + b * genCapCost params vars₂ := by
  simp only [genCapCost_def, add_vreExp, smul_vreExp, add_convExp, smul_convExp,
    capMaintInv_combo hab, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Concavity of `lowerWelfare` along convex combinations when scenario weights, hours, and
demand slopes are nonnegative. -/
theorem lowerWelfare_combo_ge
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasNonnegDemandSlope params)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (vars₁ vars₂ : MarketVars N S E R I nT) :
    a * lowerWelfare params vars₁ + b * lowerWelfare params vars₂ ≤
      lowerWelfare params (a • vars₁ + b • vars₂) := by
  simp only [lowerWelfare_def, convGenOpCost_smul_add, genCapCost_smul_add params hab,
    add_demand, smul_demand]
  have hsurp :
      a * (∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * demandSurplus params s t n (vars₁.demand s t n)) +
        b * (∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * demandSurplus params s t n (vars₂.demand s t n)) ≤
      ∑ n : N, ∑ t : Fin nT, ∑ s : S,
        params.prob s *
          demandSurplus params s t n (a * vars₁.demand s t n + b * vars₂.demand s t n) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
    linarith [mul_le_mul_of_nonneg_left (demandSurplus_combo_ge params s t n (hhours.pos t)
      (hslope.nonneg s t n) ha hb hab (vars₁.demand s t n) (vars₂.demand s t n)) (hprob s)]
  linarith

/-- Concavity of `centralWelfare` along joint convex combinations of `(u, vars)`. -/
theorem centralWelfare_combo_ge
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasNonnegDemandSlope params)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u₁ u₂ : TransmPlan N) (vars₁ vars₂ : MarketVars N S E R I nT) :
    a * centralWelfare params u₁ vars₁ + b * centralWelfare params u₂ vars₂ ≤
      centralWelfare params (a • u₁ + b • u₂) (a • vars₁ + b • vars₂) := by
  simp only [centralWelfare_eq_lowerWelfare_sub_transmCost, transmCost_smul_add params hab]
  linarith [lowerWelfare_combo_ge hprob hhours hslope ha hb hab vars₁ vars₂]

/-- Vertex upper bound on single-node gross consumer surplus when `0 < hours t` and
`0 < demandSlope s t n`. -/
theorem demandSurplus_le_sq_div (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (ht : 0 < params.hours t) (hslope : 0 < params.demandSlope s t n) (q : ℝ) :
    demandSurplus params s t n q ≤
      (params.demandIntercept s t n) ^ 2 * params.hours t / (2 * params.demandSlope s t n) := by
  rw [demandSurplus_def]
  have hdiff :
      (params.demandIntercept s t n) ^ 2 * params.hours t / (2 * params.demandSlope s t n) -
      (params.demandIntercept s t n * q -
        (1 / 2 : ℝ) * params.demandSlope s t n * (q ^ 2 / params.hours t)) =
      (params.demandSlope s t n / (2 * params.hours t)) *
        (q - params.demandIntercept s t n * params.hours t / params.demandSlope s t n) ^ 2 := by
    field_simp [ht.ne', hslope.ne']; ring
  linarith [show 0 ≤ (params.demandSlope s t n / (2 * params.hours t)) *
      (q - params.demandIntercept s t n * params.hours t / params.demandSlope s t n) ^ 2 by
    positivity]

/-- Explicit uniform social-welfare upper bound obtained by maximizing each nodal quadratic
surplus term unconditionally and dropping nonnegative costs. -/
noncomputable def welfareUpperBound [Fintype N] [Fintype S]
    (params : MarketParams N S E R I nT) : ℝ :=
  ∑ n : N, ∑ t : Fin nT, ∑ s : S,
    params.prob s * ((params.demandIntercept s t n) ^ 2 * params.hours t /
      (2 * params.demandSlope s t n))
theorem welfareUpperBound_def [Fintype N] [Fintype S] (params : MarketParams N S E R I nT) :
    welfareUpperBound params = ∑ n : N, ∑ t : Fin nT, ∑ s : S,
      params.prob s * ((params.demandIntercept s t n) ^ 2 * params.hours t /
        (2 * params.demandSlope s t n)) := rfl

private lemma convGenOpCost_nonneg [Fintype N] [Fintype S] [Fintype E] [Fintype I]
    {params : MarketParams N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hcost : HasNonnegMarketCosts params) {vars : MarketVars N S E R I nT}
    (hconv : ∀ s t n i e, 0 ≤ vars.convGen s t n i e) : 0 ≤ convGenOpCost params vars := by
  rw [convGenOpCost_def]
  refine Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (hprob s) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦ ?_)
  have := hcost.convOpCost_nonneg n i e; have := hcost.carbonTax_nonneg e; have := hconv s t n i e
  positivity

/-- Uniform upper bound on `lowerWelfare` for all nonnegative lower-level decisions. -/
theorem lowerWelfare_le_upperBound
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (hcost : HasNonnegMarketCosts params) (hcap : HasNonnegInitCaps params)
    {vars : MarketVars N S E R I nT} (hnn : IsPrimalNonneg vars) :
    lowerWelfare params vars ≤ welfareUpperBound params := by
  rw [lowerWelfare_def, welfareUpperBound_def]
  have hsurp :
      ∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * demandSurplus params s t n (vars.demand s t n) ≤
        ∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * ((params.demandIntercept s t n) ^ 2 * params.hours t /
            (2 * params.demandSlope s t n)) :=
    Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left
        (demandSurplus_le_sq_div params s t n (hhours.pos t) (hslope.pos s t n) (vars.demand s t n))
        (hprob s)
  linarith [convGenOpCost_nonneg hprob hcost hnn.convGen_nonneg,
    genCapCost_nonneg params vars hcost hcap hnn.convExp_nonneg hnn.vreExp_nonneg]

/-- Uniform upper bound on `centralWelfare` for all nonnegative plans and variables. -/
theorem centralWelfare_le_upperBound
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (hcost : HasNonnegMarketCosts params) (hcap : HasNonnegInitCaps params)
    {u : TransmPlan N} (hu : ∀ n m, 0 ≤ u.lineExp n m)
    {vars : MarketVars N S E R I nT} (hnn : IsPrimalNonneg vars) :
    centralWelfare params u vars ≤ welfareUpperBound params := by
  rw [centralWelfare_eq_lowerWelfare_sub_transmCost]
  linarith [transmCost_nonneg params u hcost hcap hu,
    lowerWelfare_le_upperBound hprob hhours hslope hcost hcap hnn]

end ConservationAndBounds

/-! ### 3. Canonical Coordinate Equivalences and Frank–Wolfe Attainment -/

section Existence

variable {N S E R I : Type*} {nT : ℕ}

/-- Canonical coordinate index type for lower-level primal variables `MarketVars`. -/
inductive VarIdx (N S E R I : Type*) (nT : ℕ) where
  | convGen : S → Fin nT → N → I → E → VarIdx N S E R I nT
  | vreGen : S → Fin nT → N → I → R → VarIdx N S E R I nT
  | demand : S → Fin nT → N → VarIdx N S E R I nT
  | flow : S → Fin nT → N → N → VarIdx N S E R I nT
  | convExp : N → I → E → VarIdx N S E R I nT
  | vreExp : N → I → R → VarIdx N S E R I nT
  deriving DecidableEq

/-- Equivalence packaging `VarIdx` as nested sums and products for `Fintype` synthesis. -/
def varIdxEquiv :
    VarIdx N S E R I nT ≃
      ((S × Fin nT × N × I × E) ⊕ (S × Fin nT × N × I × R) ⊕ (S × Fin nT × N)) ⊕
        ((S × Fin nT × N × N) ⊕ (N × I × E) ⊕ (N × I × R)) where
  toFun
    | .convGen s t n i e => .inl (.inl (s, t, n, i, e))
    | .vreGen s t n i r => .inl (.inr (.inl (s, t, n, i, r)))
    | .demand s t n => .inl (.inr (.inr (s, t, n)))
    | .flow s t n m => .inr (.inl (s, t, n, m))
    | .convExp n i e => .inr (.inr (.inl (n, i, e)))
    | .vreExp n i r => .inr (.inr (.inr (n, i, r)))
  invFun
    | .inl (.inl (s, t, n, i, e)) => .convGen s t n i e
    | .inl (.inr (.inl (s, t, n, i, r))) => .vreGen s t n i r
    | .inl (.inr (.inr (s, t, n))) => .demand s t n
    | .inr (.inl (s, t, n, m)) => .flow s t n m
    | .inr (.inr (.inl (n, i, e))) => .convExp n i e
    | .inr (.inr (.inr (n, i, r))) => .vreExp n i r
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (y | y) <;> rcases y with (y | y | y) <;> rfl

/-- Finite index typeclass instance for `VarIdx`. -/
instance [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I] :
    Fintype (VarIdx N S E R I nT) := Fintype.ofEquiv _ varIdxEquiv.symm

/-- Linear equivalence between `MarketVars N S E R I nT` and `VarIdx N S E R I nT → ℝ`. -/
def marketVarsEquiv : MarketVars N S E R I nT ≃ₗ[ℝ] (VarIdx N S E R I nT → ℝ) where
  toFun vars
    | .convGen s t n i e => vars.convGen s t n i e
    | .vreGen s t n i r => vars.vreGen s t n i r
    | .demand s t n => vars.demand s t n
    | .flow s t n m => vars.flow s t n m
    | .convExp n i e => vars.convExp n i e
    | .vreExp n i r => vars.vreExp n i r
  invFun x :=
    { convGen := fun s t n i e ↦ x (.convGen s t n i e)
      vreGen := fun s t n i r ↦ x (.vreGen s t n i r)
      demand := fun s t n ↦ x (.demand s t n)
      flow := fun s t n m ↦ x (.flow s t n m)
      convExp := fun n i e ↦ x (.convExp n i e)
      vreExp := fun n i r ↦ x (.vreExp n i r) }
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext idx; cases idx <;> rfl
  map_add' _ _ := by ext idx; cases idx <;> rfl
  map_smul' _ _ := by ext idx; cases idx <;> rfl

section EquivSimp
variable (v : MarketVars N S E R I nT) (x : VarIdx N S E R I nT → ℝ)
  (s : S) (t : Fin nT) (n m : N) (i : I) (e : E) (r : R)
@[simp] theorem marketVarsEquiv_convGen :
    marketVarsEquiv v (.convGen s t n i e) = v.convGen s t n i e := rfl
@[simp] theorem marketVarsEquiv_vreGen :
    marketVarsEquiv v (.vreGen s t n i r) = v.vreGen s t n i r := rfl
@[simp] theorem marketVarsEquiv_demand : marketVarsEquiv v (.demand s t n) = v.demand s t n := rfl
@[simp] theorem marketVarsEquiv_flow : marketVarsEquiv v (.flow s t n m) = v.flow s t n m := rfl
@[simp] theorem marketVarsEquiv_convExp :
    marketVarsEquiv v (.convExp n i e) = v.convExp n i e := rfl
@[simp] theorem marketVarsEquiv_vreExp : marketVarsEquiv v (.vreExp n i r) = v.vreExp n i r := rfl
@[simp] theorem marketVarsEquiv_symm_convGen :
    (marketVarsEquiv.symm x).convGen s t n i e = x (.convGen s t n i e) := rfl
@[simp] theorem marketVarsEquiv_symm_vreGen :
    (marketVarsEquiv.symm x).vreGen s t n i r = x (.vreGen s t n i r) := rfl
@[simp] theorem marketVarsEquiv_symm_demand :
    (marketVarsEquiv.symm x).demand s t n = x (.demand s t n) := rfl
@[simp] theorem marketVarsEquiv_symm_flow :
    (marketVarsEquiv.symm x).flow s t n m = x (.flow s t n m) := rfl
@[simp] theorem marketVarsEquiv_symm_convExp :
    (marketVarsEquiv.symm x).convExp n i e = x (.convExp n i e) := rfl
@[simp] theorem marketVarsEquiv_symm_vreExp :
    (marketVarsEquiv.symm x).vreExp n i r = x (.vreExp n i r) := rfl
end EquivSimp

/-- Canonical coordinate index type for joint centralized decisions `(u, vars)`. -/
abbrev CentralIdx (N S E R I : Type*) (nT : ℕ) := (N × N) ⊕ VarIdx N S E R I nT

/-- Linear equivalence between `TransmPlan N × MarketVars N S E R I nT` and
`CentralIdx N S E R I nT → ℝ`. -/
def centralEquiv :
    (TransmPlan N × MarketVars N S E R I nT) ≃ₗ[ℝ] (CentralIdx N S E R I nT → ℝ) where
  toFun p := Sum.elim (fun nm ↦ p.1.lineExp nm.1 nm.2) (marketVarsEquiv p.2)
  invFun z := (⟨fun n m ↦ z (.inl (n, m))⟩, marketVarsEquiv.symm (fun v ↦ z (.inr v)))
  left_inv p := by ext <;> rfl
  right_inv z := by ext idx; rcases idx with ⟨n, m⟩ | v <;> simp
  map_add' p q := by ext idx; rcases idx with ⟨n, m⟩ | v <;> simp
  map_smul' c p := by ext idx; rcases idx with ⟨n, m⟩ | v <;> simp

@[simp] theorem centralEquiv_inl (u : TransmPlan N) (v : MarketVars N S E R I nT) (n m : N) :
    centralEquiv (u, v) (.inl (n, m)) = u.lineExp n m := rfl
@[simp] theorem centralEquiv_inr (u : TransmPlan N) (v : MarketVars N S E R I nT)
    (idx : VarIdx N S E R I nT) :
    centralEquiv (u, v) (.inr idx) = marketVarsEquiv v idx := rfl
@[simp] theorem centralEquiv_symm_lineExp (z : CentralIdx N S E R I nT → ℝ) (n m : N) :
    (centralEquiv.symm z).1.lineExp n m = z (.inl (n, m)) := rfl
@[simp] theorem centralEquiv_symm_snd (z : CentralIdx N S E R I nT → ℝ) :
    (centralEquiv.symm z).2 = marketVarsEquiv.symm (fun v ↦ z (.inr v)) := rfl

private lemma isConvexPolyhedron_forall_linear_le {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite ι]
    (L : ι → V →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : V | ∀ i, L i x ≤ b i} := by
  let g (i : ι) : V →ᴬ[ℝ] ℝ :=
    (L i).toContinuousLinearMap.toContinuousAffineMap - ContinuousAffineMap.const ℝ V (b i)
  rw [show {x : V | ∀ i, L i x ≤ b i} = {x : V | ∀ i, g i x ≤ 0} by ext x; simp [g]]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isConvexPolyhedron_forall_linear_eq {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Finite ι]
    (L : ι → V →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : V | ∀ i, L i x = b i} := by
  have heq : {x : V | ∀ i, L i x = b i} =
      {x : V | ∀ i, L i x ≤ b i} ∩ {x : V | ∀ i, (-L i) x ≤ -b i} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.neg_apply, neg_le_neg_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).le, fun i ↦ (h i).ge⟩,
      fun ⟨h1, h2⟩ i ↦ le_antisymm (h1 i) (h2 i)⟩
  rw [heq]; exact (isConvexPolyhedron_forall_linear_le L b).inter
    (isConvexPolyhedron_forall_linear_le (fun i ↦ -L i) (-b))

private lemma isConvexPolyhedron_centralLower
    [Fintype N] [LinearOrder N] [Fintype E] [Fintype R] [Fintype I]
    [Finite S] (params : MarketParams N S E R I nT) :
    TauCeti.IsConvexPolyhedron
      {z : CentralIdx N S E R I nT → ℝ |
        IsLowerFeasible params (centralEquiv.symm z).1 (centralEquiv.symm z).2} := by
  classical
  cases nonempty_fintype S
  let e : CentralIdx N S E R I nT → (CentralIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
  let Lgb (i : I) := (∑ n : N, ∑ r : R, params.vreInvCost n i r • e (.inr (.vreExp n i r))) +
    ∑ n : N, ∑ e₀ : E, params.convInvCost n i e₀ • e (.inr (.convExp n i e₀))
  let Lbal (p : S × Fin nT × N) := e (.inr (.demand p.1 p.2.1 p.2.2)) -
    ∑ i : I, ((∑ e₀ : E, e (.inr (.convGen p.1 p.2.1 p.2.2 i e₀))) +
      ∑ r : R, e (.inr (.vreGen p.1 p.2.1 p.2.2 i r))) +
    ((∑ m ∈ Finset.univ.filter (p.2.2 < ·), e (.inr (.flow p.1 p.2.1 p.2.2 m))) -
      ∑ m ∈ Finset.univ.filter (· < p.2.2), e (.inr (.flow p.1 p.2.1 m p.2.2)))
  let Lvre (p : S × Fin nT × N × I × R) :=
    e (.inr (.vreGen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) -
      (params.hours p.2.1 * params.vreAvail p.1 p.2.1 p.2.2.1 p.2.2.2.2) •
        e (.inr (.vreExp p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  let Lconv (p : S × Fin nT × N × I × E) :=
    e (.inr (.convGen p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) -
      params.hours p.2.1 • e (.inr (.convExp p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  let Lrup (p : S × {t : Fin nT // 0 < t.val} × N × I × E) :=
    let tp : Fin nT := ⟨p.2.1.1.val - 1, (Nat.sub_lt p.2.1.2 zero_lt_one).trans p.2.1.1.isLt⟩
    e (.inr (.convGen p.1 p.2.1.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) -
      e (.inr (.convGen p.1 tp p.2.2.1 p.2.2.2.1 p.2.2.2.2)) -
      (params.hours p.2.1.1 * params.rampUpRate p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
        e (.inr (.convExp p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  let Lrdn (p : S × {t : Fin nT // 0 < t.val} × N × I × E) :=
    let tp : Fin nT := ⟨p.2.1.1.val - 1, (Nat.sub_lt p.2.1.2 zero_lt_one).trans p.2.1.1.isLt⟩
    e (.inr (.convGen p.1 tp p.2.2.1 p.2.2.2.1 p.2.2.2.2)) -
      e (.inr (.convGen p.1 p.2.1.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) -
      (params.hours p.2.1.1 * params.rampDownRate p.2.2.1 p.2.2.2.1 p.2.2.2.2) •
        e (.inr (.convExp p.2.2.1 p.2.2.2.1 p.2.2.2.2))
  let Lfl₁ (p : S × Fin nT × N × N) :=
    -e (.inr (.flow p.1 p.2.1 p.2.2.1 p.2.2.2)) - params.hours p.2.1 • e (.inl (p.2.2.1, p.2.2.2))
  let Lfl₂ (p : S × Fin nT × N × N) :=
    e (.inr (.flow p.1 p.2.1 p.2.2.1 p.2.2.2)) - params.hours p.2.1 • e (.inl (p.2.2.1, p.2.2.2))
  let Lf0 (p : S × Fin nT × {q : N × N // q.2 ≤ q.1}) :=
    e (.inr (.flow p.1 p.2.1 p.2.2.1.1 p.2.2.1.2))
  let Lnn : (N × I × E) ⊕ (N × I × R) ⊕ (S × Fin nT × N) ⊕
      (S × Fin nT × N × I × E) ⊕ (S × Fin nT × N × I × R) →
      (CentralIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ
    | .inl (n, i, e₀) => -e (.inr (.convExp n i e₀))
    | .inr (.inl (n, i, r)) => -e (.inr (.vreExp n i r))
    | .inr (.inr (.inl (s, t, n))) => -e (.inr (.demand s t n))
    | .inr (.inr (.inr (.inl (s, t, n, i, e₀)))) => -e (.inr (.convGen s t n i e₀))
    | .inr (.inr (.inr (.inr (s, t, n, i, r)))) => -e (.inr (.vreGen s t n i r))
  have heq :
      {z : CentralIdx N S E R I nT → ℝ |
          IsLowerFeasible params (centralEquiv.symm z).1 (centralEquiv.symm z).2} =
        {z | ∀ i, Lgb i z ≤ params.genBudget i} ∩ {z | ∀ p, Lbal p z = 0} ∩
        {z | ∀ p, Lvre p z ≤ params.hours p.2.1 * params.vreAvail p.1 p.2.1 p.2.2.1 p.2.2.2.2 *
          params.vreInitCap p.2.2.1 p.2.2.2.1 p.2.2.2.2} ∩
        {z | ∀ p, Lconv p z ≤
          params.hours p.2.1 * params.convInitCap p.2.2.1 p.2.2.2.1 p.2.2.2.2} ∩
        {z | ∀ p, Lrup p z ≤ params.hours p.2.1.1 *
          params.rampUpRate p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
          params.convInitCap p.2.2.1 p.2.2.2.1 p.2.2.2.2} ∩
        {z | ∀ p, Lrdn p z ≤ params.hours p.2.1.1 *
          params.rampDownRate p.2.2.1 p.2.2.2.1 p.2.2.2.2 *
          params.convInitCap p.2.2.1 p.2.2.2.1 p.2.2.2.2} ∩
        {z | ∀ p, Lfl₁ p z ≤ params.hours p.2.1 * params.lineInitCap p.2.2.1 p.2.2.2} ∩
        {z | ∀ p, Lfl₂ p z ≤ params.hours p.2.1 * params.lineInitCap p.2.2.1 p.2.2.2} ∩
        {z | ∀ p, Lf0 p z = 0} ∩ {z | ∀ p, Lnn p z ≤ 0} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isLowerFeasible_iff, isGenBudgetFeas_iff,
      isPowerBalance_iff, isVRECapBound_iff, isConvCapBound_iff, isRampUpBound_iff,
      isRampDownBound_iff, isFlowBound_iff, isFlowZeroTriangle_iff, isPrimalNonneg_iff,
      lineTotalCap_def, centralEquiv_symm_lineExp, centralEquiv_symm_snd,
      marketVarsEquiv_symm_convGen, marketVarsEquiv_symm_vreGen, marketVarsEquiv_symm_demand,
      marketVarsEquiv_symm_flow, marketVarsEquiv_symm_convExp, marketVarsEquiv_symm_vreExp,
      Lgb, Lbal, Lvre, Lconv, Lrup, Lrdn, Lfl₁, Lfl₂, Lf0, Lnn, e, netOutflow_def,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Prod.forall, Subtype.forall,
      Sum.forall, neg_nonpos]
    constructor
    · rintro ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, fun s t n i r ↦ by linarith [c3 s t n i r]⟩,
        fun s t n i e ↦ by linarith [c4 s t n i e]⟩,
        fun s t ht n i e ↦ by linarith [c5 s t ht n i e]⟩,
        fun s t ht n i e ↦ by linarith [c6 s t ht n i e]⟩,
        fun s t n m ↦ by linarith [(c7 s t n m).1]⟩,
        fun s t n m ↦ by linarith [(c7 s t n m).2]⟩, c8⟩, c9⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7a⟩, c7b⟩, c8⟩, c9⟩
      exact ⟨c1, c2, fun s t n i r ↦ by linarith [c3 s t n i r],
        fun s t n i e ↦ by linarith [c4 s t n i e],
        fun s t ht n i e ↦ by linarith [c5 s t ht n i e],
        fun s t ht n i e ↦ by linarith [c6 s t ht n i e],
        fun s t n m ↦ ⟨by linarith [c7a s t n m], by linarith [c7b s t n m]⟩, c8, c9⟩
  rw [heq]
  exact ((((((((((isConvexPolyhedron_forall_linear_le Lgb _).inter
    (isConvexPolyhedron_forall_linear_eq Lbal _)).inter
    (isConvexPolyhedron_forall_linear_le Lvre _)).inter
    (isConvexPolyhedron_forall_linear_le Lconv _)).inter
    (isConvexPolyhedron_forall_linear_le Lrup _)).inter
    (isConvexPolyhedron_forall_linear_le Lrdn _)).inter
    (isConvexPolyhedron_forall_linear_le Lfl₁ _)).inter
    (isConvexPolyhedron_forall_linear_le Lfl₂ _)).inter
    (isConvexPolyhedron_forall_linear_eq Lf0 _)).inter
    (isConvexPolyhedron_forall_linear_le Lnn _))

private noncomputable def lowerQuadBilinear
    [Fintype N] [Fintype S] (params : MarketParams N S E R I nT) :
    (VarIdx N S E R I nT → ℝ) →ₗ[ℝ] (VarIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ ∑ n : N, ∑ t : Fin nT, ∑ s : S,
        params.prob s * ((1 / 2 : ℝ) * params.demandSlope s t n / params.hours t) *
          x (.demand s t n) * y (.demand s t n)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ _,
          ← Finset.mul_sum] }
  map_add' _ _ := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply, add_mul,
      mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      LinearMap.smul_apply, RingHom.id_apply, mul_left_comm _ _, ← Finset.mul_sum, mul_assoc]

private noncomputable def lowerQuadLinear
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) : (VarIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ :=
  let e : VarIdx N S E R I nT → (VarIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ);
  -(∑ n : N, ∑ t : Fin nT, ∑ s : S,
      (params.prob s * params.demandIntercept s t n) • e (.demand s t n)) +
    (∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e₀ : E,
      (params.prob s * (params.convOpCost n i e₀ + params.carbonTax e₀)) •
        e (.convGen s t n i e₀)) +
    ∑ n : N, ∑ i : I, ((∑ r : R, (params.vreMaintCost n i r + params.vreInvCost n i r) •
        e (.vreExp n i r)) +
      ∑ e₀ : E, (params.convMaintCost n i e₀ + params.convInvCost n i e₀) • e (.convExp n i e₀))

private noncomputable def lowerQuadConst
    [Fintype N] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) : ℝ :=
  ∑ n : N, ∑ i : I, ((∑ r : R, params.vreMaintCost n i r * params.vreInitCap n i r) +
    ∑ e : E, params.convMaintCost n i e * params.convInitCap n i e)

private lemma lowerQuad_eq_neg_lowerWelfare
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (x : VarIdx N S E R I nT → ℝ) :
    lowerQuadBilinear params x x + lowerQuadLinear params x + lowerQuadConst params =
      -lowerWelfare params (marketVarsEquiv.symm x) := by
  simp only [lowerQuadBilinear, lowerQuadLinear, lowerQuadConst, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, lowerWelfare_def, demandSurplus_def, convGenOpCost_def,
    genCapCost_def, marketVarsEquiv_symm_demand, marketVarsEquiv_symm_convGen,
    marketVarsEquiv_symm_vreExp, marketVarsEquiv_symm_convExp, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum]
  have hq :
      ∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * ((1 / 2 : ℝ) * params.demandSlope s t n / params.hours t) *
            x (.demand s t n) * x (.demand s t n) =
        ∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * ((1 / 2 : ℝ) * params.demandSlope s t n *
            (x (.demand s t n) ^ 2 / params.hours t)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hl :
      ∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * params.demandIntercept s t n * x (.demand s t n) =
        ∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * (params.demandIntercept s t n * x (.demand s t n)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hop :
      ∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E,
          params.prob s * (params.convOpCost n i e + params.carbonTax e) *
            x (.convGen s t n i e) =
        ∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E,
          params.prob s * ((params.convOpCost n i e + params.carbonTax e) *
            x (.convGen s t n i e)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hq, hl, hop]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]; ring

/-- Existence of a global lower-level maximizer `vars` under feasibility and standard
nonnegativity/positivity assumptions (by the Frank–Wolfe theorem on convex polyhedra). -/
theorem exists_isLowerMax_of_feasible
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hfeas : ∃ vars₀, IsLowerFeasible params u vars₀) :
    ∃ vars, IsLowerFeasible params u vars ∧
      ∀ vars', IsLowerFeasible params u vars' →
        lowerWelfare params vars' ≤ lowerWelfare params vars := by
  classical
  let inrL : (VarIdx N S E R I nT → ℝ) →ₗ[ℝ] (CentralIdx N S E R I nT → ℝ) :=
    { toFun := Sum.elim (fun _ ↦ 0)
      map_add' := fun _ _ ↦ by ext idx; rcases idx with _ | _ <;> simp
      map_smul' := fun _ _ ↦ by ext idx; rcases idx with _ | _ <;> simp }
  let A : (VarIdx N S E R I nT → ℝ) →ᴬ[ℝ] (CentralIdx N S E R I nT → ℝ) :=
    inrL.toContinuousLinearMap.toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (VarIdx N S E R I nT → ℝ)
        (Sum.elim (fun nm ↦ u.lineExp nm.1 nm.2) 0)
  let P : Set (VarIdx N S E R I nT → ℝ) :=
    {x | IsLowerFeasible params u (marketVarsEquiv.symm x)}
  have hP_eq : P = A ⁻¹' {z : CentralIdx N S E R I nT → ℝ |
      IsLowerFeasible params (centralEquiv.symm z).1 (centralEquiv.symm z).2} := by
    ext x
    have hsymm : centralEquiv.symm (A x) = (u, marketVarsEquiv.symm x) := by
      ext <;> simp [A, inrL]
    rw [Set.mem_preimage]
    change _ ↔ IsLowerFeasible params (centralEquiv.symm (A x)).1 (centralEquiv.symm (A x)).2
    rw [hsymm]; rfl
  obtain ⟨vars₀, hvars₀⟩ := hfeas
  have hbdd : BddBelow ((fun x ↦ lowerQuadBilinear params x x + lowerQuadLinear params x +
      lowerQuadConst params) '' P) := by
    refine ⟨-welfareUpperBound params, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [lowerQuad_eq_neg_lowerWelfare]
    exact neg_le_neg (lowerWelfare_le_upperBound hprob hhours hslope hcost hcap hx.primalNonneg)
  obtain ⟨xStar, hxStar, hxStar_min⟩ := Optimization.exists_isMinOn_quad_of_isConvexPolyhedron
    (hP_eq ▸ (isConvexPolyhedron_centralLower params).preimage A)
    ⟨marketVarsEquiv vars₀, by simpa [P] using hvars₀⟩
    (lowerQuadBilinear params) (lowerQuadLinear params) (lowerQuadConst params) hbdd
  refine ⟨marketVarsEquiv.symm xStar, hxStar, fun vars' hvars' ↦ ?_⟩
  have hle := hxStar_min (show marketVarsEquiv vars' ∈ P by simpa [P] using hvars')
  change lowerQuadBilinear params xStar xStar + lowerQuadLinear params xStar +
      lowerQuadConst params ≤
    lowerQuadBilinear params (marketVarsEquiv vars') (marketVarsEquiv vars') +
      lowerQuadLinear params (marketVarsEquiv vars') + lowerQuadConst params at hle
  rw [lowerQuad_eq_neg_lowerWelfare, lowerQuad_eq_neg_lowerWelfare] at hle
  simpa using neg_le_neg hle

/-- Existence of a centralized social-welfare optimum given joint feasibility (by Frank–Wolfe
attainment on the joint centralized polyhedron). -/
theorem exists_isCentralOptimal_of_feasible
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params)
    (hfeas : ∃ u₀ vars₀, IsCentralFeasible params u₀ vars₀) :
    ∃ u vars, IsCentralOptimal params u vars := by
  classical
  let e : CentralIdx N S E R I nT → (CentralIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ)
  let Lsymm (p : N × N) := e (.inl p) - e (.inl (p.2, p.1))
  let Ltb (_ : Unit) := ∑ n : N, ∑ m : N, params.lineInvCost n m • e (.inl (n, m))
  let Lunn (p : N × N) := -e (.inl p)
  let P : Set (CentralIdx N S E R I nT → ℝ) :=
    {z | IsCentralFeasible params (centralEquiv.symm z).1 (centralEquiv.symm z).2}
  have hP_eq : P =
      ({z | ∀ p, Lsymm p z = 0} ∩ {z | ∀ _ : Unit, Ltb () z ≤ params.transmBudget} ∩
        {z | ∀ p, Lunn p z ≤ 0}) ∩
      {z | IsLowerFeasible params (centralEquiv.symm z).1 (centralEquiv.symm z).2} := by
    ext z
    simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq, isCentralFeasible_iff,
      isUpperFeasible_iff, isLineSymm_iff, isTransmBudgetFeas_iff, centralEquiv_symm_lineExp,
      Lsymm, Ltb, Lunn, e, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Prod.forall, Unique.forall_iff,
      sub_eq_zero, neg_nonpos]
    tauto
  obtain ⟨u₀, vars₀, h₀⟩ := hfeas
  let piLower : (CentralIdx N S E R I nT → ℝ) →ₗ[ℝ] (VarIdx N S E R I nT → ℝ) :=
    { toFun := fun z v ↦ z (.inr v), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let B : (CentralIdx N S E R I nT → ℝ) →ₗ[ℝ] (CentralIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z₁ ↦ (lowerQuadBilinear params (piLower z₁)).comp piLower
      map_add' := fun z₁ z₂ ↦ LinearMap.ext fun w ↦ by
        change lowerQuadBilinear params (piLower z₁ + piLower z₂) (piLower w) = _; simp
      map_smul' := fun c z ↦ LinearMap.ext fun w ↦ by
        change lowerQuadBilinear params (c • piLower z) (piLower w) = _; simp }
  let ℓ : (CentralIdx N S E R I nT → ℝ) →ₗ[ℝ] ℝ :=
    (lowerQuadLinear params).comp piLower +
      ∑ n : N, ∑ m : N, ((1 / 2 : ℝ) * params.lineMaintCost n m +
        (1 / 2 : ℝ) * params.lineInvCost n m) • e (.inl (n, m))
  let c₀ : ℝ := lowerQuadConst params +
    ∑ n : N, ∑ m : N, params.lineMaintCost n m * (1 / 2 : ℝ) * params.lineInitCap n m
  have hobj (z : CentralIdx N S E R I nT → ℝ) : B z z + ℓ z + c₀ =
      -centralWelfare params (centralEquiv.symm z).1 (centralEquiv.symm z).2 := by
    have hlow := lowerQuad_eq_neg_lowerWelfare params (piLower z)
    change lowerQuadBilinear params (piLower z) (piLower z) +
        lowerQuadLinear params (piLower z) + lowerQuadConst params =
      -lowerWelfare params (centralEquiv.symm z).2 at hlow
    simp only [B, ℓ, c₀, e, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
      centralWelfare_eq_lowerWelfare_sub_transmCost, transmCost_def, centralEquiv_symm_lineExp]
    have htr : (∑ n : N, ∑ m : N, ((1 / 2 : ℝ) * params.lineMaintCost n m +
          (1 / 2 : ℝ) * params.lineInvCost n m) * z (.inl (n, m))) +
        ∑ n : N, ∑ m : N, params.lineMaintCost n m * (1 / 2 : ℝ) * params.lineInitCap n m =
        ∑ n : N, ∑ m : N, (params.lineMaintCost n m * (1 / 2 : ℝ) *
            (params.lineInitCap n m + z (.inl (n, m))) +
          (1 / 2 : ℝ) * params.lineInvCost n m * z (.inl (n, m))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    change lowerQuadBilinear params (piLower z) (piLower z) +
        (lowerQuadLinear params (piLower z) + _) + (lowerQuadConst params + _) = _
    linarith [hlow, htr]
  have hbdd : BddBelow ((fun z ↦ B z z + ℓ z + c₀) '' P) := by
    refine ⟨-welfareUpperBound params, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change B z z + ℓ z + c₀ ≥ -welfareUpperBound params; rw [hobj]
    have hzc : IsCentralFeasible params (centralEquiv.symm z).1 (centralEquiv.symm z).2 := hz
    exact neg_le_neg (centralWelfare_le_upperBound hprob hhours hslope hcost hcap
      hzc.upper.lineExp_nonneg hzc.lower.primalNonneg)
  obtain ⟨zStar, hzStar, hzStar_min⟩ := Optimization.exists_isMinOn_quad_of_isConvexPolyhedron
    (hP_eq ▸ (((isConvexPolyhedron_forall_linear_eq Lsymm _).inter
      (isConvexPolyhedron_forall_linear_le Ltb _)).inter
      (isConvexPolyhedron_forall_linear_le Lunn _)).inter (isConvexPolyhedron_centralLower params))
    ⟨centralEquiv (u₀, vars₀), by simpa [P] using h₀⟩ B ℓ c₀ hbdd
  refine ⟨(centralEquiv.symm zStar).1, (centralEquiv.symm zStar).2, hzStar, fun u' vars' h' ↦ ?_⟩
  have hle := hzStar_min (show centralEquiv (u', vars') ∈ P by simpa [P] using h')
  change B zStar zStar + ℓ zStar + c₀ ≤ B (centralEquiv (u', vars')) (centralEquiv (u', vars')) +
    ℓ (centralEquiv (u', vars')) + c₀ at hle
  rw [hobj, hobj] at hle; simp only [LinearEquiv.symm_apply_apply] at hle; linarith

/-- Unconditional existence of a global centralized social-welfare optimum under standing
parameter assumptions (with `(0, 0)` witnessing feasibility). -/
theorem exists_isCentralOptimal
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (havail : HasUnitIntervalVREAvail params)
    (hramp : HasNonnegRampRates params) (hbud : HasNonnegBudgets params) :
    ∃ u vars, IsCentralOptimal params u vars :=
  exists_isCentralOptimal_of_feasible hprob hhours hslope hcost hcap
    ⟨0, 0, isCentralFeasible_zero hhours hcap havail hramp hbud⟩

end Existence

/-! ### 4. Budget Monotonicity, Carbon-Tax Suppression, and Non-Degenerate Witness -/

section PolicyAndWitness

variable {N S E R I : Type*} {nT : ℕ}

/-- Monotonicity of upper-level feasibility under larger transmission investment budgets. -/
theorem isUpperFeasible_withBudgets_mono [Fintype N] {params : MarketParams N S E R I nT}
    {teb₁ teb₂ : ℝ} {geb₁ geb₂ : I → ℝ} {u : TransmPlan N} (hteb : teb₁ ≤ teb₂)
    (h : IsUpperFeasible (withBudgets teb₁ geb₁ params) u) :
    IsUpperFeasible (withBudgets teb₂ geb₂ params) u :=
  ⟨h.lineSymm, by simp only [isTransmBudgetFeas_iff, withBudgets_lineInvCost,
    withBudgets_transmBudget] at *; exact h.transmBudgetFeas.trans hteb, h.lineExp_nonneg⟩

/-- Monotonicity of lower-level feasibility under larger generation investment budgets. -/
theorem isLowerFeasible_withBudgets_mono [Fintype N] [LinearOrder N] [Fintype E] [Fintype R]
    [Fintype I] {params : MarketParams N S E R I nT} {teb₁ teb₂ : ℝ} {geb₁ geb₂ : I → ℝ}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} (hgeb : ∀ i : I, geb₁ i ≤ geb₂ i)
    (h : IsLowerFeasible (withBudgets teb₁ geb₁ params) u vars) :
    IsLowerFeasible (withBudgets teb₂ geb₂ params) u vars :=
  ⟨fun i ↦ by simpa using (h.genBudgetFeas i).trans (hgeb i), h.powerBalance, h.vreCapBound,
    h.convCapBound, h.rampUpBound, h.rampDownBound, h.flowBound, h.flowZeroTriangle,
    h.primalNonneg⟩

/-- Monotonicity of joint centralized feasibility under larger expansion budgets. -/
theorem isCentralFeasible_withBudgets_mono [Fintype N] [LinearOrder N] [Fintype E] [Fintype R]
    [Fintype I] {params : MarketParams N S E R I nT} {teb₁ teb₂ : ℝ} {geb₁ geb₂ : I → ℝ}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} (hteb : teb₁ ≤ teb₂)
    (hgeb : ∀ i : I, geb₁ i ≤ geb₂ i)
    (h : IsCentralFeasible (withBudgets teb₁ geb₁ params) u vars) :
    IsCentralFeasible (withBudgets teb₂ geb₂ params) u vars :=
  ⟨isUpperFeasible_withBudgets_mono hteb h.upper, isLowerFeasible_withBudgets_mono hgeb h.lower⟩

/-- Replacing budgets leaves `centralWelfare` unchanged. -/
theorem centralWelfare_withBudgets_eq [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (teb : ℝ) (geb : I → ℝ) (params : MarketParams N S E R I nT)
    (u : TransmPlan N) (vars : MarketVars N S E R I nT) :
    centralWelfare (withBudgets teb geb params) u vars = centralWelfare params u vars := by
  simp [centralWelfare_def, demandSurplus_def]

/-- Optimal centralized social welfare is monotonically nondecreasing in transmission and
generation expansion budgets. -/
theorem centralWelfare_le_of_budget_mono [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] {params : MarketParams N S E R I nT}
    {teb₁ teb₂ : ℝ} {geb₁ geb₂ : I → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT} (hteb : teb₁ ≤ teb₂) (hgeb : ∀ i : I, geb₁ i ≤ geb₂ i)
    (h₁ : IsCentralFeasible (withBudgets teb₁ geb₁ params) u₁ vars₁)
    (h₂ : IsCentralOptimal (withBudgets teb₂ geb₂ params) u₂ vars₂) :
    centralWelfare params u₁ vars₁ ≤ centralWelfare params u₂ vars₂ := by
  rw [← centralWelfare_withBudgets_eq teb₁ geb₁ params u₁ vars₁,
    ← centralWelfare_withBudgets_eq teb₂ geb₂ params u₂ vars₂]
  exact h₂.le_of_feasible (isCentralFeasible_withBudgets_mono hteb hgeb h₁)

/-- Quantitative carbon-tax suppression bound: expected carbon-tax payments at any centralized
optimum are bounded by `welfareUpperBound params - centralWelfare params 0 0`. -/
theorem sum_prob_carbonTax_convGen_le_of_isCentralOptimal
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (havail : HasUnitIntervalVREAvail params)
    (hramp : HasNonnegRampRates params) (hbud : HasNonnegBudgets params)
    (hopt : IsCentralOptimal params u vars) :
    ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
      params.prob s * params.carbonTax e * vars.convGen s t n i e ≤
      welfareUpperBound params - centralWelfare params 0 0 := by
  have hzero := hopt.le_of_feasible (isCentralFeasible_zero hhours hcap havail hramp hbud)
  have hsurp :
      ∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * demandSurplus params s t n (vars.demand s t n) ≤
        welfareUpperBound params :=
    Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left
        (demandSurplus_le_sq_div params s t n (hhours.pos t) (hslope.pos s t n) (vars.demand s t n))
        (hprob s)
  have hop_nn : 0 ≤ ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
      ∑ i : I, ∑ e : E, params.convOpCost n i e * vars.convGen s t n i e :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hprob s) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦
        mul_nonneg (hcost.convOpCost_nonneg n i e)
          (hopt.feasible.lower.primalNonneg.convGen_nonneg s t n i e))
  have hop_split : convGenOpCost params vars =
      (∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
        ∑ i : I, ∑ e : E, params.convOpCost n i e * vars.convGen s t n i e) +
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        params.prob s * params.carbonTax e * vars.convGen s t n i e := by
    rw [convGenOpCost_def]
    have h1 :
        ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
            ∑ i : I, ∑ e : E, (params.convOpCost n i e + params.carbonTax e) *
              vars.convGen s t n i e =
          (∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
            ∑ i : I, ∑ e : E, params.convOpCost n i e * vars.convGen s t n i e) +
          ∑ n : N, ∑ t : Fin nT, ∑ s : S,
            ∑ i : I, ∑ e : E, params.prob s * params.carbonTax e * vars.convGen s t n i e := by
      simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hswap :
        (∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E,
            params.prob s * params.carbonTax e * vars.convGen s t n i e) =
          ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
            params.prob s * params.carbonTax e * vars.convGen s t n i e := by
      calc ∑ n : N, ∑ t : Fin nT, ∑ s : S, ∑ i : I, ∑ e : E,
            params.prob s * params.carbonTax e * vars.convGen s t n i e
          = ∑ t : Fin nT, ∑ n : N, ∑ s : S, ∑ i : I, ∑ e : E,
            params.prob s * params.carbonTax e * vars.convGen s t n i e := Finset.sum_comm
        _ = ∑ t : Fin nT, ∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E,
            params.prob s * params.carbonTax e * vars.convGen s t n i e :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h1, hswap]
  have hgen := genCapCost_nonneg params vars hcost hcap
    hopt.feasible.lower.primalNonneg.convExp_nonneg hopt.feasible.lower.primalNonneg.vreExp_nonneg
  have htr := transmCost_nonneg params u hcost hcap hopt.feasible.upper.lineExp_nonneg
  have hcw : centralWelfare params u vars =
      (∑ n : N, ∑ t : Fin nT, ∑ s : S,
        params.prob s * demandSurplus params s t n (vars.demand s t n)) -
      ((∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s *
        ∑ i : I, ∑ e : E, params.convOpCost n i e * vars.convGen s t n i e) +
        ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
          params.prob s * params.carbonTax e * vars.convGen s t n i e) -
      genCapCost params vars - transmCost params u := by
    rw [centralWelfare_eq_lowerWelfare_sub_transmCost, lowerWelfare_def, hop_split]
  rw [hcw] at hzero
  linarith

private def fin2Params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2 :=
  { hours := fun _ ↦ 1, prob := fun _ ↦ 1, demandSlope := fun _ _ _ ↦ 1,
    demandIntercept := fun _ _ n ↦ if n = 0 then 20 else 100, genBudget := fun _ ↦ 1000,
    convMaintCost := fun _ _ _ ↦ 1, convOpCost := fun _ _ _ ↦ 8,
    convInitCap := fun n _ _ ↦ if n = 0 then 50 else 10, convInvCost := fun _ _ _ ↦ 100,
    rampUpRate := fun _ _ _ ↦ 1, rampDownRate := fun _ _ _ ↦ 1, carbonTax := fun _ ↦ 2,
    vreMaintCost := fun _ _ _ ↦ 1, vreInitCap := fun n _ _ ↦ if n = 0 then 20 else 10,
    vreInvCost := fun _ _ _ ↦ 100, vreAvail := fun _ _ _ _ ↦ 1,
    lineInitCap := fun _ _ ↦ 0, lineMaintCost := fun _ _ ↦ 2, lineInvCost := fun _ _ ↦ 38,
    transmBudget := 10000 }

private def fin2UStar : TransmPlan (Fin 2) := ⟨fun n m ↦ if n = m then 0 else 50⟩

private def fin2VarsStar : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2 :=
  { convGen := fun _ _ n _ _ ↦ if n = 0 then 40 else 10
    vreGen := fun _ _ n _ _ ↦ if n = 0 then 20 else 10
    demand := fun _ _ n ↦ if n = 0 then 10 else 70
    flow := fun _ _ n m ↦ if n = 0 ∧ m = 1 then 50 else 0
    convExp := fun _ _ _ ↦ 0, vreExp := fun _ _ _ ↦ 0 }

private lemma fin2_welfare_id (u : TransmPlan (Fin 2))
    (vars : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2)
    (hsym : IsLineSymm u) (hbal : IsPowerBalance vars) :
    centralWelfare fin2Params u vars = 6310 -
      (1 / 2 : ℝ) * ((vars.demand 0 0 0 - 10) ^ 2 + (vars.demand 0 1 0 - 10) ^ 2 +
        (vars.demand 0 0 1 - 70) ^ 2 + (vars.demand 0 1 1 - 70) ^ 2) -
      (101 * vars.convExp 0 0 0 + 81 * vars.vreExp 0 0 0 +
        61 * vars.convExp 1 0 0 + 41 * vars.vreExp 1 0 0) -
      (20 * u.lineExp 0 0 + 20 * u.lineExp 1 1) -
      20 * (u.lineExp 0 1 - vars.flow 0 0 0 1) - 20 * (u.lineExp 0 1 - vars.flow 0 1 0 1) -
      20 * (10 + vars.convExp 1 0 0 - vars.convGen 0 0 1 0 0) -
      20 * (10 + vars.convExp 1 0 0 - vars.convGen 0 1 1 0 0) -
      10 * (20 + vars.vreExp 0 0 0 - vars.vreGen 0 0 0 0 0) -
      10 * (20 + vars.vreExp 0 0 0 - vars.vreGen 0 1 0 0 0) -
      30 * (10 + vars.vreExp 1 0 0 - vars.vreGen 0 0 1 0 0) -
      30 * (10 + vars.vreExp 1 0 0 - vars.vreGen 0 1 1 0 0) := by
  have hb00 := hbal 0 0 0; have hb01 := hbal 0 0 1
  have hb10 := hbal 0 1 0; have hb11 := hbal 0 1 1
  have hus : u.lineExp 1 0 = u.lineExp 0 1 := hsym 1 0
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, netOutflow_def, Finset.sum_filter,
    Fin.lt_def, Fin.val_zero, Fin.val_one] at hb00 hb01 hb10 hb11
  norm_num at hb00 hb01 hb10 hb11
  have hzero :
      10 * (vars.demand 0 0 0 - (vars.convGen 0 0 0 0 0 + vars.vreGen 0 0 0 0 0) +
          vars.flow 0 0 0 1) +
        30 * (vars.demand 0 0 1 - (vars.convGen 0 0 1 0 0 + vars.vreGen 0 0 1 0 0) +
          -vars.flow 0 0 0 1) +
        10 * (vars.demand 0 1 0 - (vars.convGen 0 1 0 0 0 + vars.vreGen 0 1 0 0 0) +
          vars.flow 0 1 0 1) +
        30 * (vars.demand 0 1 1 - (vars.convGen 0 1 1 0 0 + vars.vreGen 0 1 1 0 0) +
          -vars.flow 0 1 0 1) = 0 := by
    rw [hb00, hb01, hb10, hb11]; norm_num
  rw [← sub_zero (centralWelfare fin2Params u vars), ← hzero]
  simp only [centralWelfare_def, demandSurplus_def, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.isValue, fin2Params, hus]
  norm_num; ring

private lemma fin2_welfare_ub (u : TransmPlan (Fin 2))
    (vars : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2)
    (hsym : IsLineSymm u) (hunn : ∀ n m, 0 ≤ u.lineExp n m)
    (hl : IsLowerFeasible fin2Params u vars) :
    centralWelfare fin2Params u vars ≤ 6310 -
      (1 / 2 : ℝ) * (vars.demand 0 0 1 - 70) ^ 2 -
      (61 * vars.convExp 1 0 0 + 41 * vars.vreExp 1 0 0) := by
  rw [fin2_welfare_id u vars hsym hl.powerBalance]
  have hf0 := (hl.flowBound 0 0 0 1).2; have hf1 := (hl.flowBound 0 1 0 1).2
  have hc0 := hl.convCapBound 0 0 1 0 0; have hc1 := hl.convCapBound 0 1 1 0 0
  have hv00 := hl.vreCapBound 0 0 0 0 0; have hv10 := hl.vreCapBound 0 1 0 0 0
  have hv01 := hl.vreCapBound 0 0 1 0 0; have hv11 := hl.vreCapBound 0 1 1 0 0
  simp only [lineTotalCap_def, fin2Params, Fin.isValue] at hf0 hf1 hc0 hc1 hv00 hv10 hv01 hv11
  norm_num at hf0 hf1 hc0 hc1 hv00 hv10 hv01 hv11
  have hsq : 0 ≤ (1 / 2 : ℝ) * ((vars.demand 0 0 0 - 10) ^ 2 + (vars.demand 0 1 0 - 10) ^ 2 +
      (vars.demand 0 1 1 - 70) ^ 2) := by positivity
  have hce0 := hl.primalNonneg.convExp_nonneg 0 0 0
  have hve0 := hl.primalNonneg.vreExp_nonneg 0 0 0
  have hu0 := hunn 0 0; have hu1 := hunn 1 1
  linarith

/-- Non-degenerate two-node centralized planning witness with strictly positive optimal
transmission expansion, flow, conventional generation, VRE generation, and strict expansion gain
over zero transmission expansion `u = 0`. -/
theorem exists_central_optimal_and_expansion_gain_fin2 :
    ∃ (params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2)
      (uStar : TransmPlan (Fin 2))
      (varsStar : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2),
      HasPosProbs params ∧ HasPositiveHours params ∧ HasPosDemandSlope params ∧
      HasNonnegMarketCosts params ∧ HasNonnegInitCaps params ∧ HasSymmetricLines params ∧
      HasUnitIntervalVREAvail params ∧ HasNonnegRampRates params ∧ HasNonnegBudgets params ∧
      IsProbDist params.prob ∧
      0 < uStar.lineExp 0 1 ∧ 0 < varsStar.flow 0 0 0 1 ∧
      0 < varsStar.convGen 0 0 0 0 0 ∧ 0 < varsStar.vreGen 0 0 0 0 0 ∧
      IsCentralOptimal params uStar varsStar ∧
      ∀ vars₀, IsLowerFeasible params 0 vars₀ →
        centralWelfare params 0 vars₀ < centralWelfare params uStar varsStar := by
  have hwStar : centralWelfare fin2Params fin2UStar fin2VarsStar = 6310 := by
    simp only [centralWelfare_def, demandSurplus_def, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, fin2Params, fin2UStar, fin2VarsStar]
    norm_num
  have hfeasStar : IsCentralFeasible fin2Params fin2UStar fin2VarsStar := by
    refine ⟨⟨fun n m ↦ ?_, ?_, fun n m ↦ ?_⟩,
      ⟨fun i ↦ ?_, fun s t n ↦ ?_, fun s t n i r ↦ ?_, fun s t n i e ↦ ?_,
        fun s t _ n i e ↦ ?_, fun s t _ n i e ↦ ?_, fun s t n m ↦ ?_, fun s t n m hmn ↦ ?_,
        ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun s t n ↦ ?_, fun s t n i e ↦ ?_,
          fun s t n i r ↦ ?_⟩⟩⟩
    · fin_cases n <;> fin_cases m <;> simp [fin2UStar]
    · simp only [isTransmBudgetFeas_iff, Fin.sum_univ_two, Fin.isValue, fin2Params, fin2UStar]
      norm_num
    · fin_cases n <;> fin_cases m <;> norm_num [fin2UStar]
    · fin_cases i; simp [fin2Params, fin2VarsStar]
    · fin_cases s; fin_cases t <;> fin_cases n <;> dsimp <;>
        simp [netOutflow_def, fin2VarsStar] <;> norm_num
    · fin_cases s; fin_cases t <;> fin_cases n <;> dsimp <;> simp [fin2Params, fin2VarsStar]
    · fin_cases s; fin_cases t <;> fin_cases n <;> dsimp <;>
        simp [fin2Params, fin2VarsStar] <;> norm_num
    · fin_cases s; fin_cases n <;> dsimp <;> simp [fin2Params, fin2VarsStar]
    · fin_cases s; fin_cases n <;> dsimp <;> simp [fin2Params, fin2VarsStar]
    · fin_cases s; fin_cases t <;> fin_cases n <;> fin_cases m <;> dsimp <;>
        simp [lineTotalCap_def, fin2Params, fin2UStar, fin2VarsStar]
    · fin_cases s; fin_cases t <;> fin_cases n <;> fin_cases m <;> dsimp at hmn ⊢ <;>
        simp [fin2VarsStar] at hmn ⊢
    · fin_cases n <;> norm_num [fin2VarsStar]
    · fin_cases n <;> norm_num [fin2VarsStar]
    · fin_cases n <;> norm_num [fin2VarsStar]
  refine ⟨fin2Params, fin2UStar, fin2VarsStar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num [fin2UStar], by norm_num [fin2VarsStar], by norm_num [fin2VarsStar],
    by norm_num [fin2VarsStar], ⟨hfeasStar, fun u vars hc ↦ ?_⟩, fun vars₀ hl₀ ↦ ?_⟩
  · intro s; norm_num [fin2Params]
  · intro t; norm_num [fin2Params]
  · intro s t n; norm_num [fin2Params]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> norm_num [fin2Params]
  · refine ⟨fun n _ _ ↦ ?_, fun n _ _ ↦ ?_, fun _ _ ↦ le_rfl⟩ <;>
      fin_cases n <;> norm_num [fin2Params]
  · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro _ _ _ _; norm_num [fin2Params]
  · intro _ _ _; norm_num [fin2Params]
  · exact ⟨by norm_num [fin2Params], fun _ ↦ by norm_num [fin2Params]⟩
  · exact ⟨fun _ ↦ by norm_num [fin2Params], by simp [fin2Params]⟩
  · have := fin2_welfare_ub u vars hc.upper.lineSymm hc.upper.lineExp_nonneg hc.lower
    have hsq : 0 ≤ (1 / 2 : ℝ) * (vars.demand 0 0 1 - 70) ^ 2 := by positivity
    have hc1 := hc.lower.primalNonneg.convExp_nonneg 1 0 0
    have hv1 := hc.lower.primalNonneg.vreExp_nonneg 1 0 0
    linarith
  · have hw0 := fin2_welfare_ub 0 vars₀ (fun _ _ ↦ rfl) (fun _ _ ↦ le_rfl) hl₀
    have hfl0 : vars₀.flow 0 0 0 1 = 0 := by
      have h1 := (hl₀.flowBound 0 0 0 1).1; have h2 := (hl₀.flowBound 0 0 0 1).2
      simp only [lineTotalCap_def, zero_lineExp, add_zero, fin2Params] at h1 h2
      linarith
    have hb01 := hl₀.powerBalance 0 0 1
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, netOutflow_def, Finset.sum_filter,
      Fin.lt_def, Fin.val_zero, Fin.val_one] at hb01
    norm_num at hb01
    rw [hfl0] at hb01
    have hcg := hl₀.convCapBound 0 0 1 0 0; have hvg := hl₀.vreCapBound 0 0 1 0 0
    simp only [fin2Params, Fin.isValue] at hcg hvg; norm_num at hcg hvg
    have hq_le : vars₀.demand 0 0 1 ≤ 20 + vars₀.convExp 1 0 0 + vars₀.vreExp 1 0 0 := by linarith
    have hc1 := hl₀.primalNonneg.convExp_nonneg 1 0 0
    have hv1 := hl₀.primalNonneg.vreExp_nonneg 1 0 0
    by_cases hsum : vars₀.convExp 1 0 0 + vars₀.vreExp 1 0 0 ≤ 40
    · have hq60 : vars₀.demand 0 0 1 ≤ 60 := by linarith
      have hsq50 : 50 ≤ (1 / 2 : ℝ) * (vars₀.demand 0 0 1 - 70) ^ 2 := by nlinarith
      linarith
    · have hsq0 : 0 ≤ (1 / 2 : ℝ) * (vars₀.demand 0 0 1 - 70) ^ 2 := by positivity
      linarith

end PolicyAndWitness

end Papers.arxiv_2302_10562
