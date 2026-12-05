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

public import Papers.arxiv_2302_10562.CentralPlanning

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Level Market Optimality and KKT Sufficiency

Formalization of lower-level market optimality (`IsLowerOptimal`) and the repaired first-order KKT
system (`IsDualNonneg`, `IsLowerCompSlack`, `IsLowerStat`, `IsLowerKKT`), together with direct KKT
sufficiency (`IsLowerKKT.isLowerOptimal`) and telescoping/concavity identities for the stochastic
multi-period electricity market operations subproblem (`Sections 2.2` and `3`) of Belyak, Gabriel,
Khabarov, and Oliveira (`arXiv:2302.10562v5`).

## Main declarations

- Lower-level optimality and decomposed KKT predicates: `IsLowerOptimal`, `IsDualNonneg`,
  `IsLowerCompSlack`, `IsLowerStat`, `IsLowerKKT`, together with `_def`/`_iff` characterizations
  and field projections.
- Concavity, ramping telescoping, and KKT sufficiency: `demandSurplus_sub_le_invDemandPrice`,
  `sum_ramp_telescoping`, `IsLowerKKT.isLowerOptimal`.

## Source correspondence

- `main.tex`: Section 2.2 (`\eqref{llm: objective}`) and Section 3
  (`\label{sec: mppdc}`, lower-level primal-dual KKT conditions).

## Formalization notes

In Section 3 (`\label{sec: mppdc}` of `arXiv:2302.10562v5`), the displayed KKT system omits the
nonnegativity multiplier `lamDemand` and complementarity condition for $q_{s,t,n} \ge 0$, omits
the future-period `(t + 1)` ramping adjoint terms $-\beta^{up,e}_{s,t+1} + \beta^{down,e}_{s,t+1}$
in conventional generation stationarity, applies the $m \le n$ guard to the entire flow
stationarity equation instead of separating $n < m$ from $m \le n$, sums over $i \in I$ in the
$\overline{g}^{r+}_{n,i}$ budget term, and writes maximization-sign objective gradients alongside
`-\lambda` multipliers. `IsLowerStat`, `IsLowerCompSlack`, and `IsLowerKKT` record the amended KKT
conditions for minimizing `-lowerWelfare`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10562

/-! ### 1. Lower-Level Optimality and KKT Predicates -/

section Predicates

variable {N S E R I : Type*} {nT : ℕ}

/-- Lower-level optimality: `vars` is lower-level feasible under `u` and maximizes
`lowerWelfare` among all lower-level feasible dispatches under `u`. -/
def IsLowerOptimal [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N)
    (vars : MarketVars N S E R I nT) : Prop :=
  IsLowerFeasible params u vars ∧ ∀ vars', IsLowerFeasible params u vars' →
    lowerWelfare params vars' ≤ lowerWelfare params vars

theorem isLowerOptimal_def [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R]
    [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsLowerOptimal p u v =
      (IsLowerFeasible p u v ∧
        ∀ v', IsLowerFeasible p u v' → lowerWelfare p v' ≤ lowerWelfare p v) := rfl

@[grind =] theorem isLowerOptimal_iff [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsLowerOptimal p u v ↔
      IsLowerFeasible p u v ∧
        ∀ v', IsLowerFeasible p u v' → lowerWelfare p v' ≤ lowerWelfare p v := Iff.rfl

theorem IsLowerOptimal.feasible [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R]
    [Fintype I] {p : MarketParams N S E R I nT} {u : TransmPlan N} {v : MarketVars N S E R I nT}
    (h : IsLowerOptimal p u v) : IsLowerFeasible p u v := h.1

theorem IsLowerOptimal.le_of_feasible [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} (h : IsLowerOptimal p u v) {v' : MarketVars N S E R I nT}
    (hv' : IsLowerFeasible p u v') : lowerWelfare p v' ≤ lowerWelfare p v := h.2 v' hv'

/-- Dual nonnegativity conditions for all lower-level inequality multipliers in `MarketDuals`. -/
def IsDualNonneg (d : MarketDuals N S E R I nT) : Prop :=
  (∀ i, 0 ≤ d.betaGenBudget i) ∧ (∀ s t n i r, 0 ≤ d.betaVRECap s t n i r) ∧
    (∀ s t n i e, 0 ≤ d.betaConvCap s t n i e) ∧ (∀ s t n i e, 0 ≤ d.betaRampUp s t n i e) ∧
    (∀ s t n i e, 0 ≤ d.betaRampDown s t n i e) ∧ (∀ s t n m, 0 ≤ d.betaFlowUpper s t n m) ∧
    (∀ s t n m, 0 ≤ d.betaFlowLower s t n m) ∧ (∀ n i e, 0 ≤ d.lamConvExp n i e) ∧
    (∀ n i r, 0 ≤ d.lamVREExp n i r) ∧ (∀ s t n, 0 ≤ d.lamDemand s t n) ∧
    (∀ s t n i e, 0 ≤ d.lamConvGen s t n i e) ∧ (∀ s t n i r, 0 ≤ d.lamVREGen s t n i r)

theorem isDualNonneg_def (d : MarketDuals N S E R I nT) : IsDualNonneg d =
    ((∀ i, 0 ≤ d.betaGenBudget i) ∧ (∀ s t n i r, 0 ≤ d.betaVRECap s t n i r) ∧
      (∀ s t n i e, 0 ≤ d.betaConvCap s t n i e) ∧ (∀ s t n i e, 0 ≤ d.betaRampUp s t n i e) ∧
      (∀ s t n i e, 0 ≤ d.betaRampDown s t n i e) ∧ (∀ s t n m, 0 ≤ d.betaFlowUpper s t n m) ∧
      (∀ s t n m, 0 ≤ d.betaFlowLower s t n m) ∧ (∀ n i e, 0 ≤ d.lamConvExp n i e) ∧
      (∀ n i r, 0 ≤ d.lamVREExp n i r) ∧ (∀ s t n, 0 ≤ d.lamDemand s t n) ∧
      (∀ s t n i e, 0 ≤ d.lamConvGen s t n i e) ∧
      (∀ s t n i r, 0 ≤ d.lamVREGen s t n i r)) := rfl

@[simp, grind =] theorem isDualNonneg_iff (d : MarketDuals N S E R I nT) : IsDualNonneg d ↔
    (∀ i, 0 ≤ d.betaGenBudget i) ∧ (∀ s t n i r, 0 ≤ d.betaVRECap s t n i r) ∧
      (∀ s t n i e, 0 ≤ d.betaConvCap s t n i e) ∧ (∀ s t n i e, 0 ≤ d.betaRampUp s t n i e) ∧
      (∀ s t n i e, 0 ≤ d.betaRampDown s t n i e) ∧ (∀ s t n m, 0 ≤ d.betaFlowUpper s t n m) ∧
      (∀ s t n m, 0 ≤ d.betaFlowLower s t n m) ∧ (∀ n i e, 0 ≤ d.lamConvExp n i e) ∧
      (∀ n i r, 0 ≤ d.lamVREExp n i r) ∧ (∀ s t n, 0 ≤ d.lamDemand s t n) ∧
      (∀ s t n i e, 0 ≤ d.lamConvGen s t n i e) ∧
      (∀ s t n i r, 0 ≤ d.lamVREGen s t n i r) := Iff.rfl

section DualNonnegProj
variable {d : MarketDuals N S E R I nT}
theorem IsDualNonneg.betaGenBudget_nonneg (h : IsDualNonneg d) (i : I) :
    0 ≤ d.betaGenBudget i := h.1 i
theorem IsDualNonneg.betaVRECap_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n : N)
    (i : I) (r : R) : 0 ≤ d.betaVRECap s t n i r := h.2.1 s t n i r
theorem IsDualNonneg.betaConvCap_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n : N)
    (i : I) (e : E) : 0 ≤ d.betaConvCap s t n i e := h.2.2.1 s t n i e
theorem IsDualNonneg.betaRampUp_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n : N)
    (i : I) (e : E) : 0 ≤ d.betaRampUp s t n i e := h.2.2.2.1 s t n i e
theorem IsDualNonneg.betaRampDown_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n : N)
    (i : I) (e : E) : 0 ≤ d.betaRampDown s t n i e := h.2.2.2.2.1 s t n i e
theorem IsDualNonneg.betaFlowUpper_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n m : N) :
    0 ≤ d.betaFlowUpper s t n m := h.2.2.2.2.2.1 s t n m
theorem IsDualNonneg.betaFlowLower_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n m : N) :
    0 ≤ d.betaFlowLower s t n m := h.2.2.2.2.2.2.1 s t n m
theorem IsDualNonneg.lamConvExp_nonneg (h : IsDualNonneg d) (n : N) (i : I) (e : E) :
    0 ≤ d.lamConvExp n i e := h.2.2.2.2.2.2.2.1 n i e
theorem IsDualNonneg.lamVREExp_nonneg (h : IsDualNonneg d) (n : N) (i : I) (r : R) :
    0 ≤ d.lamVREExp n i r := h.2.2.2.2.2.2.2.2.1 n i r
theorem IsDualNonneg.lamDemand_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n : N) :
    0 ≤ d.lamDemand s t n := h.2.2.2.2.2.2.2.2.2.1 s t n
theorem IsDualNonneg.lamConvGen_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n : N)
    (i : I) (e : E) : 0 ≤ d.lamConvGen s t n i e := h.2.2.2.2.2.2.2.2.2.2.1 s t n i e
theorem IsDualNonneg.lamVREGen_nonneg (h : IsDualNonneg d) (s : S) (t : Fin nT) (n : N)
    (i : I) (r : R) : 0 ≤ d.lamVREGen s t n i r := h.2.2.2.2.2.2.2.2.2.2.2 s t n i r
end DualNonnegProj

/-- Complementary slackness equations for all lower-level inequality constraints. -/
def IsLowerCompSlack [Fintype N] [Fintype E] [Fintype R]
    (params : MarketParams N S E R I nT) (u : TransmPlan N)
    (vars : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : Prop :=
  (∀ i, d.betaGenBudget i * ((∑ n : N, ∑ r : R, params.vreInvCost n i r * vars.vreExp n i r) +
      (∑ n : N, ∑ e : E, params.convInvCost n i e * vars.convExp n i e) -
      params.genBudget i) = 0) ∧
    (∀ s t n i r, d.betaVRECap s t n i r * (vars.vreGen s t n i r -
      params.hours t * params.vreAvail s t n r * (params.vreInitCap n i r + vars.vreExp n i r)) =
      0) ∧
    (∀ s t n i e, d.betaConvCap s t n i e * (vars.convGen s t n i e -
      params.hours t * (params.convInitCap n i e + vars.convExp n i e)) = 0) ∧
    (∀ s (t : Fin nT) (ht : 0 < t.val) n i e, d.betaRampUp s t n i e *
      (vars.convGen s t n i e -
        vars.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
        params.hours t * params.rampUpRate n i e *
          (params.convInitCap n i e + vars.convExp n i e)) = 0) ∧
    (∀ s (t : Fin nT) (ht : 0 < t.val) n i e, d.betaRampDown s t n i e *
      (vars.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
        vars.convGen s t n i e -
        params.hours t * params.rampDownRate n i e *
          (params.convInitCap n i e + vars.convExp n i e)) = 0) ∧
    (∀ s t n m, d.betaFlowUpper s t n m *
      (vars.flow s t n m - params.hours t * lineTotalCap params u n m) = 0) ∧
    (∀ s t n m, d.betaFlowLower s t n m *
      (-vars.flow s t n m - params.hours t * lineTotalCap params u n m) = 0) ∧
    (∀ n i e, d.lamConvExp n i e * vars.convExp n i e = 0) ∧
    (∀ n i r, d.lamVREExp n i r * vars.vreExp n i r = 0) ∧
    (∀ s t n, d.lamDemand s t n * vars.demand s t n = 0) ∧
    (∀ s t n i e, d.lamConvGen s t n i e * vars.convGen s t n i e = 0) ∧
    (∀ s t n i r, d.lamVREGen s t n i r * vars.vreGen s t n i r = 0)

theorem isLowerCompSlack_def [Fintype N] [Fintype E] [Fintype R]
    (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsLowerCompSlack p u v d =
      ((∀ i, d.betaGenBudget i * ((∑ n : N, ∑ r : R, p.vreInvCost n i r * v.vreExp n i r) +
          (∑ n : N, ∑ e : E, p.convInvCost n i e * v.convExp n i e) - p.genBudget i) = 0) ∧
        (∀ s t n i r, d.betaVRECap s t n i r * (v.vreGen s t n i r -
          p.hours t * p.vreAvail s t n r * (p.vreInitCap n i r + v.vreExp n i r)) = 0) ∧
        (∀ s t n i e, d.betaConvCap s t n i e * (v.convGen s t n i e -
          p.hours t * (p.convInitCap n i e + v.convExp n i e)) = 0) ∧
        (∀ s (t : Fin nT) (ht : 0 < t.val) n i e, d.betaRampUp s t n i e *
          (v.convGen s t n i e -
            v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
            p.hours t * p.rampUpRate n i e * (p.convInitCap n i e + v.convExp n i e)) = 0) ∧
        (∀ s (t : Fin nT) (ht : 0 < t.val) n i e, d.betaRampDown s t n i e *
          (v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
            v.convGen s t n i e -
            p.hours t * p.rampDownRate n i e * (p.convInitCap n i e + v.convExp n i e)) = 0) ∧
        (∀ s t n m, d.betaFlowUpper s t n m *
          (v.flow s t n m - p.hours t * lineTotalCap p u n m) = 0) ∧
        (∀ s t n m, d.betaFlowLower s t n m *
          (-v.flow s t n m - p.hours t * lineTotalCap p u n m) = 0) ∧
        (∀ n i e, d.lamConvExp n i e * v.convExp n i e = 0) ∧
        (∀ n i r, d.lamVREExp n i r * v.vreExp n i r = 0) ∧
        (∀ s t n, d.lamDemand s t n * v.demand s t n = 0) ∧
        (∀ s t n i e, d.lamConvGen s t n i e * v.convGen s t n i e = 0) ∧
        (∀ s t n i r, d.lamVREGen s t n i r * v.vreGen s t n i r = 0)) := rfl

@[simp, grind =] theorem isLowerCompSlack_iff [Fintype N] [Fintype E] [Fintype R]
    (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsLowerCompSlack p u v d ↔
      (∀ i, d.betaGenBudget i * ((∑ n : N, ∑ r : R, p.vreInvCost n i r * v.vreExp n i r) +
          (∑ n : N, ∑ e : E, p.convInvCost n i e * v.convExp n i e) - p.genBudget i) = 0) ∧
        (∀ s t n i r, d.betaVRECap s t n i r * (v.vreGen s t n i r -
          p.hours t * p.vreAvail s t n r * (p.vreInitCap n i r + v.vreExp n i r)) = 0) ∧
        (∀ s t n i e, d.betaConvCap s t n i e * (v.convGen s t n i e -
          p.hours t * (p.convInitCap n i e + v.convExp n i e)) = 0) ∧
        (∀ s (t : Fin nT) (ht : 0 < t.val) n i e, d.betaRampUp s t n i e *
          (v.convGen s t n i e -
            v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
            p.hours t * p.rampUpRate n i e * (p.convInitCap n i e + v.convExp n i e)) = 0) ∧
        (∀ s (t : Fin nT) (ht : 0 < t.val) n i e, d.betaRampDown s t n i e *
          (v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
            v.convGen s t n i e -
            p.hours t * p.rampDownRate n i e * (p.convInitCap n i e + v.convExp n i e)) = 0) ∧
        (∀ s t n m, d.betaFlowUpper s t n m *
          (v.flow s t n m - p.hours t * lineTotalCap p u n m) = 0) ∧
        (∀ s t n m, d.betaFlowLower s t n m *
          (-v.flow s t n m - p.hours t * lineTotalCap p u n m) = 0) ∧
        (∀ n i e, d.lamConvExp n i e * v.convExp n i e = 0) ∧
        (∀ n i r, d.lamVREExp n i r * v.vreExp n i r = 0) ∧
        (∀ s t n, d.lamDemand s t n * v.demand s t n = 0) ∧
        (∀ s t n i e, d.lamConvGen s t n i e * v.convGen s t n i e = 0) ∧
        (∀ s t n i r, d.lamVREGen s t n i r * v.vreGen s t n i r = 0) := Iff.rfl

section LowerCompSlackProj
variable [Fintype N] [Fintype E] [Fintype R] {p : MarketParams N S E R I nT}
  {u : TransmPlan N} {v : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
theorem IsLowerCompSlack.comp_genBudget (h : IsLowerCompSlack p u v d) (i : I) :
    d.betaGenBudget i * ((∑ n : N, ∑ r : R, p.vreInvCost n i r * v.vreExp n i r) +
      (∑ n : N, ∑ e : E, p.convInvCost n i e * v.convExp n i e) - p.genBudget i) = 0 := h.1 i
theorem IsLowerCompSlack.comp_vreCap (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (n : N) (i : I) (r : R) : d.betaVRECap s t n i r * (v.vreGen s t n i r -
      p.hours t * p.vreAvail s t n r * (p.vreInitCap n i r + v.vreExp n i r)) = 0 :=
  h.2.1 s t n i r
theorem IsLowerCompSlack.comp_convCap (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (n : N) (i : I) (e : E) : d.betaConvCap s t n i e * (v.convGen s t n i e -
      p.hours t * (p.convInitCap n i e + v.convExp n i e)) = 0 := h.2.2.1 s t n i e
theorem IsLowerCompSlack.comp_rampUp (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (ht : 0 < t.val) (n : N) (i : I) (e : E) : d.betaRampUp s t n i e * (v.convGen s t n i e -
      v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
      p.hours t * p.rampUpRate n i e * (p.convInitCap n i e + v.convExp n i e)) = 0 :=
  h.2.2.2.1 s t ht n i e
theorem IsLowerCompSlack.comp_rampDown (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (ht : 0 < t.val) (n : N) (i : I) (e : E) : d.betaRampDown s t n i e *
      (v.convGen s ⟨t.val - 1, (Nat.sub_lt ht zero_lt_one).trans t.isLt⟩ n i e -
        v.convGen s t n i e -
        p.hours t * p.rampDownRate n i e * (p.convInitCap n i e + v.convExp n i e)) = 0 :=
  h.2.2.2.2.1 s t ht n i e
theorem IsLowerCompSlack.comp_flowUpper (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (n m : N) : d.betaFlowUpper s t n m *
      (v.flow s t n m - p.hours t * lineTotalCap p u n m) = 0 := h.2.2.2.2.2.1 s t n m
theorem IsLowerCompSlack.comp_flowLower (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (n m : N) : d.betaFlowLower s t n m *
      (-v.flow s t n m - p.hours t * lineTotalCap p u n m) = 0 := h.2.2.2.2.2.2.1 s t n m
theorem IsLowerCompSlack.comp_convExp (h : IsLowerCompSlack p u v d) (n : N) (i : I) (e : E) :
    d.lamConvExp n i e * v.convExp n i e = 0 := h.2.2.2.2.2.2.2.1 n i e
theorem IsLowerCompSlack.comp_vreExp (h : IsLowerCompSlack p u v d) (n : N) (i : I) (r : R) :
    d.lamVREExp n i r * v.vreExp n i r = 0 := h.2.2.2.2.2.2.2.2.1 n i r
theorem IsLowerCompSlack.comp_demand (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (n : N) : d.lamDemand s t n * v.demand s t n = 0 := h.2.2.2.2.2.2.2.2.2.1 s t n
theorem IsLowerCompSlack.comp_convGen (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (n : N) (i : I) (e : E) : d.lamConvGen s t n i e * v.convGen s t n i e = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.1 s t n i e
theorem IsLowerCompSlack.comp_vreGen (h : IsLowerCompSlack p u v d) (s : S) (t : Fin nT)
    (n : N) (i : I) (r : R) : d.lamVREGen s t n i r * v.vreGen s t n i r = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2 s t n i r
end LowerCompSlackProj

/-- Repaired first-order stationarity equations for minimizing `-lowerWelfare` over
`MarketVars`. -/
def IsLowerStat [LinearOrder N] [Fintype S]
    (params : MarketParams N S E R I nT) (vars : MarketVars N S E R I nT)
    (d : MarketDuals N S E R I nT) : Prop :=
  (∀ s t n i e, params.prob s * (params.convOpCost n i e + params.carbonTax e) - d.theta s t n +
      d.betaConvCap s t n i e +
      (if 0 < t.val then d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) +
      (if ht1 : t.val + 1 < nT then
        -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
      else 0) - d.lamConvGen s t n i e = 0) ∧
    (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
    (∀ s t n, -(params.prob s * invDemandPrice params s t n (vars.demand s t n)) +
      d.theta s t n - d.lamDemand s t n = 0) ∧
    (∀ n i e, params.convMaintCost n i e + params.convInvCost n i e +
      d.betaGenBudget i * params.convInvCost n i e -
      (∑ s : S, ∑ t : Fin nT, params.hours t * d.betaConvCap s t n i e) -
      (∑ s : S, ∑ t : Fin nT,
        if 0 < t.val then params.hours t * params.rampUpRate n i e * d.betaRampUp s t n i e
        else 0) -
      (∑ s : S, ∑ t : Fin nT,
        if 0 < t.val then params.hours t * params.rampDownRate n i e * d.betaRampDown s t n i e
        else 0) - d.lamConvExp n i e = 0) ∧
    (∀ n i r, params.vreMaintCost n i r + params.vreInvCost n i r +
      d.betaGenBudget i * params.vreInvCost n i r -
      (∑ s : S, ∑ t : Fin nT,
        params.hours t * params.vreAvail s t n r * d.betaVRECap s t n i r) -
      d.lamVREExp n i r = 0) ∧
    (∀ s t n m, n < m →
      d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m - d.betaFlowLower s t n m = 0) ∧
    (∀ s t n m, m ≤ n →
      d.betaFlowUpper s t n m - d.betaFlowLower s t n m + d.lamFlowZero s t n m = 0)

theorem isLowerStat_def [LinearOrder N] [Fintype S]
    (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT)
    (d : MarketDuals N S E R I nT) : IsLowerStat p v d =
      ((∀ s t n i e, p.prob s * (p.convOpCost n i e + p.carbonTax e) - d.theta s t n +
          d.betaConvCap s t n i e +
          (if 0 < t.val then d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) +
          (if ht1 : t.val + 1 < nT then
            -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
          else 0) - d.lamConvGen s t n i e = 0) ∧
        (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
        (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) +
          d.theta s t n - d.lamDemand s t n = 0) ∧
        (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e +
          d.betaGenBudget i * p.convInvCost n i e -
          (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
          (∑ s : S, ∑ t : Fin nT,
            if 0 < t.val then p.hours t * p.rampUpRate n i e * d.betaRampUp s t n i e else 0) -
          (∑ s : S, ∑ t : Fin nT,
            if 0 < t.val then p.hours t * p.rampDownRate n i e * d.betaRampDown s t n i e
            else 0) - d.lamConvExp n i e = 0) ∧
        (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r +
          d.betaGenBudget i * p.vreInvCost n i r -
          (∑ s : S, ∑ t : Fin nT,
            p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
          d.lamVREExp n i r = 0) ∧
        (∀ s t n m, n < m →
          d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m - d.betaFlowLower s t n m = 0) ∧
        (∀ s t n m, m ≤ n →
          d.betaFlowUpper s t n m - d.betaFlowLower s t n m + d.lamFlowZero s t n m = 0)) := rfl

@[simp, grind =] theorem isLowerStat_iff [LinearOrder N] [Fintype S]
    (p : MarketParams N S E R I nT) (v : MarketVars N S E R I nT)
    (d : MarketDuals N S E R I nT) : IsLowerStat p v d ↔
      (∀ s t n i e, p.prob s * (p.convOpCost n i e + p.carbonTax e) - d.theta s t n +
          d.betaConvCap s t n i e +
          (if 0 < t.val then d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) +
          (if ht1 : t.val + 1 < nT then
            -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
          else 0) - d.lamConvGen s t n i e = 0) ∧
        (∀ s t n i r, -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0) ∧
        (∀ s t n, -(p.prob s * invDemandPrice p s t n (v.demand s t n)) +
          d.theta s t n - d.lamDemand s t n = 0) ∧
        (∀ n i e, p.convMaintCost n i e + p.convInvCost n i e +
          d.betaGenBudget i * p.convInvCost n i e -
          (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
          (∑ s : S, ∑ t : Fin nT,
            if 0 < t.val then p.hours t * p.rampUpRate n i e * d.betaRampUp s t n i e else 0) -
          (∑ s : S, ∑ t : Fin nT,
            if 0 < t.val then p.hours t * p.rampDownRate n i e * d.betaRampDown s t n i e
            else 0) - d.lamConvExp n i e = 0) ∧
        (∀ n i r, p.vreMaintCost n i r + p.vreInvCost n i r +
          d.betaGenBudget i * p.vreInvCost n i r -
          (∑ s : S, ∑ t : Fin nT,
            p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
          d.lamVREExp n i r = 0) ∧
        (∀ s t n m, n < m →
          d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m - d.betaFlowLower s t n m = 0) ∧
        (∀ s t n m, m ≤ n →
          d.betaFlowUpper s t n m - d.betaFlowLower s t n m + d.lamFlowZero s t n m = 0) :=
  Iff.rfl

section LowerStatProj
variable [LinearOrder N] [Fintype S] {p : MarketParams N S E R I nT}
  {v : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
theorem IsLowerStat.stat_convGen (h : IsLowerStat p v d) (s : S) (t : Fin nT) (n : N) (i : I)
    (e : E) : p.prob s * (p.convOpCost n i e + p.carbonTax e) - d.theta s t n +
      d.betaConvCap s t n i e +
      (if 0 < t.val then d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) +
      (if ht1 : t.val + 1 < nT then
        -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
      else 0) - d.lamConvGen s t n i e = 0 := h.1 s t n i e
theorem IsLowerStat.stat_vreGen (h : IsLowerStat p v d) (s : S) (t : Fin nT) (n : N) (i : I)
    (r : R) : -d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r = 0 :=
  h.2.1 s t n i r
theorem IsLowerStat.stat_demand (h : IsLowerStat p v d) (s : S) (t : Fin nT) (n : N) :
    -(p.prob s * invDemandPrice p s t n (v.demand s t n)) +
      d.theta s t n - d.lamDemand s t n = 0 := h.2.2.1 s t n
theorem IsLowerStat.stat_convExp (h : IsLowerStat p v d) (n : N) (i : I) (e : E) :
    p.convMaintCost n i e + p.convInvCost n i e +
      d.betaGenBudget i * p.convInvCost n i e -
      (∑ s : S, ∑ t : Fin nT, p.hours t * d.betaConvCap s t n i e) -
      (∑ s : S, ∑ t : Fin nT,
        if 0 < t.val then p.hours t * p.rampUpRate n i e * d.betaRampUp s t n i e else 0) -
      (∑ s : S, ∑ t : Fin nT,
        if 0 < t.val then p.hours t * p.rampDownRate n i e * d.betaRampDown s t n i e else 0) -
      d.lamConvExp n i e = 0 := h.2.2.2.1 n i e
theorem IsLowerStat.stat_vreExp (h : IsLowerStat p v d) (n : N) (i : I) (r : R) :
    p.vreMaintCost n i r + p.vreInvCost n i r +
      d.betaGenBudget i * p.vreInvCost n i r -
      (∑ s : S, ∑ t : Fin nT, p.hours t * p.vreAvail s t n r * d.betaVRECap s t n i r) -
      d.lamVREExp n i r = 0 := h.2.2.2.2.1 n i r
theorem IsLowerStat.stat_flow_lt (h : IsLowerStat p v d) (s : S) (t : Fin nT) {n m : N}
    (hnm : n < m) :
    d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m - d.betaFlowLower s t n m = 0 :=
  h.2.2.2.2.2.1 s t n m hnm
theorem IsLowerStat.stat_flow_ge (h : IsLowerStat p v d) (s : S) (t : Fin nT) {n m : N}
    (hmn : m ≤ n) :
    d.betaFlowUpper s t n m - d.betaFlowLower s t n m + d.lamFlowZero s t n m = 0 :=
  h.2.2.2.2.2.2 s t n m hmn
end LowerStatProj

/-- Repaired first-order KKT conditions for minimizing `-lowerWelfare` subject to
`IsLowerFeasible params u vars`. -/
def IsLowerKKT [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    (params : MarketParams N S E R I nT) (u : TransmPlan N)
    (vars : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : Prop :=
  IsLowerFeasible params u vars ∧ IsDualNonneg d ∧
    IsLowerCompSlack params u vars d ∧ IsLowerStat params vars d

theorem isLowerKKT_def [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R]
    [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsLowerKKT p u v d =
      (IsLowerFeasible p u v ∧ IsDualNonneg d ∧ IsLowerCompSlack p u v d ∧ IsLowerStat p v d) :=
  rfl

@[grind =] theorem isLowerKKT_iff [Fintype N] [LinearOrder N] [Fintype S] [Fintype E]
    [Fintype R] [Fintype I] (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsLowerKKT p u v d ↔
      IsLowerFeasible p u v ∧ IsDualNonneg d ∧ IsLowerCompSlack p u v d ∧ IsLowerStat p v d :=
  Iff.rfl

section LowerKKTProj
variable [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
  {p : MarketParams N S E R I nT} {u : TransmPlan N} {v : MarketVars N S E R I nT}
  {d : MarketDuals N S E R I nT}
theorem IsLowerKKT.feasible (h : IsLowerKKT p u v d) : IsLowerFeasible p u v := h.1
theorem IsLowerKKT.dualNonneg (h : IsLowerKKT p u v d) : IsDualNonneg d := h.2.1
theorem IsLowerKKT.compSlack (h : IsLowerKKT p u v d) : IsLowerCompSlack p u v d := h.2.2.1
theorem IsLowerKKT.stat (h : IsLowerKKT p u v d) : IsLowerStat p v d := h.2.2.2
end LowerKKTProj

end Predicates

/-! ### 2. Concavity, Ramping Telescoping, and Direct KKT Sufficiency -/

section LowerLevelSufficiency

variable {N S E R I : Type*} {nT : ℕ}

/-- Linear tangent upper bound for gross consumer surplus under `0 < hours t` and
`0 ≤ demandSlope s t n`. -/
theorem demandSurplus_sub_le_invDemandPrice (params : MarketParams N S E R I nT) (s : S)
    (t : Fin nT) (n : N) (ht : 0 < params.hours t) (hslope : 0 ≤ params.demandSlope s t n)
    (q q' : ℝ) :
    demandSurplus params s t n q' - demandSurplus params s t n q ≤
      invDemandPrice params s t n q * (q' - q) := by
  have hdiff :
      invDemandPrice params s t n q * (q' - q) -
        (demandSurplus params s t n q' - demandSurplus params s t n q) =
      (1 / 2 : ℝ) * params.demandSlope s t n / params.hours t * (q' - q) ^ 2 := by
    rw [invDemandPrice_def, demandSurplus_def, demandSurplus_def]
    ring
  have hquad : 0 ≤ (1 / 2 : ℝ) * params.demandSlope s t n / params.hours t * (q' - q) ^ 2 := by
    positivity
  linarith

private def posFinEquiv (k : ℕ) : Fin k ≃ {t : Fin (k + 1) // 0 < t.val} where
  toFun j := ⟨j.succ, Nat.succ_pos j.val⟩
  invFun t := ⟨t.1.val - 1, by have := t.2; have := t.1.isLt; omega⟩
  left_inv j := Fin.ext (by simp)
  right_inv t := Subtype.ext (Fin.ext (by
    change (t.1.val - 1) + 1 = t.1.val; have := t.2; omega))

/-- Discrete integration-by-parts identity relating `(t, t + 1)` adjoint ramping differences to
forward ramping differences `(t, t - 1)` over positive time indices `0 < t.val`. -/
theorem sum_ramp_telescoping {nT : ℕ} (β x : Fin nT → ℝ) :
    (∑ t : Fin nT,
      ((if 0 < t.val then β t else 0) -
        if ht1 : t.val + 1 < nT then β ⟨t.val + 1, ht1⟩ else 0) * x t) =
    ∑ t : {t : Fin nT // 0 < t.val},
      β t.1 * (x t.1 - x ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩) := by
  cases nT with
  | zero => simp
  | succ k =>
    have h1 : (∑ t : Fin (k + 1), (if 0 < t.val then β t else 0) * x t) =
        ∑ j : Fin k, β j.succ * x j.succ := by
      rw [Fin.sum_univ_succ]; simp
    have h2 : (∑ t : Fin (k + 1),
        (if ht1 : t.val + 1 < k + 1 then β ⟨t.val + 1, ht1⟩ else 0) * x t) =
        ∑ j : Fin k, β j.succ * x j.castSucc := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (if ht1 : (Fin.last k).val + 1 < k + 1 then
          β ⟨(Fin.last k).val + 1, ht1⟩ else 0) * x (Fin.last k) = 0 := by simp
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_castSucc, Nat.succ_lt_succ j.isLt, ↓reduceDIte]
      rfl
    have hR : (∑ t : {t : Fin (k + 1) // 0 < t.val},
        β t.1 * (x t.1 - x ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩)) =
        ∑ j : Fin k, β j.succ * (x j.succ - x j.castSucc) := by
      refine (Fintype.sum_equiv (posFinEquiv k) _ _ fun j ↦ ?_).symm
      exact congrArg (fun z ↦ β j.succ * (x j.succ - x z)) (Fin.ext (by simp [posFinEquiv]))
    rw [hR]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h2]

private lemma sum_posFin_eq_ite (f : {t : Fin nT // 0 < t.val} → ℝ) :
    (∑ t : {t : Fin nT // 0 < t.val}, f t) =
      ∑ t : Fin nT, if ht : 0 < t.val then f ⟨t, ht⟩ else 0 := by
  cases nT with
  | zero => simp
  | succ k =>
    rw [← Fintype.sum_equiv (posFinEquiv k) (fun j ↦ f ⟨j.succ, Nat.succ_pos j.val⟩) _
      (fun _ ↦ rfl), Fin.sum_univ_succ]
    simp

private lemma sum_nts_eq_stn [Fintype N] [Fintype S] (f : N → Fin nT → S → ℝ) :
    (∑ n : N, ∑ t : Fin nT, ∑ s : S, f n t s) = ∑ s : S, ∑ t : Fin nT, ∑ n : N, f n t s := by
  calc ∑ n : N, ∑ t : Fin nT, ∑ s : S, f n t s
      = ∑ t : Fin nT, ∑ n : N, ∑ s : S, f n t s := Finset.sum_comm
    _ = ∑ t : Fin nT, ∑ s : S, ∑ n : N, f n t s := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s : S, ∑ t : Fin nT, ∑ n : N, f n t s := Finset.sum_comm

private lemma mul_sub_nonpos_of_le_zero {β f f' : ℝ} (hβ : 0 ≤ β) (hcomp : β * f = 0)
    (hf' : f' ≤ 0) : β * (f' - f) ≤ 0 := by
  linarith [mul_nonpos_of_nonneg_of_nonpos hβ hf', show β * (f' - f) = β * f' - β * f by ring]

private lemma mul_sub_nonneg_of_comp {lam x x' : ℝ} (hlam : 0 ≤ lam) (hx' : 0 ≤ x')
    (hcomp : lam * x = 0) : 0 ≤ lam * (x' - x) := by
  linarith [mul_nonneg hlam hx', show lam * (x' - x) = lam * x' - lam * x by ring]

private lemma sum_nias_eq_snia {N I α S : Type*} [Fintype N] [Fintype I] [Fintype α] [Fintype S]
    (g : N → I → α → S → ℝ) :
    (∑ n : N, ∑ i : I, ∑ a : α, ∑ s : S, g n i a s) =
      ∑ s : S, ∑ n : N, ∑ i : I, ∑ a : α, g n i a s := by
  calc ∑ n : N, ∑ i : I, ∑ a : α, ∑ s : S, g n i a s
      = ∑ n : N, ∑ i : I, ∑ s : S, ∑ a : α, g n i a s :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n : N, ∑ s : S, ∑ i : I, ∑ a : α, g n i a s :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s : S, ∑ n : N, ∑ i : I, ∑ a : α, g n i a s := Finset.sum_comm

private lemma sum_nies_t_eq {N S α I : Type*} [Fintype N] [Fintype S] [Fintype α] [Fintype I]
    (g : S → Fin nT → N → I → α → ℝ) :
    (∑ n : N, ∑ i : I, ∑ a : α, ∑ s : S, ∑ t : Fin nT, g s t n i a) =
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ a : α, g s t n i a := by
  rw [sum_nias_eq_snia]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  calc ∑ n : N, ∑ i : I, ∑ a : α, ∑ t : Fin nT, g _ t n i a
      = ∑ n : N, ∑ i : I, ∑ t : Fin nT, ∑ a : α, g _ t n i a :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ n : N, ∑ t : Fin nT, ∑ i : I, ∑ a : α, g _ t n i a :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ a : α, g _ t n i a := Finset.sum_comm

private lemma lowerWelfare_diff_le_linear
    [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasNonnegDemandSlope params)
    (vars vars' : MarketVars N S E R I nT) :
    lowerWelfare params vars' - lowerWelfare params vars ≤
      (∑ s : S, ∑ t : Fin nT, ∑ n : N,
        params.prob s * invDemandPrice params s t n (vars.demand s t n) *
          (vars'.demand s t n - vars.demand s t n)) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        params.prob s * (params.convOpCost n i e + params.carbonTax e) *
          (vars'.convGen s t n i e - vars.convGen s t n i e)) -
      (∑ n : N, ∑ i : I, ∑ r : R,
        (params.vreMaintCost n i r + params.vreInvCost n i r) *
          (vars'.vreExp n i r - vars.vreExp n i r)) -
      (∑ n : N, ∑ i : I, ∑ e : E,
        (params.convMaintCost n i e + params.convInvCost n i e) *
          (vars'.convExp n i e - vars.convExp n i e)) := by
  have hsurp :
      (∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * demandSurplus params s t n (vars'.demand s t n)) -
        (∑ n : N, ∑ t : Fin nT, ∑ s : S,
          params.prob s * demandSurplus params s t n (vars.demand s t n)) ≤
      ∑ s : S, ∑ t : Fin nT, ∑ n : N,
        params.prob s * invDemandPrice params s t n (vars.demand s t n) *
          (vars'.demand s t n - vars.demand s t n) := by
    rw [← sum_nts_eq_stn (fun n t s ↦ params.prob s *
        invDemandPrice params s t n (vars.demand s t n) *
          (vars'.demand s t n - vars.demand s t n)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (demandSurplus_sub_le_invDemandPrice params s t n
      (hhours.pos t) (hslope.nonneg s t n) (vars.demand s t n) (vars'.demand s t n)) (hprob s)
  have hcg : convGenOpCost params vars' - convGenOpCost params vars =
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        params.prob s * (params.convOpCost n i e + params.carbonTax e) *
          (vars'.convGen s t n i e - vars.convGen s t n i e) := by
    rw [convGenOpCost_def, convGenOpCost_def,
      ← sum_nts_eq_stn (fun n t s ↦ ∑ i : I, ∑ e : E, params.prob s *
        (params.convOpCost n i e + params.carbonTax e) *
          (vars'.convGen s t n i e - vars.convGen s t n i e)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hsplit (v : MarketVars N S E R I nT) : genCapCost params v =
      (∑ n : N, ∑ i : I, ∑ r : R, (params.vreMaintCost n i r *
        (params.vreInitCap n i r + v.vreExp n i r) + params.vreInvCost n i r * v.vreExp n i r)) +
      ∑ n : N, ∑ i : I, ∑ e : E, (params.convMaintCost n i e *
        (params.convInitCap n i e + v.convExp n i e) +
        params.convInvCost n i e * v.convExp n i e) := by
    rw [genCapCost_def]
    calc ∑ n : N, ∑ i : I, ((∑ r : R, _) + ∑ e : E, _)
        = ∑ n : N, ((∑ i : I, ∑ r : R, _) + ∑ i : I, ∑ e : E, _) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib
      _ = _ := Finset.sum_add_distrib
  have hr : (∑ n : N, ∑ i : I, ∑ r : R, (params.vreMaintCost n i r *
        (params.vreInitCap n i r + vars'.vreExp n i r) +
        params.vreInvCost n i r * vars'.vreExp n i r)) -
      (∑ n : N, ∑ i : I, ∑ r : R, (params.vreMaintCost n i r *
        (params.vreInitCap n i r + vars.vreExp n i r) +
        params.vreInvCost n i r * vars.vreExp n i r)) =
      ∑ n : N, ∑ i : I, ∑ r : R, (params.vreMaintCost n i r + params.vreInvCost n i r) *
        (vars'.vreExp n i r - vars.vreExp n i r) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have he : (∑ n : N, ∑ i : I, ∑ e : E, (params.convMaintCost n i e *
        (params.convInitCap n i e + vars'.convExp n i e) +
        params.convInvCost n i e * vars'.convExp n i e)) -
      (∑ n : N, ∑ i : I, ∑ e : E, (params.convMaintCost n i e *
        (params.convInitCap n i e + vars.convExp n i e) +
        params.convInvCost n i e * vars.convExp n i e)) =
      ∑ n : N, ∑ i : I, ∑ e : E, (params.convMaintCost n i e + params.convInvCost n i e) *
        (vars'.convExp n i e - vars.convExp n i e) := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [lowerWelfare_def, lowerWelfare_def]
  linarith [hsurp, hcg, hsplit vars', hsplit vars, hr, he]

private lemma lkk_sum_convGen_eq
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype I]
    {params : MarketParams N S E R I nT} {vars : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hst : IsLowerStat params vars d)
    (dc : S → Fin nT → N → I → E → ℝ) :
    (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        params.prob s * (params.convOpCost n i e + params.carbonTax e) * dc s t n i e) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, d.theta s t n * dc s t n i e) +
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        d.betaConvCap s t n i e * dc s t n i e) +
      (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
        d.betaRampUp s t.1 n i e * (dc s t.1 n i e -
          dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) -
      (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
        d.betaRampDown s t.1 n i e * (dc s t.1 n i e -
          dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        d.lamConvGen s t n i e * dc s t n i e) = 0 := by
  have hsplit (s : S) (n : N) (i : I) (e : E) :
      (∑ t : Fin nT, params.prob s * (params.convOpCost n i e + params.carbonTax e) *
          dc s t n i e) -
        (∑ t : Fin nT, d.theta s t n * dc s t n i e) +
        (∑ t : Fin nT, d.betaConvCap s t n i e * dc s t n i e) +
        (∑ t : {t : Fin nT // 0 < t.val}, d.betaRampUp s t.1 n i e * (dc s t.1 n i e -
          dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) -
        (∑ t : {t : Fin nT // 0 < t.val}, d.betaRampDown s t.1 n i e * (dc s t.1 n i e -
          dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) -
        (∑ t : Fin nT, d.lamConvGen s t n i e * dc s t n i e) = 0 := by
    have hru := sum_ramp_telescoping (fun t ↦ d.betaRampUp s t n i e) (fun t ↦ dc s t n i e)
    have hrd := sum_ramp_telescoping (fun t ↦ d.betaRampDown s t n i e) (fun t ↦ dc s t n i e)
    have hrew (t : Fin nT) :
        (params.prob s * (params.convOpCost n i e + params.carbonTax e) -
          d.theta s t n + d.betaConvCap s t n i e +
          (if 0 < t.val then d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) +
          (if ht1 : t.val + 1 < nT then
            -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
          else 0) - d.lamConvGen s t n i e) * dc s t n i e =
        params.prob s * (params.convOpCost n i e + params.carbonTax e) * dc s t n i e -
          d.theta s t n * dc s t n i e + d.betaConvCap s t n i e * dc s t n i e +
          ((if 0 < t.val then d.betaRampUp s t n i e else 0) -
            if ht1 : t.val + 1 < nT then d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e else 0) *
              dc s t n i e -
          ((if 0 < t.val then d.betaRampDown s t n i e else 0) -
            if ht1 : t.val + 1 < nT then d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e else 0) *
              dc s t n i e -
          d.lamConvGen s t n i e * dc s t n i e := by
      split_ifs <;> ring
    have hsum : ∑ t : Fin nT, (params.prob s * (params.convOpCost n i e + params.carbonTax e) -
        d.theta s t n + d.betaConvCap s t n i e +
        (if 0 < t.val then d.betaRampUp s t n i e - d.betaRampDown s t n i e else 0) +
        (if ht1 : t.val + 1 < nT then
          -d.betaRampUp s ⟨t.val + 1, ht1⟩ n i e + d.betaRampDown s ⟨t.val + 1, ht1⟩ n i e
        else 0) - d.lamConvGen s t n i e) * dc s t n i e = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by rw [hst.stat_convGen s t n i e, zero_mul]
    simp only [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    linarith
  have hsumAll := Finset.sum_eq_zero (s := Finset.univ)
    (f := fun s : S ↦ ∑ n : N, ∑ i : I, ∑ e : E,
      ((∑ t : Fin nT, params.prob s * (params.convOpCost n i e + params.carbonTax e) *
          dc s t n i e) -
        (∑ t : Fin nT, d.theta s t n * dc s t n i e) +
        (∑ t : Fin nT, d.betaConvCap s t n i e * dc s t n i e) +
        (∑ t : {t : Fin nT // 0 < t.val}, d.betaRampUp s t.1 n i e * (dc s t.1 n i e -
          dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) -
        (∑ t : {t : Fin nT // 0 < t.val}, d.betaRampDown s t.1 n i e * (dc s t.1 n i e -
          dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) -
        (∑ t : Fin nT, d.lamConvGen s t n i e * dc s t n i e)))
    fun s _ ↦ Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun e _ ↦ hsplit s n i e
  have hswapAll (g : S → Fin nT → N → I → E → ℝ) :
      (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : Fin nT, g s t n i e) =
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, g s t n i e :=
    Finset.sum_congr rfl fun _ _ ↦ by
      calc ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : Fin nT, g _ t n i e
          = ∑ n : N, ∑ i : I, ∑ t : Fin nT, ∑ e : E, g _ t n i e :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ n : N, ∑ t : Fin nT, ∑ i : I, ∑ e : E, g _ t n i e :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, g _ t n i e := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswapAll] at hsumAll
  exact hsumAll

private lemma lkk_sum_vreGen_eq
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {vars : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hst : IsLowerStat params vars d)
    (dv : S → Fin nT → N → I → R → ℝ) :
    -(∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R, d.theta s t n * dv s t n i r) +
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R,
        d.betaVRECap s t n i r * dv s t n i r) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R,
        d.lamVREGen s t n i r * dv s t n i r) = 0 := by
  have hs := Finset.sum_eq_zero (s := Finset.univ) (f := fun s : S ↦
    ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R,
      (-d.theta s t n + d.betaVRECap s t n i r - d.lamVREGen s t n i r) * dv s t n i r)
    fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun n _ ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦ by
        rw [hst.stat_vreGen s t n i r, zero_mul]
  simp only [sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hs
  exact hs

private lemma lkk_sum_demand_eq
    [Fintype N] [LinearOrder N] [Fintype S]
    {params : MarketParams N S E R I nT} {vars : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hst : IsLowerStat params vars d) (dq : S → Fin nT → N → ℝ) :
    -(∑ s : S, ∑ t : Fin nT, ∑ n : N,
        params.prob s * invDemandPrice params s t n (vars.demand s t n) * dq s t n) +
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, d.theta s t n * dq s t n) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, d.lamDemand s t n * dq s t n) = 0 := by
  have hs := Finset.sum_eq_zero (s := Finset.univ) (f := fun s : S ↦
    ∑ t : Fin nT, ∑ n : N,
      (-(params.prob s * invDemandPrice params s t n (vars.demand s t n)) +
        d.theta s t n - d.lamDemand s t n) * dq s t n)
    fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun n _ ↦ by
      rw [hst.stat_demand s t n, zero_mul]
  simp only [sub_mul, add_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hs
  exact hs

private lemma lkk_sum_convExp_eq
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype I]
    {params : MarketParams N S E R I nT} {vars : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hst : IsLowerStat params vars d) (dce : N → I → E → ℝ) :
    (∑ n : N, ∑ i : I, ∑ e : E,
        (params.convMaintCost n i e + params.convInvCost n i e) * dce n i e) +
      (∑ i : I, d.betaGenBudget i *
        ∑ n : N, ∑ e : E, params.convInvCost n i e * dce n i e) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        d.betaConvCap s t n i e * (params.hours t * dce n i e)) -
      (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
        d.betaRampUp s t.1 n i e * (params.hours t.1 * params.rampUpRate n i e * dce n i e)) -
      (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
        d.betaRampDown s t.1 n i e * (params.hours t.1 * params.rampDownRate n i e * dce n i e)) -
      (∑ n : N, ∑ i : I, ∑ e : E, d.lamConvExp n i e * dce n i e) = 0 := by
  have hrew (n : N) (i : I) (e : E) :
      (params.convMaintCost n i e + params.convInvCost n i e +
        d.betaGenBudget i * params.convInvCost n i e -
        (∑ s : S, ∑ t : Fin nT, params.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT,
          if 0 < t.val then params.hours t * params.rampUpRate n i e * d.betaRampUp s t n i e
          else 0) -
        (∑ s : S, ∑ t : Fin nT,
          if 0 < t.val then params.hours t * params.rampDownRate n i e * d.betaRampDown s t n i e
          else 0) - d.lamConvExp n i e) * dce n i e =
      (params.convMaintCost n i e + params.convInvCost n i e) * dce n i e +
        d.betaGenBudget i * params.convInvCost n i e * dce n i e -
        (∑ s : S, ∑ t : Fin nT, params.hours t * d.betaConvCap s t n i e) * dce n i e -
        (∑ s : S, ∑ t : Fin nT,
          if 0 < t.val then params.hours t * params.rampUpRate n i e * d.betaRampUp s t n i e
          else 0) * dce n i e -
        (∑ s : S, ∑ t : Fin nT,
          if 0 < t.val then params.hours t * params.rampDownRate n i e * d.betaRampDown s t n i e
          else 0) * dce n i e - d.lamConvExp n i e * dce n i e := by ring
  have hst0 : ∑ n : N, ∑ i : I, ∑ e : E,
      (params.convMaintCost n i e + params.convInvCost n i e +
        d.betaGenBudget i * params.convInvCost n i e -
        (∑ s : S, ∑ t : Fin nT, params.hours t * d.betaConvCap s t n i e) -
        (∑ s : S, ∑ t : Fin nT,
          if 0 < t.val then params.hours t * params.rampUpRate n i e * d.betaRampUp s t n i e
          else 0) -
        (∑ s : S, ∑ t : Fin nT,
          if 0 < t.val then params.hours t * params.rampDownRate n i e * d.betaRampDown s t n i e
          else 0) - d.lamConvExp n i e) * dce n i e = 0 :=
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      rw [hst.stat_convExp n i e, zero_mul]
  simp only [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hst0
  have hgb : (∑ n : N, ∑ i : I, ∑ e : E, d.betaGenBudget i * params.convInvCost n i e *
      dce n i e) =
      ∑ i : I, d.betaGenBudget i * ∑ n : N, ∑ e : E, params.convInvCost n i e * dce n i e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcc : (∑ n : N, ∑ i : I, ∑ e : E,
      (∑ s : S, ∑ t : Fin nT, params.hours t * d.betaConvCap s t n i e) * dce n i e) =
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        d.betaConvCap s t n i e * (params.hours t * dce n i e) := by
    simp_rw [Finset.sum_mul]
    rw [sum_nies_t_eq (fun s t n i e ↦ params.hours t * d.betaConvCap s t n i e * dce n i e)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrampTerm (b : S → Fin nT → N → I → E → ℝ) (rate : N → I → E → ℝ) :
      (∑ n : N, ∑ i : I, ∑ e : E, (∑ s : S, ∑ t : Fin nT,
        if 0 < t.val then params.hours t * rate n i e * b s t n i e else 0) * dce n i e) =
      ∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
        b s t.1 n i e * (params.hours t.1 * rate n i e * dce n i e) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    have hsub (n : N) (i : I) (e : E) (s : S) :
        (∑ t : Fin nT, if 0 < t.val then
            params.hours t * rate n i e * b s t n i e * dce n i e else 0) =
          ∑ t : {t : Fin nT // 0 < t.val},
            b s t.1 n i e * (params.hours t.1 * rate n i e * dce n i e) := by
      rw [sum_posFin_eq_ite]
      exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> [ring; rfl]
    simp_rw [hsub]
    exact sum_nias_eq_snia fun n i e s ↦ ∑ t : {t : Fin nT // 0 < t.val},
      b s t.1 n i e * (params.hours t.1 * rate n i e * dce n i e)
  linarith [hst0, hgb, hcc, hrampTerm d.betaRampUp params.rampUpRate,
    hrampTerm d.betaRampDown params.rampDownRate]

private lemma lkk_sum_vreExp_eq
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {vars : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hst : IsLowerStat params vars d) (dve : N → I → R → ℝ) :
    (∑ n : N, ∑ i : I, ∑ r : R,
        (params.vreMaintCost n i r + params.vreInvCost n i r) * dve n i r) +
      (∑ i : I, d.betaGenBudget i * ∑ n : N, ∑ r : R, params.vreInvCost n i r * dve n i r) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R,
        d.betaVRECap s t n i r * (params.hours t * params.vreAvail s t n r * dve n i r)) -
      (∑ n : N, ∑ i : I, ∑ r : R, d.lamVREExp n i r * dve n i r) = 0 := by
  have hrew (n : N) (i : I) (r : R) :
      (params.vreMaintCost n i r + params.vreInvCost n i r +
        d.betaGenBudget i * params.vreInvCost n i r -
        (∑ s : S, ∑ t : Fin nT,
          params.hours t * params.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r) * dve n i r =
      (params.vreMaintCost n i r + params.vreInvCost n i r) * dve n i r +
        d.betaGenBudget i * params.vreInvCost n i r * dve n i r -
        (∑ s : S, ∑ t : Fin nT,
          params.hours t * params.vreAvail s t n r * d.betaVRECap s t n i r) * dve n i r -
        d.lamVREExp n i r * dve n i r := by ring
  have hst0 : ∑ n : N, ∑ i : I, ∑ r : R,
      (params.vreMaintCost n i r + params.vreInvCost n i r +
        d.betaGenBudget i * params.vreInvCost n i r -
        (∑ s : S, ∑ t : Fin nT,
          params.hours t * params.vreAvail s t n r * d.betaVRECap s t n i r) -
        d.lamVREExp n i r) * dve n i r = 0 :=
    Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun r _ ↦ by
      rw [hst.stat_vreExp n i r, zero_mul]
  simp only [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hst0
  have hgb : (∑ n : N, ∑ i : I, ∑ r : R, d.betaGenBudget i * params.vreInvCost n i r *
      dve n i r) =
      ∑ i : I, d.betaGenBudget i * ∑ n : N, ∑ r : R, params.vreInvCost n i r * dve n i r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hvc : (∑ n : N, ∑ i : I, ∑ r : R,
      (∑ s : S, ∑ t : Fin nT,
        params.hours t * params.vreAvail s t n r * d.betaVRECap s t n i r) * dve n i r) =
      ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R,
        d.betaVRECap s t n i r * (params.hours t * params.vreAvail s t n r * dve n i r) := by
    simp_rw [Finset.sum_mul]
    rw [sum_nies_t_eq (fun s t n i r ↦
      params.hours t * params.vreAvail s t n r * d.betaVRECap s t n i r * dve n i r)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hst0, hgb, hvc]

private lemma lkk_sum_flow_eq
    [Fintype N] [LinearOrder N] [Fintype S]
    {params : MarketParams N S E R I nT} {vars vars' : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hst : IsLowerStat params vars d)
    (hzt : IsFlowZeroTriangle vars) (hzt' : IsFlowZeroTriangle vars') :
    (∑ s : S, ∑ t : Fin nT, ∑ n : N, d.theta s t n *
        netOutflow (vars'.flow s t - vars.flow s t) n) +
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ m : N,
        d.betaFlowUpper s t n m * (vars'.flow s t n m - vars.flow s t n m)) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ m : N,
        d.betaFlowLower s t n m * (vars'.flow s t n m - vars.flow s t n m)) = 0 := by
  let df := fun s t n m ↦ vars'.flow s t n m - vars.flow s t n m
  have hst_pt (s : S) (t : Fin nT) :
      (∑ n : N, d.theta s t n * netOutflow (vars'.flow s t - vars.flow s t) n) +
        (∑ n : N, ∑ m : N, d.betaFlowUpper s t n m * df s t n m) -
        (∑ n : N, ∑ m : N, d.betaFlowLower s t n m * df s t n m) = 0 := by
    have hid : ∑ n : N, ∑ m ∈ Finset.univ.filter (n < ·),
        (d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m - d.betaFlowLower s t n m) *
          df s t n m = 0 :=
      Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m hm ↦ by
        rw [hst.stat_flow_lt s t (Finset.mem_filter.mp hm).2, zero_mul]
    have hfext (β : N → N → ℝ) :
        (∑ n : N, ∑ m ∈ Finset.univ.filter (n < ·), β n m * df s t n m) =
          ∑ n : N, ∑ m : N, β n m * df s t n m := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hnm : n < m
      · simp [hnm]
      · have h0 : df s t n m = 0 := by
          simp [df, hzt' s t n m (not_lt.mp hnm), hzt s t n m (not_lt.mp hnm)]
        simp [hnm, h0]
    have hnet : (∑ n : N, ∑ m ∈ Finset.univ.filter (n < ·),
        (d.theta s t n - d.theta s t m) * df s t n m) =
        ∑ n : N, d.theta s t n * netOutflow (vars'.flow s t - vars.flow s t) n := by
      rw [sum_mul_netOutflow_eq]; rfl
    have hrew (n m : N) :
        (d.theta s t n - d.theta s t m + d.betaFlowUpper s t n m - d.betaFlowLower s t n m) *
          df s t n m =
        (d.theta s t n - d.theta s t m) * df s t n m +
          d.betaFlowUpper s t n m * df s t n m - d.betaFlowLower s t n m * df s t n m := by ring
    simp only [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hid
    linarith [hfext (d.betaFlowUpper s t), hfext (d.betaFlowLower s t), hnet]
  have hsumAll := Finset.sum_eq_zero (s := Finset.univ) (f := fun s : S ↦ ∑ t : Fin nT,
    ((∑ n : N, d.theta s t n * netOutflow (vars'.flow s t - vars.flow s t) n) +
      (∑ n : N, ∑ m : N, d.betaFlowUpper s t n m * df s t n m) -
      (∑ n : N, ∑ m : N, d.betaFlowLower s t n m * df s t n m)))
    fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ hst_pt s t
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsumAll
  exact hsumAll

private lemma lkk_sum_balance_eq
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {vars vars' : MarketVars N S E R I nT} (hb : IsPowerBalance vars)
    (hb' : IsPowerBalance vars') (theta : S → Fin nT → N → ℝ) :
    (∑ s : S, ∑ t : Fin nT, ∑ n : N, theta s t n * (vars'.demand s t n - vars.demand s t n)) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
        theta s t n * (vars'.convGen s t n i e - vars.convGen s t n i e)) -
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R,
        theta s t n * (vars'.vreGen s t n i r - vars.vreGen s t n i r)) +
      (∑ s : S, ∑ t : Fin nT, ∑ n : N,
        theta s t n * netOutflow (vars'.flow s t - vars.flow s t) n) = 0 := by
  have hs := Finset.sum_eq_zero (s := Finset.univ) (f := fun s : S ↦
    ∑ t : Fin nT, ∑ n : N, theta s t n *
      ((vars'.demand s t n - vars.demand s t n) -
        (∑ i : I, ((∑ e : E, (vars'.convGen s t n i e - vars.convGen s t n i e)) +
          ∑ r : R, (vars'.vreGen s t n i r - vars.vreGen s t n i r))) +
        netOutflow (vars'.flow s t - vars.flow s t) n))
    fun s _ ↦ Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun n _ ↦ by
      have h1 := hb s t n
      have h2 := hb' s t n
      have hp : (vars'.demand s t n - vars.demand s t n) -
          (∑ i : I, ((∑ e : E, (vars'.convGen s t n i e - vars.convGen s t n i e)) +
            ∑ r : R, (vars'.vreGen s t n i r - vars.vreGen s t n i r))) +
          netOutflow (vars'.flow s t - vars.flow s t) n = 0 := by
        rw [netOutflow_sub]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 ⊢
        linarith
      rw [hp, mul_zero]
  have hrew (s : S) (t : Fin nT) (n : N) :
      theta s t n * ((vars'.demand s t n - vars.demand s t n) -
        (∑ i : I, ((∑ e : E, (vars'.convGen s t n i e - vars.convGen s t n i e)) +
          ∑ r : R, (vars'.vreGen s t n i r - vars.vreGen s t n i r))) +
        netOutflow (vars'.flow s t - vars.flow s t) n) =
      theta s t n * (vars'.demand s t n - vars.demand s t n) -
        (∑ i : I, ∑ e : E, theta s t n * (vars'.convGen s t n i e - vars.convGen s t n i e)) -
        (∑ i : I, ∑ r : R, theta s t n * (vars'.vreGen s t n i r - vars.vreGen s t n i r)) +
        theta s t n * netOutflow (vars'.flow s t - vars.flow s t) n := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.mul_sum]; ring
  simp_rw [hrew] at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  exact hs

/-- Direct convexity/Lagrangian sufficiency of the repaired KKT conditions for global lower-level
optimality under nonnegative scenario weights, positive hours, and nonnegative inverse-demand
slopes. -/
theorem IsLowerKKT.isLowerOptimal
    [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hkkt : IsLowerKKT params u vars d)
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasNonnegDemandSlope params) :
    IsLowerOptimal params u vars := by
  refine ⟨hkkt.feasible, fun vars' hv' ↦ ?_⟩
  let dc := fun s t n i e ↦ vars'.convGen s t n i e - vars.convGen s t n i e
  let dv := fun s t n i r ↦ vars'.vreGen s t n i r - vars.vreGen s t n i r
  let dq := fun s t n ↦ vars'.demand s t n - vars.demand s t n
  let df := fun s t n m ↦ vars'.flow s t n m - vars.flow s t n m
  let dce := fun n i e ↦ vars'.convExp n i e - vars.convExp n i e
  let dve := fun n i r ↦ vars'.vreExp n i r - vars.vreExp n i r
  have hc_gb :
      (∑ i : I, d.betaGenBudget i * ∑ n : N, ∑ r : R, params.vreInvCost n i r * dve n i r) +
        (∑ i : I, d.betaGenBudget i * ∑ n : N, ∑ e : E, params.convInvCost n i e * dce n i e) ≤
      0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [← mul_add, show (∑ n : N, ∑ r : R, params.vreInvCost n i r * dve n i r) +
        (∑ n : N, ∑ e : E, params.convInvCost n i e * dce n i e) =
        ((∑ n : N, ∑ r : R, params.vreInvCost n i r * vars'.vreExp n i r) +
          ∑ n : N, ∑ e : E, params.convInvCost n i e * vars'.convExp n i e - params.genBudget i) -
        ((∑ n : N, ∑ r : R, params.vreInvCost n i r * vars.vreExp n i r) +
          ∑ n : N, ∑ e : E, params.convInvCost n i e * vars.convExp n i e - params.genBudget i)
        by simp only [dve, dce, mul_sub, Finset.sum_sub_distrib]; ring]
    exact mul_sub_nonpos_of_le_zero (hkkt.dualNonneg.betaGenBudget_nonneg i)
      (hkkt.compSlack.comp_genBudget i) (sub_nonpos.mpr (hv'.genBudgetFeas i))
  have hc_vc :
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R, d.betaVRECap s t n i r * dv s t n i r) -
        (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R,
          d.betaVRECap s t n i r * (params.hours t * params.vreAvail s t n r * dve n i r)) ≤ 0 := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun t _ ↦
      Finset.sum_nonpos fun n _ ↦ Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun r _ ↦ ?_
    rw [show dv s t n i r - params.hours t * params.vreAvail s t n r * dve n i r =
        (vars'.vreGen s t n i r - params.hours t * params.vreAvail s t n r *
          (params.vreInitCap n i r + vars'.vreExp n i r)) -
        (vars.vreGen s t n i r - params.hours t * params.vreAvail s t n r *
          (params.vreInitCap n i r + vars.vreExp n i r)) by simp only [dv, dve]; ring]
    exact mul_sub_nonpos_of_le_zero (hkkt.dualNonneg.betaVRECap_nonneg s t n i r)
      (hkkt.compSlack.comp_vreCap s t n i r) (sub_nonpos.mpr (hv'.vreCapBound s t n i r))
  have hc_cc :
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, d.betaConvCap s t n i e * dc s t n i e) -
        (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E,
          d.betaConvCap s t n i e * (params.hours t * dce n i e)) ≤ 0 := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun t _ ↦
      Finset.sum_nonpos fun n _ ↦ Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun e _ ↦ ?_
    rw [show dc s t n i e - params.hours t * dce n i e =
        (vars'.convGen s t n i e -
          params.hours t * (params.convInitCap n i e + vars'.convExp n i e)) -
        (vars.convGen s t n i e -
          params.hours t * (params.convInitCap n i e + vars.convExp n i e))
        by simp only [dc, dce]; ring]
    exact mul_sub_nonpos_of_le_zero (hkkt.dualNonneg.betaConvCap_nonneg s t n i e)
      (hkkt.compSlack.comp_convCap s t n i e) (sub_nonpos.mpr (hv'.convCapBound s t n i e))
  have hc_ru :
      (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
        d.betaRampUp s t.1 n i e * (dc s t.1 n i e -
          dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) -
        (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
          d.betaRampUp s t.1 n i e * (params.hours t.1 * params.rampUpRate n i e * dce n i e)) ≤
      0 := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun n _ ↦
      Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun e _ ↦ Finset.sum_nonpos fun t _ ↦ ?_
    rw [show dc s t.1 n i e -
        dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e -
        params.hours t.1 * params.rampUpRate n i e * dce n i e =
        (vars'.convGen s t.1 n i e -
          vars'.convGen s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e -
          params.hours t.1 * params.rampUpRate n i e *
            (params.convInitCap n i e + vars'.convExp n i e)) -
        (vars.convGen s t.1 n i e -
          vars.convGen s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e -
          params.hours t.1 * params.rampUpRate n i e *
            (params.convInitCap n i e + vars.convExp n i e)) by simp only [dc, dce]; ring]
    exact mul_sub_nonpos_of_le_zero (hkkt.dualNonneg.betaRampUp_nonneg s t.1 n i e)
      (hkkt.compSlack.comp_rampUp s t.1 t.2 n i e)
      (sub_nonpos.mpr (hv'.rampUpBound s t.1 t.2 n i e))
  have hc_rd_nonneg :
      0 ≤ (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
          d.betaRampDown s t.1 n i e * (dc s t.1 n i e -
            dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e)) +
        (∑ s : S, ∑ n : N, ∑ i : I, ∑ e : E, ∑ t : {t : Fin nT // 0 < t.val},
          d.betaRampDown s t.1 n i e *
            (params.hours t.1 * params.rampDownRate n i e * dce n i e)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun n _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
    have hle := mul_sub_nonpos_of_le_zero (hkkt.dualNonneg.betaRampDown_nonneg s t.1 n i e)
      (hkkt.compSlack.comp_rampDown s t.1 t.2 n i e)
      (sub_nonpos.mpr (hv'.rampDownBound s t.1 t.2 n i e))
    linarith [show d.betaRampDown s t.1 n i e * (dc s t.1 n i e -
        dc s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e) +
        d.betaRampDown s t.1 n i e *
          (params.hours t.1 * params.rampDownRate n i e * dce n i e) =
      -(d.betaRampDown s t.1 n i e * ((vars'.convGen s
          ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e -
          vars'.convGen s t.1 n i e - params.hours t.1 * params.rampDownRate n i e *
            (params.convInitCap n i e + vars'.convExp n i e)) -
        (vars.convGen s ⟨t.1.val - 1, (Nat.sub_lt t.2 zero_lt_one).trans t.1.isLt⟩ n i e -
          vars.convGen s t.1 n i e - params.hours t.1 * params.rampDownRate n i e *
            (params.convInitCap n i e + vars.convExp n i e)))) by
      simp only [dc, dce]; ring]
  have hc_fu :
      (∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ m : N, d.betaFlowUpper s t n m * df s t n m) ≤ 0 := by
    refine Finset.sum_nonpos fun s _ ↦ Finset.sum_nonpos fun t _ ↦
      Finset.sum_nonpos fun n _ ↦ Finset.sum_nonpos fun m _ ↦ ?_
    rw [show df s t n m = (vars'.flow s t n m - params.hours t * lineTotalCap params u n m) -
        (vars.flow s t n m - params.hours t * lineTotalCap params u n m) by simp only [df]; ring]
    exact mul_sub_nonpos_of_le_zero (hkkt.dualNonneg.betaFlowUpper_nonneg s t n m)
      (hkkt.compSlack.comp_flowUpper s t n m) (sub_nonpos.mpr (hv'.flowBound s t n m).2)
  have hc_fl :
      0 ≤ ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ m : N, d.betaFlowLower s t n m * df s t n m := by
    refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
    have hle := mul_sub_nonpos_of_le_zero (hkkt.dualNonneg.betaFlowLower_nonneg s t n m)
      (hkkt.compSlack.comp_flowLower s t n m)
      (show -vars'.flow s t n m - params.hours t * lineTotalCap params u n m ≤ 0 by
        linarith [(hv'.flowBound s t n m).1])
    linarith [show d.betaFlowLower s t n m * df s t n m = -(d.betaFlowLower s t n m *
      ((-vars'.flow s t n m - params.hours t * lineTotalCap params u n m) -
        (-vars.flow s t n m - params.hours t * lineTotalCap params u n m))) by
      simp only [df]; ring]
  have hc_lce : 0 ≤ ∑ n : N, ∑ i : I, ∑ e : E, d.lamConvExp n i e * dce n i e :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦
      mul_sub_nonneg_of_comp (hkkt.dualNonneg.lamConvExp_nonneg n i e)
        (hv'.primalNonneg.convExp_nonneg n i e) (hkkt.compSlack.comp_convExp n i e)
  have hc_lve : 0 ≤ ∑ n : N, ∑ i : I, ∑ r : R, d.lamVREExp n i r * dve n i r :=
    Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
      mul_sub_nonneg_of_comp (hkkt.dualNonneg.lamVREExp_nonneg n i r)
        (hv'.primalNonneg.vreExp_nonneg n i r) (hkkt.compSlack.comp_vreExp n i r)
  have hc_ld : 0 ≤ ∑ s : S, ∑ t : Fin nT, ∑ n : N, d.lamDemand s t n * dq s t n :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_sub_nonneg_of_comp (hkkt.dualNonneg.lamDemand_nonneg s t n)
        (hv'.primalNonneg.demand_nonneg s t n) (hkkt.compSlack.comp_demand s t n)
  have hc_lcg :
      0 ≤ ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ e : E, d.lamConvGen s t n i e * dc s t n i e :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun n _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun e _ ↦
        mul_sub_nonneg_of_comp (hkkt.dualNonneg.lamConvGen_nonneg s t n i e)
          (hv'.primalNonneg.convGen_nonneg s t n i e) (hkkt.compSlack.comp_convGen s t n i e)
  have hc_lvg :
      0 ≤ ∑ s : S, ∑ t : Fin nT, ∑ n : N, ∑ i : I, ∑ r : R, d.lamVREGen s t n i r * dv s t n i r :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun n _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
        mul_sub_nonneg_of_comp (hkkt.dualNonneg.lamVREGen_nonneg s t n i r)
          (hv'.primalNonneg.vreGen_nonneg s t n i r) (hkkt.compSlack.comp_vreGen s t n i r)
  linarith [lowerWelfare_diff_le_linear hprob hhours hslope vars vars',
    lkk_sum_convGen_eq hkkt.stat dc, lkk_sum_vreGen_eq hkkt.stat dv,
    lkk_sum_demand_eq hkkt.stat dq, lkk_sum_convExp_eq hkkt.stat dce,
    lkk_sum_vreExp_eq hkkt.stat dve,
    lkk_sum_flow_eq hkkt.stat hkkt.feasible.flowZeroTriangle hv'.flowZeroTriangle,
    lkk_sum_balance_eq hkkt.feasible.powerBalance hv'.powerBalance d.theta]

end LowerLevelSufficiency

end Papers.arxiv_2302_10562
