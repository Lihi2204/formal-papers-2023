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

public import Papers.arxiv_2302_10562.LowerLevelQP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bi-Level Market Equilibrium, MPEC Equivalence, Uniqueness, and Sensitivity Analysis

Formalization of the bi-level transmission and generation capacity expansion formulation and its
single-level MPEC reformulation (`Sections 2.2`, `2.3`, and `3`, `arXiv:2302.10562v5`): feasibility
and optimality predicates (`IsBilevelFeasible`, `IsBilevelOptimal`, `IsMPECFeasible`,
`IsMPECOptimal`), exact equivalences with MPEC and centralized planning, uniqueness of equilibrium
nodal demand and prices via strict quadratic consumer-surplus concavity, existence of equilibria,
nodal price clearing, carbon-tax shutdown, and a concrete two-node witness.

## Main declarations

- Bi-level and MPEC predicates: `IsBilevelFeasible`, `IsBilevelOptimal`, `IsMPECFeasible`,
  `IsMPECOptimal`, with `_def`/`_iff` characterizations and projections.
- Exact equivalences: `isBilevelFeasible_iff_exists_isMPECFeasible`,
  `isBilevelOptimal_iff_exists_isMPECOptimal`, `isBilevelOptimal_of_isCentralOptimal`,
  `isCentralOptimal_iff_isBilevelOptimal`.
- Uniqueness and existence: `demandSurplus_combo_gt`, `demand_eq_of_isLowerOptimal`,
  `invDemandPrice_eq_of_isLowerOptimal`, `lowerWelfare_eq_of_isLowerOptimal`,
  `upperWelfare_eq_of_isLowerOptimal`, `demand_eq_of_isCentralOptimal`,
  `demand_eq_of_isBilevelOptimal`, `invDemandPrice_eq_of_isBilevelOptimal`,
  `exists_isLowerOptimal_of_feasible`, `exists_isLowerOptimal`,
  `exists_isBilevelOptimal_of_feasible`, `exists_isBilevelOptimal`, `exists_isMPECOptimal`.
- Nodal pricing, carbon-tax shutdown, and witness:
  `invDemandPrice_eq_theta_div_of_isLowerKKT_of_demand_pos`,
  `theta_eq_of_uncongested_lt_of_isLowerKKT`, `invDemandPrice_eq_of_uncongested_lt_of_isLowerKKT`,
  `convGen_eq_zero_of_carbonTax_gt_intercept`, `optimal_stable_above_zero_convGen_carbonTax`,
  `upperWelfare_le_of_budget_mono`, `vreShare_eq_one_of_convGen_zero`,
  `exists_bilevel_mpec_optimal_witness_fin2`.

## Source correspondence

- `main.tex`:
  - Section 2.2 (`\eqref{llm: objective}`): lower-level market operations (`IsLowerOptimal`).
  - Section 2.3 (repaired `\eqref{ulm: objective}`): upper-level transmission planning
    (`IsBilevelFeasible`, `IsBilevelOptimal`, `upperWelfare`).
  - Section 3 (`\label{sec: mppdc}`, `\eqref{bi_level_formulation}`): MPEC reformulation
    (`IsMPECFeasible`, `IsMPECOptimal`, `isBilevelOptimal_iff_exists_isMPECOptimal`).

## Formalization notes

In Section 2.3 (`\eqref{ulm: objective}`, `main.tex` line 354 of `arXiv:2302.10562v5`), the
quadratic consumer-surplus term omits the `/ T_t` factor (see `MarketParams.lean`); all results
here use `upperWelfare` with the `/ params.hours t` scaling matching `\eqref{slm: objective}` and
`\eqref{llm: objective}`. In Section 3, `IsMPECFeasible` and
`IsMPECOptimal` incorporate the amended KKT conditions `IsLowerKKT` from `LowerLevelKKT.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10562

/-! ### 1. Bi-Level and Single-Level MPEC Predicates -/

section Predicates

variable {N S E R I : Type*} {nT : ℕ}
  [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]

/-- Bi-level feasibility: `u` is upper-level feasible and `v` is lower-level optimal under `u`. -/
def IsBilevelFeasible (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : Prop :=
  IsUpperFeasible p u ∧ IsLowerOptimal p u v

theorem isBilevelFeasible_def (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) :
    IsBilevelFeasible p u v = (IsUpperFeasible p u ∧ IsLowerOptimal p u v) := rfl

@[grind =] theorem isBilevelFeasible_iff (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) :
    IsBilevelFeasible p u v ↔ IsUpperFeasible p u ∧ IsLowerOptimal p u v := Iff.rfl

theorem IsBilevelFeasible.upper {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} (h : IsBilevelFeasible p u v) : IsUpperFeasible p u := h.1

theorem IsBilevelFeasible.lowerOptimal {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} (h : IsBilevelFeasible p u v) : IsLowerOptimal p u v := h.2

/-- Bi-level optimality: `(u, v)` is bi-level feasible and maximizes `upperWelfare`. -/
def IsBilevelOptimal (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : Prop :=
  IsBilevelFeasible p u v ∧
    ∀ u' v', IsBilevelFeasible p u' v' → upperWelfare p u' v' ≤ upperWelfare p u v

theorem isBilevelOptimal_def (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsBilevelOptimal p u v = (IsBilevelFeasible p u v ∧
      ∀ u' v', IsBilevelFeasible p u' v' → upperWelfare p u' v' ≤ upperWelfare p u v) := rfl

@[grind =] theorem isBilevelOptimal_iff (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) : IsBilevelOptimal p u v ↔ IsBilevelFeasible p u v ∧
      ∀ u' v', IsBilevelFeasible p u' v' → upperWelfare p u' v' ≤ upperWelfare p u v := Iff.rfl

theorem IsBilevelOptimal.feasible {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} (h : IsBilevelOptimal p u v) : IsBilevelFeasible p u v := h.1

theorem IsBilevelOptimal.le_of_feasible {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} (h : IsBilevelOptimal p u v) {u' : TransmPlan N}
    {v' : MarketVars N S E R I nT} (h' : IsBilevelFeasible p u' v') :
    upperWelfare p u' v' ≤ upperWelfare p u v := h.2 u' v' h'

/-- Single-level MPEC feasibility: `u` is upper-level feasible and `(v, d)` satisfies lower-level
KKT conditions under `u`. -/
def IsMPECFeasible (p : MarketParams N S E R I nT) (u : TransmPlan N) (v : MarketVars N S E R I nT)
    (d : MarketDuals N S E R I nT) : Prop :=
  IsUpperFeasible p u ∧ IsLowerKKT p u v d

theorem isMPECFeasible_def (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsMPECFeasible p u v d = (IsUpperFeasible p u ∧ IsLowerKKT p u v d) := rfl

@[grind =] theorem isMPECFeasible_iff (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) :
    IsMPECFeasible p u v d ↔ IsUpperFeasible p u ∧ IsLowerKKT p u v d := Iff.rfl

theorem IsMPECFeasible.upper {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT} (h : IsMPECFeasible p u v d) :
    IsUpperFeasible p u := h.1

theorem IsMPECFeasible.lowerKKT {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT} (h : IsMPECFeasible p u v d) :
    IsLowerKKT p u v d := h.2

/-- Single-level MPEC optimality: `(u, v, d)` is MPEC feasible and maximizes `upperWelfare`. -/
def IsMPECOptimal (p : MarketParams N S E R I nT) (u : TransmPlan N) (v : MarketVars N S E R I nT)
    (d : MarketDuals N S E R I nT) : Prop :=
  IsMPECFeasible p u v d ∧
    ∀ u' v' d', IsMPECFeasible p u' v' d' → upperWelfare p u' v' ≤ upperWelfare p u v

theorem isMPECOptimal_def (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : IsMPECOptimal p u v d =
      (IsMPECFeasible p u v d ∧
        ∀ u' v' d', IsMPECFeasible p u' v' d' → upperWelfare p u' v' ≤ upperWelfare p u v) := rfl

@[grind =] theorem isMPECOptimal_iff (p : MarketParams N S E R I nT) (u : TransmPlan N)
    (v : MarketVars N S E R I nT) (d : MarketDuals N S E R I nT) : IsMPECOptimal p u v d ↔
      IsMPECFeasible p u v d ∧
        ∀ u' v' d', IsMPECFeasible p u' v' d' → upperWelfare p u' v' ≤ upperWelfare p u v := Iff.rfl

theorem IsMPECOptimal.feasible {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT} (h : IsMPECOptimal p u v d) :
    IsMPECFeasible p u v d := h.1

theorem IsMPECOptimal.le_of_feasible {p : MarketParams N S E R I nT} {u : TransmPlan N}
    {v : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT} (h : IsMPECOptimal p u v d)
    {u' : TransmPlan N} {v' : MarketVars N S E R I nT} {d' : MarketDuals N S E R I nT}
    (h' : IsMPECFeasible p u' v' d') : upperWelfare p u' v' ≤ upperWelfare p u v := h.2 u' v' d' h'

end Predicates

/-! ### 2. Bi-Level ↔ MPEC and Centralized Equivalences, Uniqueness, and Existence -/

section DemandStrictConcavity

variable {N S E R I : Type*} {nT : ℕ}

/-- Strict concavity inequality for `demandSurplus` when `0 < params.hours t`,
`0 < params.demandSlope s t n`, `0 < a`, `0 < b`, `a + b = 1`, and `q₁ ≠ q₂`. -/
theorem demandSurplus_combo_gt (params : MarketParams N S E R I nT) (s : S) (t : Fin nT) (n : N)
    (ht : 0 < params.hours t) (hslope : 0 < params.demandSlope s t n) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) {q₁ q₂ : ℝ} (hne : q₁ ≠ q₂) :
    a * demandSurplus params s t n q₁ + b * demandSurplus params s t n q₂ <
      demandSurplus params s t n (a * q₁ + b * q₂) := by
  have hsq : a * q₁ ^ 2 + b * q₂ ^ 2 - (a * q₁ + b * q₂) ^ 2 = a * b * (q₁ - q₂) ^ 2 := by
    rw [← one_mul (a * q₁ ^ 2 + b * q₂ ^ 2), ← hab]; ring
  have hq : q₁ - q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hquad : 0 < (1 / 2 : ℝ) * params.demandSlope s t n / params.hours t *
      (a * b * (q₁ - q₂) ^ 2) := by positivity
  have hdiff : demandSurplus params s t n (a * q₁ + b * q₂) -
      (a * demandSurplus params s t n q₁ + b * demandSurplus params s t n q₂) =
      (1 / 2 : ℝ) * params.demandSlope s t n / params.hours t *
        (a * q₁ ^ 2 + b * q₂ ^ 2 - (a * q₁ + b * q₂) ^ 2) := by
    simp only [demandSurplus_def]; ring
  linarith [hsq ▸ hdiff]

end DemandStrictConcavity

section EquivalencesAndUniqueness

variable {N S E R I : Type*} {nT : ℕ}
  [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]

/-- Bi-level feasibility is equivalent to existence of dual multipliers satisfying MPEC
feasibility. -/
theorem isBilevelFeasible_iff_exists_isMPECFeasible {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasNonnegDemandSlope params) :
    IsBilevelFeasible params u vars ↔ ∃ d, IsMPECFeasible params u vars d := by
  rw [isBilevelFeasible_iff, isLowerOptimal_iff_exists_isLowerKKT hprob hhours hslope]
  exact ⟨fun ⟨hu, d, hd⟩ ↦ ⟨d, hu, hd⟩, fun ⟨d, hu, hd⟩ ↦ ⟨hu, d, hd⟩⟩

/-- Bi-level optimality is equivalent to existence of dual multipliers satisfying MPEC
optimality. -/
theorem isBilevelOptimal_iff_exists_isMPECOptimal {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasNonnegDemandSlope params) :
    IsBilevelOptimal params u vars ↔ ∃ d, IsMPECOptimal params u vars d := by
  constructor
  · intro hopt
    obtain ⟨d, hd⟩ :=
      (isBilevelFeasible_iff_exists_isMPECFeasible hprob hhours hslope).mp hopt.feasible
    exact ⟨d, hd, fun u' vars' d' h' ↦ hopt.le_of_feasible
      ((isBilevelFeasible_iff_exists_isMPECFeasible hprob hhours hslope).mpr ⟨d', h'⟩)⟩
  · rintro ⟨d, hmpec⟩
    refine ⟨(isBilevelFeasible_iff_exists_isMPECFeasible hprob hhours hslope).mpr
      ⟨d, hmpec.feasible⟩, fun u' vars' h' ↦ ?_⟩
    obtain ⟨d', hd'⟩ := (isBilevelFeasible_iff_exists_isMPECFeasible hprob hhours hslope).mp h'
    exact hmpec.le_of_feasible hd'

/-- Every centralized planning optimum is unconditionally a bi-level optimum. -/
theorem isBilevelOptimal_of_isCentralOptimal {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} (hopt : IsCentralOptimal params u vars) :
    IsBilevelOptimal params u vars := by
  have hlower : IsLowerOptimal params u vars := by
    refine ⟨hopt.feasible.lower, fun vars' hvars' ↦ ?_⟩
    have hcw := hopt.le_of_feasible ⟨hopt.feasible.upper, hvars'⟩
    rw [centralWelfare_eq_lowerWelfare_sub_transmCost,
      centralWelfare_eq_lowerWelfare_sub_transmCost] at hcw
    linarith
  refine ⟨⟨hopt.feasible.upper, hlower⟩, fun u' vars' h' ↦ ?_⟩
  rw [upperWelfare_eq_centralWelfare, upperWelfare_eq_centralWelfare]
  exact hopt.le_of_feasible ⟨h'.upper, h'.lowerOptimal.feasible⟩

/-- Exact equivalence between centralized and bi-level optimality under standing market
assumptions. -/
theorem isCentralOptimal_iff_isBilevelOptimal {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (hcost : HasNonnegMarketCosts params) (hcap : HasNonnegInitCaps params) :
    IsCentralOptimal params u vars ↔ IsBilevelOptimal params u vars := by
  refine ⟨isBilevelOptimal_of_isCentralOptimal, fun hbi ↦ ?_⟩
  refine ⟨⟨hbi.feasible.upper, hbi.feasible.lowerOptimal.feasible⟩, fun u' vars' hc' ↦ ?_⟩
  obtain ⟨varsStar, hstar_feas, hstar_max⟩ :=
    exists_isLowerMax_of_feasible hprob hhours hslope hcost hcap ⟨vars', hc'.lower⟩
  have hle1 : centralWelfare params u' vars' ≤ upperWelfare params u' varsStar := by
    rw [upperWelfare_eq_centralWelfare, centralWelfare_eq_lowerWelfare_sub_transmCost,
      centralWelfare_eq_lowerWelfare_sub_transmCost]
    linarith [hstar_max vars' hc'.lower]
  have hle2 : upperWelfare params u' varsStar ≤ centralWelfare params u vars := by
    rw [← upperWelfare_eq_centralWelfare]
    exact hbi.le_of_feasible ⟨hc'.upper, hstar_feas, hstar_max⟩
  exact hle1.trans hle2

private lemma capMaintInv_half (m c₀ i₀ y₁ y₂ : ℝ) :
    m * (c₀ + (1 / 2 * y₁ + 1 / 2 * y₂)) + i₀ * (1 / 2 * y₁ + 1 / 2 * y₂) =
      1 / 2 * (m * (c₀ + y₁) + i₀ * y₁) + 1 / 2 * (m * (c₀ + y₂) + i₀ * y₂) := by ring

omit [LinearOrder N] in
private lemma lowerWelfare_midpoint_gt_of_demand_ne
    {params : MarketParams N S E R I nT} (hprob : HasPosProbs params)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    {vars₁ vars₂ : MarketVars N S E R I nT} (hne : vars₁.demand ≠ vars₂.demand) :
    (1 / 2 : ℝ) * lowerWelfare params vars₁ + (1 / 2 : ℝ) * lowerWelfare params vars₂ <
      lowerWelfare params ((1 / 2 : ℝ) • vars₁ + (1 / 2 : ℝ) • vars₂) := by
  have hex : ∃ s₀ t₀ n₀, vars₁.demand s₀ t₀ n₀ ≠ vars₂.demand s₀ t₀ n₀ := by
    by_contra h; push Not at h; exact hne (by ext s t n; exact h s t n)
  obtain ⟨s₀, t₀, n₀, hne₀⟩ := hex
  let vm : MarketVars N S E R I nT := (1 / 2 : ℝ) • vars₁ + (1 / 2 : ℝ) • vars₂
  let gap : N → Fin nT → S → ℝ := fun n t s ↦
    params.prob s * demandSurplus params s t n (vm.demand s t n) -
      ((1 / 2 : ℝ) * (params.prob s * demandSurplus params s t n (vars₁.demand s t n)) +
       (1 / 2 : ℝ) * (params.prob s * demandSurplus params s t n (vars₂.demand s t n)))
  have hvm_demand (s : S) (t : Fin nT) (n : N) :
      vm.demand s t n = (1 / 2 : ℝ) * vars₁.demand s t n + (1 / 2 : ℝ) * vars₂.demand s t n := rfl
  have hgap_nn (n : N) (t : Fin nT) (s : S) : 0 ≤ gap n t s := by
    dsimp [gap]; rw [hvm_demand]
    linarith [mul_le_mul_of_nonneg_left (demandSurplus_combo_ge params s t n (hhours.pos t)
      (hslope.pos s t n).le (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (vars₁.demand s t n) (vars₂.demand s t n)) (hprob.pos s).le]
  have hgap_pos : 0 < gap n₀ t₀ s₀ := by
    dsimp [gap]; rw [hvm_demand]
    linarith [mul_lt_mul_of_pos_left (demandSurplus_combo_gt params s₀ t₀ n₀ (hhours.pos t₀)
      (hslope.pos s₀ t₀ n₀) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) hne₀) (hprob.pos s₀)]
  have hle_sum : gap n₀ t₀ s₀ ≤ ∑ n : N, ∑ t : Fin nT, ∑ s : S, gap n t s :=
    (Finset.single_le_sum (fun s _ ↦ hgap_nn n₀ t₀ s) (Finset.mem_univ s₀)).trans
      ((Finset.single_le_sum (fun t _ ↦ Finset.sum_nonneg fun s _ ↦ hgap_nn n₀ t s)
          (Finset.mem_univ t₀)).trans
        (Finset.single_le_sum (fun n _ ↦ Finset.sum_nonneg fun t _ ↦
          Finset.sum_nonneg fun s _ ↦ hgap_nn n t s) (Finset.mem_univ n₀)))
  have hsum_gap : ∑ n : N, ∑ t : Fin nT, ∑ s : S, gap n t s =
      (∑ n : N, ∑ t : Fin nT, ∑ s : S,
        params.prob s * demandSurplus params s t n (vm.demand s t n)) -
      ((1 / 2 : ℝ) * ∑ n : N, ∑ t : Fin nT, ∑ s : S,
        params.prob s * demandSurplus params s t n (vars₁.demand s t n) +
       (1 / 2 : ℝ) * ∑ n : N, ∑ t : Fin nT, ∑ s : S,
        params.prob s * demandSurplus params s t n (vars₂.demand s t n)) := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hop_eq : convGenOpCost params vm =
      (1 / 2 : ℝ) * convGenOpCost params vars₁ + (1 / 2 : ℝ) * convGenOpCost params vars₂ := by
    simp only [convGenOpCost_def, vm, add_convGen, smul_convGen, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcap_eq : genCapCost params vm =
      (1 / 2 : ℝ) * genCapCost params vars₁ + (1 / 2 : ℝ) * genCapCost params vars₂ := by
    simp only [genCapCost_def, vm, add_vreExp, smul_vreExp, add_convExp, smul_convExp,
      capMaintInv_half, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [lowerWelfare_def, lowerWelfare_def, lowerWelfare_def]
  change _ < (∑ n : N, ∑ t : Fin nT, ∑ s : S,
    params.prob s * demandSurplus params s t n (vm.demand s t n)) -
    convGenOpCost params vm - genCapCost params vm
  linarith [hgap_pos, hle_sum, hsum_gap, hop_eq, hcap_eq]

/-- Uniqueness of lower-level optimal demand under strictly positive scenario probabilities,
positive period durations, and strictly positive inverse-demand slopes. -/
theorem demand_eq_of_isLowerOptimal {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars₁ vars₂ : MarketVars N S E R I nT} (hprob : HasPosProbs params)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (h₁ : IsLowerOptimal params u vars₁) (h₂ : IsLowerOptimal params u vars₂) :
    vars₁.demand = vars₂.demand := by
  by_contra hne
  have hfeas : IsLowerFeasible params u ((1 / 2 : ℝ) • vars₁ + (1 / 2 : ℝ) • vars₂) :=
    convex_isLowerFeasible params u h₁.feasible h₂.feasible (by norm_num) (by norm_num)
      (by norm_num)
  have hgt := lowerWelfare_midpoint_gt_of_demand_ne hprob hhours hslope hne
  linarith [h₁.le_of_feasible hfeas, h₂.le_of_feasible hfeas]

/-- Uniqueness of lower-level equilibrium inverse-demand prices under strictly positive scenario
probabilities, positive period durations, and strictly positive inverse-demand slopes. -/
theorem invDemandPrice_eq_of_isLowerOptimal {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars₁ vars₂ : MarketVars N S E R I nT} (hprob : HasPosProbs params)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (h₁ : IsLowerOptimal params u vars₁) (h₂ : IsLowerOptimal params u vars₂)
    (s : S) (t : Fin nT) (n : N) :
    invDemandPrice params s t n (vars₁.demand s t n) =
      invDemandPrice params s t n (vars₂.demand s t n) := by
  rw [demand_eq_of_isLowerOptimal hprob hhours hslope h₁ h₂]

/-- Any two lower-level optimal dispatches under the same transmission plan achieve identical
lower-level welfare. -/
theorem lowerWelfare_eq_of_isLowerOptimal {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars₁ vars₂ : MarketVars N S E R I nT}
    (h₁ : IsLowerOptimal params u vars₁) (h₂ : IsLowerOptimal params u vars₂) :
    lowerWelfare params vars₁ = lowerWelfare params vars₂ :=
  le_antisymm (h₂.le_of_feasible h₁.feasible) (h₁.le_of_feasible h₂.feasible)

/-- Any two lower-level optimal dispatches under the same transmission plan achieve identical
upper-level welfare. -/
theorem upperWelfare_eq_of_isLowerOptimal {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars₁ vars₂ : MarketVars N S E R I nT}
    (h₁ : IsLowerOptimal params u vars₁) (h₂ : IsLowerOptimal params u vars₂) :
    upperWelfare params u vars₁ = upperWelfare params u vars₂ := by
  simp only [upperWelfare_def, lowerWelfare_eq_of_isLowerOptimal h₁ h₂]

/-- Uniqueness of equilibrium demand across all centralized planning optima under strictly positive
probabilities, positive period durations, and strictly positive inverse-demand slopes. -/
theorem demand_eq_of_isCentralOptimal {params : MarketParams N S E R I nT}
    {u₁ u₂ : TransmPlan N} {vars₁ vars₂ : MarketVars N S E R I nT} (hprob : HasPosProbs params)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (h₁ : IsCentralOptimal params u₁ vars₁) (h₂ : IsCentralOptimal params u₂ vars₂) :
    vars₁.demand = vars₂.demand := by
  by_contra hne
  let um : TransmPlan N := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂
  let vm : MarketVars N S E R I nT := (1 / 2 : ℝ) • vars₁ + (1 / 2 : ℝ) • vars₂
  have hfeas : IsCentralFeasible params um vm :=
    convex_isCentralFeasible params (x := (u₁, vars₁)) (y := (u₂, vars₂))
      h₁.feasible h₂.feasible (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  have hgt := lowerWelfare_midpoint_gt_of_demand_ne hprob hhours hslope hne
  have htr := transmCost_smul_add params (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1) u₁ u₂
  have hw₁ := h₁.le_of_feasible hfeas
  have hw₂ := h₂.le_of_feasible hfeas
  simp only [centralWelfare_eq_lowerWelfare_sub_transmCost] at hw₁ hw₂
  linarith

/-- Uniqueness of equilibrium demand across all bi-level optima under standing market
assumptions. -/
theorem demand_eq_of_isBilevelOptimal {params : MarketParams N S E R I nT}
    {u₁ u₂ : TransmPlan N} {vars₁ vars₂ : MarketVars N S E R I nT} (hprob : HasPosProbs params)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (hcost : HasNonnegMarketCosts params) (hcap : HasNonnegInitCaps params)
    (h₁ : IsBilevelOptimal params u₁ vars₁) (h₂ : IsBilevelOptimal params u₂ vars₂) :
    vars₁.demand = vars₂.demand :=
  demand_eq_of_isCentralOptimal hprob hhours hslope
    ((isCentralOptimal_iff_isBilevelOptimal hprob.nonneg hhours hslope hcost hcap).mpr h₁)
    ((isCentralOptimal_iff_isBilevelOptimal hprob.nonneg hhours hslope hcost hcap).mpr h₂)

/-- Uniqueness of equilibrium inverse-demand prices across all bi-level optima under standing
market assumptions. -/
theorem invDemandPrice_eq_of_isBilevelOptimal {params : MarketParams N S E R I nT}
    {u₁ u₂ : TransmPlan N} {vars₁ vars₂ : MarketVars N S E R I nT} (hprob : HasPosProbs params)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (hcost : HasNonnegMarketCosts params) (hcap : HasNonnegInitCaps params)
    (h₁ : IsBilevelOptimal params u₁ vars₁) (h₂ : IsBilevelOptimal params u₂ vars₂)
    (s : S) (t : Fin nT) (n : N) :
    invDemandPrice params s t n (vars₁.demand s t n) =
      invDemandPrice params s t n (vars₂.demand s t n) := by
  rw [demand_eq_of_isBilevelOptimal hprob hhours hslope hcost hcap h₁ h₂]

/-- Existence of a lower-level optimal dispatch whenever the lower-level feasible set is
nonempty under standing parameter assumptions. -/
theorem exists_isLowerOptimal_of_feasible {params : MarketParams N S E R I nT} {u : TransmPlan N}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hfeas : ∃ vars₀, IsLowerFeasible params u vars₀) :
    ∃ vars, IsLowerOptimal params u vars :=
  exists_isLowerMax_of_feasible hprob hhours hslope hcost hcap hfeas

/-- Unconditional existence of a lower-level optimal dispatch for any nonnegative transmission
plan under standing parameter assumptions. -/
theorem exists_isLowerOptimal {params : MarketParams N S E R I nT} {u : TransmPlan N}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (havail : HasUnitIntervalVREAvail params)
    (hramp : HasNonnegRampRates params) (hbud : HasNonnegBudgets params)
    (hu : ∀ n m, 0 ≤ u.lineExp n m) :
    ∃ vars, IsLowerOptimal params u vars :=
  exists_isLowerOptimal_of_feasible hprob hhours hslope hcost hcap
    ⟨0, isLowerFeasible_zero hhours hcap havail hramp hbud hu⟩

/-- Existence of a bi-level optimum given joint centralized feasibility under standing parameter
assumptions. -/
theorem exists_isBilevelOptimal_of_feasible {params : MarketParams N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (hfeas : ∃ u₀ vars₀, IsCentralFeasible params u₀ vars₀) :
    ∃ u vars, IsBilevelOptimal params u vars := by
  obtain ⟨u, vars, hcent⟩ :=
    exists_isCentralOptimal_of_feasible hprob hhours hslope hcost hcap hfeas
  exact ⟨u, vars, isBilevelOptimal_of_isCentralOptimal hcent⟩

/-- Unconditional existence of a bi-level optimum under standing parameter assumptions. -/
theorem exists_isBilevelOptimal {params : MarketParams N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (havail : HasUnitIntervalVREAvail params)
    (hramp : HasNonnegRampRates params) (hbud : HasNonnegBudgets params) :
    ∃ u vars, IsBilevelOptimal params u vars := by
  obtain ⟨u, vars, hcent⟩ :=
    exists_isCentralOptimal hprob hhours hslope hcost hcap havail hramp hbud
  exact ⟨u, vars, isBilevelOptimal_of_isCentralOptimal hcent⟩

/-- Unconditional existence of a single-level MPEC optimum `(u, vars, d)` under standing
parameter assumptions. -/
theorem exists_isMPECOptimal {params : MarketParams N S E R I nT}
    (hprob : ∀ s : S, 0 ≤ params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasPosDemandSlope params) (hcost : HasNonnegMarketCosts params)
    (hcap : HasNonnegInitCaps params) (havail : HasUnitIntervalVREAvail params)
    (hramp : HasNonnegRampRates params) (hbud : HasNonnegBudgets params) :
    ∃ u vars d, IsMPECOptimal params u vars d := by
  obtain ⟨u, vars, hbi⟩ :=
    exists_isBilevelOptimal hprob hhours hslope hcost hcap havail hramp hbud
  obtain ⟨d, hmpec⟩ :=
    (isBilevelOptimal_iff_exists_isMPECOptimal hprob hhours
      hslope.hasNonnegDemandSlope).mp hbi
  exact ⟨u, vars, d, hmpec⟩

end EquivalencesAndUniqueness

/-! ### 3. Nodal Pricing, Carbon-Tax Shutdown, and Non-Degenerate Witness -/

section MarketAnalysis

variable {N S E R I : Type*} {nT : ℕ}
  [Fintype N] [LinearOrder N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]

/-- Nodal market clearing: at a KKT point with positive scenario weight and positive demand,
the inverse-demand price equals the nodal power-balance shadow price divided by scenario weight. -/
theorem invDemandPrice_eq_theta_div_of_isLowerKKT_of_demand_pos
    {params : MarketParams N S E R I nT} {u : TransmPlan N} {vars : MarketVars N S E R I nT}
    {d : MarketDuals N S E R I nT} (hkkt : IsLowerKKT params u vars d) {s : S} {t : Fin nT}
    {n : N} (hprob : 0 < params.prob s) (hq : 0 < vars.demand s t n) :
    invDemandPrice params s t n (vars.demand s t n) = d.theta s t n / params.prob s := by
  have hlam : d.lamDemand s t n = 0 :=
    (mul_eq_zero.mp (hkkt.compSlack.comp_demand s t n)).resolve_right hq.ne'
  have hstat := hkkt.stat.stat_demand s t n
  rw [hlam, sub_zero] at hstat
  exact eq_div_of_mul_eq hprob.ne' (by linarith)

/-- Uncongested shadow-price equalization: if the flow on ordered line `n < m` lies strictly
inside its capacity bounds, the nodal shadow prices at `n` and `m` coincide. -/
theorem theta_eq_of_uncongested_lt_of_isLowerKKT {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) {s : S} {t : Fin nT} {n m : N} (hnm : n < m)
    (hlo : -(params.hours t * lineTotalCap params u n m) < vars.flow s t n m)
    (hhi : vars.flow s t n m < params.hours t * lineTotalCap params u n m) :
    d.theta s t n = d.theta s t m := by
  have hbu := (mul_eq_zero.mp (hkkt.compSlack.comp_flowUpper s t n m)).resolve_right
    (sub_ne_zero.mpr hhi.ne)
  have hbl := (mul_eq_zero.mp (hkkt.compSlack.comp_flowLower s t n m)).resolve_right
    (by linarith)
  linarith [hkkt.stat.stat_flow_lt s t hnm]

/-- Uncongested nodal market-price equalization: under positive scenario weight, uncongested line
`n < m`, and strictly positive demand at both endpoints, inverse-demand prices at `n` and `m`
coincide. -/
theorem invDemandPrice_eq_of_uncongested_lt_of_isLowerKKT {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) {s : S} {t : Fin nT} {n m : N} (hnm : n < m)
    (hprob : 0 < params.prob s) (hqn : 0 < vars.demand s t n) (hqm : 0 < vars.demand s t m)
    (hlo : -(params.hours t * lineTotalCap params u n m) < vars.flow s t n m)
    (hhi : vars.flow s t n m < params.hours t * lineTotalCap params u n m) :
    invDemandPrice params s t n (vars.demand s t n) =
      invDemandPrice params s t m (vars.demand s t m) := by
  rw [invDemandPrice_eq_theta_div_of_isLowerKKT_of_demand_pos hkkt hprob hqn,
    invDemandPrice_eq_theta_div_of_isLowerKKT_of_demand_pos hkkt hprob hqm,
    theta_eq_of_uncongested_lt_of_isLowerKKT hkkt hnm hlo hhi]

private lemma theta_le_of_step {params : MarketParams N S E R I nT} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) (hhours : HasPositiveHours params)
    (hcap : HasNonnegInitCaps params) (hu : ∀ a b, 0 ≤ u.lineExp a b) (s : S) (t : Fin nT)
    {a b : N} (hstep : (a < b ∧ 0 < vars.flow s t a b) ∨ (b < a ∧ vars.flow s t b a < 0)) :
    d.theta s t a ≤ d.theta s t b := by
  rcases hstep with ⟨hab, hpos⟩ | ⟨hba, hneg⟩
  · have hcap_nn : 0 ≤ params.hours t * lineTotalCap params u a b := by
      rw [lineTotalCap_def]
      exact mul_nonneg (hhours.pos t).le (add_nonneg (hcap.lineInitCap_nonneg a b) (hu a b))
    have hbl := (mul_eq_zero.mp (hkkt.compSlack.comp_flowLower s t a b)).resolve_right
      (by linarith)
    linarith [hkkt.stat.stat_flow_lt s t hab, hkkt.dualNonneg.betaFlowUpper_nonneg s t a b]
  · have hcap_nn : 0 ≤ params.hours t * lineTotalCap params u b a := by
      rw [lineTotalCap_def]
      exact mul_nonneg (hhours.pos t).le (add_nonneg (hcap.lineInitCap_nonneg b a) (hu b a))
    have hbu := (mul_eq_zero.mp (hkkt.compSlack.comp_flowUpper s t b a)).resolve_right
      (by linarith)
    linarith [hkkt.stat.stat_flow_lt s t hba, hkkt.dualNonneg.betaFlowLower_nonneg s t b a]

private lemma sum_netOutflow_reach_nonpos (f : N → N → ℝ) (n₀ : N) (U : Finset N)
    (hU : ∀ m, m ∈ U ↔
      Relation.ReflTransGen (fun a b ↦ (a < b ∧ 0 < f a b) ∨ (b < a ∧ f b a < 0)) n₀ m) :
    ∑ m ∈ U, netOutflow f m ≤ 0 := by
  classical
  let Uc : Finset N := Finset.univ \ U
  have hpart (g : N → ℝ) : (∑ k : N, g k) = (∑ k ∈ U, g k) + (∑ k ∈ Uc, g k) := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ U)]
  have hsplit : ∑ m ∈ U, netOutflow f m =
      ∑ m ∈ U, ∑ k ∈ Uc, ((if m < k then f m k else 0) - if k < m then f k m else 0) := by
    simp only [netOutflow_eq_ite, Finset.sum_sub_distrib]
    have h1 := Finset.sum_congr rfl (fun m (_ : m ∈ U) ↦ hpart (fun k ↦ if m < k then f m k else 0))
    have h2 := Finset.sum_congr rfl (fun m (_ : m ∈ U) ↦ hpart (fun k ↦ if k < m then f k m else 0))
    simp only [Finset.sum_add_distrib] at h1 h2
    have hcancel : (∑ m ∈ U, ∑ k ∈ U, if m < k then f m k else 0) =
        ∑ m ∈ U, ∑ k ∈ U, if k < m then f k m else 0 := Finset.sum_comm
    have hs : (∑ m ∈ U, ∑ k ∈ Uc, if m < k then f m k else 0) -
        (∑ m ∈ U, ∑ k ∈ Uc, if k < m then f k m else 0) =
        ∑ m ∈ U, ∑ k ∈ Uc, ((if m < k then f m k else 0) - if k < m then f k m else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
    linarith
  rw [hsplit]
  refine Finset.sum_nonpos fun m hm ↦ Finset.sum_nonpos fun k hk ↦ ?_
  have hm_reach := (hU m).mp hm
  have hk_not : ¬ Relation.ReflTransGen
      (fun a b ↦ (a < b ∧ 0 < f a b) ∨ (b < a ∧ f b a < 0)) n₀ k :=
    fun hr ↦ (Finset.mem_sdiff.mp hk).2 ((hU k).mpr hr)
  by_cases hmk : m < k
  · simp [hmk, not_lt.mpr hmk.le, not_lt.mp fun hp ↦ hk_not (hm_reach.tail (Or.inl ⟨hmk, hp⟩))]
  · by_cases hkm : k < m
    · simp [hmk, hkm, not_lt.mp fun hn ↦ hk_not (hm_reach.tail (Or.inr ⟨hkm, hn⟩))]
    · simp [hmk, hkm]

private lemma sum_Icc_ramp_nonneg {params : MarketParams N S E R I nT} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) (s : S) (n₀ : N) (i₀ : I) (e₀ : E) {t₁ t₂ : Fin nT}
    (ht12 : t₁ ≤ t₂) (hdown : 0 < t₁.val → d.betaRampDown s t₁ n₀ i₀ e₀ = 0)
    (hup : ∀ ht : t₂.val + 1 < nT, d.betaRampUp s ⟨t₂.val + 1, ht⟩ n₀ i₀ e₀ = 0) :
    0 ≤ ∑ t ∈ Finset.Icc t₁ t₂,
      ((if 0 < t.val then d.betaRampUp s t n₀ i₀ e₀ - d.betaRampDown s t n₀ i₀ e₀ else 0) +
       (if ht1 : t.val + 1 < nT then -d.betaRampUp s ⟨t.val + 1, ht1⟩ n₀ i₀ e₀ +
         d.betaRampDown s ⟨t.val + 1, ht1⟩ n₀ i₀ e₀ else 0)) := by
  let w : ℕ → ℝ := fun k ↦ if hk : k < nT then
    if 0 < k then d.betaRampUp s ⟨k, hk⟩ n₀ i₀ e₀ - d.betaRampDown s ⟨k, hk⟩ n₀ i₀ e₀ else 0 else 0
  have hterm (t : Fin nT) :
      (if 0 < t.val then d.betaRampUp s t n₀ i₀ e₀ - d.betaRampDown s t n₀ i₀ e₀ else 0) +
        (if ht1 : t.val + 1 < nT then -d.betaRampUp s ⟨t.val + 1, ht1⟩ n₀ i₀ e₀ +
          d.betaRampDown s ⟨t.val + 1, ht1⟩ n₀ i₀ e₀ else 0) = w t.val - w (t.val + 1) := by
    simp only [w, t.isLt, ↓reduceDIte, Nat.succ_pos, ↓reduceIte]; split_ifs <;> ring
  have hbij : (∑ t ∈ Finset.Icc t₁ t₂, (w t.val - w (t.val + 1))) =
      ∑ k ∈ Finset.Icc t₁.val t₂.val, (w k - w (k + 1)) :=
    Finset.sum_bij (fun t _ ↦ t.val)
      (fun _ ht ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Icc.mp hk).2.trans_lt t₂.isLt⟩,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have htelesc : ∀ a b : ℕ, a ≤ b →
      (∑ k ∈ Finset.Icc a b, (w k - w (k + 1))) = w a - w (b + 1) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  simp_rw [hterm]; rw [hbij, htelesc t₁.val t₂.val ht12]
  have hw1 : 0 ≤ w t₁.val := by
    by_cases h0 : 0 < t₁.val
    · simp [w, t₁.isLt, h0, hdown h0, hkkt.dualNonneg.betaRampUp_nonneg s t₁ n₀ i₀ e₀]
    · simp [w, t₁.isLt, h0]
  have hw2 : w (t₂.val + 1) ≤ 0 := by
    by_cases hlt : t₂.val + 1 < nT
    · simp [w, hlt, hup hlt, hkkt.dualNonneg.betaRampDown_nonneg s ⟨t₂.val + 1, hlt⟩ n₀ i₀ e₀]
    · simp [w, hlt]
  linarith

private lemma theta_lt_of_convGen_pos {params : MarketParams N S E R I nT} {u : TransmPlan N}
    {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) {s : S} {n₀ : N} {i₀ : I} {e₀ : E} {t : Fin nT}
    (hprob : 0 < params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasNonnegDemandSlope params) (hcap : HasNonnegInitCaps params)
    (hu : ∀ a b, 0 ≤ u.lineExp a b) (ht_pos : 0 < vars.convGen s t n₀ i₀ e₀)
    (hgt : ∀ m : N,
      params.demandIntercept s t m < params.convOpCost n₀ i₀ e₀ + params.carbonTax e₀) :
    d.theta s t n₀ < params.prob s * (params.convOpCost n₀ i₀ e₀ + params.carbonTax e₀) := by
  classical
  let step : N → N → Prop :=
    fun a b ↦ (a < b ∧ 0 < vars.flow s t a b) ∨ (b < a ∧ vars.flow s t b a < 0)
  let U : Finset N := Finset.univ.filter (Relation.ReflTransGen step n₀)
  have hn0_U : n₀ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have htheta_reach : ∀ m, Relation.ReflTransGen step n₀ m → d.theta s t n₀ ≤ d.theta s t m := by
    intro m hr
    induction hr with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (theta_le_of_step hkkt hhours hcap hu s t hstep)
  have hsum_bal : (∑ m ∈ U, vars.demand s t m) + ∑ m ∈ U, netOutflow (vars.flow s t) m =
      ∑ m ∈ U, ∑ i : I, ((∑ e : E, vars.convGen s t m i e) + ∑ r : R, vars.vreGen s t m i r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ isPowerBalance_eq_add hkkt.feasible.powerBalance s t m
  have hnn := hkkt.feasible.primalNonneg
  have hgen_pos : 0 < ∑ m ∈ U, ∑ i : I,
      ((∑ e : E, vars.convGen s t m i e) + ∑ r : R, vars.vreGen s t m i r) := by
    have h1 : (∑ i : I, ((∑ e : E, vars.convGen s t n₀ i e) +
        ∑ r : R, vars.vreGen s t n₀ i r)) ≤ ∑ m ∈ U, ∑ i : I,
        ((∑ e : E, vars.convGen s t m i e) + ∑ r : R, vars.vreGen s t m i r) :=
      Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ add_nonneg
        (Finset.sum_nonneg (s := Finset.univ) fun e _ ↦ hnn.convGen_nonneg s t m i e)
        (Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ hnn.vreGen_nonneg s t m i r)) hn0_U
    have h2 : ((∑ e : E, vars.convGen s t n₀ i₀ e) + ∑ r : R, vars.vreGen s t n₀ i₀ r) ≤
        ∑ i : I, ((∑ e : E, vars.convGen s t n₀ i e) + ∑ r : R, vars.vreGen s t n₀ i r) :=
      Finset.single_le_sum (fun i _ ↦ add_nonneg
        (Finset.sum_nonneg (s := Finset.univ) fun e _ ↦ hnn.convGen_nonneg s t n₀ i e)
        (Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ hnn.vreGen_nonneg s t n₀ i r))
        (Finset.mem_univ i₀)
    have h3 : vars.convGen s t n₀ i₀ e₀ ≤ ∑ e : E, vars.convGen s t n₀ i₀ e :=
      Finset.single_le_sum (fun e _ ↦ hnn.convGen_nonneg s t n₀ i₀ e) (Finset.mem_univ e₀)
    have h4 : 0 ≤ ∑ r : R, vars.vreGen s t n₀ i₀ r :=
      Finset.sum_nonneg fun r _ ↦ hnn.vreGen_nonneg s t n₀ i₀ r
    linarith
  have hflow_le := sum_netOutflow_reach_nonpos (vars.flow s t) n₀ U (fun m ↦ by simp [U, step])
  obtain ⟨m, hmU, hm_pos⟩ : ∃ m ∈ U, 0 < vars.demand s t m := by
    by_contra hno; push Not at hno; linarith [Finset.sum_nonpos fun m hm ↦ hno m hm]
  have htheta_m :
      d.theta s t m = params.prob s * invDemandPrice params s t m (vars.demand s t m) := by
    rw [invDemandPrice_eq_theta_div_of_isLowerKKT_of_demand_pos hkkt hprob hm_pos]
    field_simp [hprob.ne']
  have hp_le : invDemandPrice params s t m (vars.demand s t m) ≤ params.demandIntercept s t m := by
    rw [invDemandPrice_def]
    linarith [mul_nonneg (hslope.nonneg s t m) (div_nonneg hm_pos.le (hhours.pos t).le)]
  calc d.theta s t n₀ ≤ d.theta s t m := htheta_reach m (Finset.mem_filter.mp hmU).2
    _ = params.prob s * invDemandPrice params s t m (vars.demand s t m) := htheta_m
    _ ≤ params.prob s * params.demandIntercept s t m := mul_le_mul_of_nonneg_left hp_le hprob.le
    _ < params.prob s * (params.convOpCost n₀ i₀ e₀ + params.carbonTax e₀) :=
        mul_lt_mul_of_pos_left (hgt m) hprob

/-- Carbon-tax shutdown theorem: if the marginal conventional generation cost plus carbon tax
strictly exceeds every nodal demand intercept in scenario `s`, then conventional generation
vanishes identically across all time periods in that scenario at any lower-level KKT point. -/
theorem convGen_eq_zero_of_carbonTax_gt_intercept {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} {d : MarketDuals N S E R I nT}
    (hkkt : IsLowerKKT params u vars d) {s : S} {n₀ : N} {i₀ : I} {e₀ : E}
    (hprob : 0 < params.prob s) (hhours : HasPositiveHours params)
    (hslope : HasNonnegDemandSlope params) (hcap : HasNonnegInitCaps params)
    (hramp : HasNonnegRampRates params) (hu : ∀ a b, 0 ≤ u.lineExp a b)
    (hgt : ∀ t : Fin nT, ∀ m : N,
      params.demandIntercept s t m < params.convOpCost n₀ i₀ e₀ + params.carbonTax e₀) :
    ∀ t : Fin nT, vars.convGen s t n₀ i₀ e₀ = 0 := by
  classical
  by_contra hne; push Not at hne; obtain ⟨tStar, htStar⟩ := hne
  let Tpos : Finset (Fin nT) := Finset.univ.filter fun t ↦ 0 < vars.convGen s t n₀ i₀ e₀
  have hTpos_ne : Tpos.Nonempty := ⟨tStar, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_of_le_of_ne (hkkt.feasible.primalNonneg.convGen_nonneg s tStar n₀ i₀ e₀) htStar.symm⟩⟩
  let t₂ : Fin nT := Tpos.max' hTpos_ne
  have ht2_pos : 0 < vars.convGen s t₂ n₀ i₀ e₀ :=
    (Finset.mem_filter.mp (Finset.max'_mem Tpos hTpos_ne)).2
  let A : Finset (Fin nT) := (Finset.Iic t₂).filter fun t ↦ ¬ 0 < vars.convGen s t n₀ i₀ e₀
  have hblock : ∃ t₁ : Fin nT, t₁ ≤ t₂ ∧ (∀ t ∈ Finset.Icc t₁ t₂, 0 < vars.convGen s t n₀ i₀ e₀) ∧
      ∀ ht : 0 < t₁.val,
        vars.convGen s ⟨t₁.val - 1, (Nat.sub_lt ht zero_lt_one).trans t₁.isLt⟩ n₀ i₀ e₀ = 0 := by
    by_cases hAne : A.Nonempty
    · let tp := A.max' hAne; have htp_mem := Finset.max'_mem A hAne
      have htp_zero : vars.convGen s tp n₀ i₀ e₀ = 0 :=
        le_antisymm (not_lt.mp (Finset.mem_filter.mp htp_mem).2)
          (hkkt.feasible.primalNonneg.convGen_nonneg s tp n₀ i₀ e₀)
      have htp_lt : tp < t₂ := lt_of_le_of_ne (Finset.mem_Iic.mp (Finset.mem_filter.mp htp_mem).1)
        fun heq ↦ by rw [← heq] at ht2_pos; exact (Finset.mem_filter.mp htp_mem).2 ht2_pos
      refine ⟨⟨tp.val + 1, lt_of_le_of_lt htp_lt t₂.isLt⟩, htp_lt, fun t ht ↦ ?_,
        fun _ ↦ by simpa using htp_zero⟩
      by_contra hnot
      exact (Finset.le_max' A t (Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (Finset.mem_Icc.mp ht).2, hnot⟩)).not_gt
        (lt_of_lt_of_le (Nat.lt_succ_self tp.val) (Finset.mem_Icc.mp ht).1)
    · refine ⟨⟨0, Nat.zero_lt_of_lt t₂.isLt⟩, show (⟨0, Nat.zero_lt_of_lt t₂.isLt⟩ : Fin nT) ≤ t₂
        from Nat.zero_le _, fun t ht ↦ ?_, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0)⟩
      by_contra hnot; exact hAne ⟨t, Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (Finset.mem_Icc.mp ht).2, hnot⟩⟩
  obtain ⟨t₁, ht12, hIcc_pos, ht1_prev_zero⟩ := hblock
  have hdown : ∀ ht : 0 < t₁.val, d.betaRampDown s t₁ n₀ i₀ e₀ = 0 := fun ht ↦ by
    have hcomp := hkkt.compSlack.comp_rampDown s t₁ ht n₀ i₀ e₀
    have hprev := ht1_prev_zero ht
    have ht1_pos := hIcc_pos t₁ (Finset.mem_Icc.mpr ⟨le_rfl, ht12⟩)
    have hrate : 0 ≤ params.hours t₁ * params.rampDownRate n₀ i₀ e₀ *
        (params.convInitCap n₀ i₀ e₀ + vars.convExp n₀ i₀ e₀) :=
      mul_nonneg (mul_nonneg (hhours.pos t₁).le (hramp.rampDownRate_nonneg n₀ i₀ e₀))
        (add_nonneg (hcap.convInitCap_nonneg n₀ i₀ e₀)
          (hkkt.feasible.primalNonneg.convExp_nonneg n₀ i₀ e₀))
    exact (mul_eq_zero.mp hcomp).resolve_right (by linarith)
  have hup : ∀ ht : t₂.val + 1 < nT, d.betaRampUp s ⟨t₂.val + 1, ht⟩ n₀ i₀ e₀ = 0 := fun ht ↦ by
    let tn : Fin nT := ⟨t₂.val + 1, ht⟩
    have hcomp := hkkt.compSlack.comp_rampUp s tn (Nat.succ_pos _) n₀ i₀ e₀
    have htn_zero : vars.convGen s tn n₀ i₀ e₀ = 0 := by
      by_contra hnz
      exact (Nat.lt_succ_self t₂.val).not_ge (Finset.le_max' Tpos tn (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (hkkt.feasible.primalNonneg.convGen_nonneg s tn n₀ i₀ e₀)
          (Ne.symm hnz)⟩))
    have hprev_eq : (⟨tn.val - 1, (Nat.sub_lt (Nat.succ_pos _) zero_lt_one).trans tn.isLt⟩ :
        Fin nT) = t₂ := Fin.ext (by simp [tn])
    rw [htn_zero, hprev_eq] at hcomp
    have hrate : 0 ≤ params.hours tn * params.rampUpRate n₀ i₀ e₀ *
        (params.convInitCap n₀ i₀ e₀ + vars.convExp n₀ i₀ e₀) :=
      mul_nonneg (mul_nonneg (hhours.pos tn).le (hramp.rampUpRate_nonneg n₀ i₀ e₀))
        (add_nonneg (hcap.convInitCap_nonneg n₀ i₀ e₀)
          (hkkt.feasible.primalNonneg.convExp_nonneg n₀ i₀ e₀))
    exact (mul_eq_zero.mp hcomp).resolve_right (by linarith)
  have hsum_zero : ∑ t ∈ Finset.Icc t₁ t₂,
      (params.prob s * (params.convOpCost n₀ i₀ e₀ + params.carbonTax e₀) - d.theta s t n₀ +
        d.betaConvCap s t n₀ i₀ e₀ +
        ((if 0 < t.val then d.betaRampUp s t n₀ i₀ e₀ - d.betaRampDown s t n₀ i₀ e₀ else 0) +
         (if ht1 : t.val + 1 < nT then -d.betaRampUp s ⟨t.val + 1, ht1⟩ n₀ i₀ e₀ +
           d.betaRampDown s ⟨t.val + 1, ht1⟩ n₀ i₀ e₀ else 0)) - d.lamConvGen s t n₀ i₀ e₀) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by linarith [hkkt.stat.stat_convGen s t n₀ i₀ e₀]
  have hsum_lam : ∑ t ∈ Finset.Icc t₁ t₂, d.lamConvGen s t n₀ i₀ e₀ = 0 := Finset.sum_eq_zero
    fun t ht ↦ (mul_eq_zero.mp (hkkt.compSlack.comp_convGen s t n₀ i₀ e₀)).resolve_right
      (hIcc_pos t ht).ne'
  have hsum_diff_pos := Finset.sum_pos
    (fun t ht ↦ sub_pos.mpr
      (theta_lt_of_convGen_pos hkkt hprob hhours hslope hcap hu (hIcc_pos t ht) (hgt t)))
    ⟨t₁, Finset.mem_Icc.mpr ⟨le_rfl, ht12⟩⟩
  have hsum_cap_nn : 0 ≤ ∑ t ∈ Finset.Icc t₁ t₂, d.betaConvCap s t n₀ i₀ e₀ :=
    Finset.sum_nonneg fun t _ ↦ hkkt.dualNonneg.betaConvCap_nonneg s t n₀ i₀ e₀
  have hsum_ramp_nn := sum_Icc_ramp_nonneg hkkt s n₀ i₀ e₀ ht12 hdown hup
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_zero hsum_ramp_nn hsum_diff_pos
  linarith

/-- Carbon-tax stability above shutdown: if an optimal centralized solution uses zero conventional
generation everywhere, raising the carbon tax componentwise preserves centralized optimality,
bi-level optimality, and optimal welfare. -/
theorem optimal_stable_above_zero_convGen_carbonTax {params : MarketParams N S E R I nT}
    {u : TransmPlan N} {vars : MarketVars N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hopt : IsCentralOptimal params u vars) (hzero : ∀ s t n i e, vars.convGen s t n i e = 0)
    {tax' : E → ℝ} (htax : ∀ e : E, params.carbonTax e ≤ tax' e) :
    IsCentralOptimal (withCarbonTax tax' params) u vars ∧
      IsBilevelOptimal (withCarbonTax tax' params) u vars ∧
      centralWelfare (withCarbonTax tax' params) u vars = centralWelfare params u vars := by
  have hfeas_iff (u' : TransmPlan N) (v' : MarketVars N S E R I nT) :
      IsCentralFeasible (withCarbonTax tax' params) u' v' ↔ IsCentralFeasible params u' v' := by
    simp [isCentralFeasible_iff, isUpperFeasible_iff, isTransmBudgetFeas_iff, isLowerFeasible_iff,
      isGenBudgetFeas_iff, isVRECapBound_iff, isConvCapBound_iff, isRampUpBound_iff,
      isRampDownBound_iff, isFlowBound_iff, lineTotalCap_def]
  have hw_eq :
      centralWelfare (withCarbonTax tax' params) u vars = centralWelfare params u vars := by
    simp [centralWelfare_def, demandSurplus_def, hzero]
  have hw_le (u' : TransmPlan N) (v' : MarketVars N S E R I nT)
      (hnn : ∀ s t n i e, 0 ≤ v'.convGen s t n i e) :
      centralWelfare (withCarbonTax tax' params) u' v' ≤ centralWelfare params u' v' := by
    simp only [centralWelfare_eq_lowerWelfare_sub_transmCost, lowerWelfare_def, convGenOpCost_def,
      genCapCost_def, transmCost_def, demandSurplus_def, withCarbonTax_hours, withCarbonTax_prob,
      withCarbonTax_demandSlope, withCarbonTax_demandIntercept, withCarbonTax_convOpCost,
      withCarbonTax_carbonTax, withCarbonTax_vreMaintCost, withCarbonTax_vreInitCap,
      withCarbonTax_vreInvCost, withCarbonTax_convMaintCost, withCarbonTax_convInitCap,
      withCarbonTax_convInvCost, withCarbonTax_lineMaintCost, withCarbonTax_lineInitCap,
      withCarbonTax_lineInvCost]
    have hcost_le : ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s * ∑ i : I, ∑ e : E,
          (params.convOpCost n i e + params.carbonTax e) * v'.convGen s t n i e ≤
        ∑ n : N, ∑ t : Fin nT, ∑ s : S, params.prob s * ∑ i : I, ∑ e : E,
          (params.convOpCost n i e + tax' e) * v'.convGen s t n i e :=
      Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun e _ ↦
          mul_le_mul_of_nonneg_right (by gcongr; exact htax e) (hnn s t n i e)) (hprob s)
    linarith
  have hc_opt : IsCentralOptimal (withCarbonTax tax' params) u vars := by
    refine ⟨(hfeas_iff u vars).mpr hopt.feasible, fun u' v' hv' ↦ ?_⟩
    have hv := (hfeas_iff u' v').mp hv'
    exact (hw_le u' v' hv.lower.primalNonneg.convGen_nonneg).trans
      ((hopt.le_of_feasible hv).trans_eq hw_eq.symm)
  exact ⟨hc_opt, isBilevelOptimal_of_isCentralOptimal hc_opt, hw_eq⟩

/-- Monotonicity of bi-level optimal welfare with respect to transmission and generation
expansion budgets under standing market assumptions. -/
theorem upperWelfare_le_of_budget_mono {params : MarketParams N S E R I nT}
    {teb₁ teb₂ : ℝ} {geb₁ geb₂ : I → ℝ} {u₁ u₂ : TransmPlan N}
    {vars₁ vars₂ : MarketVars N S E R I nT} (hprob : ∀ s : S, 0 ≤ params.prob s)
    (hhours : HasPositiveHours params) (hslope : HasPosDemandSlope params)
    (hcost : HasNonnegMarketCosts params) (hcap : HasNonnegInitCaps params)
    (hteb : teb₁ ≤ teb₂) (hgeb : ∀ i : I, geb₁ i ≤ geb₂ i)
    (h₁ : IsBilevelFeasible (withBudgets teb₁ geb₁ params) u₁ vars₁)
    (h₂ : IsBilevelOptimal (withBudgets teb₂ geb₂ params) u₂ vars₂) :
    upperWelfare params u₁ vars₁ ≤ upperWelfare params u₂ vars₂ := by
  have hc₂ : IsCentralOptimal (withBudgets teb₂ geb₂ params) u₂ vars₂ :=
    (isCentralOptimal_iff_isBilevelOptimal (by simpa using hprob) (by simpa using hhours)
      (by simpa using hslope) (by simpa using hcost) (by simpa using hcap)).mpr h₂
  rw [upperWelfare_eq_centralWelfare, upperWelfare_eq_centralWelfare]
  exact centralWelfare_le_of_budget_mono hteb hgeb ⟨h₁.upper, h₁.lowerOptimal.feasible⟩ hc₂

end MarketAnalysis

section MixSummary

variable {N S E R I : Type*} {nT : ℕ}
  [Fintype N] [Fintype S] [Fintype E] [Fintype R] [Fintype I]

/-- When conventional generation vanishes everywhere and VRE generation is positive, the VRE
generation share equals `1`. -/
theorem vreShare_eq_one_of_convGen_zero {vars : MarketVars N S E R I nT}
    (hzero : ∀ s t n i e, vars.convGen s t n i e = 0) (hpos : 0 < totalVREGen vars) :
    vreShare vars = 1 := by
  have hconv : totalConvGen vars = 0 := by simp [totalConvGen_def, hzero]
  rw [vreShare_def, totalGen_def, hconv, zero_add, div_self hpos.ne']

end MixSummary

/-- Non-degenerate two-node bi-level and MPEC optimal witness reusing
`exists_central_optimal_and_expansion_gain_fin2`. -/
theorem exists_bilevel_mpec_optimal_witness_fin2 :
    ∃ (params : MarketParams (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2)
      (uStar : TransmPlan (Fin 2)) (varsStar : MarketVars (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2)
      (dualsStar : MarketDuals (Fin 2) (Fin 1) (Fin 1) (Fin 1) (Fin 1) 2),
      HasPosProbs params ∧ HasPositiveHours params ∧ HasPosDemandSlope params ∧
      HasNonnegMarketCosts params ∧ HasNonnegInitCaps params ∧ HasSymmetricLines params ∧
      HasUnitIntervalVREAvail params ∧ HasNonnegRampRates params ∧ HasNonnegBudgets params ∧
      IsProbDist params.prob ∧ 0 < uStar.lineExp 0 1 ∧ 0 < varsStar.flow 0 0 0 1 ∧
      0 < varsStar.convGen 0 0 0 0 0 ∧ 0 < varsStar.vreGen 0 0 0 0 0 ∧
      IsBilevelOptimal params uStar varsStar ∧ IsMPECOptimal params uStar varsStar dualsStar := by
  obtain ⟨params, uStar, varsStar, hprob, hhours, hslope, hcost, hcap, hsymm, havail, hramp, hbud,
    hdist, hu_pos, hf_pos, hcg_pos, hvg_pos, hcent, _⟩ :=
    exists_central_optimal_and_expansion_gain_fin2
  have hbi : IsBilevelOptimal params uStar varsStar := isBilevelOptimal_of_isCentralOptimal hcent
  obtain ⟨dualsStar, hmpec⟩ := (isBilevelOptimal_iff_exists_isMPECOptimal
    hprob.nonneg hhours hslope.hasNonnegDemandSlope).mp hbi
  exact ⟨params, uStar, varsStar, dualsStar, hprob, hhours, hslope, hcost, hcap, hsymm, havail,
    hramp, hbud, hdist, hu_pos, hf_pos, hcg_pos, hvg_pos, hbi, hmpec⟩

end Papers.arxiv_2302_10562
