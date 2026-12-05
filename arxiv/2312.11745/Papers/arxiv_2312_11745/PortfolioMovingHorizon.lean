module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babooshka Shavazipour, Theodor J. Stewart,
   "A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive
   robust decision-making under deep uncertainty", arXiv:2312.11745,
   https://arxiv.org/abs/2312.11745, DOI: https://doi.org/10.1016/j.omega.2025.103405. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11745.PortfolioModel
public import Papers.arxiv_2312_11745.MovingHorizon

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Portfolio Moving-Horizon and RGP Models

Formalization of the `2 × 2`-stage moving-horizon sequential portfolio submodels, aspiration
goal tables, reference-point goal
programming (RGP) LP scalarizations, concrete LP
efficiency witness, and sign-reversal counterexample of Babooshka Shavazipour and Theodor J.
Stewart, *A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive
robust decision-making under deep uncertainty* (`arXiv:2312.11745`,
`main.tex`), verified in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_11745.IsPortfolioSubproblemFeasible`,
  `Papers.arxiv_2312_11745.IsPortfolioSubproblemBoundedFeasible`,
  `Papers.arxiv_2312_11745.MovingHorizonPortfolioStrategy`,
  `Papers.arxiv_2312_11745.MovingHorizonPortfolioStrategy.toThreeStagePortfolioDecision`,
  `Papers.arxiv_2312_11745.IsMovingHorizonPortfolioFeasible`,
  `Papers.arxiv_2312_11745.IsMovingHorizonPortfolioBoundedFeasible`,
  `Papers.arxiv_2312_11745.isMovingHorizonPortfolioFeasible_iff_exists_threeStage`,
  `Papers.arxiv_2312_11745.isThreeStagePortfolioFeasible_toThreeStagePortfolioDecision`.
- `Papers.arxiv_2312_11745.stageZeroPortfolioGoal`,
  `Papers.arxiv_2312_11745.stageZeroPortfolioGoal_remained_unattainable`,
  `Papers.arxiv_2312_11745.twoStagePortfolioGoals`,
  `Papers.arxiv_2312_11745.stageTwoStateGoal`,
  `Papers.arxiv_2312_11745.threeStagePortfolioGoals`.
- `Papers.arxiv_2312_11745.IsThreeStagePortfolioRgpFeasible`,
  `Papers.arxiv_2312_11745.threeStagePortfolioRgpObj`,
  `Papers.arxiv_2312_11745.isMaxEfficient_of_isMinOn_threeStagePortfolioRgp`,
  `Papers.arxiv_2312_11745.IsTwoStagePortfolioRgpFeasible`,
  `Papers.arxiv_2312_11745.IsTwoStageTerminalPortfolioRgpFeasible`,
  `Papers.arxiv_2312_11745.twoStagePortfolioRgpObj`,
  `Papers.arxiv_2312_11745.isMaxEfficient_of_isMinOn_twoStagePortfolioRgp`,
  `Papers.arxiv_2312_11745.isMaxEfficient_of_isMinOn_twoStageTerminalPortfolioRgp`,
  `Papers.arxiv_2312_11745.twoStageTerminalPortfolioRgpOpt`,
  `Papers.arxiv_2312_11745.isMaxEfficient_twoStageTerminalPortfolioRgpOpt`.
- `Papers.arxiv_2312_11745.goodPortfolioDecision`,
  `Papers.arxiv_2312_11745.dominatedPortfolioDecision`,
  `Papers.arxiv_2312_11745.goodPortfolio_stronglyMaxDominates_dominated`,
  `Papers.arxiv_2312_11745.portfolio_wrongSign_rgp_prefers_dominated`.

## Source correspondence

- `\label{fig:e3scenarios1}` (`main.tex` lines 872–890): `IsPortfolioSubproblemFeasible`,
  `IsPortfolioSubproblemBoundedFeasible`, `MovingHorizonPortfolioStrategy`,
  `IsMovingHorizonPortfolioFeasible`, `IsMovingHorizonPortfolioBoundedFeasible`,
  `isMovingHorizonPortfolioFeasible_iff_exists_threeStage`.
- `\label{tab:goals}` (`main.tex` lines 848–870): `stageZeroPortfolioGoal`,
  `stageZeroPortfolioGoal_remained_unattainable`, `twoStagePortfolioGoals`, `stageTwoStateGoal`,
  `threeStagePortfolioGoals`.
- `\label{3sRGP}`, `\label{eq:e32sGP}` (`main.tex` lines
  1272–1362): `IsThreeStagePortfolioRgpFeasible`, `IsTwoStagePortfolioRgpFeasible`,
  `IsTwoStageTerminalPortfolioRgpFeasible`, `twoStageTerminalPortfolioRgpOpt`,
  `goodPortfolioDecision`, `dominatedPortfolioDecision`,
  `portfolio_wrongSign_rgp_prefers_dominated`.

## Formalization Notes

- `\label{eq:e33sGP}` line 1283 and `\label{eq:e32sGP}` line 1333: print minimization equality
  `Z - \delta = g` (and `z - \delta = g`) rather than maximization shortfall `Z + \delta = g`;
  `portfolio_wrongSign_rgp_prefers_dominated` witnesses a strictly dominated wrong-sign optimum.
-/

@[expose] public section

namespace Papers.arxiv_2312_11745

open Multiobjective
open PaperLib.Multiobjective (StronglyMaxDominates IsMaxEfficient)

/-! ### Two-stage moving-horizon portfolio subproblems -/

section MovingHorizonPortfolio

/-- Parameterized two-stage portfolio subproblem feasibility starting in state `s₀ : Fin 5` with
available initial capital `initCap : Fin 5 → ℝ` and plausible next-stage states `states : Fin 3 →
Fin 5`, modeling Models 0–3 of the `2 × 2`-stage moving-horizon approach
(`\label{fig:e3scenarios1}`, `main.tex` lines 872–890). -/
def IsPortfolioSubproblemFeasible (s₀ : Fin 5) (initCap : Fin 5 → ℝ) (states : Fin 3 → Fin 5)
    (d : TwoStagePortfolioDecision) : Prop :=
  (∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k i, 0 ≤ d.x₁Withdraw k i) ∧ (∀ k i, 0 ≤ d.x₁Remain k i) ∧
  (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty s₀ i j) * d.x₀ i j = initCap i) ∧
  (∀ (k : Fin 3) (i : Fin 5),
    (1 + portfolioPenalty (states k) i 5) * d.x₁Withdraw k i + d.x₁Remain k i =
      ∑ j : Fin 5, (1 + portfolioGrowth i (states k)) * d.x₀ j i.castSucc) ∧
  minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
  (∀ k : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁Withdraw k i)

theorem isPortfolioSubproblemFeasible_def (s₀ : Fin 5) (initCap : Fin 5 → ℝ)
    (states : Fin 3 → Fin 5) (d : TwoStagePortfolioDecision) :
    IsPortfolioSubproblemFeasible s₀ initCap states d =
      ((∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k i, 0 ≤ d.x₁Withdraw k i) ∧ (∀ k i, 0 ≤ d.x₁Remain k i) ∧
      (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty s₀ i j) * d.x₀ i j = initCap i) ∧
      (∀ (k : Fin 3) (i : Fin 5),
        (1 + portfolioPenalty (states k) i 5) * d.x₁Withdraw k i + d.x₁Remain k i =
          ∑ j : Fin 5, (1 + portfolioGrowth i (states k)) * d.x₀ j i.castSucc) ∧
      minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
      (∀ k : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁Withdraw k i)) := rfl

@[simp, grind =] theorem isPortfolioSubproblemFeasible_iff {s₀ : Fin 5} {initCap : Fin 5 → ℝ}
    {states : Fin 3 → Fin 5} {d : TwoStagePortfolioDecision} :
    IsPortfolioSubproblemFeasible s₀ initCap states d ↔
      (∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k i, 0 ≤ d.x₁Withdraw k i) ∧ (∀ k i, 0 ≤ d.x₁Remain k i) ∧
      (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty s₀ i j) * d.x₀ i j = initCap i) ∧
      (∀ (k : Fin 3) (i : Fin 5),
        (1 + portfolioPenalty (states k) i 5) * d.x₁Withdraw k i + d.x₁Remain k i =
          ∑ j : Fin 5, (1 + portfolioGrowth i (states k)) * d.x₀ j i.castSucc) ∧
      minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
      (∀ k : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁Withdraw k i) := Iff.rfl

/-- Parameterized two-stage portfolio subproblem coincides with `IsTwoStagePortfolioFeasible` when
specialized to `s₀ = portfolioInitState`, `initCap = portfolioInitCapital`, and `states =
portfolioState₁`. -/
theorem isPortfolioSubproblemFeasible_init_iff {d : TwoStagePortfolioDecision} :
    IsPortfolioSubproblemFeasible portfolioInitState portfolioInitCapital portfolioState₁ d ↔
      IsTwoStagePortfolioFeasible d := Iff.rfl

/-- Bounded parameterized two-stage portfolio subproblem feasibility enforcing
`≤ maxPortfolioWithdrawal` (`main.tex` line 654). -/
def IsPortfolioSubproblemBoundedFeasible (s₀ : Fin 5) (initCap : Fin 5 → ℝ)
    (states : Fin 3 → Fin 5) (d : TwoStagePortfolioDecision) : Prop :=
  IsPortfolioSubproblemFeasible s₀ initCap states d ∧
  ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
  (∀ k : Fin 3, ∑ i : Fin 5, d.x₁Withdraw k i ≤ maxPortfolioWithdrawal)

theorem isPortfolioSubproblemBoundedFeasible_def (s₀ : Fin 5) (initCap : Fin 5 → ℝ)
    (states : Fin 3 → Fin 5) (d : TwoStagePortfolioDecision) :
    IsPortfolioSubproblemBoundedFeasible s₀ initCap states d =
      (IsPortfolioSubproblemFeasible s₀ initCap states d ∧
      ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
      (∀ k : Fin 3, ∑ i : Fin 5, d.x₁Withdraw k i ≤ maxPortfolioWithdrawal)) := rfl

@[simp, grind =] theorem isPortfolioSubproblemBoundedFeasible_iff {s₀ : Fin 5}
    {initCap : Fin 5 → ℝ} {states : Fin 3 → Fin 5} {d : TwoStagePortfolioDecision} :
    IsPortfolioSubproblemBoundedFeasible s₀ initCap states d ↔
      IsPortfolioSubproblemFeasible s₀ initCap states d ∧
      ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
      (∀ k : Fin 3, ∑ i : Fin 5, d.x₁Withdraw k i ≤ maxPortfolioWithdrawal) := Iff.rfl

/-- Complete `2 × 2`-stage moving-horizon portfolio strategy: Model 0
(`m₀`) determines stage-0 transfers/withdrawals `X^0`, and for each realized stage-1 state
`k₁ ∈ {S₂, S₃, S₄}` Model `(k₁ + 1)` (`m₁ k₁`) computes the contingent stage-1 transfers/withdrawals
`X^1_{k(1)}` and stage-2 recourse (`X^2_{k(1)k(2)}`). -/
@[ext]
structure MovingHorizonPortfolioStrategy where
  /-- First two-stage problem solution (`Model 0`, implemented at stage 0 via `m₀.x₀`). -/
  m₀ : TwoStagePortfolioDecision
  /-- Second two-stage recourse solutions (`Model 1`, `Model 2`, `Model 3` at `S₂, S₃, S₄`). -/
  m₁ : Fin 3 → TwoStagePortfolioDecision

/-- Stage-1 realized available capital entering Model `(k₁ + 1)` from `m₀.x₀` under state
`portfolioState₁ k₁` (`main.tex` line 875). -/
noncomputable def MovingHorizonPortfolioStrategy.stageOneCapital
    (s : MovingHorizonPortfolioStrategy) (k₁ : Fin 3) (i : Fin 5) : ℝ :=
  (1 + portfolioGrowth i (portfolioState₁ k₁)) * ∑ j : Fin 5, s.m₀.x₀ j i.castSucc

@[simp, grind =] theorem MovingHorizonPortfolioStrategy.stageOneCapital_apply
    (s : MovingHorizonPortfolioStrategy) (k₁ : Fin 3) (i : Fin 5) :
    s.stageOneCapital k₁ i =
      (1 + portfolioGrowth i (portfolioState₁ k₁)) * ∑ j : Fin 5, s.m₀.x₀ j i.castSucc := rfl

/-- Implemented three-stage portfolio policy induced by a `2 × 2`-stage moving-horizon strategy
`s`: stage-0 allocations from `s.m₀.x₀`, stage-1 allocations from `(s.m₁ k₁).x₀`, and stage-2
withdrawals/remaining funds from `(s.m₁ k₁).x₁Withdraw` / `(s.m₁ k₁).x₁Remain`. -/
def MovingHorizonPortfolioStrategy.toThreeStagePortfolioDecision
    (s : MovingHorizonPortfolioStrategy) : ThreeStagePortfolioDecision where
  x₀ := s.m₀.x₀
  x₁ k₁ := (s.m₁ k₁).x₀
  x₂Withdraw k₁ := (s.m₁ k₁).x₁Withdraw
  x₂Remain k₁ := (s.m₁ k₁).x₁Remain

@[simp, grind =] theorem MovingHorizonPortfolioStrategy.toThreeStage_x₀
    (s : MovingHorizonPortfolioStrategy) : s.toThreeStagePortfolioDecision.x₀ = s.m₀.x₀ := rfl

@[simp, grind =] theorem MovingHorizonPortfolioStrategy.toThreeStage_x₁
    (s : MovingHorizonPortfolioStrategy) (k₁ : Fin 3) :
    s.toThreeStagePortfolioDecision.x₁ k₁ = (s.m₁ k₁).x₀ := rfl

@[simp, grind =] theorem MovingHorizonPortfolioStrategy.toThreeStage_x₂Withdraw
    (s : MovingHorizonPortfolioStrategy) (k₁ : Fin 3) :
    s.toThreeStagePortfolioDecision.x₂Withdraw k₁ = (s.m₁ k₁).x₁Withdraw := rfl

@[simp, grind =] theorem MovingHorizonPortfolioStrategy.toThreeStage_x₂Remain
    (s : MovingHorizonPortfolioStrategy) (k₁ : Fin 3) :
    s.toThreeStagePortfolioDecision.x₂Remain k₁ = (s.m₁ k₁).x₁Remain := rfl

/-- Feasibility predicate for a `2 × 2`-stage moving-horizon portfolio strategy: Model 0 is
feasible at `S₃` and Models 1–3 are each feasible at `(portfolioState₁ k₁)` starting from
`s.stageOneCapital k₁`. -/
def IsMovingHorizonPortfolioFeasible (s : MovingHorizonPortfolioStrategy) : Prop :=
  IsTwoStagePortfolioFeasible s.m₀ ∧
  ∀ k₁ : Fin 3,
    IsPortfolioSubproblemFeasible (portfolioState₁ k₁) (s.stageOneCapital k₁)
      (portfolioState₂ k₁) (s.m₁ k₁)

@[simp, grind =] theorem isMovingHorizonPortfolioFeasible_iff
    {s : MovingHorizonPortfolioStrategy} :
    IsMovingHorizonPortfolioFeasible s ↔
      IsTwoStagePortfolioFeasible s.m₀ ∧
      ∀ k₁ : Fin 3,
        IsPortfolioSubproblemFeasible (portfolioState₁ k₁) (s.stageOneCapital k₁)
          (portfolioState₂ k₁) (s.m₁ k₁) := Iff.rfl

/-- Bounded feasibility for a `2 × 2`-stage moving-horizon portfolio strategy respecting
`maxPortfolioWithdrawal`. -/
def IsMovingHorizonPortfolioBoundedFeasible (s : MovingHorizonPortfolioStrategy) : Prop :=
  IsTwoStagePortfolioBoundedFeasible s.m₀ ∧
  ∀ k₁ : Fin 3,
    IsPortfolioSubproblemBoundedFeasible (portfolioState₁ k₁) (s.stageOneCapital k₁)
      (portfolioState₂ k₁) (s.m₁ k₁)

@[simp, grind =] theorem isMovingHorizonPortfolioBoundedFeasible_iff
    {s : MovingHorizonPortfolioStrategy} :
    IsMovingHorizonPortfolioBoundedFeasible s ↔
      IsTwoStagePortfolioBoundedFeasible s.m₀ ∧
      ∀ k₁ : Fin 3,
        IsPortfolioSubproblemBoundedFeasible (portfolioState₁ k₁) (s.stageOneCapital k₁)
          (portfolioState₂ k₁) (s.m₁ k₁) := Iff.rfl

/-- Implemented `2 × 2`-stage moving-horizon policies are always three-stage portfolio feasible. -/
theorem isThreeStagePortfolioFeasible_toThreeStagePortfolioDecision
    {s : MovingHorizonPortfolioStrategy} (hs : IsMovingHorizonPortfolioFeasible s) :
    IsThreeStagePortfolioFeasible s.toThreeStagePortfolioDecision := by
  rcases hs with ⟨hm₀, hm₁⟩
  refine ⟨hm₀.1, fun k₁ ↦ (hm₁ k₁).1, fun k₁ ↦ (hm₁ k₁).2.1, fun k₁ ↦ (hm₁ k₁).2.2.1,
    hm₀.2.2.2.1, fun k₁ i ↦ ?_, fun k₁ k₂ i ↦ (hm₁ k₁).2.2.2.2.1 k₂ i,
    hm₀.2.2.2.2.2.1, fun k₁ ↦ (hm₁ k₁).2.2.2.2.2.1, fun k₁ k₂ ↦ (hm₁ k₁).2.2.2.2.2.2 k₂⟩
  have hbal := (hm₁ k₁).2.2.2.1 i
  simpa [Finset.mul_sum] using hbal

/-- Bounded `2 × 2`-stage moving-horizon strategies induce bounded three-stage feasible policies.
-/
theorem isThreeStagePortfolioBoundedFeasible_toThreeStagePortfolioDecision
    {s : MovingHorizonPortfolioStrategy} (hs : IsMovingHorizonPortfolioBoundedFeasible s) :
    IsThreeStagePortfolioBoundedFeasible s.toThreeStagePortfolioDecision :=
  ⟨isThreeStagePortfolioFeasible_toThreeStagePortfolioDecision ⟨hs.1.1, fun k₁ ↦ (hs.2 k₁).1⟩,
    hs.1.2.1, fun k₁ ↦ (hs.2 k₁).2.1, fun k₁ k₂ ↦ (hs.2 k₁).2.2 k₂⟩

/-- Portfolio specialization of the moving-horizon equivalence: a three-stage feasible portfolio
exists iff a feasible `2 × 2`-stage moving-horizon portfolio strategy exists, and specifically any
stage-0 allocation `x₀` is part of a moving-horizon strategy iff it extends to stage 2. -/
theorem isMovingHorizonPortfolioFeasible_iff_exists_threeStage :
    (∃ s : MovingHorizonPortfolioStrategy, IsMovingHorizonPortfolioFeasible s) ↔
      ∃ d : ThreeStagePortfolioDecision, IsThreeStagePortfolioFeasible d := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.toThreeStagePortfolioDecision,
      isThreeStagePortfolioFeasible_toThreeStagePortfolioDecision hs⟩
  · rintro ⟨d, hd⟩
    refine ⟨⟨d.toTwoStage, fun k₁ ↦ ⟨d.x₁ k₁, d.x₂Withdraw k₁, d.x₂Remain k₁⟩⟩,
      isTwoStagePortfolioFeasible_toTwoStage_of_isThreeStagePortfolioFeasible hd, fun k₁ ↦ ?_⟩
    refine ⟨hd.2.1 k₁, hd.2.2.1 k₁, hd.2.2.2.1 k₁, fun i ↦ ?_, hd.2.2.2.2.2.2.1 k₁,
      hd.2.2.2.2.2.2.2.2.1 k₁, hd.2.2.2.2.2.2.2.2.2 k₁⟩
    simpa [Finset.mul_sum] using hd.2.2.2.2.2.1 k₁ i

end MovingHorizonPortfolio

/-! ### Aspiration goal tables and RGP formulations -/

section PortfolioRgp

/-- Stage-0 aspiration goals `(g_1^0(S_3), g_2^0(S_3)) = (€5,500,000, €750,000)`
(`\label{tab:goals}` lines 857–858). -/
def stageZeroPortfolioGoal : Fin 2 → ℝ := ![5500000, 750000]

theorem stageZeroPortfolioGoal_def : stageZeroPortfolioGoal = ![5500000, 750000] := rfl

private lemma portfolioPenalty_two_withdraw_ge (i : Fin 5) :
    (8 / 1000 : ℝ) ≤ portfolioPenalty portfolioInitState i 5 := by
  fin_cases i <;> norm_num [portfolioPenalty_def, portfolioInitState_def]

/-- The stage-0 remained-fund aspiration `stageZeroPortfolioGoal 0 = €5,500,000` is unattainable
for any feasible portfolio allocation at stage 0: after
withdrawing at least `minPortfolioWithdrawal = €250,000` (with minimum stage-0 withdrawal penalty
`0.8%`), total stage-0 invested funds cannot exceed `€4,748,000 < €5,500,000`. -/
theorem stageZeroPortfolioGoal_remained_unattainable {d : ThreeStagePortfolioDecision}
    (hd : IsThreeStagePortfolioFeasible d) :
    ∑ i : Fin 5, ∑ j : Fin 5, d.x₀ i j.castSucc ≤ 4748000 ∧
      (4748000 : ℝ) < stageZeroPortfolioGoal 0 := by
  rcases hd with ⟨hx₀, _, _, _, hbal₀, _, _, hw₀, _, _⟩
  have hrow : ∀ i : Fin 5,
      (∑ j : Fin 5, d.x₀ i j.castSucc) + (1 + 8 / 1000 : ℝ) * d.x₀ i 5 ≤ 1000000 := by
    intro i
    have hinv : ∑ j : Fin 5, d.x₀ i j.castSucc ≤
        ∑ j : Fin 5, (1 + portfolioPenalty portfolioInitState i j.castSucc) * d.x₀ i j.castSucc :=
      Finset.sum_le_sum fun j _ ↦ by
        have hp := portfolioPenalty_nonneg portfolioInitState i j.castSucc
        nlinarith [hx₀ i j.castSucc]
    have hw_row : (1 + 8 / 1000 : ℝ) * d.x₀ i 5 ≤
        (1 + portfolioPenalty portfolioInitState i 5) * d.x₀ i 5 :=
      mul_le_mul_of_nonneg_right (add_le_add_right (portfolioPenalty_two_withdraw_ge i) 1)
        (hx₀ i 5)
    have hsplit : (∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j) =
        (∑ j : Fin 5, (1 + portfolioPenalty portfolioInitState i j.castSucc) * d.x₀ i j.castSucc) +
          (1 + portfolioPenalty portfolioInitState i 5) * d.x₀ i 5 :=
      Fin.sum_univ_castSucc _
    have hbi := hbal₀ i
    rw [portfolioInitCapital_apply] at hbi
    linarith
  have hsum : (∑ i : Fin 5, ∑ j : Fin 5, d.x₀ i j.castSucc) +
      (1 + 8 / 1000 : ℝ) * ∑ i : Fin 5, d.x₀ i 5 ≤ 5000000 := by
    calc
      (∑ i : Fin 5, ∑ j : Fin 5, d.x₀ i j.castSucc) +
          (1 + 8 / 1000 : ℝ) * ∑ i : Fin 5, d.x₀ i 5
        = ∑ i : Fin 5, ((∑ j : Fin 5, d.x₀ i j.castSucc) + (1 + 8 / 1000 : ℝ) * d.x₀ i 5) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ _i : Fin 5, (1000000 : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = 5000000 := by norm_num
  have hw_min : (250000 : ℝ) ≤ ∑ i : Fin 5, d.x₀ i 5 := by
    simpa [minPortfolioWithdrawal_def] using hw₀
  refine ⟨by linarith, by norm_num [stageZeroPortfolioGoal]⟩

/-- Stage-1 aspiration goals `g_{n, k(1)}^1` (`\label{tab:goals}` lines 860–861, in Euros) for
`n ∈ {0, 1}` (`f₁, f₂`) across `k₁ ∈ {0, 1, 2}` (`S₂, S₃, S₄`). -/
def twoStagePortfolioGoals : Fin 2 → Fin 3 → ℝ :=
  ![ ![6500000, 7000000, 7500000],
     ![ 500000,  750000, 1000000] ]

theorem twoStagePortfolioGoals_def :
    twoStagePortfolioGoals =
      ![ ![6500000, 7000000, 7500000],
         ![ 500000,  750000, 1000000] ] := rfl

/-- State-indexed stage-2 aspiration goals `g_n^2(S)` (`\label{tab:goals}` lines 863–864, in
Euros) across states `S₁..S₅` (`0..4`). -/
def stageTwoStateGoal : Fin 2 → Fin 5 → ℝ :=
  ![ ![7000000, 7500000, 8000000, 9000000, 11000000],
     ![ 500000,  500000,  750000, 1000000,  1500000] ]

theorem stageTwoStateGoal_def :
    stageTwoStateGoal =
      ![ ![7000000, 7500000, 8000000, 9000000, 11000000],
         ![ 500000,  500000,  750000, 1000000,  1500000] ] := rfl

/-- Stage-2 scenario-path aspiration goals `g_{n, k(1), k(2)}` (`\label{tab:goals}` lines 863–864)
used in the three-stage RGP model `\label{eq:e33sGP}`. -/
def threeStagePortfolioGoals (n : Fin 2) (k₁ k₂ : Fin 3) : ℝ :=
  stageTwoStateGoal n (portfolioState₂ k₁ k₂)

theorem threeStagePortfolioGoals_def (n : Fin 2) (k₁ k₂ : Fin 3) :
    threeStagePortfolioGoals n k₁ k₂ = stageTwoStateGoal n (portfolioState₂ k₁ k₂) := rfl

@[simp, grind =] theorem threeStagePortfolioGoals_apply (n : Fin 2) (k₁ k₂ : Fin 3) :
    threeStagePortfolioGoals n k₁ k₂ = stageTwoStateGoal n (portfolioState₂ k₁ k₂) := rfl

/-- Flattened 18-dimensional cumulative meta-objective map `(n, k₁, k₂) ↦ Z_{n, k₁, k₂}(d)` for
the three-stage portfolio model. -/
def threeStagePortfolioMetaObj (d : ThreeStagePortfolioDecision)
    (q : Fin 2 × Fin 3 × Fin 3) : ℝ :=
  if q.1 = 0 then threeStagePortfolioObj₁ d q.2.1 q.2.2 else threeStagePortfolioObj₂ d q.2.1 q.2.2

theorem threeStagePortfolioMetaObj_def (d : ThreeStagePortfolioDecision)
    (q : Fin 2 × Fin 3 × Fin 3) :
    threeStagePortfolioMetaObj d q =
      if q.1 = 0 then threeStagePortfolioObj₁ d q.2.1 q.2.2
      else threeStagePortfolioObj₂ d q.2.1 q.2.2 := rfl

@[simp, grind =] theorem threeStagePortfolioMetaObj_zero (d : ThreeStagePortfolioDecision)
    (k₁ k₂ : Fin 3) :
    threeStagePortfolioMetaObj d (0, k₁, k₂) = threeStagePortfolioObj₁ d k₁ k₂ := rfl

@[simp, grind =] theorem threeStagePortfolioMetaObj_one (d : ThreeStagePortfolioDecision)
    (k₁ k₂ : Fin 3) :
    threeStagePortfolioMetaObj d (1, k₁, k₂) = threeStagePortfolioObj₂ d k₁ k₂ := rfl

/-- Flattened 18-dimensional aspiration goal vector for the three-stage portfolio RGP model. -/
def threeStagePortfolioGoalVec (q : Fin 2 × Fin 3 × Fin 3) : ℝ :=
  threeStagePortfolioGoals q.1 q.2.1 q.2.2

theorem threeStagePortfolioGoalVec_def (q : Fin 2 × Fin 3 × Fin 3) :
    threeStagePortfolioGoalVec q = threeStagePortfolioGoals q.1 q.2.1 q.2.2 := rfl

@[simp, grind =] theorem threeStagePortfolioGoalVec_apply (q : Fin 2 × Fin 3 × Fin 3) :
    threeStagePortfolioGoalVec q = threeStagePortfolioGoals q.1 q.2.1 q.2.2 := rfl

/-- Feasibility predicate (`\label{eq:e33sGP}` lines 1281–1315) for the three-stage reference-point
goal programming LP (`φ` and `δ` free of sign in `ℝ`). -/
def IsThreeStagePortfolioRgpFeasible (d : ThreeStagePortfolioDecision)
    (δ : Fin 2 × Fin 3 × Fin 3 → ℝ) (φ : ℝ) : Prop :=
  IsThreeStagePortfolioFeasible d ∧
  (∀ q, threeStagePortfolioMetaObj d q + δ q = threeStagePortfolioGoalVec q) ∧
  (∀ q, δ q - φ ≤ 0)

theorem isThreeStagePortfolioRgpFeasible_def (d : ThreeStagePortfolioDecision)
    (δ : Fin 2 × Fin 3 × Fin 3 → ℝ) (φ : ℝ) :
    IsThreeStagePortfolioRgpFeasible d δ φ =
      (IsThreeStagePortfolioFeasible d ∧
      (∀ q, threeStagePortfolioMetaObj d q + δ q = threeStagePortfolioGoalVec q) ∧
      (∀ q, δ q - φ ≤ 0)) := rfl

@[simp, grind =] theorem isThreeStagePortfolioRgpFeasible_iff
    {d : ThreeStagePortfolioDecision} {δ : Fin 2 × Fin 3 × Fin 3 → ℝ} {φ : ℝ} :
    IsThreeStagePortfolioRgpFeasible d δ φ ↔
      IsThreeStagePortfolioFeasible d ∧
      (∀ q, threeStagePortfolioMetaObj d q + δ q = threeStagePortfolioGoalVec q) ∧
      (∀ q, δ q - φ ≤ 0) := Iff.rfl

/-- Objective `ψ = φ + ε ∑_{k₂} ∑_{k₁} ∑_{n} δ_{n, k₁, k₂}` (`\label{eq:e33sGP}` line 1279) of
the three-stage portfolio RGP LP. -/
def threeStagePortfolioRgpObj (ε : ℝ) (δ : Fin 2 × Fin 3 × Fin 3 → ℝ) (φ : ℝ) : ℝ :=
  φ + ε * ∑ k₂ : Fin 3, ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁, k₂)

theorem threeStagePortfolioRgpObj_def (ε : ℝ) (δ : Fin 2 × Fin 3 × Fin 3 → ℝ) (φ : ℝ) :
    threeStagePortfolioRgpObj ε δ φ =
      φ + ε * ∑ k₂ : Fin 3, ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁, k₂) := rfl

@[simp, grind =] theorem threeStagePortfolioRgpObj_apply (ε : ℝ)
    (δ : Fin 2 × Fin 3 × Fin 3 → ℝ) (φ : ℝ) :
    threeStagePortfolioRgpObj ε δ φ =
      φ + ε * ∑ k₂ : Fin 3, ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁, k₂) := rfl

/-- Exact equivalence between `IsThreeStagePortfolioRgpFeasible` and `IsMaxRgpEpigraphFeasible`
with unit weights `w ≡ 1`. -/
theorem isThreeStagePortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible
    {d : ThreeStagePortfolioDecision} {δ : Fin 2 × Fin 3 × Fin 3 → ℝ} {φ : ℝ} :
    IsThreeStagePortfolioRgpFeasible d δ φ ↔
      IsMaxRgpEpigraphFeasible {x | IsThreeStagePortfolioFeasible x}
        (fun _ ↦ 1) threeStagePortfolioGoalVec threeStagePortfolioMetaObj d δ φ := by
  simp only [isThreeStagePortfolioRgpFeasible_iff, isMaxRgpEpigraphFeasible_iff,
    Set.mem_ofPred_eq, one_mul]

/-- `threeStagePortfolioRgpObj` coincides with `maxRgpEpigraphObj` for unit weights `w ≡ 1`. -/
theorem threeStagePortfolioRgpObj_eq_maxRgpEpigraphObj (ε : ℝ)
    (d : ThreeStagePortfolioDecision) (δ : Fin 2 × Fin 3 × Fin 3 → ℝ) (φ : ℝ) :
    threeStagePortfolioRgpObj ε δ φ =
      maxRgpEpigraphObj (fun _ : Fin 2 × Fin 3 × Fin 3 ↦ (1 : ℝ)) ε (d, δ, φ) := by
  rw [threeStagePortfolioRgpObj_def, maxRgpEpigraphObj_def]
  have hsum : (∑ x : Fin 2 × Fin 3 × Fin 3, (1 : ℝ) * δ x) =
      ∑ k₂ : Fin 3, ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁, k₂) := by
    simp only [Fintype.sum_prod_type, one_mul]
    rw [Finset.sum_comm (f := fun (n : Fin 2) (k₁ : Fin 3) ↦ ∑ k₂ : Fin 3, δ (n, k₁, k₂))]
    have hinner : ∀ k₁ : Fin 3,
        (∑ n : Fin 2, ∑ k₂ : Fin 3, δ (n, k₁, k₂)) =
          ∑ k₂ : Fin 3, ∑ n : Fin 2, δ (n, k₁, k₂) :=
      fun k₁ ↦ Finset.sum_comm
    simp_rw [hinner]
    exact Finset.sum_comm
  rw [hsum]

/-- Any minimizer `(dStar, δStar, φStar)` of `threeStagePortfolioRgpObj ε` (`0 < ε`) over
`IsThreeStagePortfolioRgpFeasible` is Pareto efficient (`IsMaxEfficient`) for all `18`
meta-objectives of the three-stage portfolio model. -/
theorem isMaxEfficient_of_isMinOn_threeStagePortfolioRgp {ε : ℝ} (hε : 0 < ε)
    {dStar : ThreeStagePortfolioDecision} {δStar : Fin 2 × Fin 3 × Fin 3 → ℝ} {φStar : ℝ}
    (hfeas : IsThreeStagePortfolioRgpFeasible dStar δStar φStar)
    (hmin : IsMinOn (fun v ↦ threeStagePortfolioRgpObj ε v.2.1 v.2.2)
      {v | IsThreeStagePortfolioRgpFeasible v.1 v.2.1 v.2.2} (dStar, δStar, φStar)) :
    IsMaxEfficient {x | IsThreeStagePortfolioFeasible x} threeStagePortfolioMetaObj dStar := by
  refine isMaxEfficient_of_isMinOn_maxRgpEpigraph (fun _ ↦ zero_lt_one) hε
    (mem_maxRgpEpigraphSet_iff.mpr
      (isThreeStagePortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible.mp hfeas)) fun v hv ↦ ?_
  have hle := hmin (isThreeStagePortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible.mpr
    (mem_maxRgpEpigraphSet_iff.mp hv))
  change threeStagePortfolioRgpObj ε δStar φStar ≤ threeStagePortfolioRgpObj ε v.2.1 v.2.2 at hle
  rwa [threeStagePortfolioRgpObj_eq_maxRgpEpigraphObj ε dStar,
    threeStagePortfolioRgpObj_eq_maxRgpEpigraphObj ε v.1] at hle

/-- Flattened 6-dimensional cumulative meta-objective map `(n, k₁) ↦ Z_{n, k₁}(d)` for the
two-stage portfolio model. -/
def twoStagePortfolioMetaObj (d : TwoStagePortfolioDecision) (q : Fin 2 × Fin 3) : ℝ :=
  if q.1 = 0 then twoStagePortfolioObj₁ d q.2 else twoStagePortfolioObj₂ d q.2

theorem twoStagePortfolioMetaObj_def (d : TwoStagePortfolioDecision) (q : Fin 2 × Fin 3) :
    twoStagePortfolioMetaObj d q =
      if q.1 = 0 then twoStagePortfolioObj₁ d q.2 else twoStagePortfolioObj₂ d q.2 := rfl

@[simp, grind =] theorem twoStagePortfolioMetaObj_zero (d : TwoStagePortfolioDecision)
    (k₁ : Fin 3) : twoStagePortfolioMetaObj d (0, k₁) = twoStagePortfolioObj₁ d k₁ := rfl

@[simp, grind =] theorem twoStagePortfolioMetaObj_one (d : TwoStagePortfolioDecision)
    (k₁ : Fin 3) : twoStagePortfolioMetaObj d (1, k₁) = twoStagePortfolioObj₂ d k₁ := rfl

/-- Flattened 6-dimensional terminal-remained-fund meta-objective map for the two-stage portfolio
model (`twoStageTerminalObj₁`, `twoStagePortfolioObj₂`), matching the `\label{tab:goals}` aspiration
levels. -/
def twoStageTerminalPortfolioMetaObj (d : TwoStagePortfolioDecision) (q : Fin 2 × Fin 3) : ℝ :=
  if q.1 = 0 then twoStageTerminalObj₁ d q.2 else twoStagePortfolioObj₂ d q.2

@[simp, grind =] theorem twoStageTerminalPortfolioMetaObj_zero (d : TwoStagePortfolioDecision)
    (k₁ : Fin 3) : twoStageTerminalPortfolioMetaObj d (0, k₁) = twoStageTerminalObj₁ d k₁ := rfl

@[simp, grind =] theorem twoStageTerminalPortfolioMetaObj_one (d : TwoStagePortfolioDecision)
    (k₁ : Fin 3) : twoStageTerminalPortfolioMetaObj d (1, k₁) = twoStagePortfolioObj₂ d k₁ := rfl

/-- Flattened 6-dimensional aspiration goal vector for the two-stage portfolio RGP model. -/
def twoStagePortfolioGoalVec (q : Fin 2 × Fin 3) : ℝ :=
  twoStagePortfolioGoals q.1 q.2

theorem twoStagePortfolioGoalVec_def (q : Fin 2 × Fin 3) :
    twoStagePortfolioGoalVec q = twoStagePortfolioGoals q.1 q.2 := rfl

@[simp, grind =] theorem twoStagePortfolioGoalVec_apply (q : Fin 2 × Fin 3) :
    twoStagePortfolioGoalVec q = twoStagePortfolioGoals q.1 q.2 := rfl

/-- Feasibility predicate (`\label{eq:e32sGP}` lines 1331–1356) for the two-stage reference-point
goal programming LP (`φ` and `δ` free of sign in `ℝ`) with cumulative `Z₁`. -/
def IsTwoStagePortfolioRgpFeasible (d : TwoStagePortfolioDecision)
    (δ : Fin 2 × Fin 3 → ℝ) (φ : ℝ) : Prop :=
  IsTwoStagePortfolioFeasible d ∧
  (∀ q, twoStagePortfolioMetaObj d q + δ q = twoStagePortfolioGoalVec q) ∧
  (∀ q, δ q - φ ≤ 0)

theorem isTwoStagePortfolioRgpFeasible_def (d : TwoStagePortfolioDecision)
    (δ : Fin 2 × Fin 3 → ℝ) (φ : ℝ) :
    IsTwoStagePortfolioRgpFeasible d δ φ =
      (IsTwoStagePortfolioFeasible d ∧
      (∀ q, twoStagePortfolioMetaObj d q + δ q = twoStagePortfolioGoalVec q) ∧
      (∀ q, δ q - φ ≤ 0)) := rfl

@[simp, grind =] theorem isTwoStagePortfolioRgpFeasible_iff
    {d : TwoStagePortfolioDecision} {δ : Fin 2 × Fin 3 → ℝ} {φ : ℝ} :
    IsTwoStagePortfolioRgpFeasible d δ φ ↔
      IsTwoStagePortfolioFeasible d ∧
      (∀ q, twoStagePortfolioMetaObj d q + δ q = twoStagePortfolioGoalVec q) ∧
      (∀ q, δ q - φ ≤ 0) := Iff.rfl

/-- Feasibility predicate for the two-stage terminal-remained-fund RGP LP (`f₁`, `f₂`) with goals
from `\label{tab:goals}`. -/
def IsTwoStageTerminalPortfolioRgpFeasible (d : TwoStagePortfolioDecision)
    (δ : Fin 2 × Fin 3 → ℝ) (φ : ℝ) : Prop :=
  IsTwoStagePortfolioFeasible d ∧
  (∀ q, twoStageTerminalPortfolioMetaObj d q + δ q = twoStagePortfolioGoalVec q) ∧
  (∀ q, δ q - φ ≤ 0)

@[simp, grind =] theorem isTwoStageTerminalPortfolioRgpFeasible_iff
    {d : TwoStagePortfolioDecision} {δ : Fin 2 × Fin 3 → ℝ} {φ : ℝ} :
    IsTwoStageTerminalPortfolioRgpFeasible d δ φ ↔
      IsTwoStagePortfolioFeasible d ∧
      (∀ q, twoStageTerminalPortfolioMetaObj d q + δ q = twoStagePortfolioGoalVec q) ∧
      (∀ q, δ q - φ ≤ 0) := Iff.rfl

/-- Objective `ψ = φ + ε ∑_{k₁} ∑_{n} δ_{n, k₁}` (`\label{eq:e32sGP}` line 1329) of the two-stage
portfolio RGP LP. -/
def twoStagePortfolioRgpObj (ε : ℝ) (δ : Fin 2 × Fin 3 → ℝ) (φ : ℝ) : ℝ :=
  φ + ε * ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁)

theorem twoStagePortfolioRgpObj_def (ε : ℝ) (δ : Fin 2 × Fin 3 → ℝ) (φ : ℝ) :
    twoStagePortfolioRgpObj ε δ φ = φ + ε * ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁) := rfl

@[simp, grind =] theorem twoStagePortfolioRgpObj_apply (ε : ℝ) (δ : Fin 2 × Fin 3 → ℝ)
    (φ : ℝ) :
    twoStagePortfolioRgpObj ε δ φ = φ + ε * ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁) := rfl

/-- Exact equivalence between `IsTwoStagePortfolioRgpFeasible` and `IsMaxRgpEpigraphFeasible`
with unit weights `w ≡ 1`. -/
theorem isTwoStagePortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible
    {d : TwoStagePortfolioDecision} {δ : Fin 2 × Fin 3 → ℝ} {φ : ℝ} :
    IsTwoStagePortfolioRgpFeasible d δ φ ↔
      IsMaxRgpEpigraphFeasible {x | IsTwoStagePortfolioFeasible x}
        (fun _ ↦ 1) twoStagePortfolioGoalVec twoStagePortfolioMetaObj d δ φ := by
  simp only [isTwoStagePortfolioRgpFeasible_iff, isMaxRgpEpigraphFeasible_iff,
    Set.mem_ofPred_eq, one_mul]

/-- Exact equivalence between `IsTwoStageTerminalPortfolioRgpFeasible` and
`IsMaxRgpEpigraphFeasible` with unit weights `w ≡ 1`. -/
theorem isTwoStageTerminalPortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible
    {d : TwoStagePortfolioDecision} {δ : Fin 2 × Fin 3 → ℝ} {φ : ℝ} :
    IsTwoStageTerminalPortfolioRgpFeasible d δ φ ↔
      IsMaxRgpEpigraphFeasible {x | IsTwoStagePortfolioFeasible x}
        (fun _ ↦ 1) twoStagePortfolioGoalVec twoStageTerminalPortfolioMetaObj d δ φ := by
  simp only [isTwoStageTerminalPortfolioRgpFeasible_iff, isMaxRgpEpigraphFeasible_iff,
    Set.mem_ofPred_eq, one_mul]

/-- `twoStagePortfolioRgpObj` coincides with `maxRgpEpigraphObj` for unit weights `w ≡ 1`. -/
theorem twoStagePortfolioRgpObj_eq_maxRgpEpigraphObj (ε : ℝ)
    (d : TwoStagePortfolioDecision) (δ : Fin 2 × Fin 3 → ℝ) (φ : ℝ) :
    twoStagePortfolioRgpObj ε δ φ =
      maxRgpEpigraphObj (fun _ : Fin 2 × Fin 3 ↦ (1 : ℝ)) ε (d, δ, φ) := by
  rw [twoStagePortfolioRgpObj_def, maxRgpEpigraphObj_def]
  have hsum : (∑ x : Fin 2 × Fin 3, (1 : ℝ) * δ x) =
      ∑ k₁ : Fin 3, ∑ n : Fin 2, δ (n, k₁) := by
    rw [Fintype.sum_prod_type,
      Finset.sum_comm (f := fun (x : Fin 2) (y : Fin 3) ↦ (1 : ℝ) * δ (x, y))]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsum]

/-- Any minimizer `(dStar, δStar, φStar)` of `twoStagePortfolioRgpObj ε` (`0 < ε`) over
`IsTwoStagePortfolioRgpFeasible` is Pareto efficient (`IsMaxEfficient`) for all `6`
meta-objectives of the two-stage portfolio model. -/
theorem isMaxEfficient_of_isMinOn_twoStagePortfolioRgp {ε : ℝ} (hε : 0 < ε)
    {dStar : TwoStagePortfolioDecision} {δStar : Fin 2 × Fin 3 → ℝ} {φStar : ℝ}
    (hfeas : IsTwoStagePortfolioRgpFeasible dStar δStar φStar)
    (hmin : IsMinOn (fun v ↦ twoStagePortfolioRgpObj ε v.2.1 v.2.2)
      {v | IsTwoStagePortfolioRgpFeasible v.1 v.2.1 v.2.2} (dStar, δStar, φStar)) :
    IsMaxEfficient {x | IsTwoStagePortfolioFeasible x} twoStagePortfolioMetaObj dStar := by
  refine isMaxEfficient_of_isMinOn_maxRgpEpigraph (fun _ ↦ zero_lt_one) hε
    (mem_maxRgpEpigraphSet_iff.mpr
      (isTwoStagePortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible.mp hfeas)) fun v hv ↦ ?_
  have hle := hmin (isTwoStagePortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible.mpr
    (mem_maxRgpEpigraphSet_iff.mp hv))
  change twoStagePortfolioRgpObj ε δStar φStar ≤ twoStagePortfolioRgpObj ε v.2.1 v.2.2 at hle
  rwa [twoStagePortfolioRgpObj_eq_maxRgpEpigraphObj ε dStar,
    twoStagePortfolioRgpObj_eq_maxRgpEpigraphObj ε v.1] at hle

/-- Any minimizer `(dStar, δStar, φStar)` of `twoStagePortfolioRgpObj ε` (`0 < ε`) over
`IsTwoStageTerminalPortfolioRgpFeasible` is Pareto efficient (`IsMaxEfficient`) for the `6`
terminal-remained-fund / withdrawal meta-objectives. -/
theorem isMaxEfficient_of_isMinOn_twoStageTerminalPortfolioRgp {ε : ℝ} (hε : 0 < ε)
    {dStar : TwoStagePortfolioDecision} {δStar : Fin 2 × Fin 3 → ℝ} {φStar : ℝ}
    (hfeas : IsTwoStageTerminalPortfolioRgpFeasible dStar δStar φStar)
    (hmin : IsMinOn (fun v ↦ twoStagePortfolioRgpObj ε v.2.1 v.2.2)
      {v | IsTwoStageTerminalPortfolioRgpFeasible v.1 v.2.1 v.2.2} (dStar, δStar, φStar)) :
    IsMaxEfficient {x | IsTwoStagePortfolioFeasible x} twoStageTerminalPortfolioMetaObj dStar := by
  refine isMaxEfficient_of_isMinOn_maxRgpEpigraph (fun _ ↦ zero_lt_one) hε
    (mem_maxRgpEpigraphSet_iff.mpr
      (isTwoStageTerminalPortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible.mp hfeas))
    fun v hv ↦ ?_
  have hle := hmin (isTwoStageTerminalPortfolioRgpFeasible_iff_isMaxRgpEpigraphFeasible.mpr
    (mem_maxRgpEpigraphSet_iff.mp hv))
  change twoStagePortfolioRgpObj ε δStar φStar ≤ twoStagePortfolioRgpObj ε v.2.1 v.2.2 at hle
  rwa [twoStagePortfolioRgpObj_eq_maxRgpEpigraphObj ε dStar,
    twoStagePortfolioRgpObj_eq_maxRgpEpigraphObj ε v.1] at hle

end PortfolioRgp

/-! ### Exact LP optimal two-stage portfolio witness -/

section PortfolioRgpWitness

/-- Explicit optimal two-stage portfolio policy (`twoStageTerminalPortfolioRgpOpt`) concentrating
initial capital into `I₁, I₂, I₅` (`X⁰ = (1,000,000, 1,000,000, 0, 0, 275,548,000 / 101)` after
stage-0 withdrawal `250,000` from `I₅`), and withdrawing `€250,000` at stage 1 from `I₂`, `I₅`,
and `I₁` under `S₂, S₃, S₄`, respectively. -/
noncomputable def twoStageTerminalPortfolioRgpOpt : TwoStagePortfolioDecision where
  x₀ :=
    ![ ![1000000, 0, 0, 0, 0, 0],
       ![0, 1000000, 0, 0, 0, 0],
       ![0, 0, 0, 0, 100000000 / 101, 0],
       ![0, 0, 0, 0, 100000000 / 101, 0],
       ![0, 0, 0, 0, 748000, 250000] ]
  x₁Withdraw :=
    ![ ![0, 250000, 0, 0, 0],
       ![0, 0, 0, 0, 250000],
       ![250000, 0, 0, 0, 0] ]
  x₁Remain k₁ i :=
    (∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) *
      (![ ![1000000, 0, 0, 0, 0, 0],
          ![0, 1000000, 0, 0, 0, 0],
          ![0, 0, 0, 0, 100000000 / 101, 0],
          ![0, 0, 0, 0, 100000000 / 101, 0],
          ![0, 0, 0, 0, 748000, 250000] ] j i.castSucc)) -
      (1 + portfolioPenalty (portfolioState₁ k₁) i 5) *
        (![ ![0, 250000, 0, 0, 0],
            ![0, 0, 0, 0, 250000],
            ![250000, 0, 0, 0, 0] ] k₁ i)

theorem twoStageTerminalPortfolioRgpOpt_def :
    twoStageTerminalPortfolioRgpOpt =
      { x₀ :=
          ![ ![1000000, 0, 0, 0, 0, 0],
             ![0, 1000000, 0, 0, 0, 0],
             ![0, 0, 0, 0, 100000000 / 101, 0],
             ![0, 0, 0, 0, 100000000 / 101, 0],
             ![0, 0, 0, 0, 748000, 250000] ]
        x₁Withdraw :=
          ![ ![0, 250000, 0, 0, 0],
             ![0, 0, 0, 0, 250000],
             ![250000, 0, 0, 0, 0] ]
        x₁Remain := fun k₁ i ↦
          (∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) *
            (![ ![1000000, 0, 0, 0, 0, 0],
                ![0, 1000000, 0, 0, 0, 0],
                ![0, 0, 0, 0, 100000000 / 101, 0],
                ![0, 0, 0, 0, 100000000 / 101, 0],
                ![0, 0, 0, 0, 748000, 250000] ] j i.castSucc)) -
            (1 + portfolioPenalty (portfolioState₁ k₁) i 5) *
              (![ ![0, 250000, 0, 0, 0],
                  ![0, 0, 0, 0, 250000],
                  ![250000, 0, 0, 0, 0] ] k₁ i) } := rfl

/-- Feasibility of `twoStageTerminalPortfolioRgpOpt` for `\label{eq:e32s}` and
`maxPortfolioWithdrawal`. -/
theorem isTwoStagePortfolioBoundedFeasible_rgpOpt :
    IsTwoStagePortfolioBoundedFeasible twoStageTerminalPortfolioRgpOpt := by
  refine ⟨⟨fun i j ↦ ?_, fun k₁ i ↦ ?_, fun k₁ i ↦ ?_, fun i ↦ ?_, fun k₁ i ↦ ?_, ?_,
    fun k₁ ↦ ?_⟩, ?_, fun k₁ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [twoStageTerminalPortfolioRgpOpt]
  · fin_cases k₁ <;> fin_cases i <;> norm_num [twoStageTerminalPortfolioRgpOpt]
  · fin_cases k₁ <;> fin_cases i <;>
      norm_num [twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_five, portfolioGrowth_def,
        portfolioPenalty_def, portfolioState₁_apply]
  · fin_cases i <;>
      norm_num [twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_six, portfolioInitState_def,
        portfolioPenalty_def, portfolioInitCapital_apply]
  · fin_cases k₁ <;> fin_cases i <;>
      norm_num [twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_five, portfolioGrowth_def,
        portfolioPenalty_def, portfolioState₁_apply]
  · norm_num [minPortfolioWithdrawal_def, twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_five]
  · fin_cases k₁ <;>
      norm_num [minPortfolioWithdrawal_def, twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_five]
  · norm_num [maxPortfolioWithdrawal_def, twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_five]
  · fin_cases k₁ <;>
      norm_num [maxPortfolioWithdrawal_def, twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_five]

/-- Canonical RGP shortfall vector for `twoStageTerminalPortfolioRgpOpt`. -/
noncomputable def twoStageTerminalPortfolioRgpOptDev : Fin 2 × Fin 3 → ℝ :=
  fun q ↦
    twoStagePortfolioGoalVec q -
      twoStageTerminalPortfolioMetaObj twoStageTerminalPortfolioRgpOpt q

/-- Canonical RGP minimax scalar `φ` for `twoStageTerminalPortfolioRgpOpt`. -/
noncomputable def twoStageTerminalPortfolioRgpOptPhi : ℝ :=
  209717650 / 101

/-- Exact evaluation of `twoStagePortfolioRgpObj (1 / 1000)` at
`twoStageTerminalPortfolioRgpOpt`. -/
theorem twoStageTerminalPortfolioRgpOpt_feas_and_val :
    IsTwoStageTerminalPortfolioRgpFeasible twoStageTerminalPortfolioRgpOpt
      twoStageTerminalPortfolioRgpOptDev twoStageTerminalPortfolioRgpOptPhi ∧
    twoStagePortfolioRgpObj (1 / 1000)
      twoStageTerminalPortfolioRgpOptDev twoStageTerminalPortfolioRgpOptPhi =
        21036456457 / 10100 := by
  refine ⟨⟨isTwoStagePortfolioBoundedFeasible_rgpOpt.1, fun q ↦ by
    dsimp only [twoStageTerminalPortfolioRgpOptDev]; ring, fun q ↦ ?_⟩, ?_⟩
  · rcases q with ⟨n, k₁⟩
    fin_cases n <;> fin_cases k₁ <;>
      norm_num [twoStageTerminalPortfolioRgpOptDev, twoStageTerminalPortfolioRgpOptPhi,
        twoStagePortfolioGoalVec, twoStagePortfolioGoals, twoStageTerminalPortfolioMetaObj,
        twoStageTerminalObj₁_apply, twoStagePortfolioObj₂_apply, twoStageTerminalPortfolioRgpOpt,
        Fin.sum_univ_five, portfolioGrowth_def, portfolioPenalty_def, portfolioState₁_apply]
  · norm_num [twoStagePortfolioRgpObj, twoStageTerminalPortfolioRgpOptDev,
      twoStageTerminalPortfolioRgpOptPhi, twoStagePortfolioGoalVec, twoStagePortfolioGoals,
      twoStageTerminalPortfolioMetaObj, twoStageTerminalObj₁_apply, twoStagePortfolioObj₂_apply,
      twoStageTerminalPortfolioRgpOpt, Fin.sum_univ_five, Fin.sum_univ_two, Fin.sum_univ_three,
      portfolioGrowth_def, portfolioPenalty_def, portfolioState₁_apply]

private lemma rgpOpt_stage0_transfer_dual (i j : Fin 5) :
    let α : Fin 3 → ℝ := ![1 / 1000, 1 / 1000, 1001 / 1000]
    let μ : Fin 5 → ℝ := ![6017 / 5000, 240679 / 200000, 120341 / 101000, 120341 / 101000,
      120341 / 100000]
    let γ02 : ℝ := 1 / 1003000
    (∑ k₁ : Fin 3, α k₁ * (1 + portfolioGrowth j (portfolioState₁ k₁))) +
        (if j = 2 then γ02 * (1 + portfolioGrowth 2 (portfolioState₁ 0)) else 0) ≤
      μ i * (1 + portfolioPenalty portfolioInitState i j.castSucc) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, portfolioGrowth_def, portfolioPenalty_def,
      portfolioInitState_def, portfolioState₁_apply]

private lemma rgpOpt_stage0_withdraw_dual (i : Fin 5) :
    let μ : Fin 5 → ℝ := ![6017 / 5000, 240679 / 200000, 120341 / 101000, 120341 / 101000,
      120341 / 100000]
    (7562733 / 6250000 : ℝ) ≤
      μ i * (1 + portfolioPenalty portfolioInitState i 5) - 3 / 1000 := by
  fin_cases i <;> norm_num [portfolioPenalty_def, portfolioInitState_def]

private lemma rgpOpt_stage1_withdraw_dual (k₁ : Fin 3) (i : Fin 5) :
    let α : Fin 3 → ℝ := ![1 / 1000, 1 / 1000, 1001 / 1000]
    let β : Fin 3 → ℝ := ![4 / 1000000, 8 / 1000000, 1001001 / 1000000]
    let γ02 : ℝ := 1 / 1003000
    β k₁ ≤ α k₁ * (1 + portfolioPenalty (portfolioState₁ k₁) i 5) - 1 / 1000 +
      (if k₁ = 0 ∧ i = 2 then γ02 * (1 + portfolioPenalty (portfolioState₁ 0) 2 5) else 0) := by
  fin_cases k₁ <;> fin_cases i <;> norm_num [portfolioPenalty_def, portfolioState₁_apply]

/-- Exact LP optimality proof via explicit dual multipliers (`twoStageTerminalPortfolioRgpOpt`
minimizes `twoStagePortfolioRgpObj (1 / 1000)` over all `IsTwoStageTerminalPortfolioRgpFeasible`
triples, hence is Pareto efficient `IsMaxEfficient` for `twoStageTerminalPortfolioMetaObj`). -/
theorem isMinOn_and_isMaxEfficient_twoStageTerminalPortfolioRgpOpt :
    IsMinOn (fun v ↦ twoStagePortfolioRgpObj (1 / 1000) v.2.1 v.2.2)
      {v | IsTwoStageTerminalPortfolioRgpFeasible v.1 v.2.1 v.2.2}
      (twoStageTerminalPortfolioRgpOpt, twoStageTerminalPortfolioRgpOptDev,
        twoStageTerminalPortfolioRgpOptPhi) ∧
    IsMaxEfficient {x | IsTwoStagePortfolioFeasible x} twoStageTerminalPortfolioMetaObj
      twoStageTerminalPortfolioRgpOpt := by
  have hopt := twoStageTerminalPortfolioRgpOpt_feas_and_val
  have hmin : IsMinOn (fun v ↦ twoStagePortfolioRgpObj (1 / 1000) v.2.1 v.2.2)
      {v | IsTwoStageTerminalPortfolioRgpFeasible v.1 v.2.1 v.2.2}
      (twoStageTerminalPortfolioRgpOpt, twoStageTerminalPortfolioRgpOptDev,
        twoStageTerminalPortfolioRgpOptPhi) := by
    rintro ⟨d, δ, φ⟩ ⟨hd, hδ, hφ⟩
    change twoStagePortfolioRgpObj (1 / 1000) twoStageTerminalPortfolioRgpOptDev
      twoStageTerminalPortfolioRgpOptPhi ≤ twoStagePortfolioRgpObj (1 / 1000) δ φ
    rw [hopt.2]
    rcases hd with ⟨hx₀, hx₁w, hx₁r, hbal₀, hbal₁, hw₀, hw₁⟩
    let α : Fin 3 → ℝ := ![1 / 1000, 1 / 1000, 1001 / 1000]
    let β : Fin 3 → ℝ := ![4 / 1000000, 8 / 1000000, 1001001 / 1000000]
    let μ : Fin 5 → ℝ := ![6017 / 5000, 240679 / 200000, 120341 / 101000, 120341 / 101000,
      120341 / 100000]
    let γ02 : ℝ := 1 / 1003000
    have hphi : δ (0, 2) ≤ φ := sub_nonpos.mp (hφ (0, 2))
    have hrem : ∀ k₁ : Fin 3, ∑ i : Fin 5, d.x₁Remain k₁ i =
        (∑ i : Fin 5,
          (1 + portfolioGrowth i (portfolioState₁ k₁)) * ∑ j : Fin 5, d.x₀ j i.castSucc) -
          ∑ i : Fin 5, (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * d.x₁Withdraw k₁ i := by
      intro k₁
      have heq : ∀ i : Fin 5, d.x₁Remain k₁ i =
          (1 + portfolioGrowth i (portfolioState₁ k₁)) * (∑ j : Fin 5, d.x₀ j i.castSucc) -
            (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * d.x₁Withdraw k₁ i := fun i ↦ by
        linarith [hbal₁ k₁ i, Finset.mul_sum (Finset.univ : Finset (Fin 5))
          (fun j ↦ d.x₀ j i.castSucc) (1 + portfolioGrowth i (portfolioState₁ k₁))]
      simp_rw [heq, Finset.sum_sub_distrib]
    have h02_rem :
        γ02 * d.x₁Remain 0 2 =
          γ02 * (1 + portfolioGrowth 2 (portfolioState₁ 0)) *
              (∑ j : Fin 5, d.x₀ j (2 : Fin 5).castSucc) -
            γ02 * (1 + portfolioPenalty (portfolioState₁ 0) 2 5) * d.x₁Withdraw 0 2 := by
      have h02 : d.x₁Remain 0 2 =
          (1 + portfolioGrowth 2 (portfolioState₁ 0)) * (∑ j : Fin 5, d.x₀ j (2 : Fin 5).castSucc) -
            (1 + portfolioPenalty (portfolioState₁ 0) 2 5) * d.x₁Withdraw 0 2 := by
        linarith [hbal₁ 0 2, Finset.mul_sum (Finset.univ : Finset (Fin 5))
          (fun j ↦ d.x₀ j (2 : Fin 5).castSucc) (1 + portfolioGrowth 2 (portfolioState₁ 0))]
      rw [h02]; ring
    have hbal0_zero :
        (∑ i : Fin 5, μ i * 1000000) -
          ∑ i : Fin 5,
            μ i * ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j = 0 := by
      have hi : ∀ i : Fin 5,
          μ i * 1000000 =
            μ i * ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j :=
        fun i ↦ by rw [hbal₀ i, portfolioInitCapital_apply]
      simp_rw [← hi, sub_self]
    have hδ_expand : twoStagePortfolioRgpObj (1 / 1000) δ φ - 21036456457 / 10100 =
        (φ - δ (0, 2)) + γ02 * d.x₁Remain 0 2 +
        (7562733 / 6250000 : ℝ) * ((∑ i : Fin 5, d.x₀ i 5) - 250000) +
        (∑ k₁ : Fin 3, β k₁ * ((∑ i : Fin 5, d.x₁Withdraw k₁ i) - 250000)) +
        (∑ i : Fin 5, ∑ j : Fin 5,
          (μ i * (1 + portfolioPenalty portfolioInitState i j.castSucc) -
            ((∑ k₁ : Fin 3, α k₁ * (1 + portfolioGrowth j (portfolioState₁ k₁))) +
              if j = 2 then γ02 * (1 + portfolioGrowth 2 (portfolioState₁ 0)) else 0)) *
            d.x₀ i j.castSucc) +
        (∑ i : Fin 5, (μ i * (1 + portfolioPenalty portfolioInitState i 5) - 3 / 1000 -
          7562733 / 6250000) * d.x₀ i 5) +
        (∑ k₁ : Fin 3, ∑ i : Fin 5,
          ((α k₁ * (1 + portfolioPenalty (portfolioState₁ k₁) i 5) - 1 / 1000 +
            if k₁ = 0 ∧ i = 2 then γ02 * (1 + portfolioPenalty (portfolioState₁ 0) 2 5) else 0) -
              β k₁) * d.x₁Withdraw k₁ i) := by
      have h0 : δ (0, 0) = 6500000 - ∑ i : Fin 5, d.x₁Remain 0 i := by
        have := hδ (0, 0)
        simp only [twoStageTerminalPortfolioMetaObj_zero, twoStageTerminalObj₁_apply,
          twoStagePortfolioGoalVec_apply, twoStagePortfolioGoals_def] at this
        norm_num at this; linarith
      have h1 : δ (0, 1) = 7000000 - ∑ i : Fin 5, d.x₁Remain 1 i := by
        have := hδ (0, 1)
        simp only [twoStageTerminalPortfolioMetaObj_zero, twoStageTerminalObj₁_apply,
          twoStagePortfolioGoalVec_apply, twoStagePortfolioGoals_def] at this
        norm_num at this; linarith
      have h2 : δ (0, 2) = 7500000 - ∑ i : Fin 5, d.x₁Remain 2 i := by
        have := hδ (0, 2)
        simp only [twoStageTerminalPortfolioMetaObj_zero, twoStageTerminalObj₁_apply,
          twoStagePortfolioGoalVec_apply, twoStagePortfolioGoals_def] at this
        norm_num at this; linarith
      have h3 : δ (1, 0) = 500000 - ∑ i : Fin 5, (d.x₀ i 5 + d.x₁Withdraw 0 i) := by
        have := hδ (1, 0)
        simp only [twoStageTerminalPortfolioMetaObj_one, twoStagePortfolioObj₂_apply,
          twoStagePortfolioGoalVec_apply, twoStagePortfolioGoals_def] at this
        norm_num at this; linarith
      have h4 : δ (1, 1) = 750000 - ∑ i : Fin 5, (d.x₀ i 5 + d.x₁Withdraw 1 i) := by
        have := hδ (1, 1)
        simp only [twoStageTerminalPortfolioMetaObj_one, twoStagePortfolioObj₂_apply,
          twoStagePortfolioGoalVec_apply, twoStagePortfolioGoals_def] at this
        norm_num at this; linarith
      have h5 : δ (1, 2) = 1000000 - ∑ i : Fin 5, (d.x₀ i 5 + d.x₁Withdraw 2 i) := by
        have := hδ (1, 2)
        simp only [twoStageTerminalPortfolioMetaObj_one, twoStagePortfolioObj₂_apply,
          twoStagePortfolioGoalVec_apply, twoStagePortfolioGoals_def] at this
        norm_num at this; linarith
      have hr0 := hrem 0; have hr1 := hrem 1; have hr2 := hrem 2
      have hbal0' := hbal0_zero
      simp only [twoStagePortfolioRgpObj_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.sum_univ_five, Fin.sum_univ_six] at ⊢ hr0 hr1 hr2 hbal0' h02_rem h0 h1 h2 h3 h4 h5
      norm_num [portfolioGrowth_def, portfolioPenalty_def, portfolioInitState_def,
        portfolioState₁_apply, α, β, μ, γ02] at ⊢ hr0 hr1 hr2 hbal0' h02_rem h0 h1 h2 h3 h4 h5
      linarith
    have hnonneg : 0 ≤ twoStagePortfolioRgpObj (1 / 1000) δ φ - 21036456457 / 10100 := by
      rw [hδ_expand]
      have hw0' : (250000 : ℝ) ≤ ∑ i : Fin 5, d.x₀ i 5 := by
        simpa [minPortfolioWithdrawal_def] using hw₀
      have hw1' : ∀ k₁ : Fin 3, (250000 : ℝ) ≤ ∑ i : Fin 5, d.x₁Withdraw k₁ i := fun k₁ ↦ by
        simpa [minPortfolioWithdrawal_def] using hw₁ k₁
      have hβnn : ∀ k₁ : Fin 3, 0 ≤ β k₁ := fun k₁ ↦ by fin_cases k₁ <;> norm_num [β]
      refine add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_
      · linarith
      · exact mul_nonneg (by norm_num [γ02]) (hx₁r 0 2)
      · exact mul_nonneg (by norm_num) (sub_nonneg.mpr hw0')
      · exact Finset.sum_nonneg fun k₁ _ ↦ mul_nonneg (hβnn k₁) (sub_nonneg.mpr (hw1' k₁))
      · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (sub_nonneg.mpr (rgpOpt_stage0_transfer_dual i j)) (hx₀ i j.castSucc)
      · exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sub_nonneg.mpr (rgpOpt_stage0_withdraw_dual i)) (hx₀ i 5)
      · exact Finset.sum_nonneg fun k₁ _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (sub_nonneg.mpr (rgpOpt_stage1_withdraw_dual k₁ i)) (hx₁w k₁ i)
    linarith
  exact ⟨hmin, isMaxEfficient_of_isMinOn_twoStageTerminalPortfolioRgp
    (by norm_num : (0 : ℝ) < 1 / 1000) hopt.1 hmin⟩

end PortfolioRgpWitness

/-! ### Portfolio sign-reversal counterexample -/

section PortfolioSignReversal

/-- Perturbed feasible three-stage portfolio matching `sampleThreeStagePortfolioDecision` except
for withdrawing `€50,100` instead of `€50,000` from stock `I₁` at stage `1`. -/
noncomputable def goodPortfolioDecision : ThreeStagePortfolioDecision where
  x₀ := sampleThreeStagePortfolioDecision.x₀
  x₁ k₁ i j :=
    let w₁ : ℝ := if i = 0 then 50100 else 50000
    let avail := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
      (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000)
    if j = 5 then w₁
    else if j = i.castSucc then avail - (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * w₁
    else 0
  x₂Withdraw := sampleThreeStagePortfolioDecision.x₂Withdraw
  x₂Remain k₁ k₂ i :=
    let w₁ : ℝ := if i = 0 then 50100 else 50000
    let x₁Self := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
        (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) -
      (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * w₁
    (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * x₁Self -
      (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * 50000

/-- Feasible three-stage portfolio trading `€100,000` between stocks `I₁` and `I₃` at stage `0`,
incurring `€500 + €1,200 = €1,700` of avoidable transfer penalties and leaving it strictly
dominated across every objective and scenario by `goodPortfolioDecision`. -/
noncomputable def dominatedPortfolioDecision : ThreeStagePortfolioDecision where
  x₀ i j :=
    if i = 0 ∧ j = 0 then 849000
    else if i = 0 ∧ j = 2 then 100000
    else if i = 2 ∧ j = 0 then 100000
    else if i = 2 ∧ j = 2 then 847800
    else sampleThreeStagePortfolioDecision.x₀ i j
  x₁ k₁ i j :=
    let avail := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
      (if i = 0 then (949000 : ℝ) else if i = 2 then 947800
       else portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000)
    if j = 5 then 50000
    else if j = i.castSucc then avail - (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000
    else 0
  x₂Withdraw := sampleThreeStagePortfolioDecision.x₂Withdraw
  x₂Remain k₁ k₂ i :=
    let avail := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
      (if i = 0 then (949000 : ℝ) else if i = 2 then 947800
       else portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000)
    let x₁Self := avail - (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000
    (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * x₁Self -
      (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * 50000

private lemma portfolioPenalty_2_0_5 : portfolioPenalty 2 0 5 = 1 / 100 := by
  norm_num [portfolioPenalty_def]
private lemma portfolioPenalty_2_2_5 : portfolioPenalty 2 2 5 = 2 / 100 := by
  norm_num [portfolioPenalty_def]
private lemma portfolioPenalty_2_0_2 : portfolioPenalty 2 0 2 = 5 / 1000 := by
  norm_num [portfolioPenalty_def]
private lemma portfolioPenalty_2_2_0 : portfolioPenalty 2 2 0 = 12 / 1000 := by
  norm_num [portfolioPenalty_def]

private lemma dom_x₀_inflow (i : Fin 5) :
    (∑ j : Fin 5, dominatedPortfolioDecision.x₀ j i.castSucc) =
      if i = 0 then (949000 : ℝ) else if i = 2 then 947800
      else portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000 := by
  fin_cases i
  · simp [Fin.sum_univ_five, dominatedPortfolioDecision, sampleThreeStage_x₀_apply]
    norm_num
  · simp [Fin.sum_univ_five, dominatedPortfolioDecision, sampleThreeStage_x₀_apply,
      portfolioInitCapital_apply]
  · simp [Fin.sum_univ_five, dominatedPortfolioDecision, sampleThreeStage_x₀_apply]
    norm_num
  · simp [Fin.sum_univ_five, dominatedPortfolioDecision, sampleThreeStage_x₀_apply,
      portfolioInitCapital_apply]
  · simp [Fin.sum_univ_five, dominatedPortfolioDecision, sampleThreeStage_x₀_apply,
      portfolioInitCapital_apply]

/-- Feasibility of `goodPortfolioDecision` for `\label{eq:e33s}`. -/
theorem isThreeStagePortfolioFeasible_good :
    IsThreeStagePortfolioFeasible goodPortfolioDecision := by
  refine ⟨isThreeStagePortfolioFeasible_sample.1, fun k₁ i j ↦ ?_,
    isThreeStagePortfolioFeasible_sample.2.2.1, fun k₁ k₂ i ↦ ?_,
    isThreeStagePortfolioFeasible_sample.2.2.2.2.1, fun k₁ i ↦ ?_, fun k₁ k₂ i ↦ ?_,
    isThreeStagePortfolioFeasible_sample.2.2.2.2.2.2.2.1,
    fun k₁ ↦ ?_, isThreeStagePortfolioFeasible_sample.2.2.2.2.2.2.2.2.2⟩
  · dsimp only [goodPortfolioDecision]
    by_cases hj5 : j = 5
    · simp only [hj5, ↓reduceIte]; split_ifs <;> norm_num
    · by_cases hji : j = i.castSucc
      · rw [ite_eq_right hj5, ite_eq_left hji]
        refine (by norm_num : (0 : ℝ) ≤ 700000).trans (portfolio_x₁Self_bounds k₁ i ?_ ?_ ?_)
        · have hp := portfolioPenalty_withdraw_le 2 i; rw [portfolioInitCapital_apply]; linarith
        · split_ifs <;> norm_num
        · split_ifs <;> norm_num
      · rw [ite_eq_right hj5, ite_eq_right hji]
  · dsimp only [goodPortfolioDecision]
    refine portfolio_x₂Remain_nonneg k₁ k₂ i ?_ (by split_ifs <;> norm_num)
      (by split_ifs <;> norm_num)
    have hp := portfolioPenalty_withdraw_le 2 i; rw [portfolioInitCapital_apply]; linarith
  · rw [Fin.sum_univ_castSucc, Finset.sum_eq_single i]
    · conv_rhs => rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [show goodPortfolioDecision.x₀ j i.castSucc = 0 from
            sampleThreeStage_x₀_offdiag hji.symm, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
      change (1 + portfolioPenalty _ i i.castSucc) * goodPortfolioDecision.x₁ k₁ i i.castSucc +
        (1 + portfolioPenalty _ i 5) * goodPortfolioDecision.x₁ k₁ i 5 = _
      dsimp only [goodPortfolioDecision]
      simp only [h5, ↓reduceIte, portfolioPenalty_diag, sampleThreeStage_x₀_diag i]; ring
    · intro j _ hji; dsimp only [goodPortfolioDecision]
      have h5 : j.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last j
      have hji' : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hji
      simp only [h5, hji', ↓reduceIte, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · conv_rhs => rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      dsimp only [goodPortfolioDecision]
      have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
      have hji' : i.castSucc ≠ j.castSucc := Fin.castSucc_inj.ne.mpr hji.symm
      simp only [h5, hji', ↓reduceIte, mul_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [show goodPortfolioDecision.x₂Withdraw k₁ k₂ i = 50000 from rfl]
    dsimp only [goodPortfolioDecision]
    have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
    simp only [h5, ↓reduceIte]; ring
  · dsimp only [goodPortfolioDecision]
    rw [minPortfolioWithdrawal_def, Fin.sum_univ_five]; norm_num

/-- Feasibility of `dominatedPortfolioDecision` for `\label{eq:e33s}`. -/
theorem isThreeStagePortfolioFeasible_dominated :
    IsThreeStagePortfolioFeasible dominatedPortfolioDecision := by
  refine ⟨fun i j ↦ ?_, fun k₁ i j ↦ ?_, isThreeStagePortfolioFeasible_sample.2.2.1,
    fun k₁ k₂ i ↦ ?_, fun i ↦ ?_, fun k₁ i ↦ ?_, fun k₁ k₂ i ↦ ?_, ?_, fun k₁ ↦ ?_,
    isThreeStagePortfolioFeasible_sample.2.2.2.2.2.2.2.2.2⟩
  · dsimp only [dominatedPortfolioDecision]; split_ifs <;>
      first | exact isThreeStagePortfolioFeasible_sample.1 i j | norm_num
  · dsimp only [dominatedPortfolioDecision]
    by_cases hj5 : j = 5
    · simp only [hj5, ↓reduceIte]; norm_num
    · by_cases hji : j = i.castSucc
      · rw [ite_eq_right hj5, ite_eq_left hji]
        refine (by norm_num : (0 : ℝ) ≤ 700000).trans
          (portfolio_x₁Self_bounds k₁ i ?_ (by norm_num) (by norm_num))
        have hp := portfolioPenalty_withdraw_le 2 i
        rw [portfolioInitCapital_apply]; split_ifs <;> linarith
      · rw [ite_eq_right hj5, ite_eq_right hji]
  · dsimp only [dominatedPortfolioDecision]
    refine portfolio_x₂Remain_nonneg k₁ k₂ i ?_ (by norm_num) (by norm_num)
    have hp := portfolioPenalty_withdraw_le 2 i
    rw [portfolioInitCapital_apply]; split_ifs <;> linarith
  · have hb := isThreeStagePortfolioFeasible_sample.2.2.2.2.1 i
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [Fin.sum_univ_six, dominatedPortfolioDecision, sampleThreeStage_x₀_apply,
        portfolioInitState_def, portfolioInitCapital_apply, portfolioPenalty_2_0_2,
        portfolioPenalty_2_0_5, show portfolioPenalty 2 0 0 = 0 from portfolioPenalty_diag 2 0]
      norm_num
    · rcases eq_or_ne i 2 with rfl | hi2
      · simp [Fin.sum_univ_six, dominatedPortfolioDecision, sampleThreeStage_x₀_apply,
          portfolioInitState_def, portfolioInitCapital_apply, portfolioPenalty_2_2_0,
          portfolioPenalty_2_2_5, show portfolioPenalty 2 2 2 = 0 from portfolioPenalty_diag 2 2]
        norm_num
      · simpa [dominatedPortfolioDecision, hi0, hi2] using hb
  · rw [Fin.sum_univ_castSucc, Finset.sum_eq_single i]
    · conv_rhs => rw [← Finset.mul_sum, dom_x₀_inflow i]
      have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
      change (1 + portfolioPenalty _ i i.castSucc) * dominatedPortfolioDecision.x₁ k₁ i i.castSucc +
        (1 + portfolioPenalty _ i 5) * dominatedPortfolioDecision.x₁ k₁ i 5 = _
      dsimp only [dominatedPortfolioDecision]; simp only [h5, ↓reduceIte, portfolioPenalty_diag]
      ring
    · intro j _ hji; dsimp only [dominatedPortfolioDecision]
      have h5 : j.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last j
      have hji' : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hji
      simp only [h5, hji', ↓reduceIte, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · conv_rhs => rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      dsimp only [dominatedPortfolioDecision]
      have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
      have hji' : i.castSucc ≠ j.castSucc := Fin.castSucc_inj.ne.mpr hji.symm
      simp only [h5, hji', ↓reduceIte, mul_zero]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [show dominatedPortfolioDecision.x₂Withdraw k₁ k₂ i = 50000 from rfl]
    dsimp only [dominatedPortfolioDecision]
    have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
    simp only [h5, ↓reduceIte]; ring
  · dsimp only [dominatedPortfolioDecision]
    rw [minPortfolioWithdrawal_def, Fin.sum_univ_five]
    simp [sampleThreeStage_x₀_withdraw]; norm_num
  · dsimp only [dominatedPortfolioDecision]
    rw [minPortfolioWithdrawal_def, Fin.sum_univ_five]; norm_num

private lemma portfolioGrowth_zero_state₁_pos (k₁ : Fin 3) :
    4 / 100 ≤ portfolioGrowth 0 (portfolioState₁ k₁) := by
  fin_cases k₁ <;> norm_num [portfolioGrowth_def, portfolioState₁_apply]

/-- `goodPortfolioDecision` strictly maximization-dominates `dominatedPortfolioDecision` across
all `18` three-stage meta-objectives AND all `6` two-stage truncated meta-objectives. -/
theorem goodPortfolio_stronglyMaxDominates_dominated :
    StronglyMaxDominates (threeStagePortfolioMetaObj goodPortfolioDecision)
      (threeStagePortfolioMetaObj dominatedPortfolioDecision) ∧
    StronglyMaxDominates (twoStagePortfolioMetaObj goodPortfolioDecision.toTwoStage)
      (twoStagePortfolioMetaObj dominatedPortfolioDecision.toTwoStage) := by
  have hx0_lt : (∑ j : Fin 5, ∑ i : Fin 5, dominatedPortfolioDecision.x₀ i j.castSucc) <
      ∑ j : Fin 5, ∑ i : Fin 5, goodPortfolioDecision.x₀ i j.castSucc := by
    have hsumD : (∑ j : Fin 5, ∑ i : Fin 5, dominatedPortfolioDecision.x₀ i j.castSucc) =
        ∑ i : Fin 5, (if i = 0 then (949000 : ℝ) else if i = 2 then 947800
          else portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) :=
      Finset.sum_congr rfl fun i _ ↦ dom_x₀_inflow i
    have hsumG : (∑ j : Fin 5, ∑ i : Fin 5, goodPortfolioDecision.x₀ i j.castSucc) =
        ∑ i : Fin 5, (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
        (Finset.sum_eq_single i (fun j _ hji ↦ sampleThreeStage_x₀_offdiag hji)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (sampleThreeStage_x₀_diag i)
    rw [hsumD, hsumG, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [portfolioInitCapital_apply, portfolioPenalty_2_0_5, portfolioPenalty_2_2_5]
    linarith
  have hx1_entry_le : ∀ k₁ i (j : Fin 5),
      dominatedPortfolioDecision.x₁ k₁ i j.castSucc ≤ goodPortfolioDecision.x₁ k₁ i j.castSucc := by
    intro k₁ i j; dsimp only [dominatedPortfolioDecision, goodPortfolioDecision]
    have h5 : j.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last j
    simp only [h5, ↓reduceIte]
    by_cases hji : j.castSucc = i.castSucc
    · rw [ite_eq_left hji, ite_eq_left hji]
      rcases eq_or_ne i 0 with rfl | hi0
      · have hg0 := portfolioGrowth_zero_state₁_pos k₁
        have hp0 := portfolioPenalty_withdraw_le (portfolioState₁ k₁) 0
        simp only [↓reduceIte, portfolioInitCapital_apply, portfolioPenalty_2_0_5]
        linarith
      · rcases eq_or_ne i 2 with rfl | hi2
        · have hg2 := neg_one_fifth_le_portfolioGrowth 2 (portfolioState₁ k₁)
          simp only [hi0, ↓reduceIte, portfolioInitCapital_apply, portfolioPenalty_2_2_5]
          linarith
        · rw [ite_eq_right hi0, ite_eq_right hi2, ite_eq_right hi0]
    · rw [ite_eq_right hji, ite_eq_right hji]
  have hx2_le : ∀ k₁ k₂ i,
      dominatedPortfolioDecision.x₂Remain k₁ k₂ i ≤ goodPortfolioDecision.x₂Remain k₁ k₂ i := by
    intro k₁ k₂ i; dsimp only [dominatedPortfolioDecision, goodPortfolioDecision]
    rcases eq_or_ne i 0 with rfl | hi0
    · have hg2 := neg_one_fifth_le_portfolioGrowth 0 (portfolioState₂ k₁ k₂)
      have hg1 := portfolioGrowth_zero_state₁_pos k₁
      have hp1 := portfolioPenalty_withdraw_le (portfolioState₁ k₁) 0
      simp only [↓reduceIte, portfolioInitCapital_apply, portfolioPenalty_2_0_5]
      nlinarith
    · rcases eq_or_ne i 2 with rfl | hi2
      · have hg2 := neg_one_fifth_le_portfolioGrowth 2 (portfolioState₂ k₁ k₂)
        have hg1 := neg_one_fifth_le_portfolioGrowth 2 (portfolioState₁ k₁)
        simp only [hi0, ↓reduceIte, portfolioInitCapital_apply, portfolioPenalty_2_2_5]
        nlinarith
      · rw [ite_eq_right hi0, ite_eq_right hi2, ite_eq_right hi0]
  constructor
  · rintro ⟨n, k₁, k₂⟩; fin_cases n
    · change threeStagePortfolioObj₁ dominatedPortfolioDecision k₁ k₂ <
        threeStagePortfolioObj₁ goodPortfolioDecision k₁ k₂
      simp only [threeStagePortfolioObj₁_apply]
      have hs1 : (∑ j : Fin 5, ∑ i : Fin 5, dominatedPortfolioDecision.x₁ k₁ i j.castSucc) ≤
          ∑ j : Fin 5, ∑ i : Fin 5, goodPortfolioDecision.x₁ k₁ i j.castSucc :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hx1_entry_le k₁ i j
      have hs2 : (∑ i : Fin 5, dominatedPortfolioDecision.x₂Remain k₁ k₂ i) ≤
          ∑ i : Fin 5, goodPortfolioDecision.x₂Remain k₁ k₂ i :=
        Finset.sum_le_sum fun i _ ↦ hx2_le k₁ k₂ i
      have hsum := add_lt_add_of_lt_of_le hx0_lt hs1
      simp only [Finset.sum_add_distrib] at ⊢; linarith
    · change ∑ i : Fin 5, (dominatedPortfolioDecision.x₀ i 5 +
          dominatedPortfolioDecision.x₁ k₁ i 5 + dominatedPortfolioDecision.x₂Withdraw k₁ k₂ i) <
        ∑ i : Fin 5, (goodPortfolioDecision.x₀ i 5 +
          goodPortfolioDecision.x₁ k₁ i 5 + goodPortfolioDecision.x₂Withdraw k₁ k₂ i)
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      dsimp only [dominatedPortfolioDecision, goodPortfolioDecision]
      simp [sampleThreeStage_x₀_withdraw, sampleThreeStage_x₂Withdraw_apply]
      norm_num
  · rintro ⟨n, k₁⟩; fin_cases n
    · change twoStagePortfolioObj₁ dominatedPortfolioDecision.toTwoStage k₁ <
        twoStagePortfolioObj₁ goodPortfolioDecision.toTwoStage k₁
      simp only [twoStagePortfolioObj₁_apply, ThreeStagePortfolioDecision.toTwoStage_x₀,
        ThreeStagePortfolioDecision.toTwoStage_x₁Remain]
      have hs1 : (∑ i : Fin 5, ∑ j : Fin 5,
          (1 + portfolioPenalty (portfolioState₁ k₁) i j.castSucc) *
            dominatedPortfolioDecision.x₁ k₁ i j.castSucc) ≤
          ∑ i : Fin 5, ∑ j : Fin 5,
            (1 + portfolioPenalty (portfolioState₁ k₁) i j.castSucc) *
              goodPortfolioDecision.x₁ k₁ i j.castSucc := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hx1_entry_le k₁ i j) ?_
        linarith [portfolioPenalty_nonneg (portfolioState₁ k₁) i j.castSucc]
      linarith
    · change ∑ i : Fin 5, (dominatedPortfolioDecision.toTwoStage.x₀ i 5 +
          dominatedPortfolioDecision.toTwoStage.x₁Withdraw k₁ i) <
        ∑ i : Fin 5, (goodPortfolioDecision.toTwoStage.x₀ i 5 +
          goodPortfolioDecision.toTwoStage.x₁Withdraw k₁ i)
      rw [Fin.sum_univ_five, Fin.sum_univ_five]
      simp only [ThreeStagePortfolioDecision.toTwoStage_x₀,
        ThreeStagePortfolioDecision.toTwoStage_x₁Withdraw]
      dsimp only [dominatedPortfolioDecision, goodPortfolioDecision]
      simp [sampleThreeStage_x₀_withdraw]
      norm_num

/-- **Portfolio sign-reversal counterexample** (`\label{eq:e33sGP}` line 1283 and
`\label{eq:e32sGP}` line 1333): keeping the minimization equality sign `Z - δ = g` (instead of
shortfall `Z + δ = g`) for maximization assigns strictly smaller LP objective value to
`dominatedPortfolioDecision` (and its two-stage truncation) than to ANY wrong-sign RGP feasible
lift of `goodPortfolioDecision`, for every `ε ≥ 0`. -/
theorem portfolio_wrongSign_rgp_prefers_dominated {ε : ℝ} (hε : 0 ≤ ε) :
    let δ3Dom := fun q ↦ threeStagePortfolioMetaObj dominatedPortfolioDecision q -
      threeStagePortfolioGoalVec q
    let φ3Dom := Finset.univ.sup' Finset.univ_nonempty δ3Dom
    let δ2Dom := fun q ↦ twoStagePortfolioMetaObj dominatedPortfolioDecision.toTwoStage q -
      twoStagePortfolioGoalVec q
    let φ2Dom := Finset.univ.sup' Finset.univ_nonempty δ2Dom
    IsThreeStagePortfolioFeasible dominatedPortfolioDecision ∧
    IsThreeStagePortfolioFeasible goodPortfolioDecision ∧
    (∀ q, threeStagePortfolioMetaObj dominatedPortfolioDecision q - δ3Dom q =
      threeStagePortfolioGoalVec q) ∧ (∀ q, δ3Dom q - φ3Dom ≤ 0) ∧
    (∀ δ3Good φ3Good,
      (∀ q, threeStagePortfolioMetaObj goodPortfolioDecision q - δ3Good q =
        threeStagePortfolioGoalVec q) → (∀ q, δ3Good q - φ3Good ≤ 0) →
      threeStagePortfolioRgpObj ε δ3Dom φ3Dom < threeStagePortfolioRgpObj ε δ3Good φ3Good) ∧
    IsTwoStagePortfolioFeasible dominatedPortfolioDecision.toTwoStage ∧
    IsTwoStagePortfolioFeasible goodPortfolioDecision.toTwoStage ∧
    (∀ q, twoStagePortfolioMetaObj dominatedPortfolioDecision.toTwoStage q - δ2Dom q =
      twoStagePortfolioGoalVec q) ∧ (∀ q, δ2Dom q - φ2Dom ≤ 0) ∧
    (∀ δ2Good φ2Good,
      (∀ q, twoStagePortfolioMetaObj goodPortfolioDecision.toTwoStage q - δ2Good q =
        twoStagePortfolioGoalVec q) → (∀ q, δ2Good q - φ2Good ≤ 0) →
      twoStagePortfolioRgpObj ε δ2Dom φ2Dom < twoStagePortfolioRgpObj ε δ2Good φ2Good) := by
  intro δ3Dom φ3Dom δ2Dom φ2Dom
  obtain ⟨hdom3, hdom2⟩ := goodPortfolio_stronglyMaxDominates_dominated
  refine ⟨isThreeStagePortfolioFeasible_dominated, isThreeStagePortfolioFeasible_good,
    fun _ ↦ by ring, fun q ↦ sub_nonpos.mpr (Finset.le_sup' δ3Dom (Finset.mem_univ q)),
    fun δ3Good φ3Good hδG hφG ↦ ?_,
    isTwoStagePortfolioFeasible_toTwoStage_of_isThreeStagePortfolioFeasible
      isThreeStagePortfolioFeasible_dominated,
    isTwoStagePortfolioFeasible_toTwoStage_of_isThreeStagePortfolioFeasible
      isThreeStagePortfolioFeasible_good,
    fun _ ↦ by ring, fun q ↦ sub_nonpos.mpr (Finset.le_sup' δ2Dom (Finset.mem_univ q)),
    fun δ2Good φ2Good hδG hφG ↦ ?_⟩
  · have hlt : ∀ q, δ3Dom q < δ3Good q := fun q ↦ by
      rw [show δ3Good q = threeStagePortfolioMetaObj goodPortfolioDecision q -
        threeStagePortfolioGoalVec q by linarith [hδG q]]; exact sub_lt_sub_right (hdom3 q) _
    have hφ : φ3Dom < φ3Good := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun q _ ↦
      (hlt q).trans_le (sub_nonpos.mp (hφG q))
    have hs : (∑ k₂ : Fin 3, ∑ k₁ : Fin 3, ∑ n : Fin 2, δ3Dom (n, k₁, k₂)) ≤
        ∑ k₂ : Fin 3, ∑ k₁ : Fin 3, ∑ n : Fin 2, δ3Good (n, k₁, k₂) :=
      Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun k₁ _ ↦
        Finset.sum_le_sum fun n _ ↦ (hlt (n, k₁, k₂)).le
    exact add_lt_add_of_lt_of_le hφ (mul_le_mul_of_nonneg_left hs hε)
  · have hlt : ∀ q, δ2Dom q < δ2Good q := fun q ↦ by
      rw [show δ2Good q = twoStagePortfolioMetaObj goodPortfolioDecision.toTwoStage q -
        twoStagePortfolioGoalVec q by linarith [hδG q]]; exact sub_lt_sub_right (hdom2 q) _
    have hφ : φ2Dom < φ2Good := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun q _ ↦
      (hlt q).trans_le (sub_nonpos.mp (hφG q))
    have hs : (∑ k₁ : Fin 3, ∑ n : Fin 2, δ2Dom (n, k₁)) ≤
        ∑ k₁ : Fin 3, ∑ n : Fin 2, δ2Good (n, k₁) :=
      Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun n _ ↦ (hlt (n, k₁)).le
    exact add_lt_add_of_lt_of_le hφ (mul_le_mul_of_nonneg_left hs hε)

end PortfolioSignReversal

end Papers.arxiv_2312_11745
