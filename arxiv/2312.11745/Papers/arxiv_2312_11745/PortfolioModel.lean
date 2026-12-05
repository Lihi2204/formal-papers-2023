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

public import Papers.arxiv_2312_11745.GoalProgramming

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequential Portfolio Model and Feasibility

Formalization of the sequential portfolio selection data, transition rules, three-stage and
two-stage linear constraints, cumulative vs. terminal remained-fund objectives, and stage-2
truncation (`\label{portfolio}`,
`\label{tab:penS1}`–`\label{tab:penS5}`) of Babooshka Shavazipour and Theodor J. Stewart,
*A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive robust
decision-making under deep uncertainty* (`arXiv:2312.11745`,
`main.tex`), verified in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_11745.portfolioCanTransition`,
  `Papers.arxiv_2312_11745.portfolioInitState`,
  `Papers.arxiv_2312_11745.portfolioState₁`,
  `Papers.arxiv_2312_11745.portfolioState₂`,
  `Papers.arxiv_2312_11745.card_portfolioThreeStagePath`,
  `Papers.arxiv_2312_11745.card_portfolioThreeStageMetaObjective`,
  `Papers.arxiv_2312_11745.card_portfolioTwoStageMetaObjective`.
- `Papers.arxiv_2312_11745.portfolioGrowth`, `Papers.arxiv_2312_11745.portfolioPenalty`,
  `Papers.arxiv_2312_11745.portfolioInitCapital`,
  `Papers.arxiv_2312_11745.minPortfolioWithdrawal`,
  `Papers.arxiv_2312_11745.maxPortfolioWithdrawal`.
- `Papers.arxiv_2312_11745.ThreeStagePortfolioDecision`,
  `Papers.arxiv_2312_11745.threeStagePortfolioObj₁`,
  `Papers.arxiv_2312_11745.threeStageTerminalObj₁`,
  `Papers.arxiv_2312_11745.threeStagePortfolioObj₁_eq_add_terminal`,
  `Papers.arxiv_2312_11745.threeStagePortfolioObj₂`,
  `Papers.arxiv_2312_11745.IsThreeStagePortfolioFeasible`,
  `Papers.arxiv_2312_11745.IsThreeStagePortfolioBoundedFeasible`.
- `Papers.arxiv_2312_11745.TwoStagePortfolioDecision`,
  `Papers.arxiv_2312_11745.twoStagePortfolioObj₁`,
  `Papers.arxiv_2312_11745.twoStageTerminalObj₁`,
  `Papers.arxiv_2312_11745.twoStagePortfolioObj₁_eq_add_terminal`,
  `Papers.arxiv_2312_11745.twoStagePortfolioObj₂`,
  `Papers.arxiv_2312_11745.IsTwoStagePortfolioFeasible`,
  `Papers.arxiv_2312_11745.IsTwoStagePortfolioBoundedFeasible`,
  `Papers.arxiv_2312_11745.ThreeStagePortfolioDecision.toTwoStage`,
`Papers.arxiv_2312_11745.isTwoStagePortfolioFeasible_toTwoStage_of_isThreeStagePortfolioFeasible`,
  `Papers.arxiv_2312_11745.sampleThreeStagePortfolioDecision`,
  `Papers.arxiv_2312_11745.isThreeStagePortfolioBoundedFeasible_sample`.

## Source correspondence

- `\label{portfolio}`,
  `\label{tab:penS1}`–`\label{tab:penS5}`, `\label{fig:e3scenarios}`:
  `portfolioCanTransition`, `portfolioInitState`, `portfolioState₁`, `portfolioState₂`,
  `portfolioThreeStageBranching`, `portfolioTwoStageBranching`, `portfolioGrowth`,
  `portfolioPenalty`, `portfolioInitCapital`, `minPortfolioWithdrawal`, `maxPortfolioWithdrawal`.
- `\label{eq:e33s}`, `\label{tab:var}`:
  `ThreeStagePortfolioDecision`, `threeStagePortfolioObj₁`, `threeStageTerminalObj₁`,
  `threeStagePortfolioObj₂`, `IsThreeStagePortfolioFeasible`,
  `IsThreeStagePortfolioBoundedFeasible`, `TwoStagePortfolioDecision`, `twoStagePortfolioObj₁`,
  `twoStageTerminalObj₁`, `twoStagePortfolioObj₂`, `IsTwoStagePortfolioFeasible`,
  `IsTwoStagePortfolioBoundedFeasible`, `ThreeStagePortfolioDecision.toTwoStage`,
  `sampleThreeStagePortfolioDecision`.

## Formalization Notes

- `\label{tab:penS1}`–`\label{tab:penS5}`, `\label{eq:e33s}`: penalty tables print minus signs
  while the funds-balance equations multiply by `(1 + p_{ij})`, suppressing the state index `s`
  on `p_{s,i,j}`.
- `\label{eq:e33s}` lines 811, 821: stage-2 balance prints `\sum_{i=1}^5 ... x_{jik(1)}^1` for
  summation over `j`, and stage-2 minimum withdrawal prints `x_{i6k(1)k(2)}^0` for
  `x_{i6k(1)k(2)}^2`.
- `\label{eq:e33s}` line 792 and `\label{eq:e32s}` line 1239: displayed formulas `Z_1` add
  earlier-stage allocations `∑ (x^0 + x^1)` / `∑ x^0` to terminal remained funds, whereas the
  aspiration goals and reported outcomes evaluate terminal remained funds (`threeStageTerminalObj₁`,
  `twoStageTerminalObj₁`). Both variants and their exact difference identities are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2312_11745

/-! ### Economic states, transitions, and scenario tree -/

section ScenarioTree

/-- State transition adjacency: from economic state `s ∈ {S₁..S₅}` (`0..4`),
the next-stage state `s'` can remain unchanged or shift by at most one step (`|s - s'| ≤ 1`). -/
def portfolioCanTransition (s s' : Fin 5) : Prop :=
  s.val ≤ s'.val + 1 ∧ s'.val ≤ s.val + 1

theorem portfolioCanTransition_def (s s' : Fin 5) :
    portfolioCanTransition s s' = (s.val ≤ s'.val + 1 ∧ s'.val ≤ s.val + 1) := rfl

@[simp, grind =] theorem portfolioCanTransition_iff {s s' : Fin 5} :
    portfolioCanTransition s s' ↔ s.val ≤ s'.val + 1 ∧ s'.val ≤ s.val + 1 := Iff.rfl

/-- Decidability instance for the state transition relation `portfolioCanTransition`. -/
instance instDecidableRelPortfolioCanTransition : DecidableRel portfolioCanTransition :=
  fun s s' ↦ inferInstanceAs (Decidable (s.val ≤ s'.val + 1 ∧ s'.val ≤ s.val + 1))

/-- Every economic state can persist to the next stage (`portfolioCanTransition s s`). -/
theorem portfolioCanTransition_refl (s : Fin 5) : portfolioCanTransition s s := by
  rw [portfolioCanTransition_iff]; omega

/-- State transition adjacency is symmetric. -/
theorem portfolioCanTransition_symm {s s' : Fin 5} (h : portfolioCanTransition s s') :
    portfolioCanTransition s' s := by
  rw [portfolioCanTransition_iff] at h ⊢; omega

/-- Initial economic state at stage `0`: baseline inflation `S₃` (`2 : Fin 5`). -/
def portfolioInitState : Fin 5 := 2

theorem portfolioInitState_def : portfolioInitState = (2 : Fin 5) := rfl

/-- Stage-1 plausible states `K₁ = {S₂, S₃, S₄}` (`1, 2, 3 : Fin 5`) reachable from `S₃`. -/
def portfolioState₁ : Fin 3 → Fin 5 := ![1, 2, 3]

@[simp, grind =] theorem portfolioState₁_apply (k₁ : Fin 3) :
    portfolioState₁ k₁ = ⟨k₁.val + 1, by omega⟩ := by
  fin_cases k₁ <;> rfl

/-- Stage-2 conditional plausible states `K₂(k₁)` (`{S₁,S₂,S₃}`, `{S₂,S₃,S₄}`, or `{S₃,S₄,S₅}`)
given stage-1 realization `k₁ : Fin 3`. -/
def portfolioState₂ (k₁ k₂ : Fin 3) : Fin 5 := ⟨k₁.val + k₂.val, by omega⟩

@[simp, grind =] theorem portfolioState₂_apply (k₁ k₂ : Fin 3) :
    portfolioState₂ k₁ k₂ = ⟨k₁.val + k₂.val, by omega⟩ := rfl

/-- Every stage-1 state `portfolioState₁ k₁` is a valid transition from `portfolioInitState`. -/
theorem portfolioCanTransition_init_state₁ (k₁ : Fin 3) :
    portfolioCanTransition portfolioInitState (portfolioState₁ k₁) := by
  fin_cases k₁ <;> decide

/-- Every stage-2 state `portfolioState₂ k₁ k₂` is a valid transition from `portfolioState₁ k₁`. -/
theorem portfolioCanTransition_state₁_state₂ (k₁ k₂ : Fin 3) :
    portfolioCanTransition (portfolioState₁ k₁) (portfolioState₂ k₁ k₂) := by
  fin_cases k₁ <;> fin_cases k₂ <;> decide

/-- Branching vector `![3, 3]` of the three-stage sequential portfolio tree. -/
def portfolioThreeStageBranching : Fin (3 - 1) → ℕ := ![3, 3]

/-- Branching vector `![3]` of the two-stage sequential portfolio tree. -/
def portfolioTwoStageBranching : Fin (2 - 1) → ℕ := ![3]

/-- The three-stage portfolio problem has `3 × 3 = 9` scenario paths. -/
theorem card_portfolioThreeStagePath :
    Fintype.card (ScenarioPath portfolioThreeStageBranching) = 9 := by
  rw [card_scenarioPath, Fin.prod_univ_two]; rfl

/-- With `2` objectives and `9` scenario paths, the three-stage model has `18` meta-objectives. -/
theorem card_portfolioThreeStageMetaObjective :
    Fintype.card (MetaObjective 2 portfolioThreeStageBranching) = 18 := by
  rw [card_metaObjective]; rfl

/-- The two-stage portfolio problem has `3` scenarios. -/
theorem card_portfolioTwoStagePath :
    Fintype.card (ScenarioPath portfolioTwoStageBranching) = 3 := by
  rw [card_scenarioPath, Fin.prod_univ_one]; rfl

/-- With `2` objectives and `3` scenarios, the two-stage model has `6` meta-objectives. -/
theorem card_portfolioTwoStageMetaObjective :
    Fintype.card (MetaObjective 2 portfolioTwoStageBranching) = 6 := by
  rw [card_metaObjective]; rfl

end ScenarioTree

/-! ### Growth rates, penalty rates, initial capital, and withdrawal bounds -/

section Parameters

/-- Anticipated percentage growth rate `c_{i,s}` of stock `i ∈ {I₁..I₅}`
(`0..4`) under economic state `s ∈ {S₁..S₅}` (`0..4`), expressed as exact rational fractions. -/
noncomputable def portfolioGrowth : Fin 5 → Fin 5 → ℝ :=
  ![ ![-20 / 100,   4 / 100,  16 / 100,  20 / 100, 50 / 100],
     ![ -2 / 100,   8 / 100, 115 / 1000, 20 / 100, 30 / 100],
     ![  8 / 100,  85 / 1000,  9 / 100,  95 / 1000, 10 / 100],
     ![  4 / 100,   7 / 100,  12 / 100,  16 / 100, 20 / 100],
     ![-15 / 100,   6 / 100,  15 / 100,  20 / 100, 35 / 100] ]

theorem portfolioGrowth_def :
    portfolioGrowth =
      ![ ![-20 / 100,   4 / 100,  16 / 100,  20 / 100, 50 / 100],
         ![ -2 / 100,   8 / 100, 115 / 1000, 20 / 100, 30 / 100],
         ![  8 / 100,  85 / 1000,  9 / 100,  95 / 1000, 10 / 100],
         ![  4 / 100,   7 / 100,  12 / 100,  16 / 100, 20 / 100],
         ![-15 / 100,   6 / 100,  15 / 100,  20 / 100, 35 / 100] ] := rfl

/-- Every growth factor `1 + portfolioGrowth i s` is strictly positive (`-1 < portfolioGrowth i s`).
-/
theorem portfolioGrowth_gt_neg_one (i s : Fin 5) : -1 < portfolioGrowth i s := by
  fin_cases i <;> fin_cases s <;> norm_num [portfolioGrowth]

/-- State-dependent transfer and withdrawal penalty rate `p_{s,i,j}` (`\label{tab:penS1}`–
`\label{tab:penS5}`) in state `s : Fin 5`, from stock `i : Fin 5`, to destination `j : Fin 6`
(`0..4` = stocks `I₁..I₅`, `5` = cash withdrawal). -/
noncomputable def portfolioPenalty : Fin 5 → Fin 5 → Fin 6 → ℝ :=
  ![ ![ ![0,         25 / 1000,  3 / 100,   3 / 100,   2 / 100,   3 / 100],
        ![5 / 10000, 0,          1 / 100,   1 / 1000,  1 / 1000,  3 / 1000],
        ![1 / 10000, 1 / 1000,   0,         1 / 10000, 1 / 10000, 1 / 1000],
        ![1 / 10000, 1 / 10000,  8 / 1000,  0,         1 / 10000, 2 / 1000],
        ![1 / 1000,  25 / 1000,  3 / 100,   3 / 100,   0,         25 / 1000] ],
     ![ ![0,         1 / 100,   12 / 1000,  1 / 100,   7 / 1000,  2 / 100],
        ![5 / 1000,  0,          1 / 100,   5 / 1000,  3 / 1000,  4 / 1000],
        ![7 / 1000,  2 / 1000,   0,         1 / 10000, 2 / 1000,  3 / 1000],
        ![5 / 1000,  1 / 100,   15 / 1000,  0,         1 / 1000,  4 / 1000],
        ![2 / 1000,  1 / 100,   15 / 1000,  1 / 1000,  0,         15 / 1000] ],
     ![ ![0,         4 / 1000,   5 / 1000,  3 / 1000,  1 / 100,   1 / 100],
        ![11 / 1000, 0,          2 / 1000,  1 / 10000, 11 / 1000, 12 / 1000],
        ![12 / 1000, 1 / 100,    0,         3 / 1000,  1 / 100,   2 / 100],
        ![11 / 1000, 15 / 1000,  7 / 1000,  0,         1 / 100,   2 / 100],
        ![8 / 1000,  3 / 1000,   3 / 1000,  2 / 1000,  0,         8 / 1000] ],
     ![ ![0,         1 / 10000,  1 / 10000, 1 / 10000, 5 / 1000,  1 / 1000],
        ![2 / 100,   0,          1 / 1000,  1 / 1000,  2 / 100,   15 / 1000],
        ![3 / 100,   25 / 1000,  0,         7 / 1000,  3 / 100,   25 / 1000],
        ![3 / 100,   2 / 100,    1 / 1000,  0,         3 / 100,   25 / 1000],
        ![5 / 100,   1 / 10000,  1 / 10000, 1 / 10000, 0,         1 / 1000] ],
     ![ ![0,         1 / 10000,  1 / 10000, 1 / 10000, 15 / 1000, 2 / 1000],
        ![15 / 1000, 0,          5 / 10000, 1 / 1000,  25 / 1000, 15 / 1000],
        ![3 / 100,   25 / 1000,  0,         1 / 100,   3 / 100,   25 / 1000],
        ![25 / 1000, 2 / 100,    1 / 1000,  0,         3 / 100,   25 / 1000],
        ![1 / 10000, 1 / 10000,  1 / 10000, 1 / 10000, 0,         1 / 1000] ] ]

theorem portfolioPenalty_def :
    portfolioPenalty =
      ![ ![ ![0,         25 / 1000,  3 / 100,   3 / 100,   2 / 100,   3 / 100],
            ![5 / 10000, 0,          1 / 100,   1 / 1000,  1 / 1000,  3 / 1000],
            ![1 / 10000, 1 / 1000,   0,         1 / 10000, 1 / 10000, 1 / 1000],
            ![1 / 10000, 1 / 10000,  8 / 1000,  0,         1 / 10000, 2 / 1000],
            ![1 / 1000,  25 / 1000,  3 / 100,   3 / 100,   0,         25 / 1000] ],
         ![ ![0,         1 / 100,   12 / 1000,  1 / 100,   7 / 1000,  2 / 100],
            ![5 / 1000,  0,          1 / 100,   5 / 1000,  3 / 1000,  4 / 1000],
            ![7 / 1000,  2 / 1000,   0,         1 / 10000, 2 / 1000,  3 / 1000],
            ![5 / 1000,  1 / 100,   15 / 1000,  0,         1 / 1000,  4 / 1000],
            ![2 / 1000,  1 / 100,   15 / 1000,  1 / 1000,  0,         15 / 1000] ],
         ![ ![0,         4 / 1000,   5 / 1000,  3 / 1000,  1 / 100,   1 / 100],
            ![11 / 1000, 0,          2 / 1000,  1 / 10000, 11 / 1000, 12 / 1000],
            ![12 / 1000, 1 / 100,    0,         3 / 1000,  1 / 100,   2 / 100],
            ![11 / 1000, 15 / 1000,  7 / 1000,  0,         1 / 100,   2 / 100],
            ![8 / 1000,  3 / 1000,   3 / 1000,  2 / 1000,  0,         8 / 1000] ],
         ![ ![0,         1 / 10000,  1 / 10000, 1 / 10000, 5 / 1000,  1 / 1000],
            ![2 / 100,   0,          1 / 1000,  1 / 1000,  2 / 100,   15 / 1000],
            ![3 / 100,   25 / 1000,  0,         7 / 1000,  3 / 100,   25 / 1000],
            ![3 / 100,   2 / 100,    1 / 1000,  0,         3 / 100,   25 / 1000],
            ![5 / 100,   1 / 10000,  1 / 10000, 1 / 10000, 0,         1 / 1000] ],
         ![ ![0,         1 / 10000,  1 / 10000, 1 / 10000, 15 / 1000, 2 / 1000],
            ![15 / 1000, 0,          5 / 10000, 1 / 1000,  25 / 1000, 15 / 1000],
            ![3 / 100,   25 / 1000,  0,         1 / 100,   3 / 100,   25 / 1000],
            ![25 / 1000, 2 / 100,    1 / 1000,  0,         3 / 100,   25 / 1000],
            ![1 / 10000, 1 / 10000,  1 / 10000, 1 / 10000, 0,         1 / 1000] ] ] := rfl

/-- All transfer and withdrawal penalty rates `portfolioPenalty s i j` are nonnegative. -/
theorem portfolioPenalty_nonneg (s : Fin 5) (i : Fin 5) (j : Fin 6) :
    0 ≤ portfolioPenalty s i j := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;> norm_num [portfolioPenalty]

/-- Keeping funds in the same stock (`j = i.castSucc`) incurs zero penalty in every state. -/
@[simp, grind =] theorem portfolioPenalty_diag (s : Fin 5) (i : Fin 5) :
    portfolioPenalty s i i.castSucc = 0 := by
  fin_cases s <;> fin_cases i <;> rfl

/-- Initial available capital `b_i^0 = €1,000,000` in each of the five stocks (`main.tex` lines 654
and 911). -/
def portfolioInitCapital : Fin 5 → ℝ := fun _ ↦ 1000000

theorem portfolioInitCapital_def : portfolioInitCapital = fun _ : Fin 5 ↦ (1000000 : ℝ) := rfl

@[simp, grind =] theorem portfolioInitCapital_apply (i : Fin 5) :
    portfolioInitCapital i = 1000000 := rfl

/-- Total initial capital across all five stocks equals `€5,000,000`. -/
theorem sum_portfolioInitCapital : ∑ i : Fin 5, portfolioInitCapital i = 5000000 := by
  norm_num [portfolioInitCapital]

/-- Minimum required cash withdrawal `b_6^t = €250,000` at every stage (`main.tex` line 654). -/
def minPortfolioWithdrawal : ℝ := 250000

theorem minPortfolioWithdrawal_def : minPortfolioWithdrawal = 250000 := rfl

/-- Maximum cash withdrawal `€1,500,000` per stage stated in the problem description (`main.tex`
line 654). -/
def maxPortfolioWithdrawal : ℝ := 1500000

theorem maxPortfolioWithdrawal_def : maxPortfolioWithdrawal = 1500000 := rfl

end Parameters

/-! ### Three-stage and two-stage sequential portfolio optimization models -/

section PortfolioModels

/-- Decision variables of the three-stage sequential
portfolio optimization model: stage-0 allocations `x₀ i j` (`j < 5` inter-stock transfers,
`j = 5` withdrawal), stage-1 scenario-contingent allocations `x₁ k₁ i j`, stage-2 withdrawals
`x₂Withdraw k₁ k₂ i` (`x^2_{i6k(1)k(2)}`), and stage-2 remaining funds `x₂Remain k₁ k₂ i`
(`x^2_{i7k(1)k(2)}`). -/
@[ext]
structure ThreeStagePortfolioDecision where
  /-- Stage-0 allocation `x^0_{ij}` (`j < 5` to stock `j`, `j = 5` to withdrawal). -/
  x₀ : Fin 5 → Fin 6 → ℝ
  /-- Stage-1 contingent allocation `x^1_{ijk(1)}` given `k₁ : Fin 3`. -/
  x₁ : Fin 3 → Fin 5 → Fin 6 → ℝ
  /-- Stage-2 contingent cash withdrawal `x^2_{i6k(1)k(2)}` given `(k₁, k₂)`. -/
  x₂Withdraw : Fin 3 → Fin 3 → Fin 5 → ℝ
  /-- Stage-2 remaining invested fund `x^2_{i7k(1)k(2)}` given `(k₁, k₂)`. -/
  x₂Remain : Fin 3 → Fin 3 → Fin 5 → ℝ

/-- First three-stage objective `Z_{1k(1)k(2)}` (`\label{eq:e33s}` line 792): cumulative invested
funds across stages 0 and 1 plus remaining funds `x^2_{i7k(1)k(2)}` at the end of stage 2. -/
def threeStagePortfolioObj₁ (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) : ℝ :=
  (∑ j : Fin 5, ∑ i : Fin 5, (d.x₀ i j.castSucc + d.x₁ k₁ i j.castSucc)) +
    ∑ i : Fin 5, d.x₂Remain k₁ k₂ i

theorem threeStagePortfolioObj₁_def (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) :
    threeStagePortfolioObj₁ d k₁ k₂ =
      (∑ j : Fin 5, ∑ i : Fin 5, (d.x₀ i j.castSucc + d.x₁ k₁ i j.castSucc)) +
        ∑ i : Fin 5, d.x₂Remain k₁ k₂ i := rfl

@[simp, grind =] theorem threeStagePortfolioObj₁_apply (d : ThreeStagePortfolioDecision)
    (k₁ k₂ : Fin 3) :
    threeStagePortfolioObj₁ d k₁ k₂ =
      (∑ j : Fin 5, ∑ i : Fin 5, (d.x₀ i j.castSucc + d.x₁ k₁ i j.castSucc)) +
        ∑ i : Fin 5, d.x₂Remain k₁ k₂ i := rfl

/-- Terminal available remained fund `f_1 = ∑_{i=1}^5 x^2_{i7k(1)k(2)}` (`main.tex` line 763) at
the end of stage 2. -/
def threeStageTerminalObj₁ (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) : ℝ :=
  ∑ i : Fin 5, d.x₂Remain k₁ k₂ i

theorem threeStageTerminalObj₁_def (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) :
    threeStageTerminalObj₁ d k₁ k₂ = ∑ i : Fin 5, d.x₂Remain k₁ k₂ i := rfl

@[simp, grind =] theorem threeStageTerminalObj₁_apply (d : ThreeStagePortfolioDecision)
    (k₁ k₂ : Fin 3) :
    threeStageTerminalObj₁ d k₁ k₂ = ∑ i : Fin 5, d.x₂Remain k₁ k₂ i := rfl

/-- Relationship between the cumulative displayed objective `threeStagePortfolioObj₁` (`eq:e33s`)
and the terminal remained fund `threeStageTerminalObj₁`: they differ by the
sum of stage-0 and stage-1 invested funds `∑ (x^0_{ij} + x^1_{ijk(1)})`. -/
theorem threeStagePortfolioObj₁_eq_add_terminal (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) :
    threeStagePortfolioObj₁ d k₁ k₂ =
      (∑ j : Fin 5, ∑ i : Fin 5, (d.x₀ i j.castSucc + d.x₁ k₁ i j.castSucc)) +
        threeStageTerminalObj₁ d k₁ k₂ := rfl

/-- Second three-stage objective `Z_{2k(1)k(2)}` (`\label{eq:e33s}` line 796): total cash
withdrawals `∑_{i=1}^5 (x^0_{i6} + x^1_{i6k(1)} + x^2_{i6k(1)k(2)})` across all three stages. -/
def threeStagePortfolioObj₂ (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) : ℝ :=
  ∑ i : Fin 5, (d.x₀ i 5 + d.x₁ k₁ i 5 + d.x₂Withdraw k₁ k₂ i)

theorem threeStagePortfolioObj₂_def (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) :
    threeStagePortfolioObj₂ d k₁ k₂ =
      ∑ i : Fin 5, (d.x₀ i 5 + d.x₁ k₁ i 5 + d.x₂Withdraw k₁ k₂ i) := rfl

@[simp, grind =] theorem threeStagePortfolioObj₂_apply (d : ThreeStagePortfolioDecision)
    (k₁ k₂ : Fin 3) :
    threeStagePortfolioObj₂ d k₁ k₂ =
      ∑ i : Fin 5, (d.x₀ i 5 + d.x₁ k₁ i 5 + d.x₂Withdraw k₁ k₂ i) := rfl

/-- Feasibility predicate (`\label{eq:e33s}` lines 803–829) for the three-stage sequential
portfolio model: non-negativity, stage-0/1/2 funds balance equations, and stage-0/1/2 minimum
withdrawal constraints. -/
def IsThreeStagePortfolioFeasible (d : ThreeStagePortfolioDecision) : Prop :=
  (∀ i j, 0 ≤ d.x₀ i j) ∧
  (∀ k₁ i j, 0 ≤ d.x₁ k₁ i j) ∧
  (∀ k₁ k₂ i, 0 ≤ d.x₂Withdraw k₁ k₂ i) ∧
  (∀ k₁ k₂ i, 0 ≤ d.x₂Remain k₁ k₂ i) ∧
  (∀ i : Fin 5,
    ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j =
      portfolioInitCapital i) ∧
  (∀ (k₁ : Fin 3) (i : Fin 5),
    ∑ j : Fin 6, (1 + portfolioPenalty (portfolioState₁ k₁) i j) * d.x₁ k₁ i j =
      ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) * d.x₀ j i.castSucc) ∧
  (∀ (k₁ k₂ : Fin 3) (i : Fin 5),
    (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * d.x₂Withdraw k₁ k₂ i +
        d.x₂Remain k₁ k₂ i =
      ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * d.x₁ k₁ j i.castSucc) ∧
  minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
  (∀ k₁ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁ k₁ i 5) ∧
  (∀ k₁ k₂ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₂Withdraw k₁ k₂ i)

theorem isThreeStagePortfolioFeasible_def (d : ThreeStagePortfolioDecision) :
    IsThreeStagePortfolioFeasible d =
      ((∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k₁ i j, 0 ≤ d.x₁ k₁ i j) ∧ (∀ k₁ k₂ i, 0 ≤ d.x₂Withdraw k₁ k₂ i) ∧
      (∀ k₁ k₂ i, 0 ≤ d.x₂Remain k₁ k₂ i) ∧
      (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j =
        portfolioInitCapital i) ∧
      (∀ (k₁ : Fin 3) (i : Fin 5),
        ∑ j : Fin 6, (1 + portfolioPenalty (portfolioState₁ k₁) i j) * d.x₁ k₁ i j =
          ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) * d.x₀ j i.castSucc) ∧
      (∀ (k₁ k₂ : Fin 3) (i : Fin 5),
        (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * d.x₂Withdraw k₁ k₂ i +
            d.x₂Remain k₁ k₂ i =
          ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * d.x₁ k₁ j i.castSucc) ∧
      minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
      (∀ k₁ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁ k₁ i 5) ∧
      (∀ k₁ k₂ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₂Withdraw k₁ k₂ i)) := rfl

@[simp, grind =] theorem isThreeStagePortfolioFeasible_iff {d : ThreeStagePortfolioDecision} :
    IsThreeStagePortfolioFeasible d ↔
      (∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k₁ i j, 0 ≤ d.x₁ k₁ i j) ∧ (∀ k₁ k₂ i, 0 ≤ d.x₂Withdraw k₁ k₂ i) ∧
      (∀ k₁ k₂ i, 0 ≤ d.x₂Remain k₁ k₂ i) ∧
      (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j =
        portfolioInitCapital i) ∧
      (∀ (k₁ : Fin 3) (i : Fin 5),
        ∑ j : Fin 6, (1 + portfolioPenalty (portfolioState₁ k₁) i j) * d.x₁ k₁ i j =
          ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) * d.x₀ j i.castSucc) ∧
      (∀ (k₁ k₂ : Fin 3) (i : Fin 5),
        (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * d.x₂Withdraw k₁ k₂ i +
            d.x₂Remain k₁ k₂ i =
          ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * d.x₁ k₁ j i.castSucc) ∧
      minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
      (∀ k₁ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁ k₁ i 5) ∧
      (∀ k₁ k₂ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₂Withdraw k₁ k₂ i) := Iff.rfl

/-- Bounded three-stage portfolio feasibility incorporating the `maxPortfolioWithdrawal`
(`€1,500,000`) per-stage cash withdrawal upper bound stated at `main.tex` line 654. -/
def IsThreeStagePortfolioBoundedFeasible (d : ThreeStagePortfolioDecision) : Prop :=
  IsThreeStagePortfolioFeasible d ∧
  ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
  (∀ k₁ : Fin 3, ∑ i : Fin 5, d.x₁ k₁ i 5 ≤ maxPortfolioWithdrawal) ∧
  (∀ k₁ k₂ : Fin 3, ∑ i : Fin 5, d.x₂Withdraw k₁ k₂ i ≤ maxPortfolioWithdrawal)

theorem isThreeStagePortfolioBoundedFeasible_def (d : ThreeStagePortfolioDecision) :
    IsThreeStagePortfolioBoundedFeasible d =
      (IsThreeStagePortfolioFeasible d ∧
      ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
      (∀ k₁ : Fin 3, ∑ i : Fin 5, d.x₁ k₁ i 5 ≤ maxPortfolioWithdrawal) ∧
      (∀ k₁ k₂ : Fin 3, ∑ i : Fin 5, d.x₂Withdraw k₁ k₂ i ≤ maxPortfolioWithdrawal)) := rfl

@[simp, grind =] theorem isThreeStagePortfolioBoundedFeasible_iff
    {d : ThreeStagePortfolioDecision} :
    IsThreeStagePortfolioBoundedFeasible d ↔
      IsThreeStagePortfolioFeasible d ∧
      ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
      (∀ k₁ : Fin 3, ∑ i : Fin 5, d.x₁ k₁ i 5 ≤ maxPortfolioWithdrawal) ∧
      (∀ k₁ k₂ : Fin 3, ∑ i : Fin 5, d.x₂Withdraw k₁ k₂ i ≤ maxPortfolioWithdrawal) := Iff.rfl

/-- Decision variables of the two-stage sequential
portfolio optimization model: stage-0 allocations `x₀ i j`, stage-1 withdrawals `x₁Withdraw k₁ i`
(`x^1_{i6k(1)}`), and stage-1 remaining funds `x₁Remain k₁ i` (`x^1_{i7k(1)}`). -/
@[ext]
structure TwoStagePortfolioDecision where
  /-- Stage-0 allocation `x^0_{ij}` (`j < 5` to stock `j`, `j = 5` to withdrawal). -/
  x₀ : Fin 5 → Fin 6 → ℝ
  /-- Stage-1 contingent cash withdrawal `x^1_{i6k(1)}` given `k₁ : Fin 3`. -/
  x₁Withdraw : Fin 3 → Fin 5 → ℝ
  /-- Stage-1 remaining invested fund `x^1_{i7k(1)}` given `k₁ : Fin 3`. -/
  x₁Remain : Fin 3 → Fin 5 → ℝ

/-- First two-stage objective `Z_{1k(1)}` (`\label{eq:e32s}` line 1239): stage-0 invested funds
plus remaining funds `x^1_{i7k(1)}` at the end of stage 1. -/
def twoStagePortfolioObj₁ (d : TwoStagePortfolioDecision) (k₁ : Fin 3) : ℝ :=
  (∑ j : Fin 5, ∑ i : Fin 5, d.x₀ i j.castSucc) + ∑ i : Fin 5, d.x₁Remain k₁ i

theorem twoStagePortfolioObj₁_def (d : TwoStagePortfolioDecision) (k₁ : Fin 3) :
    twoStagePortfolioObj₁ d k₁ =
      (∑ j : Fin 5, ∑ i : Fin 5, d.x₀ i j.castSucc) + ∑ i : Fin 5, d.x₁Remain k₁ i := rfl

@[simp, grind =] theorem twoStagePortfolioObj₁_apply (d : TwoStagePortfolioDecision)
    (k₁ : Fin 3) :
    twoStagePortfolioObj₁ d k₁ =
      (∑ j : Fin 5, ∑ i : Fin 5, d.x₀ i j.castSucc) + ∑ i : Fin 5, d.x₁Remain k₁ i := rfl

/-- Terminal available remained fund `f_1 = ∑_{i=1}^5 x^1_{i7k(1)}` at the end of stage 1 for a
two-stage portfolio decision. -/
def twoStageTerminalObj₁ (d : TwoStagePortfolioDecision) (k₁ : Fin 3) : ℝ :=
  ∑ i : Fin 5, d.x₁Remain k₁ i

theorem twoStageTerminalObj₁_def (d : TwoStagePortfolioDecision) (k₁ : Fin 3) :
    twoStageTerminalObj₁ d k₁ = ∑ i : Fin 5, d.x₁Remain k₁ i := rfl

@[simp, grind =] theorem twoStageTerminalObj₁_apply (d : TwoStagePortfolioDecision) (k₁ : Fin 3) :
    twoStageTerminalObj₁ d k₁ = ∑ i : Fin 5, d.x₁Remain k₁ i := rfl

/-- Relationship between the cumulative displayed objective `twoStagePortfolioObj₁` (`eq:e32s`)
and the terminal remained fund `twoStageTerminalObj₁`. -/
theorem twoStagePortfolioObj₁_eq_add_terminal (d : TwoStagePortfolioDecision) (k₁ : Fin 3) :
    twoStagePortfolioObj₁ d k₁ =
      (∑ j : Fin 5, ∑ i : Fin 5, d.x₀ i j.castSucc) + twoStageTerminalObj₁ d k₁ := rfl

/-- Second two-stage objective `Z_{2k(1)}` (`\label{eq:e32s}` line 1242): cumulative cash
withdrawals `∑_{i=1}^5 (x^0_{i6} + x^1_{i6k(1)})` across stages 0 and 1. -/
def twoStagePortfolioObj₂ (d : TwoStagePortfolioDecision) (k₁ : Fin 3) : ℝ :=
  ∑ i : Fin 5, (d.x₀ i 5 + d.x₁Withdraw k₁ i)

theorem twoStagePortfolioObj₂_def (d : TwoStagePortfolioDecision) (k₁ : Fin 3) :
    twoStagePortfolioObj₂ d k₁ = ∑ i : Fin 5, (d.x₀ i 5 + d.x₁Withdraw k₁ i) := rfl

@[simp, grind =] theorem twoStagePortfolioObj₂_apply (d : TwoStagePortfolioDecision)
    (k₁ : Fin 3) :
    twoStagePortfolioObj₂ d k₁ = ∑ i : Fin 5, (d.x₀ i 5 + d.x₁Withdraw k₁ i) := rfl

/-- Feasibility predicate (`\label{eq:e32s}` lines 1246–1265) for the two-stage sequential
portfolio model. -/
def IsTwoStagePortfolioFeasible (d : TwoStagePortfolioDecision) : Prop :=
  (∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k₁ i, 0 ≤ d.x₁Withdraw k₁ i) ∧ (∀ k₁ i, 0 ≤ d.x₁Remain k₁ i) ∧
  (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j =
    portfolioInitCapital i) ∧
  (∀ (k₁ : Fin 3) (i : Fin 5),
    (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * d.x₁Withdraw k₁ i + d.x₁Remain k₁ i =
      ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) * d.x₀ j i.castSucc) ∧
  minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
  (∀ k₁ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁Withdraw k₁ i)

theorem isTwoStagePortfolioFeasible_def (d : TwoStagePortfolioDecision) :
    IsTwoStagePortfolioFeasible d =
      ((∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k₁ i, 0 ≤ d.x₁Withdraw k₁ i) ∧ (∀ k₁ i, 0 ≤ d.x₁Remain k₁ i) ∧
      (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j =
        portfolioInitCapital i) ∧
      (∀ (k₁ : Fin 3) (i : Fin 5),
        (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * d.x₁Withdraw k₁ i + d.x₁Remain k₁ i =
          ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) * d.x₀ j i.castSucc) ∧
      minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
      (∀ k₁ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁Withdraw k₁ i)) := rfl

@[simp, grind =] theorem isTwoStagePortfolioFeasible_iff {d : TwoStagePortfolioDecision} :
    IsTwoStagePortfolioFeasible d ↔
      (∀ i j, 0 ≤ d.x₀ i j) ∧ (∀ k₁ i, 0 ≤ d.x₁Withdraw k₁ i) ∧ (∀ k₁ i, 0 ≤ d.x₁Remain k₁ i) ∧
      (∀ i : Fin 5, ∑ j : Fin 6, (1 + portfolioPenalty portfolioInitState i j) * d.x₀ i j =
        portfolioInitCapital i) ∧
      (∀ (k₁ : Fin 3) (i : Fin 5),
        (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * d.x₁Withdraw k₁ i + d.x₁Remain k₁ i =
          ∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) * d.x₀ j i.castSucc) ∧
      minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₀ i 5 ∧
      (∀ k₁ : Fin 3, minPortfolioWithdrawal ≤ ∑ i : Fin 5, d.x₁Withdraw k₁ i) := Iff.rfl

/-- Bounded two-stage portfolio feasibility incorporating the `maxPortfolioWithdrawal`
(`€1,500,000`) per-stage cash withdrawal upper bound (`main.tex` line 654). -/
def IsTwoStagePortfolioBoundedFeasible (d : TwoStagePortfolioDecision) : Prop :=
  IsTwoStagePortfolioFeasible d ∧
  ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
  (∀ k₁ : Fin 3, ∑ i : Fin 5, d.x₁Withdraw k₁ i ≤ maxPortfolioWithdrawal)

theorem isTwoStagePortfolioBoundedFeasible_def (d : TwoStagePortfolioDecision) :
    IsTwoStagePortfolioBoundedFeasible d =
      (IsTwoStagePortfolioFeasible d ∧
      ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
      (∀ k₁ : Fin 3, ∑ i : Fin 5, d.x₁Withdraw k₁ i ≤ maxPortfolioWithdrawal)) := rfl

@[simp, grind =] theorem isTwoStagePortfolioBoundedFeasible_iff {d : TwoStagePortfolioDecision} :
    IsTwoStagePortfolioBoundedFeasible d ↔
      IsTwoStagePortfolioFeasible d ∧
      ∑ i : Fin 5, d.x₀ i 5 ≤ maxPortfolioWithdrawal ∧
      (∀ k₁ : Fin 3, ∑ i : Fin 5, d.x₁Withdraw k₁ i ≤ maxPortfolioWithdrawal) := Iff.rfl

/-- Truncates a three-stage portfolio policy `d` at stage 1 by retaining `d.x₀`,
setting stage-1 withdrawals to `d.x₁ k₁ i 5`, and aggregating the stage-1 reinvestment outlays
`∑_{j'=0}^4 (1 + p_{s₁(k₁),i,j'}) x^1_{ij'k(1)}` into remaining funds `x^1_{i7k(1)}`. -/
noncomputable def ThreeStagePortfolioDecision.toTwoStage (d : ThreeStagePortfolioDecision) :
    TwoStagePortfolioDecision where
  x₀ := d.x₀
  x₁Withdraw k₁ i := d.x₁ k₁ i 5
  x₁Remain k₁ i :=
    ∑ j : Fin 5, (1 + portfolioPenalty (portfolioState₁ k₁) i j.castSucc) * d.x₁ k₁ i j.castSucc

theorem ThreeStagePortfolioDecision.toTwoStage_def (d : ThreeStagePortfolioDecision) :
    d.toTwoStage =
      { x₀ := d.x₀
        x₁Withdraw := fun k₁ i ↦ d.x₁ k₁ i 5
        x₁Remain := fun k₁ i ↦
          ∑ j : Fin 5,
            (1 + portfolioPenalty (portfolioState₁ k₁) i j.castSucc) * d.x₁ k₁ i j.castSucc } :=
  rfl

@[simp, grind =] theorem ThreeStagePortfolioDecision.toTwoStage_x₀
    (d : ThreeStagePortfolioDecision) : d.toTwoStage.x₀ = d.x₀ := rfl

@[simp, grind =] theorem ThreeStagePortfolioDecision.toTwoStage_x₁Withdraw
    (d : ThreeStagePortfolioDecision) (k₁ : Fin 3) (i : Fin 5) :
    d.toTwoStage.x₁Withdraw k₁ i = d.x₁ k₁ i 5 := rfl

@[simp, grind =] theorem ThreeStagePortfolioDecision.toTwoStage_x₁Remain
    (d : ThreeStagePortfolioDecision) (k₁ : Fin 3) (i : Fin 5) :
    d.toTwoStage.x₁Remain k₁ i =
      ∑ j : Fin 5,
        (1 + portfolioPenalty (portfolioState₁ k₁) i j.castSucc) * d.x₁ k₁ i j.castSucc := rfl

/-- Stage-2 truncation for the sequential portfolio model: every feasible three-stage portfolio
decision `d` projects to a feasible two-stage portfolio decision `d.toTwoStage`. -/
theorem isTwoStagePortfolioFeasible_toTwoStage_of_isThreeStagePortfolioFeasible
    {d : ThreeStagePortfolioDecision} (hd : IsThreeStagePortfolioFeasible d) :
    IsTwoStagePortfolioFeasible d.toTwoStage := by
  rcases hd with ⟨hx₀, hx₁, _, _, hbal₀, hbal₁, _, hw₀, hw₁, _⟩
  refine ⟨hx₀, fun k₁ i ↦ hx₁ k₁ i 5, fun k₁ i ↦ ?_, hbal₀, fun k₁ i ↦ ?_, hw₀, hw₁⟩
  · dsimp only [ThreeStagePortfolioDecision.toTwoStage]
    refine Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ mul_nonneg ?_ (hx₁ k₁ i j.castSucc)
    linarith [portfolioPenalty_nonneg (portfolioState₁ k₁) i j.castSucc]
  · dsimp only [ThreeStagePortfolioDecision.toTwoStage]
    have hsum : (∑ j : Fin 6, (1 + portfolioPenalty (portfolioState₁ k₁) i j) * d.x₁ k₁ i j) =
        (∑ j : Fin 5,
          (1 + portfolioPenalty (portfolioState₁ k₁) i j.castSucc) * d.x₁ k₁ i j.castSucc) +
        (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * d.x₁ k₁ i 5 :=
      Fin.sum_univ_castSucc _
    rw [← hbal₁ k₁ i, hsum, add_comm]

/-- Stage-2 truncation preserves bounded withdrawal feasibility (`maxPortfolioWithdrawal`). -/
theorem isTwoStagePortfolioBoundedFeasible_toTwoStage_of_isThreeStagePortfolioBoundedFeasible
    {d : ThreeStagePortfolioDecision} (hd : IsThreeStagePortfolioBoundedFeasible d) :
    IsTwoStagePortfolioBoundedFeasible d.toTwoStage :=
  ⟨isTwoStagePortfolioFeasible_toTwoStage_of_isThreeStagePortfolioFeasible hd.1,
    hd.2.1, hd.2.2.1⟩

/-- Stage-1 cumulative withdrawals of `d.toTwoStage` match stages 0–1 withdrawals of `d`. -/
theorem twoStagePortfolioObj₂_toTwoStage_eq (d : ThreeStagePortfolioDecision) (k₁ : Fin 3) :
    twoStagePortfolioObj₂ d.toTwoStage k₁ = ∑ i : Fin 5, (d.x₀ i 5 + d.x₁ k₁ i 5) := rfl

/-- Explicit hold-and-withdraw three-stage policy withdrawing `€50,000` from each stock at every
stage (`€250,000` per stage) without cross-stock transfers, establishing non-vacuity of both
bounded and unbounded three-stage and two-stage portfolio feasibility predicates. -/
noncomputable def sampleThreeStagePortfolioDecision : ThreeStagePortfolioDecision where
  x₀ i j :=
    if j = 5 then 50000
    else if j = i.castSucc then portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000
    else 0
  x₁ k₁ i j :=
    let avail := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
      (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000)
    if j = 5 then 50000
    else if j = i.castSucc then avail - (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000
    else 0
  x₂Withdraw _ _ _ := 50000
  x₂Remain k₁ k₂ i :=
    let x₁Self := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
        (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) -
      (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000
    (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * x₁Self -
      (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * 50000

lemma neg_one_fifth_le_portfolioGrowth (i s : Fin 5) :
    (-1 / 5 : ℝ) ≤ portfolioGrowth i s := by
  fin_cases i <;> fin_cases s <;> norm_num [portfolioGrowth]

lemma portfolioPenalty_withdraw_le (s i : Fin 5) :
    portfolioPenalty s i 5 ≤ 3 / 100 := by
  fin_cases s <;> fin_cases i <;> norm_num [portfolioPenalty]

lemma portfolio_x₁Self_bounds (k₁ : Fin 3) (i : Fin 5) {c w₁ : ℝ}
    (hc : 947800 ≤ c) (hw0 : 0 ≤ w₁) (hw : w₁ ≤ 50100) :
    700000 ≤ (1 + portfolioGrowth i (portfolioState₁ k₁)) * c -
      (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * w₁ := by
  have hg := neg_one_fifth_le_portfolioGrowth i (portfolioState₁ k₁)
  have hq0 := portfolioPenalty_nonneg (portfolioState₁ k₁) i 5
  have hq := portfolioPenalty_withdraw_le (portfolioState₁ k₁) i
  nlinarith

lemma portfolio_x₂Remain_nonneg (k₁ k₂ : Fin 3) (i : Fin 5) {c w₁ : ℝ}
    (hc : 947800 ≤ c) (hw0 : 0 ≤ w₁) (hw : w₁ ≤ 50100) :
    0 ≤ (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) *
        ((1 + portfolioGrowth i (portfolioState₁ k₁)) * c -
          (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * w₁) -
      (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * 50000 := by
  have hx1 := portfolio_x₁Self_bounds k₁ i hc hw0 hw
  have hg2 := neg_one_fifth_le_portfolioGrowth i (portfolioState₂ k₁ k₂)
  have hr := portfolioPenalty_withdraw_le (portfolioState₂ k₁ k₂) i
  nlinarith

lemma sampleThreeStage_x₀_apply (i : Fin 5) (j : Fin 6) :
    sampleThreeStagePortfolioDecision.x₀ i j =
      if j = 5 then 50000
      else if j = i.castSucc then portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000
      else 0 := rfl

lemma sampleThreeStage_x₁_apply (k₁ : Fin 3) (i : Fin 5) (j : Fin 6) :
    sampleThreeStagePortfolioDecision.x₁ k₁ i j =
      let avail := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
        (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000)
      if j = 5 then 50000
      else if j = i.castSucc then avail - (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000
      else 0 := rfl

@[simp, grind =] lemma sampleThreeStage_x₂Withdraw_apply (k₁ k₂ : Fin 3) (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₂Withdraw k₁ k₂ i = 50000 := rfl

lemma sampleThreeStage_x₂Remain_apply (k₁ k₂ : Fin 3) (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₂Remain k₁ k₂ i =
      let x₁Self := (1 + portfolioGrowth i (portfolioState₁ k₁)) *
          (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) -
        (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000
      (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * x₁Self -
        (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * 50000 := rfl

lemma sampleThreeStage_x₀_offdiag {i j : Fin 5} (hji : j ≠ i) :
    sampleThreeStagePortfolioDecision.x₀ i j.castSucc = 0 := by
  dsimp only [sampleThreeStagePortfolioDecision]
  have h5 : j.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last j
  have hji' : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hji
  split_ifs <;> simp_all

lemma sampleThreeStage_x₀_diag (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₀ i i.castSucc =
      portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000 := by
  dsimp only [sampleThreeStagePortfolioDecision]
  have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
  split_ifs <;> simp_all

private lemma sampleThreeStage_x₁_offdiag (k₁ : Fin 3) {i j : Fin 5} (hji : j ≠ i) :
    sampleThreeStagePortfolioDecision.x₁ k₁ i j.castSucc = 0 := by
  dsimp only [sampleThreeStagePortfolioDecision]
  have h5 : j.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last j
  have hji' : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.ne.mpr hji
  split_ifs <;> simp_all

private lemma sampleThreeStage_x₁_diag (k₁ : Fin 3) (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₁ k₁ i i.castSucc =
      (1 + portfolioGrowth i (portfolioState₁ k₁)) *
        (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) -
      (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000 := by
  dsimp only [sampleThreeStagePortfolioDecision]
  have h5 : i.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last i
  split_ifs <;> simp_all

private lemma sampleThreeStage_x₀_withdraw_last (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₀ i (Fin.last 5) = 50000 := rfl

private lemma sampleThreeStage_x₁_withdraw_last (k₁ : Fin 3) (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₁ k₁ i (Fin.last 5) = 50000 := rfl

@[simp, grind =] lemma sampleThreeStage_x₀_withdraw (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₀ i 5 = 50000 := rfl

@[simp, grind =] lemma sampleThreeStage_x₁_withdraw (k₁ : Fin 3) (i : Fin 5) :
    sampleThreeStagePortfolioDecision.x₁ k₁ i 5 = 50000 := rfl

/-- `sampleThreeStagePortfolioDecision` satisfies all constraints of `\label{eq:e33s}`. -/
theorem isThreeStagePortfolioFeasible_sample :
    IsThreeStagePortfolioFeasible sampleThreeStagePortfolioDecision := by
  refine ⟨fun i j ↦ ?_, fun k₁ i j ↦ ?_,
    fun _ _ _ ↦ by norm_num [sampleThreeStagePortfolioDecision], fun k₁ k₂ i ↦ ?_,
    fun i ↦ ?_, fun k₁ i ↦ ?_, fun k₁ k₂ i ↦ ?_, ?_, fun k₁ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · dsimp only [sampleThreeStagePortfolioDecision]; split_ifs
    · norm_num
    · have hp1 := portfolioPenalty_withdraw_le 2 i; rw [portfolioInitCapital_apply]; linarith
    · exact le_rfl
  · dsimp only [sampleThreeStagePortfolioDecision]; split_ifs
    · norm_num
    · have hp1 := portfolioPenalty_withdraw_le 2 i
      exact le_trans (by norm_num) (portfolio_x₁Self_bounds k₁ i
        (by rw [portfolioInitCapital_apply]; linarith) (by norm_num) (by norm_num))
    · exact le_rfl
  · have hp1 := portfolioPenalty_withdraw_le 2 i
    exact portfolio_x₂Remain_nonneg k₁ k₂ i
      (by rw [portfolioInitCapital_apply]; linarith) (by norm_num) (by norm_num)
  · rw [Fin.sum_univ_castSucc, Finset.sum_eq_single i]
    · rw [sampleThreeStage_x₀_diag, sampleThreeStage_x₀_withdraw_last, portfolioInitState_def,
        portfolioPenalty_diag]
      change (1 + 0) * (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) +
        (1 + portfolioPenalty 2 i 5) * 50000 = portfolioInitCapital i; ring
    · intro j _ hji; rw [sampleThreeStage_x₀_offdiag hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Fin.sum_univ_castSucc, Finset.sum_eq_single i]
    · conv_rhs => rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [sampleThreeStage_x₀_offdiag hji.symm, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [sampleThreeStage_x₁_diag, sampleThreeStage_x₁_withdraw_last, sampleThreeStage_x₀_diag,
        portfolioPenalty_diag]
      change (1 + 0) * ((1 + portfolioGrowth i (portfolioState₁ k₁)) *
          (portfolioInitCapital i - (1 + portfolioPenalty 2 i 5) * 50000) -
        (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000) +
        (1 + portfolioPenalty (portfolioState₁ k₁) i 5) * 50000 = _; ring
    · intro j _ hji; rw [sampleThreeStage_x₁_offdiag k₁ hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · conv_rhs => rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [sampleThreeStage_x₁_offdiag k₁ hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [sampleThreeStage_x₁_diag]; dsimp only [sampleThreeStagePortfolioDecision]; ring
  · norm_num [minPortfolioWithdrawal, sampleThreeStagePortfolioDecision]
  · norm_num [minPortfolioWithdrawal, sampleThreeStagePortfolioDecision]
  · norm_num [minPortfolioWithdrawal, sampleThreeStagePortfolioDecision]

/-- `sampleThreeStagePortfolioDecision` also satisfies all `maxPortfolioWithdrawal` bounds. -/
theorem isThreeStagePortfolioBoundedFeasible_sample :
    IsThreeStagePortfolioBoundedFeasible sampleThreeStagePortfolioDecision :=
  ⟨isThreeStagePortfolioFeasible_sample,
    by norm_num [maxPortfolioWithdrawal, sampleThreeStagePortfolioDecision],
    fun _ ↦ by norm_num [maxPortfolioWithdrawal, sampleThreeStagePortfolioDecision],
    fun _ _ ↦ by norm_num [maxPortfolioWithdrawal, sampleThreeStagePortfolioDecision]⟩

/-- Truncating `sampleThreeStagePortfolioDecision` yields an explicit feasible solution to the
two-stage sequential portfolio model `\label{eq:e32s}` respecting `maxPortfolioWithdrawal`. -/
theorem isTwoStagePortfolioFeasible_sample :
    IsTwoStagePortfolioFeasible sampleThreeStagePortfolioDecision.toTwoStage :=
  isTwoStagePortfolioFeasible_toTwoStage_of_isThreeStagePortfolioFeasible
    isThreeStagePortfolioFeasible_sample

theorem isTwoStagePortfolioBoundedFeasible_sample :
    IsTwoStagePortfolioBoundedFeasible sampleThreeStagePortfolioDecision.toTwoStage :=
  isTwoStagePortfolioBoundedFeasible_toTwoStage_of_isThreeStagePortfolioBoundedFeasible
    isThreeStagePortfolioBoundedFeasible_sample

end PortfolioModels

end Papers.arxiv_2312_11745
