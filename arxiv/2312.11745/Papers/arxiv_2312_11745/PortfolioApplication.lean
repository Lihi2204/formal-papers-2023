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

public import Papers.arxiv_2312_11745.PortfolioMovingHorizon

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequential Portfolio Outcomes, Robustness, and SB-EAF Comparison

Formalization of total-profit robustness, the concrete
`2 × 2`-stage moving-horizon and robust three-stage portfolio strategies,
feasibility analysis of the reported stage-1 `S_4` stock allocation in `\label{tab:3s}`, the
`(S_3, S_3)` withdrawal arithmetic check, and scenario-based empirical attainment surface
comparison of Babooshka Shavazipour and Theodor J. Stewart, *A novel
multi-stage multi-scenario multi-objective optimisation framework for adaptive robust
decision-making under deep uncertainty* (`arXiv:2312.11745`,
`main.tex`), verified in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_11745.portfolioTotalProfit`,
  `Papers.arxiv_2312_11745.minAcceptableProfit`,
  `Papers.arxiv_2312_11745.minAcceptableProfit_eq_tenth_initCapital`,
  `Papers.arxiv_2312_11745.IsProfitRobust`.
- `Papers.arxiv_2312_11745.movingHorizonPortfolioSolution`,
  `Papers.arxiv_2312_11745.isMovingHorizonPortfolioBoundedFeasible_solution`,
  `Papers.arxiv_2312_11745.movingHorizonSolutionOutcomes`,
  `Papers.arxiv_2312_11745.movingHorizonPortfolioSolution_matches_reported_within_100`,
  `Papers.arxiv_2312_11745.not_isProfitRobust_movingHorizonPortfolioSolution`.
- `Papers.arxiv_2312_11745.table9_threeStage_S4_infeasible_bound`,
  `Papers.arxiv_2312_11745.threeStageRobustPortfolioDecision`,
  `Papers.arxiv_2312_11745.isThreeStagePortfolioBoundedFeasible_robust`,
  `Papers.arxiv_2312_11745.isProfitRobust_threeStageRobustPortfolioDecision`.
- `Papers.arxiv_2312_11745.threeStageReportedOutcomes`,
  `Papers.arxiv_2312_11745.movingHorizonReportedOutcomes`,
  `Papers.arxiv_2312_11745.isProfitRobust_threeStageReportedOutcomes`,
  `Papers.arxiv_2312_11745.not_isProfitRobust_movingHorizonReportedOutcomes`,
  `Papers.arxiv_2312_11745.movingHorizonReportedOutcomes_worstPath_neg`,
  `Papers.arxiv_2312_11745.threeStageReportedOutcomes_dominates_movingHorizon_lastPath`,
  `Papers.arxiv_2312_11745.table9_movingHorizon_S3_S3_withdrawal_mismatch`,
  `Papers.arxiv_2312_11745.portfolioCandidateOutcomes`,
  `Papers.arxiv_2312_11745.threeStage_vs_movingHorizon_attainment_surfaces`.

## Source correspondence

- `\label{dis}`, `\label{tab:benefit23s}` (`main.tex` lines 982–1022): `portfolioTotalProfit`,
  `minAcceptableProfit`, `minAcceptableProfit_eq_tenth_initCapital`, `IsProfitRobust`,
  `isProfitRobust_threeStageReportedOutcomes`, `not_isProfitRobust_movingHorizonReportedOutcomes`,
  `movingHorizonReportedOutcomes_worstPath_neg`, `isProfitRobust_threeStageRobustPortfolioDecision`.
- `\label{tab:3s}` (`main.tex` lines 891–942): `movingHorizonPortfolioSolution`,
  `movingHorizonPortfolioSolution_matches_reported_within_100`,
  `table9_threeStage_S4_infeasible_bound`, `threeStageRobustPortfolioDecision`,
  `threeStageReportedOutcomes`, `movingHorizonReportedOutcomes`,
  `threeStageReportedOutcomes_dominates_movingHorizon_lastPath`,
  `table9_movingHorizon_S3_S3_withdrawal_mismatch`.
- `\label{fig:sbeaf}` (`main.tex` lines 945–968, `Portfolio_sb_eafn_scen1.jpeg`):
  `portfolioCandidateOutcomes`, `threeStage_vs_movingHorizon_attainment_surfaces`.

## Formalization Notes

- `\label{tab:3s}` line 919: under the exact transition penalties of `\label{tab:penS3}` and
  `\label{tab:penS4}`, no feasible three-stage policy with `∑ i, d.x₁ 2 i 5 ≥ 500,000` can attain
  the reported stage-1 `S_4` allocation `5,172,200` in stock `I_1`
  (`table9_threeStage_S4_infeasible_bound` establishes the strict LP upper bound
  `27,682,303,043,750 / 5,371,443 < 5,153,607 < 5,172,200`).
- `\label{tab:3s}` line 928 and `\label{tab:benefit23s}` line 1008: `(S_3, S_3)` moving-horizon
  withdrawals `250,000 + 250,000 + 761,110 = 1,261,110` differ from printed `1,312,180`, while
  the printed profit `1,353,200` reflects `1,261,110` rounded (`1,353,210`);
  `table9_movingHorizon_S3_S3_withdrawal_mismatch` verifies both formulas, and other cells match
  `movingHorizonPortfolioSolution` within `< 78` EUR (`±100` rounding) while preserving all
  robustness inequalities.
-/

@[expose] public section

namespace Papers.arxiv_2312_11745

open Multiobjective

/-! ### Total-profit robustness analysis -/

section ProfitRobustness

/-- Total profit over the investment horizon (`main.tex` line 986): final remained fund plus
cumulative withdrawals minus the initial capital of `€5,000,000`. -/
def portfolioTotalProfit (remained withdrawal : ℝ) : ℝ :=
  remained + withdrawal - 5000000

theorem portfolioTotalProfit_def (remained withdrawal : ℝ) :
    portfolioTotalProfit remained withdrawal = remained + withdrawal - 5000000 := rfl

@[simp, grind =] theorem portfolioTotalProfit_apply (remained withdrawal : ℝ) :
    portfolioTotalProfit remained withdrawal = remained + withdrawal - 5000000 := rfl

/-- Decision-maker's minimum acceptable total profit threshold (`10%` of `€5,000,000`, i.e.,
`€500,000`, `main.tex` line 986). -/
def minAcceptableProfit : ℝ := 500000

theorem minAcceptableProfit_def : minAcceptableProfit = 500000 := rfl

/-- `minAcceptableProfit` equals `10%` of total initial capital `∑ i, portfolioInitCapital i`. -/
theorem minAcceptableProfit_eq_tenth_initCapital :
    minAcceptableProfit = (1 / 10 : ℝ) * ∑ i : Fin 5, portfolioInitCapital i := by
  rw [sum_portfolioInitCapital]; norm_num [minAcceptableProfit]

/-- Robustness criterion (`main.tex` lines 985–986): a scenario-path `(remained, withdrawal)`
outcome profile is profit-robust if every scenario path `(k₁, k₂)` achieves at least
`minAcceptableProfit`. -/
def IsProfitRobust (outcomes : Fin 3 → Fin 3 → ℝ × ℝ) : Prop :=
  ∀ k₁ k₂ : Fin 3, minAcceptableProfit ≤ portfolioTotalProfit (outcomes k₁ k₂).1 (outcomes k₁ k₂).2

theorem isProfitRobust_def (outcomes : Fin 3 → Fin 3 → ℝ × ℝ) :
    IsProfitRobust outcomes =
      (∀ k₁ k₂ : Fin 3,
        minAcceptableProfit ≤ portfolioTotalProfit (outcomes k₁ k₂).1 (outcomes k₁ k₂).2) :=
  rfl

@[simp, grind =] theorem isProfitRobust_iff {outcomes : Fin 3 → Fin 3 → ℝ × ℝ} :
    IsProfitRobust outcomes ↔
      ∀ k₁ k₂ : Fin 3,
        minAcceptableProfit ≤ portfolioTotalProfit (outcomes k₁ k₂).1 (outcomes k₁ k₂).2 :=
  Iff.rfl

/-- Exact pathwise `(threeStageTerminalObj₁, threeStagePortfolioObj₂)` outcome profile of any
`ThreeStagePortfolioDecision`. -/
def threeStagePortfolioOutcomes (d : ThreeStagePortfolioDecision) (k₁ k₂ : Fin 3) : ℝ × ℝ :=
  (threeStageTerminalObj₁ d k₁ k₂, threeStagePortfolioObj₂ d k₁ k₂)

@[simp, grind =] theorem threeStagePortfolioOutcomes_apply (d : ThreeStagePortfolioDecision)
    (k₁ k₂ : Fin 3) :
    threeStagePortfolioOutcomes d k₁ k₂ =
      (threeStageTerminalObj₁ d k₁ k₂, threeStagePortfolioObj₂ d k₁ k₂) := rfl

/-- Reported `(remained fund, total withdrawal)` outcomes across all `9` scenario paths for the
three-stage RGP solution (`\label{tab:3s}` lines 911–921, `\label{tab:benefit23s}` lines
1003–1013). -/
def threeStageReportedOutcomes : Fin 3 → Fin 3 → ℝ × ℝ :=
  ![ ![(3697200, 1857300), (4127600, 1485600), (4791900,  866700)],
     ![(4521000, 1424800), (4944700, 1428000), (5352800, 1297900)],
     ![(5123500, 1617600), (5583700, 1372300), (7507800, 1000000)] ]

theorem threeStageReportedOutcomes_def :
    threeStageReportedOutcomes =
      ![ ![(3697200, 1857300), (4127600, 1485600), (4791900,  866700)],
         ![(4521000, 1424800), (4944700, 1428000), (5352800, 1297900)],
         ![(5123500, 1617600), (5583700, 1372300), (7507800, 1000000)] ] := rfl

/-- Reported `(remained fund, total withdrawal)` outcomes across all `9` scenario paths for the
two-stage moving-horizon (`2 × 2`-stage) solution (`\label{tab:3s}` lines 923–933,
`\label{tab:benefit23s}` lines 1003–1013). -/
def movingHorizonReportedOutcomes : Fin 3 → Fin 3 → ℝ × ℝ :=
  ![ ![(4172400,  750000), (4759800,  789930), (5172400,  750000)],
     ![(4668200, 1282200), (5092100, 1312180), (5667500, 1000000)],
     ![(4653700, 1927800), (5366900, 1427300), (7305600, 1000000)] ]

theorem movingHorizonReportedOutcomes_def :
    movingHorizonReportedOutcomes =
      ![ ![(4172400,  750000), (4759800,  789930), (5172400,  750000)],
         ![(4668200, 1282200), (5092100, 1312180), (5667500, 1000000)],
         ![(4653700, 1927800), (5366900, 1427300), (7305600, 1000000)] ] := rfl

/-- Reported three-stage portfolio outcomes achieve at least `€554,500 ≥ €500,000`
(`minAcceptableProfit`) across all `9` scenario paths. -/
theorem isProfitRobust_threeStageReportedOutcomes :
    IsProfitRobust threeStageReportedOutcomes := by
  intro k₁ k₂
  fin_cases k₁ <;> fin_cases k₂ <;>
    norm_num [portfolioTotalProfit, minAcceptableProfit, threeStageReportedOutcomes]

/-- Failure of two-stage moving-horizon reported outcomes: on the worst-case
scenario path `(0, 0)` = `(S₂, S₁)`, the `2 × 2`-stage moving-horizon solution incurs a net loss
(`-€77,600 < 0 < €500,000`, reported as `-€77,640` unrounded) and is not profit-robust. -/
theorem not_isProfitRobust_movingHorizonReportedOutcomes :
    ¬ IsProfitRobust movingHorizonReportedOutcomes := by
  intro h
  have h00 := h 0 0
  norm_num [portfolioTotalProfit, minAcceptableProfit, movingHorizonReportedOutcomes] at h00

/-- On worst-case path `(0, 0)` = `(S₂, S₁)`, `movingHorizonReportedOutcomes` has negative total
profit (`-77,600 < 0`). -/
theorem movingHorizonReportedOutcomes_worstPath_neg :
    portfolioTotalProfit (movingHorizonReportedOutcomes 0 0).1
      (movingHorizonReportedOutcomes 0 0).2 = -77600 := by
  norm_num [portfolioTotalProfit, movingHorizonReportedOutcomes]

/-- Strict dominance in scenario path `s₉ = (S₄, S₅)` (`main.tex` line 955): on path `(2, 2)`,
the three-stage outcome `(7,507,800, 1,000,000)` strictly dominates the `2 × 2`-stage
moving-horizon outcome `(7,305,600, 1,000,000)` in remained fund while tying in withdrawal. -/
theorem threeStageReportedOutcomes_dominates_movingHorizon_lastPath :
    threeStageReportedOutcomes 2 2 = (7507800, 1000000) ∧
    movingHorizonReportedOutcomes 2 2 = (7305600, 1000000) ∧
    (movingHorizonReportedOutcomes 2 2).1 < (threeStageReportedOutcomes 2 2).1 ∧
    (movingHorizonReportedOutcomes 2 2).2 ≤ (threeStageReportedOutcomes 2 2).2 := by
  norm_num [threeStageReportedOutcomes, movingHorizonReportedOutcomes]

end ProfitRobustness

/-! ### Moving-horizon solution realizing the reported `2 × 2`-stage portfolio -/

section ConcreteMovingHorizonPortfolio

-- Concrete submodel allocations and recourse withdrawals for `movingHorizonPortfolioSolution`.
private noncomputable def mhModel0 : TwoStagePortfolioDecision where
  x₀ :=
    ![ ![1000000,      0, 0, 0,             0,      0],
       ![      0, 1000000, 0, 0,            0,      0],
       ![      0,  584010, 0, 0, 41014990 / 101,    0],
       ![      0,       0, 0, 0, 100000000 / 101,   0],
       ![      0,       0, 0, 0,        748000, 250000] ]
  x₁Withdraw :=
    ![ ![0, 0, 0, 0, 250000],
       ![0, 0, 0, 0, 250000],
       ![0, 0, 0, 0, 250000] ]
  x₁Remain k₁ i :=
    (∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) *
      (![ ![1000000,      0, 0, 0,             0,      0],
          ![      0, 1000000, 0, 0,            0,      0],
          ![      0,  584010, 0, 0, 41014990 / 101,    0],
          ![      0,       0, 0, 0, 100000000 / 101,   0],
          ![      0,       0, 0, 0,        748000, 250000] ] j i.castSucc)) -
      (1 + portfolioPenalty (portfolioState₁ k₁) i 5) *
        (![ ![0, 0, 0, 0, 250000],
            ![0, 0, 0, 0, 250000],
            ![0, 0, 0, 0, 250000] ] k₁ i)

private noncomputable def mhModel1X0 : Fin 5 → Fin 6 → ℝ :=
  ![ ![1040000, 0, 0,                   0,             0,      0],
     ![      0, 0, 0,                   0, 24741200 / 17, 250000],
     ![      0, 0, 0,                   0,             0,      0],
     ![      0, 0, 0,                   0,             0,      0],
     ![      0, 0, 0, 3833381079800 / 1718717, 684000 / 17,  0] ]

private noncomputable def mhModel2X0 : Fin 5 → Fin 6 → ℝ :=
  ![ ![1160000,          0, 0, 0,             0,      0],
     ![      0, 35323423 / 20, 0, 0,          0,      0],
     ![      0,          0, 0, 0,             0,      0],
     ![      0,          0, 0, 0,             0,      0],
     ![      0,          0, 0, 0, 447190877 / 202, 250000] ]

private noncomputable def mhModel3X0 : Fin 5 → Fin 6 → ℝ :=
  ![ ![      1200000, 0, 0, 0, 0,      0],
     ![31680200 / 17, 0, 0, 0, 0,      0],
     ![            0, 0, 0, 0, 0,      0],
     ![            0, 0, 0, 0, 0,      0],
     ![598071680 / 303, 0, 0, 0, 0, 500000] ]

private noncomputable def mhModelRecourse (x0 : Fin 5 → Fin 6 → ℝ)
    (states : Fin 3 → Fin 5) (w2 : Fin 3 → Fin 5 → ℝ) : TwoStagePortfolioDecision where
  x₀ := x0
  x₁Withdraw := w2
  x₁Remain k₂ i :=
    (∑ j : Fin 5, (1 + portfolioGrowth i (states k₂)) * x0 j i.castSucc) -
      (1 + portfolioPenalty (states k₂) i 5) * w2 k₂ i

private noncomputable def mhW1 : Fin 3 → Fin 5 → ℝ :=
  ![ ![0, 0, 0, 250000,      0],
     ![0, 0, 0,  58470, 231460],
     ![0, 0, 0,      0, 250000] ]

private noncomputable def mhW2 : Fin 3 → Fin 5 → ℝ :=
  ![ ![0, 152160, 0, 0, 630040],
     ![0, 367650, 0, 0, 393460],
     ![0,      0, 0, 0, 500000] ]

private noncomputable def mhW3 : Fin 3 → Fin 5 → ℝ :=
  ![ ![1177800, 0, 0, 0, 0],
     ![ 677300, 0, 0, 0, 0],
     ![ 250000, 0, 0, 0, 0] ]

end ConcreteMovingHorizonPortfolio

end Papers.arxiv_2312_11745

@[expose] public section

namespace Papers.arxiv_2312_11745

open Multiobjective

section ConcreteMovingHorizonPortfolio

/-- Exact `2 × 2`-stage moving-horizon portfolio strategy matching all printed stage-0, stage-1,
and stage-2 allocations and cash
withdrawals within `< 78` EUR (`±100` rounding), except for the printed withdrawal total typo at
`(S_3, S_3)`. -/
noncomputable def movingHorizonPortfolioSolution : MovingHorizonPortfolioStrategy where
  m₀ :=
    { x₀ :=
        ![ ![1000000,      0, 0, 0,             0,      0],
           ![      0, 1000000, 0, 0,            0,      0],
           ![      0,  584010, 0, 0, 41014990 / 101,    0],
           ![      0,       0, 0, 0, 100000000 / 101,   0],
           ![      0,       0, 0, 0,        748000, 250000] ]
      x₁Withdraw :=
        ![ ![0, 0, 0, 0, 250000],
           ![0, 0, 0, 0, 250000],
           ![0, 0, 0, 0, 250000] ]
      x₁Remain := fun k₁ i ↦
        (∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₁ k₁)) *
          (![ ![1000000,      0, 0, 0,             0,      0],
              ![      0, 1000000, 0, 0,            0,      0],
              ![      0,  584010, 0, 0, 41014990 / 101,    0],
              ![      0,       0, 0, 0, 100000000 / 101,   0],
              ![      0,       0, 0, 0,        748000, 250000] ] j i.castSucc)) -
          (1 + portfolioPenalty (portfolioState₁ k₁) i 5) *
            (![ ![0, 0, 0, 0, 250000],
                ![0, 0, 0, 0, 250000],
                ![0, 0, 0, 0, 250000] ] k₁ i) }
  m₁ :=
    let recourse (x0 : Fin 5 → Fin 6 → ℝ) (states : Fin 3 → Fin 5)
        (w2 : Fin 3 → Fin 5 → ℝ) : TwoStagePortfolioDecision :=
      { x₀ := x0
        x₁Withdraw := w2
        x₁Remain := fun k₂ i ↦
          (∑ j : Fin 5, (1 + portfolioGrowth i (states k₂)) * x0 j i.castSucc) -
            (1 + portfolioPenalty (states k₂) i 5) * w2 k₂ i }
    ![ recourse
         ![ ![1040000, 0, 0,                   0,             0,      0],
            ![      0, 0, 0,                   0, 24741200 / 17, 250000],
            ![      0, 0, 0,                   0,             0,      0],
            ![      0, 0, 0,                   0,             0,      0],
            ![      0, 0, 0, 3833381079800 / 1718717, 684000 / 17,  0] ]
         (portfolioState₂ 0)
         ![ ![0, 0, 0, 250000,      0],
            ![0, 0, 0,  58470, 231460],
            ![0, 0, 0,      0, 250000] ],
       recourse
         ![ ![1160000,          0, 0, 0,             0,      0],
            ![      0, 35323423 / 20, 0, 0,          0,      0],
            ![      0,          0, 0, 0,             0,      0],
            ![      0,          0, 0, 0,             0,      0],
            ![      0,          0, 0, 0, 447190877 / 202, 250000] ]
         (portfolioState₂ 1)
         ![ ![0, 152160, 0, 0, 630040],
            ![0, 367650, 0, 0, 393460],
            ![0,      0, 0, 0, 500000] ],
       recourse
         ![ ![      1200000, 0, 0, 0, 0,      0],
            ![31680200 / 17, 0, 0, 0, 0,      0],
            ![            0, 0, 0, 0, 0,      0],
            ![            0, 0, 0, 0, 0,      0],
            ![598071680 / 303, 0, 0, 0, 0, 500000] ]
         (portfolioState₂ 2)
         ![ ![1177800, 0, 0, 0, 0],
            ![ 677300, 0, 0, 0, 0],
            ![ 250000, 0, 0, 0, 0] ] ]

private lemma movingHorizonPortfolioSolution_m₀ :
    movingHorizonPortfolioSolution.m₀ = mhModel0 := rfl

private lemma movingHorizonPortfolioSolution_m₁_0 :
    movingHorizonPortfolioSolution.m₁ 0 =
      mhModelRecourse mhModel1X0 (portfolioState₂ 0) mhW1 := rfl

private lemma movingHorizonPortfolioSolution_m₁_1 :
    movingHorizonPortfolioSolution.m₁ 1 =
      mhModelRecourse mhModel2X0 (portfolioState₂ 1) mhW2 := rfl

private lemma movingHorizonPortfolioSolution_m₁_2 :
    movingHorizonPortfolioSolution.m₁ 2 =
      mhModelRecourse mhModel3X0 (portfolioState₂ 2) mhW3 := rfl

/-- Induced pathwise `(remained, withdrawal)` outcome array of `movingHorizonPortfolioSolution`. -/
noncomputable def movingHorizonSolutionOutcomes (k₁ k₂ : Fin 3) : ℝ × ℝ :=
  threeStagePortfolioOutcomes movingHorizonPortfolioSolution.toThreeStagePortfolioDecision k₁ k₂

private lemma isPortfolioSubproblemBoundedFeasible_mhRecourse (k₁ : Fin 3)
    (s₀ : Fin 5) (x0 : Fin 5 → Fin 6 → ℝ) (states : Fin 3 → Fin 5) (w2 : Fin 3 → Fin 5 → ℝ)
    (hx0 : ∀ i j, 0 ≤ x0 i j) (hw2 : ∀ k₂ i, 0 ≤ w2 k₂ i)
    (hr : ∀ k₂ i, 0 ≤ (mhModelRecourse x0 states w2).x₁Remain k₂ i)
    (hbal0 : ∀ i, ∑ j : Fin 6, (1 + portfolioPenalty s₀ i j) * x0 i j =
      movingHorizonPortfolioSolution.stageOneCapital k₁ i)
    (hw0min : minPortfolioWithdrawal ≤ ∑ i : Fin 5, x0 i 5)
    (hw0max : ∑ i : Fin 5, x0 i 5 ≤ maxPortfolioWithdrawal)
    (hw2min : ∀ k₂, minPortfolioWithdrawal ≤ ∑ i : Fin 5, w2 k₂ i)
    (hw2max : ∀ k₂, ∑ i : Fin 5, w2 k₂ i ≤ maxPortfolioWithdrawal) :
    IsPortfolioSubproblemBoundedFeasible s₀
      (movingHorizonPortfolioSolution.stageOneCapital k₁) states
      (mhModelRecourse x0 states w2) := by
  refine ⟨⟨hx0, hw2, hr, hbal0, fun k₂ i ↦ ?_, hw0min, hw2min⟩, hw0max, hw2max⟩
  dsimp only [mhModelRecourse]; ring

private lemma isMovingHorizonPortfolioBoundedFeasible_m1_0 :
    IsPortfolioSubproblemBoundedFeasible (portfolioState₁ 0)
      (movingHorizonPortfolioSolution.stageOneCapital 0) (portfolioState₂ 0)
      (mhModelRecourse mhModel1X0 (portfolioState₂ 0) mhW1) := by
  refine isPortfolioSubproblemBoundedFeasible_mhRecourse 0 (portfolioState₁ 0) mhModel1X0
    (portfolioState₂ 0) mhW1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [mhModel1X0]
  · intro k₂ i; fin_cases k₂ <;> fin_cases i <;> norm_num [mhW1]
  · intro k₂ i; fin_cases k₂ <;> fin_cases i <;>
      norm_num [mhModelRecourse, mhModel1X0, mhW1, Fin.sum_univ_five, portfolioGrowth_def,
        portfolioPenalty_def, portfolioState₂_apply]
  · intro i; fin_cases i <;>
      norm_num [MovingHorizonPortfolioStrategy.stageOneCapital_apply,
        movingHorizonPortfolioSolution_m₀, mhModel0, mhModel1X0, Fin.sum_univ_five,
        Fin.sum_univ_six, portfolioGrowth_def, portfolioPenalty_def, portfolioState₁_apply]
  · norm_num [minPortfolioWithdrawal_def, mhModel1X0, Fin.sum_univ_five]
  · norm_num [maxPortfolioWithdrawal_def, mhModel1X0, Fin.sum_univ_five]
  · intro k₂; fin_cases k₂ <;> norm_num [minPortfolioWithdrawal_def, mhW1, Fin.sum_univ_five]
  · intro k₂; fin_cases k₂ <;> norm_num [maxPortfolioWithdrawal_def, mhW1, Fin.sum_univ_five]

private lemma isMovingHorizonPortfolioBoundedFeasible_m1_1 :
    IsPortfolioSubproblemBoundedFeasible (portfolioState₁ 1)
      (movingHorizonPortfolioSolution.stageOneCapital 1) (portfolioState₂ 1)
      (mhModelRecourse mhModel2X0 (portfolioState₂ 1) mhW2) := by
  refine isPortfolioSubproblemBoundedFeasible_mhRecourse 1 (portfolioState₁ 1) mhModel2X0
    (portfolioState₂ 1) mhW2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [mhModel2X0]
  · intro k₂ i; fin_cases k₂ <;> fin_cases i <;> norm_num [mhW2]
  · intro k₂ i; fin_cases k₂ <;> fin_cases i <;>
      norm_num [mhModelRecourse, mhModel2X0, mhW2, Fin.sum_univ_five, portfolioGrowth_def,
        portfolioPenalty_def, portfolioState₂_apply]
  · intro i; fin_cases i <;>
      norm_num [MovingHorizonPortfolioStrategy.stageOneCapital_apply,
        movingHorizonPortfolioSolution_m₀, mhModel0, mhModel2X0, Fin.sum_univ_five,
        Fin.sum_univ_six, portfolioGrowth_def, portfolioPenalty_def, portfolioState₁_apply]
  · norm_num [minPortfolioWithdrawal_def, mhModel2X0, Fin.sum_univ_five]
  · norm_num [maxPortfolioWithdrawal_def, mhModel2X0, Fin.sum_univ_five]
  · intro k₂; fin_cases k₂ <;> norm_num [minPortfolioWithdrawal_def, mhW2, Fin.sum_univ_five]
  · intro k₂; fin_cases k₂ <;> norm_num [maxPortfolioWithdrawal_def, mhW2, Fin.sum_univ_five]

private lemma isMovingHorizonPortfolioBoundedFeasible_m1_2 :
    IsPortfolioSubproblemBoundedFeasible (portfolioState₁ 2)
      (movingHorizonPortfolioSolution.stageOneCapital 2) (portfolioState₂ 2)
      (mhModelRecourse mhModel3X0 (portfolioState₂ 2) mhW3) := by
  refine isPortfolioSubproblemBoundedFeasible_mhRecourse 2 (portfolioState₁ 2) mhModel3X0
    (portfolioState₂ 2) mhW3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [mhModel3X0]
  · intro k₂ i; fin_cases k₂ <;> fin_cases i <;> norm_num [mhW3]
  · intro k₂ i; fin_cases k₂ <;> fin_cases i <;>
      norm_num [mhModelRecourse, mhModel3X0, mhW3, Fin.sum_univ_five, portfolioGrowth_def,
        portfolioPenalty_def, portfolioState₂_apply]
  · intro i; fin_cases i <;>
      norm_num [MovingHorizonPortfolioStrategy.stageOneCapital_apply,
        movingHorizonPortfolioSolution_m₀, mhModel0, mhModel3X0, Fin.sum_univ_five,
        Fin.sum_univ_six, portfolioGrowth_def, portfolioPenalty_def, portfolioState₁_apply]
  · norm_num [minPortfolioWithdrawal_def, mhModel3X0, Fin.sum_univ_five]
  · norm_num [maxPortfolioWithdrawal_def, mhModel3X0, Fin.sum_univ_five]
  · intro k₂; fin_cases k₂ <;> norm_num [minPortfolioWithdrawal_def, mhW3, Fin.sum_univ_five]
  · intro k₂; fin_cases k₂ <;> norm_num [maxPortfolioWithdrawal_def, mhW3, Fin.sum_univ_five]

/-- `movingHorizonPortfolioSolution` is feasible for the full `2 × 2`-stage moving-horizon model
and satisfies every `maxPortfolioWithdrawal` (`€1,500,000`) upper bound. -/
theorem isMovingHorizonPortfolioBoundedFeasible_solution :
    IsMovingHorizonPortfolioBoundedFeasible movingHorizonPortfolioSolution := by
  refine ⟨⟨⟨fun i j ↦ ?_, fun k₁ i ↦ ?_, fun k₁ i ↦ ?_, fun i ↦ ?_, fun k₁ i ↦ ?_, ?_,
    fun k₁ ↦ ?_⟩, ?_, fun k₁ ↦ ?_⟩, fun k₁ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [movingHorizonPortfolioSolution_m₀, mhModel0]
  · fin_cases k₁ <;> fin_cases i <;> norm_num [movingHorizonPortfolioSolution_m₀, mhModel0]
  · fin_cases k₁ <;> fin_cases i <;>
      norm_num [movingHorizonPortfolioSolution_m₀, mhModel0, Fin.sum_univ_five, portfolioGrowth_def,
        portfolioPenalty_def, portfolioState₁_apply]
  · fin_cases i <;>
      norm_num [movingHorizonPortfolioSolution_m₀, mhModel0, Fin.sum_univ_six,
        portfolioInitState_def, portfolioPenalty_def, portfolioInitCapital_apply]
  · fin_cases k₁ <;> fin_cases i <;>
      norm_num [movingHorizonPortfolioSolution_m₀, mhModel0, Fin.sum_univ_five, portfolioGrowth_def,
        portfolioPenalty_def, portfolioState₁_apply]
  · norm_num [minPortfolioWithdrawal_def, movingHorizonPortfolioSolution_m₀, mhModel0,
      Fin.sum_univ_five]
  · fin_cases k₁ <;>
      norm_num [minPortfolioWithdrawal_def, movingHorizonPortfolioSolution_m₀, mhModel0,
        Fin.sum_univ_five]
  · norm_num [maxPortfolioWithdrawal_def, movingHorizonPortfolioSolution_m₀, mhModel0,
      Fin.sum_univ_five]
  · fin_cases k₁ <;>
      norm_num [maxPortfolioWithdrawal_def, movingHorizonPortfolioSolution_m₀, mhModel0,
        Fin.sum_univ_five]
  · fin_cases k₁
    · change IsPortfolioSubproblemBoundedFeasible (portfolioState₁ 0)
        (movingHorizonPortfolioSolution.stageOneCapital 0) (portfolioState₂ 0)
        (movingHorizonPortfolioSolution.m₁ 0)
      rw [movingHorizonPortfolioSolution_m₁_0]; exact isMovingHorizonPortfolioBoundedFeasible_m1_0
    · change IsPortfolioSubproblemBoundedFeasible (portfolioState₁ 1)
        (movingHorizonPortfolioSolution.stageOneCapital 1) (portfolioState₂ 1)
        (movingHorizonPortfolioSolution.m₁ 1)
      rw [movingHorizonPortfolioSolution_m₁_1]; exact isMovingHorizonPortfolioBoundedFeasible_m1_1
    · change IsPortfolioSubproblemBoundedFeasible (portfolioState₁ 2)
        (movingHorizonPortfolioSolution.stageOneCapital 2) (portfolioState₂ 2)
        (movingHorizonPortfolioSolution.m₁ 2)
      rw [movingHorizonPortfolioSolution_m₁_2]; exact isMovingHorizonPortfolioBoundedFeasible_m1_2

/-- Every cell of `movingHorizonPortfolioSolution`'s stage-0 allocation, stage-1 allocations, and
all `9` scenario-path remained funds and total withdrawals matches `\label{tab:3s}` within
`±100` EUR rounding (using the corrected stage withdrawal sum `1,261,110` at `(S_3, S_3)`). -/
theorem movingHorizonPortfolioSolution_matches_reported_within_100 :
    let d := movingHorizonPortfolioSolution.toThreeStagePortfolioDecision
    let tabX0 : Fin 5 → ℝ := ![1000000, 1584010, 0, 0, 2144190]
    let tabX1 : Fin 3 → Fin 5 → ℝ :=
      ![ ![1040000,       0, 0, 2230400, 1495600],
         ![1160000, 1766200, 0,       0, 2213800],
         ![5037300,       0, 0,       0,       0] ]
    (∀ i : Fin 5, |(∑ j : Fin 5, d.x₀ j i.castSucc) - tabX0 i| ≤ 2) ∧
    (∀ k₁ : Fin 3, ∀ i : Fin 5, |(∑ j : Fin 5, d.x₁ k₁ j i.castSucc) - tabX1 k₁ i| ≤ 76) ∧
    (∀ k₁ k₂ : Fin 3, |(movingHorizonSolutionOutcomes k₁ k₂).1 -
      (movingHorizonReportedOutcomes k₁ k₂).1| ≤ 78) ∧
    (∀ k₁ k₂ : Fin 3, (k₁, k₂) ≠ (1, 1) → (movingHorizonSolutionOutcomes k₁ k₂).2 =
      (movingHorizonReportedOutcomes k₁ k₂).2) ∧
    (movingHorizonSolutionOutcomes 1 1).2 = 1261110 := by
  refine ⟨fun i ↦ ?_, fun k₁ i ↦ ?_, fun k₁ k₂ ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_⟩
  · fin_cases i <;>
      norm_num [movingHorizonPortfolioSolution_m₀, mhModel0, Fin.sum_univ_five]
  · fin_cases k₁ <;> fin_cases i <;>
      norm_num [movingHorizonPortfolioSolution_m₁_0, movingHorizonPortfolioSolution_m₁_1,
        movingHorizonPortfolioSolution_m₁_2, mhModelRecourse, mhModel1X0, mhModel2X0, mhModel3X0,
        Fin.sum_univ_five]
  · fin_cases k₁ <;> fin_cases k₂ <;>
      norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStageTerminalObj₁_apply, movingHorizonPortfolioSolution_m₁_0,
        movingHorizonPortfolioSolution_m₁_1, movingHorizonPortfolioSolution_m₁_2, mhModelRecourse,
        mhModel1X0, mhModel2X0, mhModel3X0, mhW1, mhW2, mhW3, movingHorizonReportedOutcomes,
        Fin.sum_univ_five, portfolioGrowth_def, portfolioPenalty_def, portfolioState₂_apply]
  · fin_cases k₁ <;> fin_cases k₂
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_0, mhModel0, mhModelRecourse, mhModel1X0, mhW1,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_0, mhModel0, mhModelRecourse, mhModel1X0, mhW1,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_0, mhModel0, mhModelRecourse, mhModel1X0, mhW1,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_1, mhModel0, mhModelRecourse, mhModel2X0, mhW2,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
    · exact absurd rfl hne
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_1, mhModel0, mhModelRecourse, mhModel2X0, mhW2,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_2, mhModel0, mhModelRecourse, mhModel3X0, mhW3,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_2, mhModel0, mhModelRecourse, mhModel3X0, mhW3,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
    · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
        threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
        movingHorizonPortfolioSolution_m₁_2, mhModel0, mhModelRecourse, mhModel3X0, mhW3,
        movingHorizonReportedOutcomes, Fin.sum_univ_five]
  · norm_num [movingHorizonSolutionOutcomes, threeStagePortfolioOutcomes,
      threeStagePortfolioObj₂_apply, movingHorizonPortfolioSolution_m₀,
      movingHorizonPortfolioSolution_m₁_1, mhModel0, mhModelRecourse, mhModel2X0, mhW2,
      Fin.sum_univ_five]

/-- The exact feasible moving-horizon strategy `movingHorizonPortfolioSolution` fails
`IsProfitRobust` on worst-case path `(0, 0)` = `(S₂, S₁)` (`profit < -77,600 < 0 < 500,000`). -/
theorem not_isProfitRobust_movingHorizonPortfolioSolution :
    ¬ IsProfitRobust movingHorizonSolutionOutcomes := by
  intro h
  have h00 := h 0 0
  norm_num [portfolioTotalProfit, minAcceptableProfit, movingHorizonSolutionOutcomes,
    threeStagePortfolioOutcomes, threeStageTerminalObj₁_apply, threeStagePortfolioObj₂_apply,
    movingHorizonPortfolioSolution_m₀, movingHorizonPortfolioSolution_m₁_0, mhModel0,
    mhModelRecourse, mhModel1X0, mhW1, Fin.sum_univ_five, portfolioGrowth_def,
    portfolioPenalty_def, portfolioState₂_apply] at h00

end ConcreteMovingHorizonPortfolio

/-! ### Three-stage `S_4` allocation bound and robust three-stage portfolio witness -/

section ConcreteThreeStagePortfolio

private lemma table9_dual_stage1 (i : Fin 5) :
    let lam₁ : Fin 5 → ℝ := ![1, 50 / 51, 1, 1, 125 / 126]
    (1 : ℝ) ≤ lam₁ i * (1 + portfolioPenalty (portfolioState₁ 2) i 0) ∧
      (143 / 144 : ℝ) ≤ lam₁ i * (1 + portfolioPenalty (portfolioState₁ 2) i 5) := by
  fin_cases i <;> norm_num [portfolioPenalty_def, portfolioState₁_apply]

private lemma table9_dual_stage0 (i j : Fin 5) :
    let lam₀ : Fin 5 → ℝ := ![6 / 5, 400 / 337, 300 / 253, 400 / 337, 25 / 21]
    let lam₁ : Fin 5 → ℝ := ![1, 50 / 51, 1, 1, 125 / 126]
    lam₁ j * (1 + portfolioGrowth j (portfolioState₁ 2)) ≤
      lam₀ i * (1 + portfolioPenalty portfolioInitState i j.castSucc) ∧
    (6 / 5 : ℝ) ≤ lam₀ i * (1 + portfolioPenalty portfolioInitState i 5) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [portfolioGrowth_def, portfolioPenalty_def, portfolioInitState_def,
      portfolioState₁_apply]

/-- Exact LP dual certificate (`\label{tab:3s}` line 919): for every feasible three-stage
portfolio decision `d` (`IsThreeStagePortfolioFeasible d`) satisfying the reported `S_4`
withdrawal `500,000 ≤ ∑ i, d.x₁ 2 i 5`, the stage-1 allocation into stock `I_1` at `S_4` cannot
exceed `27,682,303,043,750 / 5,371,443` (`≈ 5,153,606.40 < 5,172,200`), showing that the
printed allocation `5,172,200` is infeasible under the exact penalty rates of
`\label{tab:penS3}`–`\label{tab:penS4}`. -/
theorem table9_threeStage_S4_infeasible_bound {d : ThreeStagePortfolioDecision}
    (hd : IsThreeStagePortfolioFeasible d) (hw4 : 500000 ≤ ∑ i : Fin 5, d.x₁ 2 i 5) :
    ∑ i : Fin 5, d.x₁ 2 i 0 ≤ 27682303043750 / 5371443 ∧
      (27682303043750 / 5371443 : ℝ) < 5172200 := by
  rcases hd with ⟨hx₀, hx₁, _, _, hbal₀, hbal₁, _, hw₀, _, _⟩
  let lam₀ : Fin 5 → ℝ := ![6 / 5, 400 / 337, 300 / 253, 400 / 337, 25 / 21]
  let lam₁ : Fin 5 → ℝ := ![1, 50 / 51, 1, 1, 125 / 126]
  have h1_rhs :
      (∑ i : Fin 5, d.x₁ 2 i 0) + (143 / 144 : ℝ) * (∑ i : Fin 5, d.x₁ 2 i 5) ≤
        ∑ j : Fin 5, lam₁ j * (1 + portfolioGrowth j (portfolioState₁ 2)) *
          ∑ i : Fin 5, d.x₀ i j.castSucc := by
    have hcell : ∀ i : Fin 5,
        d.x₁ 2 i 0 + (143 / 144 : ℝ) * d.x₁ 2 i 5 ≤
          lam₁ i * ∑ j : Fin 6, (1 + portfolioPenalty (portfolioState₁ 2) i j) * d.x₁ 2 i j := by
      intro i
      have hd1 := table9_dual_stage1 i
      have hsub1 : (1 : ℝ) * d.x₁ 2 i 0 ≤
          lam₁ i * (1 + portfolioPenalty (portfolioState₁ 2) i 0) * d.x₁ 2 i 0 :=
        mul_le_mul_of_nonneg_right hd1.1 (hx₁ 2 i 0)
      have hsub2 : (143 / 144 : ℝ) * d.x₁ 2 i 5 ≤
          lam₁ i * (1 + portfolioPenalty (portfolioState₁ 2) i 5) * d.x₁ 2 i 5 :=
        mul_le_mul_of_nonneg_right hd1.2 (hx₁ 2 i 5)
      have hsplit : ∑ j : Fin 6, (1 + portfolioPenalty (portfolioState₁ 2) i j) * d.x₁ 2 i j =
          (1 + portfolioPenalty (portfolioState₁ 2) i 0) * d.x₁ 2 i 0 +
            (1 + portfolioPenalty (portfolioState₁ 2) i 5) * d.x₁ 2 i 5 +
            ((1 + portfolioPenalty (portfolioState₁ 2) i 1) * d.x₁ 2 i 1 +
              (1 + portfolioPenalty (portfolioState₁ 2) i 2) * d.x₁ 2 i 2 +
              (1 + portfolioPenalty (portfolioState₁ 2) i 3) * d.x₁ 2 i 3 +
              (1 + portfolioPenalty (portfolioState₁ 2) i 4) * d.x₁ 2 i 4) := by
        simp [Fin.sum_univ_six]; ring
      have htail : 0 ≤
          (1 + portfolioPenalty (portfolioState₁ 2) i 1) * d.x₁ 2 i 1 +
            (1 + portfolioPenalty (portfolioState₁ 2) i 2) * d.x₁ 2 i 2 +
            (1 + portfolioPenalty (portfolioState₁ 2) i 3) * d.x₁ 2 i 3 +
            (1 + portfolioPenalty (portfolioState₁ 2) i 4) * d.x₁ 2 i 4 := by
        have p1 := portfolioPenalty_nonneg (portfolioState₁ 2) i 1
        have p2 := portfolioPenalty_nonneg (portfolioState₁ 2) i 2
        have p3 := portfolioPenalty_nonneg (portfolioState₁ 2) i 3
        have p4 := portfolioPenalty_nonneg (portfolioState₁ 2) i 4
        have x1 := hx₁ 2 i 1; have x2 := hx₁ 2 i 2; have x3 := hx₁ 2 i 3; have x4 := hx₁ 2 i 4
        nlinarith
      have hlam1_nonneg : 0 ≤ lam₁ i := by fin_cases i <;> norm_num [lam₁]
      nlinarith
    have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell i
    have hrewrite :
        (∑ i : Fin 5, lam₁ i * ∑ j : Fin 6,
            (1 + portfolioPenalty (portfolioState₁ 2) i j) * d.x₁ 2 i j) =
          ∑ j : Fin 5, lam₁ j * (1 + portfolioGrowth j (portfolioState₁ 2)) *
            ∑ i : Fin 5, d.x₀ i j.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbal₁ 2 i, ← Finset.mul_sum]
      ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    exact hsum1.trans_eq hrewrite
  have h0_rhs :
      (∑ j : Fin 5, lam₁ j * (1 + portfolioGrowth j (portfolioState₁ 2)) *
          ∑ i : Fin 5, d.x₀ i j.castSucc) +
        (6 / 5 : ℝ) * ∑ i : Fin 5, d.x₀ i 5 ≤ ∑ i : Fin 5, lam₀ i * 1000000 := by
    have hswap :
        (∑ j : Fin 5, lam₁ j * (1 + portfolioGrowth j (portfolioState₁ 2)) *
            ∑ i : Fin 5, d.x₀ i j.castSucc) +
          (6 / 5 : ℝ) * ∑ i : Fin 5, d.x₀ i 5 =
          ∑ i : Fin 5, ((∑ j : Fin 5,
            lam₁ j * (1 + portfolioGrowth j (portfolioState₁ 2)) * d.x₀ i j.castSucc) +
              (6 / 5 : ℝ) * d.x₀ i 5) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hbal0_i := hbal₀ i
    rw [portfolioInitCapital_apply, Fin.sum_univ_castSucc] at hbal0_i
    have hstep1 :
        (∑ j : Fin 5, lam₁ j * (1 + portfolioGrowth j (portfolioState₁ 2)) * d.x₀ i j.castSucc) ≤
          ∑ j : Fin 5, lam₀ i * (1 + portfolioPenalty portfolioInitState i j.castSucc) *
            d.x₀ i j.castSucc :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (table9_dual_stage0 i j).1 (hx₀ i j.castSucc)
    have hstep2 :
        (6 / 5 : ℝ) * d.x₀ i 5 ≤
          lam₀ i * (1 + portfolioPenalty portfolioInitState i 5) * d.x₀ i 5 :=
      mul_le_mul_of_nonneg_right (table9_dual_stage0 i 0).2 (hx₀ i 5)
    have hsum_eq :
        (∑ j : Fin 5, lam₀ i * (1 + portfolioPenalty portfolioInitState i j.castSucc) *
            d.x₀ i j.castSucc) +
          lam₀ i * (1 + portfolioPenalty portfolioInitState i (Fin.last 5)) *
            d.x₀ i (Fin.last 5) =
          lam₀ i * 1000000 := by
      rw [← hbal0_i, mul_add]
      have hfst :
          (∑ j : Fin 5, lam₀ i * (1 + portfolioPenalty portfolioInitState i j.castSucc) *
              d.x₀ i j.castSucc) =
            lam₀ i * ∑ j : Fin 5,
              (1 + portfolioPenalty portfolioInitState i j.castSucc) * d.x₀ i j.castSucc := by
        simp_rw [mul_assoc, Finset.mul_sum]
      rw [hfst]; ring
    change _ ≤ lam₀ i * 1000000
    have hstep2' : (6 / 5 : ℝ) * d.x₀ i 5 ≤
        lam₀ i * (1 + portfolioPenalty portfolioInitState i (Fin.last 5)) * d.x₀ i (Fin.last 5) :=
      hstep2
    linarith
  have hw0' : (250000 : ℝ) ≤ ∑ i : Fin 5, d.x₀ i 5 := by
    simpa [minPortfolioWithdrawal_def] using hw₀
  have hsum_lam0 :
      ∑ i : Fin 5, lam₀ i * 1000000 - (6 / 5 : ℝ) * 250000 - (143 / 144 : ℝ) * 500000 =
        27682303043750 / 5371443 := by
    norm_num [Fin.sum_univ_five, lam₀]
  refine ⟨by linarith, by norm_num⟩

private noncomputable def robX1Mat : Fin 3 → Fin 5 → Fin 6 → ℝ :=
  ![ ![ ![0, 0, 260000000 / 253, 0, 0,      0],
        ![0, 0,  82900000 / 101, 0, 0, 250000],
        ![0, 0,               0, 0, 0,      0],
        ![0, 0,               0, 0, 0,      0],
        ![0, 0, 8345168000 / 2929, 0, 0,     0] ],
     ![ ![1160000,       0, 0, 0,             0,      0],
        ![      0, 1115000, 0, 0,             0,      0],
        ![      0,       0, 0, 0,             0,      0],
        ![      0,       0, 0, 0,             0,      0],
        ![      0,       0, 0, 0, 291428200 / 101, 250000] ],
     ![ ![1200000,       0, 0, 0,             0,      0],
        ![      0, 1200000, 0, 0,             0,      0],
        ![      0,       0, 0, 0,             0,      0],
        ![      0,       0, 0, 0,             0,      0],
        ![      0,       0, 0, 0, 305382350 / 101, 250000] ] ]

private noncomputable def robW2 (k₁ k₂ : Fin 3) (i : Fin 5) : ℝ :=
  if k₁ = 0 then (if i = 2 then 250000 else 0)
  else if k₁ = 1 ∧ k₂ = 0 then (if i = 1 then 250000 else 0)
  else if i = 4 then 250000 else 0

/-- Concrete three-stage feasible, bounded-withdrawal portfolio decision matching
`twoStageTerminalPortfolioRgpOpt.x₀` at stage 0, holding `I_1, I_2, I_5` at `S_3, S_4` and
shifting to `I_3` at `S_2`, withdrawing `€250,000` at every stage (`€750,000` total) and
satisfying `IsProfitRobust` (`profit ≥ €573,171 > €500,000`) on all `9` scenario paths. -/
noncomputable def threeStageRobustPortfolioDecision : ThreeStagePortfolioDecision where
  x₀ := twoStageTerminalPortfolioRgpOpt.x₀
  x₁ :=
    ![ ![ ![0, 0, 260000000 / 253, 0, 0,      0],
          ![0, 0,  82900000 / 101, 0, 0, 250000],
          ![0, 0,               0, 0, 0,      0],
          ![0, 0,               0, 0, 0,      0],
          ![0, 0, 8345168000 / 2929, 0, 0,     0] ],
       ![ ![1160000,       0, 0, 0,             0,      0],
          ![      0, 1115000, 0, 0,             0,      0],
          ![      0,       0, 0, 0,             0,      0],
          ![      0,       0, 0, 0,             0,      0],
          ![      0,       0, 0, 0, 291428200 / 101, 250000] ],
       ![ ![1200000,       0, 0, 0,             0,      0],
          ![      0, 1200000, 0, 0,             0,      0],
          ![      0,       0, 0, 0,             0,      0],
          ![      0,       0, 0, 0,             0,      0],
          ![      0,       0, 0, 0, 305382350 / 101, 250000] ] ]
  x₂Withdraw k₁ k₂ i :=
    if k₁ = 0 then (if i = 2 then 250000 else 0)
    else if k₁ = 1 ∧ k₂ = 0 then (if i = 1 then 250000 else 0)
    else if i = 4 then 250000 else 0
  x₂Remain k₁ k₂ i :=
    let x1Mat : Fin 3 → Fin 5 → Fin 6 → ℝ :=
      ![ ![ ![0, 0, 260000000 / 253, 0, 0,      0],
            ![0, 0,  82900000 / 101, 0, 0, 250000],
            ![0, 0,               0, 0, 0,      0],
            ![0, 0,               0, 0, 0,      0],
            ![0, 0, 8345168000 / 2929, 0, 0,     0] ],
         ![ ![1160000,       0, 0, 0,             0,      0],
            ![      0, 1115000, 0, 0,             0,      0],
            ![      0,       0, 0, 0,             0,      0],
            ![      0,       0, 0, 0,             0,      0],
            ![      0,       0, 0, 0, 291428200 / 101, 250000] ],
         ![ ![1200000,       0, 0, 0,             0,      0],
            ![      0, 1200000, 0, 0,             0,      0],
            ![      0,       0, 0, 0,             0,      0],
            ![      0,       0, 0, 0,             0,      0],
            ![      0,       0, 0, 0, 305382350 / 101, 250000] ] ]
    let w2 : ℝ :=
      if k₁ = 0 then (if i = 2 then 250000 else 0)
      else if k₁ = 1 ∧ k₂ = 0 then (if i = 1 then 250000 else 0)
      else if i = 4 then 250000 else 0
    (∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * x1Mat k₁ j i.castSucc) -
      (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * w2

private lemma threeStageRobustPortfolioDecision_x₀ :
    threeStageRobustPortfolioDecision.x₀ = twoStageTerminalPortfolioRgpOpt.x₀ := rfl

private lemma threeStageRobustPortfolioDecision_x₁ :
    threeStageRobustPortfolioDecision.x₁ = robX1Mat := rfl

private lemma threeStageRobustPortfolioDecision_x₂Withdraw :
    threeStageRobustPortfolioDecision.x₂Withdraw = robW2 := rfl

private lemma threeStageRobustPortfolioDecision_x₂Remain (k₁ k₂ : Fin 3) (i : Fin 5) :
    threeStageRobustPortfolioDecision.x₂Remain k₁ k₂ i =
      (∑ j : Fin 5, (1 + portfolioGrowth i (portfolioState₂ k₁ k₂)) * robX1Mat k₁ j i.castSucc) -
        (1 + portfolioPenalty (portfolioState₂ k₁ k₂) i 5) * robW2 k₁ k₂ i := rfl

private lemma robX1_nonneg (k₁ : Fin 3) (i : Fin 5) (j : Fin 6) : 0 ≤ robX1Mat k₁ i j := by
  fin_cases k₁ <;> fin_cases i <;> fin_cases j <;> norm_num [robX1Mat]

private lemma robW2_nonneg (k₁ k₂ : Fin 3) (i : Fin 5) : 0 ≤ robW2 k₁ k₂ i := by
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases i <;> norm_num [robW2]

private lemma rob_x2Remain_nonneg (k₁ k₂ : Fin 3) (i : Fin 5) :
    0 ≤ threeStageRobustPortfolioDecision.x₂Remain k₁ k₂ i := by
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases i <;>
    norm_num [threeStageRobustPortfolioDecision_x₂Remain, robX1Mat, robW2, Fin.sum_univ_five,
      portfolioGrowth_def, portfolioPenalty_def, portfolioState₂_apply]

private lemma rob_bal1 (k₁ : Fin 3) (i : Fin 5) :
    ∑ j : Fin 6, (1 + portfolioPenalty (portfolioState₁ k₁) i j) * robX1Mat k₁ i j =
      ∑ j : Fin 5,
        (1 + portfolioGrowth i (portfolioState₁ k₁)) *
          twoStageTerminalPortfolioRgpOpt.x₀ j i.castSucc := by
  fin_cases k₁ <;> fin_cases i <;>
    norm_num [robX1Mat, twoStageTerminalPortfolioRgpOpt_def, Fin.sum_univ_five, Fin.sum_univ_six,
      portfolioGrowth_def, portfolioPenalty_def, portfolioState₁_apply]

/-- `threeStageRobustPortfolioDecision` is feasible for `\label{eq:e33s}` and satisfies every
`maxPortfolioWithdrawal` bound. -/
theorem isThreeStagePortfolioBoundedFeasible_robust :
    IsThreeStagePortfolioBoundedFeasible threeStageRobustPortfolioDecision := by
  refine ⟨⟨isTwoStagePortfolioBoundedFeasible_rgpOpt.1.1, fun k₁ i j ↦ ?_, fun k₁ k₂ i ↦ ?_,
    rob_x2Remain_nonneg, isTwoStagePortfolioBoundedFeasible_rgpOpt.1.2.2.2.1, fun k₁ i ↦ ?_,
    fun k₁ k₂ i ↦ ?_, isTwoStagePortfolioBoundedFeasible_rgpOpt.1.2.2.2.2.2.1, fun k₁ ↦ ?_,
    fun k₁ k₂ ↦ ?_⟩, isTwoStagePortfolioBoundedFeasible_rgpOpt.2.1, fun k₁ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · rw [threeStageRobustPortfolioDecision_x₁]; exact robX1_nonneg k₁ i j
  · rw [threeStageRobustPortfolioDecision_x₂Withdraw]; exact robW2_nonneg k₁ k₂ i
  · rw [threeStageRobustPortfolioDecision_x₁, threeStageRobustPortfolioDecision_x₀]
    exact rob_bal1 k₁ i
  · rw [threeStageRobustPortfolioDecision_x₂Remain, threeStageRobustPortfolioDecision_x₂Withdraw,
      threeStageRobustPortfolioDecision_x₁]
    ring
  · fin_cases k₁ <;>
      norm_num [minPortfolioWithdrawal_def, threeStageRobustPortfolioDecision_x₁, robX1Mat,
        Fin.sum_univ_five]
  · fin_cases k₁ <;> fin_cases k₂ <;>
      norm_num [minPortfolioWithdrawal_def, threeStageRobustPortfolioDecision_x₂Withdraw, robW2,
        Fin.sum_univ_five]
  · fin_cases k₁ <;>
      norm_num [maxPortfolioWithdrawal_def, threeStageRobustPortfolioDecision_x₁, robX1Mat,
        Fin.sum_univ_five]
  · fin_cases k₁ <;> fin_cases k₂ <;>
      norm_num [maxPortfolioWithdrawal_def, threeStageRobustPortfolioDecision_x₂Withdraw, robW2,
        Fin.sum_univ_five]

/-- `threeStageRobustPortfolioDecision` is profit-robust (`IsProfitRobust`) across all `9`
scenario paths, proving joint existence of a feasible, bounded-withdrawal, profit-robust
three-stage portfolio policy. -/
theorem isProfitRobust_threeStageRobustPortfolioDecision :
    IsProfitRobust (threeStagePortfolioOutcomes threeStageRobustPortfolioDecision) := by
  intro k₁ k₂
  fin_cases k₁ <;> fin_cases k₂ <;>
    norm_num [portfolioTotalProfit, minAcceptableProfit, threeStagePortfolioOutcomes,
      threeStageTerminalObj₁_apply, threeStagePortfolioObj₂_apply,
      threeStageRobustPortfolioDecision_x₀, threeStageRobustPortfolioDecision_x₁,
      threeStageRobustPortfolioDecision_x₂Withdraw, threeStageRobustPortfolioDecision_x₂Remain,
      twoStageTerminalPortfolioRgpOpt_def, robX1Mat, robW2, Fin.sum_univ_five,
      portfolioGrowth_def, portfolioPenalty_def, portfolioState₂_apply]

end ConcreteThreeStagePortfolio

/-! ### Arithmetic audit and SB-EAF attainment surfaces -/

section AuditAndAttainment

/-- Withdrawal sum discrepancy at `(S_3, S_3)` (`\label{tab:3s}` line 928 and
`\label{tab:benefit23s}` line 1008): the printed stage withdrawals `250,000 + 250,000 + 761,110`
sum to `1,261,110` (not `1,312,180`), and the reported profit `1,353,200` matches
`1,261,110` rounded (`1,353,210`) rather than `5,092,100 + 1,312,180 - 5,000,000 = 1,404,280`. -/
theorem table9_movingHorizon_S3_S3_withdrawal_mismatch :
    (250000 + 250000 + 761110 : ℝ) = 1261110 ∧ (1261110 : ℝ) ≠ 1312180 ∧
    portfolioTotalProfit 5092100 1312180 = 1404280 ∧ (1404280 : ℝ) ≠ 1353200 ∧
    portfolioTotalProfit 5092100 1261110 = 1353210 := by
  norm_num [portfolioTotalProfit]

/-- Candidate outcome family `C` consisting of the `9`-scenario-path reported objective vectors of
`threeStageReportedOutcomes` and `movingHorizonReportedOutcomes` (`\label{fig:sbeaf}`,
`main.tex` lines 948–950). -/
def portfolioCandidateOutcomes : Set (Fin 3 × Fin 3 → Fin 2 → ℝ) :=
  { fun p ↦ ![(threeStageReportedOutcomes p.1 p.2).1, (threeStageReportedOutcomes p.1 p.2).2],
    fun p ↦ ![(movingHorizonReportedOutcomes p.1 p.2).1,
      (movingHorizonReportedOutcomes p.1 p.2).2] }

/-- **SB-EAF attainment surface witnesses** (`\label{fig:sbeaf}`, `main.tex` lines 949–950):
`(7,507,800, 1,000,000)` and `(4,653,700, 1,927,800)` lie in `bestAttainmentRegion` with count `1`,
while `(4,172,400, 750,000)` lies in `worstAttainmentRegion` with count `9`. -/
theorem threeStage_vs_movingHorizon_attainment_surfaces :
    ![(7507800 : ℝ), 1000000] ∈ bestAttainmentRegion portfolioCandidateOutcomes ∧
    scenarioAttainmentCount portfolioCandidateOutcomes ![(7507800 : ℝ), 1000000] = 1 ∧
    ![(4653700 : ℝ), 1927800] ∈ bestAttainmentRegion portfolioCandidateOutcomes ∧
    scenarioAttainmentCount portfolioCandidateOutcomes ![(4653700 : ℝ), 1927800] = 1 ∧
    ![(4172400 : ℝ), 750000] ∈ worstAttainmentRegion portfolioCandidateOutcomes ∧
    scenarioAttainmentCount portfolioCandidateOutcomes ![(4172400 : ℝ), 750000] = 9 := by
  have hmem3 : (fun p : Fin 3 × Fin 3 ↦ ![(threeStageReportedOutcomes p.1 p.2).1,
      (threeStageReportedOutcomes p.1 p.2).2]) ∈ portfolioCandidateOutcomes := by
    simp [portfolioCandidateOutcomes]
  have hmemM : (fun p : Fin 3 × Fin 3 ↦ ![(movingHorizonReportedOutcomes p.1 p.2).1,
      (movingHorizonReportedOutcomes p.1 p.2).2]) ∈ portfolioCandidateOutcomes := by
    simp [portfolioCandidateOutcomes]
  have hset1 : scenarioAttainmentSet portfolioCandidateOutcomes ![(7507800 : ℝ), 1000000] =
      {(2, 2)} := by
    ext ⟨a, b⟩; simp only [mem_scenarioAttainmentSet_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨_, rfl | rfl, hle⟩ <;> have h0 := hle 0 <;> fin_cases a <;> fin_cases b <;>
        norm_num [threeStageReportedOutcomes, movingHorizonReportedOutcomes] at h0; rfl
    · intro h; rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, hmem3, fun i ↦ by fin_cases i <;> norm_num [threeStageReportedOutcomes]⟩
  have hset2 : scenarioAttainmentSet portfolioCandidateOutcomes ![(4653700 : ℝ), 1927800] =
      {(2, 0)} := by
    ext ⟨a, b⟩; simp only [mem_scenarioAttainmentSet_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨_, rfl | rfl, hle⟩ <;> have h1 := hle 1 <;> fin_cases a <;> fin_cases b <;>
        norm_num [threeStageReportedOutcomes, movingHorizonReportedOutcomes] at h1; rfl
    · intro h; rw [Prod.ext_iff] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨_, hmemM, fun i ↦ by fin_cases i <;> norm_num [movingHorizonReportedOutcomes]⟩
  have hw : ![(4172400 : ℝ), 750000] ∈ worstAttainmentRegion portfolioCandidateOutcomes :=
    fun ⟨a, b⟩ ↦ ⟨_, hmemM, fun i ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases i <;> norm_num [movingHorizonReportedOutcomes]⟩
  have hcnt : ∀ z p₀, scenarioAttainmentSet portfolioCandidateOutcomes z = {p₀} →
      scenarioAttainmentCount portfolioCandidateOutcomes z = 1 := fun z p₀ hs ↦ by
    classical
    simp [scenarioAttainmentCount_def, hs, Finset.filter_eq']
  exact ⟨⟨(2, 2), by simp [hset1]⟩, hcnt _ _ hset1, ⟨(2, 0), by simp [hset2]⟩, hcnt _ _ hset2,
    hw, (mem_worstAttainmentRegion_iff_count_eq_card.mp hw).trans (by decide)⟩

end AuditAndAttainment

end Papers.arxiv_2312_11745
