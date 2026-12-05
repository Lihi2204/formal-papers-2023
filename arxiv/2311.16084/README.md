# Blind Number Sequencing (`arXiv:2311.16084`)

Lean 4 formalization of *Blind Number Sequencing* by Parker Kuklinski and Nick Vogel (`arXiv:2311.16084`). All declarations live in `namespace Papers.arxiv_2311_16084` and all theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib.Order.Interval.Subdivision`.

## Source & Attribution

- **Title**: *Blind Number Sequencing*
- **Author(s)**: Parker Kuklinski, Nick Vogel
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2311.16084 (`arXiv:2311.16084`); arXiv math.PR (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Notes

- **Scope**: Every mathematical model, recursive strategy, analytical identity, optimality theorem, repeated-game expectation formula, and `n × n` grid comparison in Sections 2–6 of `main.tex` is formalized and proved under standard Lean axioms, with explicit optimal-cutoff identification with Equation (3) (`optimalCutoff n = rtNodes optimalWinProb n`) proved unconditionally for `n ≤ 4` (games of length up to `5`, including Figure 1) alongside unconditional general-`n` Equation (3) crossing (`branchWinProb_eq_succ_at_rtCutoff`), optimal-slot interval bounds (`optimalSlot_rtCutoff_lower`, `optimalSlot_rtCutoff_upper`), symmetry (`rtCutoff_symm`), log-concavity criterion (`strictMono_rtCutoff_of_logConcave`), and boundary avoidance (`rtCutoff_first_lt_one_div`). Numerical/Monte Carlo approximations reported in the text and figures (`p_20^{ES} ≈ 1/9,651`, `p_20^{RT} ≈ 1/7,980`, `p_40`, `lim_{n → ∞} n α_{n,1} ≈ 0.6`, `E(f_20^{ES}) ≈ 10.8414`, `E(f_20^{RT}) ≈ 11.5178`, the `n = 20` win-probability columns in Table 1, and Figures 1–5) as well as the historical remark citing Zeilberger (1991) on generating-function closed forms are observational/numerical prose rather than formal claims; exact rational computations for `n = 2, 3`, Table 1 greedy slot optimality, and rigorous probability bounds (`0.84 < p < 0.93`) for the Figure 6 `5 × 5` grid example are proved formally.
- **Section 5 Formula Correction**: The expected-draws formula printed in `main.tex:199` has a sign discrepancy (`+ 1` instead of `- 1`). Both an explicit counterexample (`section5_formula_counterexample`) and the sharp corrected expectation theorem (`expected_totalDrawsUntilWin`) are proved under standard Lean axioms; see [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2311_16084.lean`](Papers/arxiv_2311_16084/): root import module exporting the full formalization.
- [`BlindGame.lean`](Papers/arxiv_2311_16084/BlindGame.lean): i.i.d. uniform measure on `[0, 1]^n` (`uniformPiMeasure`), measurable `BlindStrategy` and monotone `CutoffStrategy` step functions, recursive win event `blindSequenceWin`, win probability `winProb`, `winProb_eq_integral`, Equation (1) `winProb_cutoff_eq_sum`, and positivity `winProb_pos`.
- [`EqualSpacing.lean`](Papers/arxiv_2311_16084/EqualSpacing.lean): `equalSpacingStrategy` (`α_{k,j} = j / k`), partial states `PartialState`, multinomial continuation probability `probCorrectSoFar` (`probCorrectSoFar_eq_multinomial`), empty-vector adjacent-slot ratio (`probCorrectSoFar_insertEmpty_succ_div`), general greedy optimality (`equalSpacing_maximizes_probCorrectSoFar`), `esWinProb_two = 3 / 4`, `esWinProb_three = 83 / 162`, and Table 1 verification (`table1_slot4_maximizes`).
- [`RiskTolerant.lean`](Papers/arxiv_2311_16084/RiskTolerant.lean): `branchWinProb` (Equation (2)), `optimalWinProb`, Bellman optimality (`winProb_le_optimalWinProb`), constructive monotone realization (`optimalCutoffStrategy`, `winProb_optimalCutoffStrategy`), `rtCutoff` (Equation (3)), symmetry `rtCutoff_symm`, general-`n` slot interval bounds (`optimalSlot_rtCutoff_lower`, `optimalSlot_rtCutoff_upper`), log-concavity monotonicity criterion (`strictMono_rtCutoff_of_logConcave`), unconditional `n ≤ 4` (Figure 1) cutoff identification (`strictMono_rtCutoff_optimalWinProb_four`, `optimalCutoff_eq_rtNodes_of_le_four`, `optimalWinProb_eq_sum_rtNodes_of_le_four`), unconditional boundary avoidance (`rtCutoff_first_lt_one_div`), unconditional strict dominance over any suboptimal strategy from `n = 3` onward (`winProb_lt_optimalWinProb_of_three_blind`), and exact `n = 2, 3` evaluations (`optimalWinProb_two = 3 / 4`, `winProb_sym3Strategy`, `optimalWinProb_three = 377 / 726` at `a = 3 / 11`).
- [`RepeatedGames.lean`](Papers/arxiv_2311_16084/RepeatedGames.lean): strict suboptimality of equal spacing (`esWinProb_lt_optimalWinProb` for all `n ≥ 3`), sequential execution (`playStep`, `playPrefix`, `eliminationTurn`, `singleGameDraws`), conditional elimination-turn law (`elimTurnMeasure`, `elimTurnExpectation`), repeated-games product measure (`repeatedGamesMeasure`), geometric law of `firstWinGame` (`hasLaw_firstWinGame`), exact expected total draws (`expected_totalDrawsUntilWin`), and `section5_formula_counterexample`.
- [`GridModel.lean`](Papers/arxiv_2311_16084/GridModel.lean): partial `n × n` grid states (`GridState`), valid insertion (`CanInsertGrid`, `canInsertGrid_iff_mem_Ioo`), greedy cell-inequality event and probability (`gridInequalitiesSatisfied`, `gridInequalitiesProb`), and the Figure 6 `5 × 5` grid example (`fig6After31_interval_counts`, `fig6After31_inequalitiesProb_bounds`).
- [`GridGame.lean`](Papers/arxiv_2311_16084/GridGame.lean): online `n × n` blind grid game (`GridStrategy`, `gridPlayPrefix`, `gridSequenceWin`, `measurableSet_gridSequenceWin`, `gridWinProb`) and row-major simulation (`rowMajorEquiv`, `rowMajorGridStrategy`, `blindSequenceWin_imp_gridSequenceWin`, `winProb_le_gridWinProb`).
- [`GridSeparation.lean`](Papers/arxiv_2311_16084/GridSeparation.lean): last-turn `2 × 2` fallback strategy (`rowMajorFallbackGridStrategy2`), recovery of the `4`-number optimal cutoffs (`optimalCutoff_eq_rtNodes_of_le_four`), and strict easiness of the `2 × 2` grid game over the `4`-number 1D challenge (`optimalWinProb_four_lt_gridWinProb_two`).

## Formalization Notes

### 1. Sign Discrepancy in the Expected-Draws Formula (Section 5)

- **Source location**: `main.tex:199` (Section 5, *Considerations for multiple games*, `arXiv:2311.16084`).
- **Source statement**: For an `n`-number blind sequencing game played repeatedly until the first win under a strategy `σ` with single-game win probability `p_n^σ` and conditional elimination-turn distribution `f_n^σ` on `{1, ..., n}` (expectation `E(f_n^σ)`), Section 5 writes:
  `E_n(σ) = n + (1 / p_n^σ + 1) E(f_n^σ)`.
- **Discrepancy**: In independent repeated trials where each round wins with probability `p_n^σ` (drawing `n` numbers) and loses with probability `1 - p_n^σ` (drawing `singleGameDraws σ x` numbers with conditional expectation `E(f_n^σ)`), the geometric sum over `m ≥ 0` losing rounds before the winning round has expectation
  `n + ((1 - p_n^σ) / p_n^σ) E(f_n^σ) = n + (1 / p_n^σ - 1) E(f_n^σ)`,
  with `- 1` rather than `+ 1`.
- **Lean counterexample**: `Papers.arxiv_2311_16084.section5_formula_counterexample` in `Papers/arxiv_2311_16084/RepeatedGames.lean` proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), that for `n = 2` with the equal-spacing strategy `equalSpacingStrategy` (`p_2 = 3/4` and conditional elimination expectation `elimTurnExpectation 2 equalSpacingStrategy = 2`):
  - the true expected number of draws until the first win is `8 / 3`;
  - the expression `2 + (1 / (3 / 4) + 1) * 2` evaluates to `20 / 3`;
  - hence the two quantities are unequal (`8 / 3 ≠ 20 / 3`).
- **Repaired statement**: `Papers.arxiv_2311_16084.expected_totalDrawsUntilWin` in `Papers/arxiv_2311_16084/RepeatedGames.lean` establishes integrability of `totalDrawsUntilWin n σ` and the sharp identity
  `∫ ω, (totalDrawsUntilWin n σ ω : ℝ) ∂(repeatedGamesMeasure n) = (n : ℝ) + (1 / winProb n σ - 1) * elimTurnExpectation n σ`
  for all `n ≥ 2` and every measurable `BlindStrategy`.
