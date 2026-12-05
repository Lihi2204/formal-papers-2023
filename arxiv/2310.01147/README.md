# Formalization of *Optimizing Symbol Visibility through Displacement* (`arXiv:2310.01147`)

This package formalizes all definitions, examples, propositions, lemmas, corollaries, theorems,
and `O(n log n)` algorithms from *Optimizing Symbol Visibility through Displacement* in Lean 4
under `namespace Papers.arxiv_2310_01147`, exported via `Papers/arxiv_2310_01147.lean`.

## Source & Attribution

- **Title**: *Optimizing Symbol Visibility through Displacement*
- **Author(s)**: Bernd Gärtner, Vishwas Kalani, Meghana M. Reddy, Wouter Meulemans, Bettina Speckmann, Miloš Stojaković
- **Copyright**: \Copyright{Bernd Gärtner, Vishwas Kalani, Wouter Meulemans, Meghana M. Reddy, Bettina Speckmann, and Miloš Stojaković}
- **Source**: https://arxiv.org/abs/2310.01147 (`arXiv:2310.01147`); DOI: https://doi.org/10.1016/j.amc.2025.129529
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2310_01147.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2310_01147/Defs.lean` | Strip instances, layouts, 1D Lebesgue visible perimeter, gaps, staircases, bad squares, uniform spacing |
| `Papers/arxiv_2310_01147/Visibility.lean` | Measure-theoretic side-length bounds, corner coverage, reflections, sublayout restriction, proper staircase gaps |
| `Papers/arxiv_2310_01147/Preliminaries.lean` | Section 2 positive-gap staircase lemma and 3-square non-attainment example |
| `Papers/arxiv_2310_01147/PointStabbed.lean` | Section 3.1 bounding-box proposition, protrusion decomposition, and tight point-stabbed bounds |
| `Papers/arxiv_2310_01147/StaircaseLP.lean` | Section 3.2 staircase LP equivalence and `O(n log n)` water-filling solver via `Cslib` |
| `Papers/arxiv_2310_01147/Squeezing.lean` | Section 4 `O(n log n)` squeezing approximation algorithm (Theorem 1) |
| `Papers/arxiv_2310_01147/UniformZigzag.lean` | Section 4 zigzag construction and exact gap formula for uniform spacing |
| `Papers/arxiv_2310_01147/BadSquares.lean` | Section 4 bad-square classification and logarithmic counting bounds |
| `Papers/arxiv_2310_01147/MonotoneStructure.lean` | Section 4 bitone stacking order after bad-square removal (Lemma `lem:monotone`) and small-`k` counterexample |
| `Papers/arxiv_2310_01147/UniformUpperBound.lean` | Section 4 asymptotic upper bound for uniform spacing (Theorem 2), small-height counterexample, and witness |

## Statement-to-Formalization Mapping

Every compiled mathematical environment and example in `main.tex`
is mapped below (all declarations reside in `Papers.arxiv_2310_01147`):

| Paper item (`main.tex`) | Lean declaration(s) |
| --- | --- |
| Geometric model, visible perimeter, gap (`main.tex:136-157`) | `StripInstance`, `Layout`, `Layout.unitSquare`, `Layout.visiblePerimeter`, `Layout.squareGap`, `Layout.gap`, `StripInstance.supGap` |
| Section 2 non-attainment example (`main.tex:158-168`) | `noOptimalInstance`, `noOptimalInstance_gap_lt`, `noOptimalInstance_exists_gap_gt`, `noOptimalInstance_supGap_eq`, `noOptimalInstance_no_optimal_layout` |
| Staircases and generalized staircases (`main.tex:169-181`) | `Layout.IsStaircase`, `Layout.IsProperStaircase`, `Layout.IsProperStaircaseUpRight`, `Layout.IsGeneralizedStaircase` |
| Lemma (`obs:positive_gap`, `main.tex:182-187`) | `uniformXStaircase`, `uniformXStaircase_reasonable`, `exists_staircase_positive_gap`, `StripInstance.supGap_pos` |
| Definition: reasonable / `ε`-reasonable (`main.tex:189-191`) | `Layout.IsReasonable`, `Layout.IsEpsReasonable` |
| Proposition (`prop:bottom_must_be_leftright`, `main.tex:214-219`) | `bottom_not_contained_in_boundingBox` |
| Lemma (`lem:staircase_value`, `main.tex:229-256`) | `Layout.deltaX`, `Layout.deltaY`, `Layout.squareGap_le_deltaX_add_deltaY`, `gap_le_of_pointStabbed` |
| Lemma (`obs:staircase_value`, `main.tex:259-264`) | `uniformPointStabbedInstance`, `uniformPointStabbedStaircase`, `exists_staircase_gap_eq_bound` |
| Linear program `eq:lp` and Lemma (`lem:free_y_opt_value`, `main.tex:274-331`) | `LPFeasible`, `lpFeasible_of_reasonable`, `staircaseOfLP`, `exists_properStaircase_of_lpFeasible` |
| Section 3.2 `O(n log n)` LP water-filling remark (`main.tex:333`) | `solveLPWaterFill`, `solveLPWaterFill_feasible`, `solveLPWaterFill_optimal`, `solveLPWaterFill_eq_supGap`, `solveLPWaterFill_time`, `computeStaircaseApprox`, `computeStaircaseApprox_correct`, `computeStaircaseApprox_time` |
| Theorem 1 (`thm:main_approx`, `main.tex:342-373`) | `squeezingAlgorithm`, `squeezingAlgorithm_time`, `squeezingAlgorithm_gap_ge`, `main_approx_w2` |
| Uniform spacing (`main.tex:377`) | `StripInstance.IsUniformSpacing` |
| Zigzag Lemma (`main.tex:379-394`) | `zigzagSlot`, `zigzagLayout`, `zigzagLayout_gap_eq`, `zigzagLayout_gap_ge`, `zigzagLayout_gap_eq_of_nat` |
| Theorem 2 (`thm:main_uniform`, `main.tex:397-402, 532-544`) | `main_uniform_upper_bound`, `main_uniform_asymptotic`, `main_uniform_counterexample_small_height`, `main_uniform_nonvacuity_witness` |
| Definition: bad / standard bad squares (`main.tex:408-410`) | `Layout.cornerCovered`, `Layout.IsBadSquare`, `Layout.leftSideCovered`, `Layout.rightSideCovered`, `Layout.IsStandardBadSquare` |
| Lemma (`lem:ad_sq`, `main.tex:412-418`) | `isStandardBadSquare_of_adj_inFront` |
| Non-standard bad square Lemma (`main.tex:428-457`) | `exists_adj_standardBad_of_nonStandardBad` |
| Corollary (`cor:standard_bad`, `main.tex:461-463`) | `card_badSquares_le_three_mul_standardBad` |
| Lemma (`lem:few_type_2`, `main.tex:467-488`) | `card_standardBadSquares_window_le` |
| Consecutive bad-squares Corollary (`main.tex:490-496`) | `card_badSquares_consecutive_le`, `card_badSquares_unitWindow_le`, `card_badSquares_twoWindow_le` |
| Lemma (`lem:monotone`, `main.tex:502-528`) | `Layout.goodSquares`, `Layout.goodLayout`, `Layout.IsDownSquare`, `Layout.IsUpSquare`, `Layout.IsFullyVisible`, `monotone_after_removing_badSquares`, `monotone_after_removing_badSquares_of_ge`, `monotone_counterexample_small_k` |

## Upstream Reuse

- **Algorithmic time complexity (`Cslib`)**: `StaircaseLP.lean` and `Squeezing.lean` track exact `O(n log n)` Real-RAM step counts using `Cslib.Algorithms.Lean.TimeM` and `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, `TimeM.mergeSort_time`, `TimeM.mergeSort_sorted`, `TimeM.mergeSort_perm`).
- **Geometric measure (`Mathlib`)**: Visible side lengths in `Defs.lean` and `Visibility.lean` are defined directly via 1D Lebesgue measure (`MeasureTheory.volume.real`) on the exposed subsets of each closed unit square's four boundary segments.

## Generalizations

- **Width-`w` factor in Theorem 1 (`thm:main_approx`, `main.tex:342-373`)**: Generalizing the scaling factor `(1 - δ) / 2` to `(w - 1 - δ) / (2 * (w - 1))` proves the bound `γ⋆ * (1 / 2 - 3 * w / ((w - 1) * k))` for all `1 < w ≤ 2` (`squeezingAlgorithm_gap_ge`), specializing directly to `γ⋆ * (1 / 2 - 6 / k)` at `w = 2` (`main_approx_w2`), while iterating over active buckets yields the height-independent `TimeM` bound `≤ n * ⌈log₂ n⌉ + 6 * n` (`squeezingAlgorithm_time`).
- **Real-vs-integer `k` in the Zigzag Lemma (`main.tex:379-394`)**: Using `2 * ⌊k⌋₊` horizontal slots gives exact gap `1 / k + (w - 1) / (2 * ⌊k⌋₊ - 1)` (`zigzagLayout_gap_eq`), which for `w = 2` is always at least `1 / k + 1 / (2 * k - 1)` (`zigzagLayout_gap_ge`) and equals `1 / k + 1 / (2 * k - 1)` whenever `k` is a natural number `≥ 1` (`zigzagLayout_gap_eq_of_nat`).

## Formalization Notes

During formalization of `arXiv:2310.01147`, we verified two subtle boundary hypotheses that are implicit in the informal asymptotic proofs of Section 4:

1. **Threshold on `k` in Lemma `lem:monotone` (`main.tex:502-508`, `arXiv:2310.01147`)**:
   - The proof at `main.tex:507` uses that consecutive surviving squares still overlap vertically after bad squares are removed ("since we have removed only `O(log k)` squares in between"). Under the standing assumption `k ≥ 2` (`main.tex:404`) alone, this overlap can fail: `Papers.arxiv_2310_01147.monotone_counterexample_small_k` constructs an explicit 5-square uniformly spaced instance with `w = 2`, `h = 13/5`, `k = 5/2 ≥ 2`, and a `(1/k)`-reasonable layout in which squares `1, 2, 3` are bad and the two surviving squares `0, 4` satisfy `y_4 - y_0 = 8/5 > 1`, so both are fully visible top squares.
   - Making the overlap threshold explicit as `6 * (Real.logb 2 k + 1) < k - 2` (which holds for all `k ≥ 41`, proved in `six_mul_logb_add_one_lt_sub_two`) yields the full conclusion of Lemma `lem:monotone` in `monotone_after_removing_badSquares` and `monotone_after_removing_badSquares_of_ge`, with joint non-vacuity on a `(1/k)`-reasonable layout witnessed by `main_uniform_nonvacuity_witness`.

2. **Strip height and large-`k` threshold in Theorem 2 (`thm:main_uniform`, `main.tex:397-402, 532-544`, `arXiv:2310.01147`)**:
   - The proof at `main.tex:535` selects a vertical window of height `4` on the majority side of the unique top square `t★`, which requires total vertical span `y (n - 1) - y 0 ≥ 8` (in addition to `k` large enough for both `lem:monotone` and the `2k - O(log k)` denominator to remain positive). Without a vertical-span lower bound, `Papers.arxiv_2310_01147.main_uniform_counterexample_small_height` proves that for every constant `C : ℝ`, there exist arbitrarily large `k ≥ 2` and a height-`2`, width-`2` uniformly spaced instance admitting a proper staircase with gap `2 / k > 1 / k + 1 / (2k - C log₂ k)`.
   - Including the vertical-span hypothesis `8 ≤ inst.y ⟨n - 1, _⟩ - inst.y ⟨0, _⟩` and `400 ≤ k` yields the sharp explicit bound `L.gap ≤ 1 / k + (w - 1) / (2k - 70 (log₂ k + 1))` (`main_uniform_upper_bound`) and its asymptotic form `1 / k + 1 / (2k - 80 log₂ k)` (`main_uniform_asymptotic`), with joint non-vacuity on a `(1/k)`-reasonable zigzag layout verified in `main_uniform_nonvacuity_witness`.
