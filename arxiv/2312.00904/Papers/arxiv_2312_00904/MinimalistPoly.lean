module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v2),
   https://arxiv.org/abs/2312.00904v2, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2312_00904.DiscreteDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Minimalist Two-Period Kyle Game Setup and Polynomial Analysis

This module contains the finite-game coordinate reduction for the minimalist two-period Kyle game
`minimalistTwoPeriodGame` together with the explicit rational profit functions (`plot1.table` and
`plot2.table`) and degree-7 equilibrium indifference polynomial at `ε = 1 / 8` from Example
`example:no_pure_equilibrium` of Kühn and Lorenz, *Insider trading in discrete time Kyle games*
(`arXiv:2312.00904v2`).

## Main declarations

- `pureCase4Poly`, `pureCase4Poly_pos`: positivity certificate on `[0, 3 / 16]` for the
  pure-strategy counterexample.
- `plot1Num`, `plot1Den`, `plot2Num`, `plot2Den`, `minimalistIndiffPoly`: exact `plot1.table`,
  `plot2.table`, and degree-7 indifference polynomials at `ε = 1 / 8`.
- `exists_root_minimalistIndiffPoly_Ioo`, `existsUnique_root_minimalistIndiffPoly_Icc`:
  existence and uniqueness of the equilibrium root `α⋆ ∈ (3 / 4, 4 / 5)` on `[0, 1]`.
- `minimalistTwoPeriodGame`, `ex0`, `ex1`, `ezNeg`, `ezZero`, `ezPos`, `eyNeg`, `eyZero`, `eyOne`,
  `eyTwo`, `yPrefix1`, `yPrefix2`, `minNode1`, `minNode2`, `mkMinStrategy`, `mkMinPricing`:
  game instance and coordinate API.
- `expectedUtility_min_of_mem_Xi`, `orderFlowJointProb_0_min_of_mem_Xi`,
  `orderFlowJointProb_1_min`, `orderFlowMarginalProb_0_min`, `orderFlowMarginalProb_1_min`,
  `isRationalPricing_min_iff`: finite-sum reductions for expected utility, order-flow
  probabilities, and rational pricing.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2312_00904

/-- Quintic numerator controlling profitability of waiting in Case `(a₁ = 1, a₀ = 0)`. -/
def pureCase4Poly (ε : ℝ) : ℝ :=
  1 - 11 * ε + 42 * ε ^ 2 - 70 * ε ^ 3 + 45 * ε ^ 4 + ε ^ 5

lemma pureCase4Poly_def (ε : ℝ) :
    pureCase4Poly ε = 1 - 11 * ε + 42 * ε ^ 2 - 70 * ε ^ 3 + 45 * ε ^ 4 + ε ^ 5 := by rfl

/-- Bernstein-basis positivity certificate for `pureCase4Poly` on `[0, 3 / 16]`. -/
theorem pureCase4Poly_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε_le : ε ≤ 3 / 16) :
    0 < pureCase4Poly ε := by
  have hsub : 0 ≤ 3 / 16 - ε := sub_nonneg.2 hε_le
  have hnum : (3 / 16 : ℝ) ^ 5 * pureCase4Poly ε =
      (3 / 16 - ε) ^ 5 + (47 / 16 : ℝ) * (3 / 16 - ε) ^ 4 * ε +
        (413 / 128 : ℝ) * (3 / 16 - ε) ^ 3 * ε ^ 2 +
        (3263 / 2048 : ℝ) * (3 / 16 - ε) ^ 2 * ε ^ 3 +
        (20477 / 65536 : ℝ) * (3 / 16 - ε) * ε ^ 4 + (8899 / 1048576 : ℝ) * ε ^ 5 := by
    dsimp [pureCase4Poly]; ring
  have hend : 0 < (3 / 16 - ε) ^ 5 + (8899 / 1048576 : ℝ) * ε ^ 5 := by
    rcases eq_or_lt_of_le hε_le with rfl | hlt
    · norm_num
    · linarith [pow_pos (sub_pos.2 hlt) 5, show 0 ≤ (8899 / 1048576 : ℝ) * ε ^ 5 by positivity]
  have hmid : 0 ≤ (47 / 16 : ℝ) * (3 / 16 - ε) ^ 4 * ε +
      (413 / 128 : ℝ) * (3 / 16 - ε) ^ 3 * ε ^ 2 + (3263 / 2048 : ℝ) * (3 / 16 - ε) ^ 2 * ε ^ 3 +
      (20477 / 65536 : ℝ) * (3 / 16 - ε) * ε ^ 4 := by positivity
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 16) 5]

/-- Numerator of the `x_1 = 1` profit curve (`plot1.table`) at `ε = 1 / 8`. -/
def plot1Num (α : ℝ) : ℝ :=
  -6914880 - 28812000 * α + 1359750 * α ^ 2 + 21590625 * α ^ 3 - 4659375 * α ^ 4

lemma plot1Num_def (α : ℝ) : plot1Num α =
    -6914880 - 28812000 * α + 1359750 * α ^ 2 + 21590625 * α ^ 3 - 4659375 * α ^ 4 := by rfl

/-- Denominator of the `x_1 = 1` profit curve (`plot1.table`) at `ε = 1 / 8`. -/
def plot1Den (α : ℝ) : ℝ :=
  3000000 * α ^ 6 - 30500000 * α ^ 5 + 34360000 * α ^ 4 + 95060000 * α ^ 3 -
    73225600 * α ^ 2 - 69148800 * α - 11063808

lemma plot1Den_def (α : ℝ) : plot1Den α =
    3000000 * α ^ 6 - 30500000 * α ^ 5 + 34360000 * α ^ 4 + 95060000 * α ^ 3 -
      73225600 * α ^ 2 - 69148800 * α - 11063808 := by rfl

/-- Numerator of the `x_1 = 0` profit curve (`plot2.table`) at `ε = 1 / 8`. -/
def plot2Num (α : ℝ) : ℝ :=
  2420208 + 7815255 * α - 8332842 * α ^ 2 - 2829750 * α ^ 3 + 2794575 * α ^ 4 -
    315000 * α ^ 5

lemma plot2Num_def (α : ℝ) : plot2Num α =
    2420208 + 7815255 * α - 8332842 * α ^ 2 - 2829750 * α ^ 3 + 2794575 * α ^ 4 -
      315000 * α ^ 5 := by rfl

/-- Denominator of the `x_1 = 0` profit curve (`plot2.table`) at `ε = 1 / 8`. -/
def plot2Den (α : ℝ) : ℝ :=
  360000 * α ^ 6 - 5880000 * α ^ 5 + 25538800 * α ^ 4 - 6722800 * α ^ 3 -
    57201424 * α ^ 2 + 35765296 * α + 11294304

lemma plot2Den_def (α : ℝ) : plot2Den α =
    360000 * α ^ 6 - 5880000 * α ^ 5 + 25538800 * α ^ 4 - 6722800 * α ^ 3 -
      57201424 * α ^ 2 + 35765296 * α + 11294304 := by rfl

/-- Exact degree-7 equilibrium indifference polynomial at `ε = 1 / 8` from
Example `example:no_pure_equilibrium`. -/
def minimalistIndiffPoly (α : ℝ) : ℝ :=
  750000 * α ^ 7 - 9485000 * α ^ 6 + 36365625 * α ^ 5 - 48108800 * α ^ 4 -
    25782575 * α ^ 3 + 80831674 * α ^ 2 - 21705040 * α - 10602816

lemma minimalistIndiffPoly_def (α : ℝ) : minimalistIndiffPoly α =
    750000 * α ^ 7 - 9485000 * α ^ 6 + 36365625 * α ^ 5 - 48108800 * α ^ 4 -
      25782575 * α ^ 3 + 80831674 * α ^ 2 - 21705040 * α - 10602816 := by rfl

private def commonPlotFactor (α : ℝ) : ℝ :=
  16 * (5 * α - 42) * (5 * α - 7) * (5 * α + 7) * (30 * α + 7)

private lemma commonPlotFactor_pos {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    0 < commonPlotFactor α := by
  dsimp [commonPlotFactor]
  nlinarith [mul_pos_of_neg_of_neg (by linarith : 5 * α - 42 < 0) (by linarith : 5 * α - 7 < 0),
    mul_pos (by linarith : 0 < 5 * α + 7) (by linarith : 0 < 30 * α + 7)]

/-- `plot1Den α < 0` on `[0, 1]`. -/
theorem plot1Den_neg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : plot1Den α < 0 := by
  have hfac : plot1Den α = 2 * commonPlotFactor α * (5 * α - 12) * (5 * α + 2) := by
    dsimp [plot1Den, commonPlotFactor]; ring
  rw [hfac]
  nlinarith [mul_pos (commonPlotFactor_pos h0 h1) (by linarith : 0 < 5 * α + 2),
    show 5 * α - 12 < 0 by linarith]

/-- `0 < plot2Den α` on `[0, 1]`. -/
theorem plot2Den_pos {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 < plot2Den α := by
  have hfac : plot2Den α = commonPlotFactor α * (α - 7) * (6 * α - 7) := by
    dsimp [plot2Den, commonPlotFactor]; ring
  rw [hfac]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (commonPlotFactor_pos h0 h1) (by linarith))
    (by linarith)

/-- Equivalence between equality of the `plot1.table` and `plot2.table` profit curves on
`[0, 1]` and vanishing of `minimalistIndiffPoly`. -/
theorem plot1_sub_plot2_iff {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    plot1Num α / plot1Den α = plot2Num α / plot2Den α ↔ minimalistIndiffPoly α = 0 := by
  have hd1 : plot1Den α ≠ 0 := ne_of_lt (plot1Den_neg h0 h1)
  have hd2 : plot2Den α ≠ 0 := ne_of_gt (plot2Den_pos h0 h1)
  have hc : commonPlotFactor α ≠ 0 := ne_of_gt (commonPlotFactor_pos h0 h1)
  have hnum : plot1Num α * plot2Den α - plot2Num α * plot1Den α =
      21 * commonPlotFactor α * minimalistIndiffPoly α := by
    dsimp [plot1Num, plot2Num, plot1Den, plot2Den, commonPlotFactor, minimalistIndiffPoly]; ring
  rw [div_eq_div_iff hd1 hd2, ← sub_eq_zero, hnum]
  simp [hc]

/-- On `[0, 3 / 4]`, `minimalistIndiffPoly α < 0`. -/
theorem minimalistIndiffPoly_neg_on_left {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 3 / 4) :
    minimalistIndiffPoly α < 0 := by
  have hsub : 0 ≤ 3 / 4 - α := sub_nonneg.2 h1
  have hid : (3 / 4 : ℝ) ^ 7 * (-minimalistIndiffPoly α) =
      10602816 * (3 / 4 - α) ^ 7 + 90498492 * (3 / 4 - α) ^ 6 * α +
        (2198911995 / 8 : ℝ) * (3 / 4 - α) ^ 5 * α ^ 2 +
        (25524364845 / 64 : ℝ) * (3 / 4 - α) ^ 4 * α ^ 3 +
        (4811616225 / 16 : ℝ) * (3 / 4 - α) ^ 3 * α ^ 4 +
        (117207914949 / 1024 : ℝ) * (3 / 4 - α) ^ 2 * α ^ 5 +
        (4647894747 / 256 : ℝ) * (3 / 4 - α) * α ^ 6 + (241156215 / 512 : ℝ) * α ^ 7 := by
    dsimp [minimalistIndiffPoly]; ring
  have hend : 0 < 10602816 * (3 / 4 - α) ^ 7 + (241156215 / 512 : ℝ) * α ^ 7 := by
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (pow_pos (sub_pos.2 hlt) 7))
        (by positivity)
  have hmid : 0 ≤ 90498492 * (3 / 4 - α) ^ 6 * α +
      (2198911995 / 8 : ℝ) * (3 / 4 - α) ^ 5 * α ^ 2 +
      (25524364845 / 64 : ℝ) * (3 / 4 - α) ^ 4 * α ^ 3 +
      (4811616225 / 16 : ℝ) * (3 / 4 - α) ^ 3 * α ^ 4 +
      (117207914949 / 1024 : ℝ) * (3 / 4 - α) ^ 2 * α ^ 5 +
      (4647894747 / 256 : ℝ) * (3 / 4 - α) * α ^ 6 := by positivity
  have : 0 < -minimalistIndiffPoly α := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 4) 7]
  linarith

/-- On `[4 / 5, 1]`, `0 < minimalistIndiffPoly α`. -/
theorem minimalistIndiffPoly_pos_on_right {α : ℝ} (h0 : 4 / 5 ≤ α) (h1 : α ≤ 1) :
    0 < minimalistIndiffPoly α := by
  have hu : 0 ≤ α - 4 / 5 := sub_nonneg.2 h0
  have hv : 0 ≤ 1 - α := sub_nonneg.2 h1
  have hid : (1 / 5 : ℝ) ^ 7 * minimalistIndiffPoly α =
      (11162976 / 25 : ℝ) * (1 - α) ^ 7 + (162146128 / 25 : ℝ) * (1 - α) ^ 6 * (α - 4 / 5) +
        (705747094 / 25 : ℝ) * (1 - α) ^ 5 * (α - 4 / 5) ^ 2 +
        (1480574683 / 25 : ℝ) * (1 - α) ^ 4 * (α - 4 / 5) ^ 3 +
        68713428 * (1 - α) ^ 3 * (α - 4 / 5) ^ 4 +
        (1129767859 / 25 : ℝ) * (1 - α) ^ 2 * (α - 4 / 5) ^ 5 +
        (78863872 / 5 : ℝ) * (1 - α) * (α - 4 / 5) ^ 6 + 2263068 * (α - 4 / 5) ^ 7 := by
    dsimp [minimalistIndiffPoly]; ring
  have hend : 0 < (11162976 / 25 : ℝ) * (1 - α) ^ 7 + 2263068 * (α - 4 / 5) ^ 7 := by
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (pow_pos (sub_pos.2 hlt) 7))
        (by positivity)
  have hmid : 0 ≤ (162146128 / 25 : ℝ) * (1 - α) ^ 6 * (α - 4 / 5) +
      (705747094 / 25 : ℝ) * (1 - α) ^ 5 * (α - 4 / 5) ^ 2 +
      (1480574683 / 25 : ℝ) * (1 - α) ^ 4 * (α - 4 / 5) ^ 3 +
      68713428 * (1 - α) ^ 3 * (α - 4 / 5) ^ 4 +
      (1129767859 / 25 : ℝ) * (1 - α) ^ 2 * (α - 4 / 5) ^ 5 +
      (78863872 / 5 : ℝ) * (1 - α) * (α - 4 / 5) ^ 6 := by positivity
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 5) 7]

private def minimalistIndiffPolyDeriv (α : ℝ) : ℝ :=
  5250000 * α ^ 6 - 56910000 * α ^ 5 + 181828125 * α ^ 4 - 192435200 * α ^ 3 -
    77347725 * α ^ 2 + 161663348 * α - 21705040

private lemma hasDerivAt_minimalistIndiffPoly (α : ℝ) :
    HasDerivAt minimalistIndiffPoly (minimalistIndiffPolyDeriv α) α := by
  have hd : HasDerivAt (fun x : ℝ ↦
      750000 * x ^ 7 - 9485000 * x ^ 6 + 36365625 * x ^ 5 - 48108800 * x ^ 4 -
        25782575 * x ^ 3 + 80831674 * x ^ 2 - 21705040 * x - 10602816) _ α :=
    ((((((((hasDerivAt_pow 7 α).const_mul 750000).sub
      ((hasDerivAt_pow 6 α).const_mul 9485000)).add
      ((hasDerivAt_pow 5 α).const_mul 36365625)).sub
      ((hasDerivAt_pow 4 α).const_mul 48108800)).sub
      ((hasDerivAt_pow 3 α).const_mul 25782575)).add
      ((hasDerivAt_pow 2 α).const_mul 80831674)).sub
      ((hasDerivAt_id α).const_mul 21705040)).sub (hasDerivAt_const α 10602816)
  refine hd.congr_deriv ?_; dsimp [minimalistIndiffPolyDeriv]; ring

private lemma minimalistIndiffPolyDeriv_pos {α : ℝ} (h0 : 3 / 4 ≤ α) (h1 : α ≤ 4 / 5) :
    0 < minimalistIndiffPolyDeriv α := by
  have hu : 0 ≤ α - 3 / 4 := sub_nonneg.2 h0
  have hv : 0 ≤ 4 / 5 - α := sub_nonneg.2 h1
  have hid : (1 / 20 : ℝ) ^ 6 * minimalistIndiffPolyDeriv α =
      (2535898663 / 128 : ℝ) * (4 / 5 - α) ^ 6 +
        (74322848551 / 640 : ℝ) * (4 / 5 - α) ^ 5 * (α - 3 / 4) +
        (72497166605 / 256 : ℝ) * (4 / 5 - α) ^ 4 * (α - 3 / 4) ^ 2 +
        (3677175391 / 10 : ℝ) * (4 / 5 - α) ^ 3 * (α - 3 / 4) ^ 3 +
        (21449539079 / 80 : ℝ) * (4 / 5 - α) ^ 2 * (α - 3 / 4) ^ 4 +
        104077073 * (4 / 5 - α) * (α - 3 / 4) ^ 5 + (84005296 / 5 : ℝ) * (α - 3 / 4) ^ 6 := by
    dsimp [minimalistIndiffPolyDeriv]; ring
  have hend : 0 < (2535898663 / 128 : ℝ) * (4 / 5 - α) ^ 6 +
      (84005296 / 5 : ℝ) * (α - 3 / 4) ^ 6 := by
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (pow_pos (sub_pos.2 hlt) 6))
        (by positivity)
  have hmid : 0 ≤ (74322848551 / 640 : ℝ) * (4 / 5 - α) ^ 5 * (α - 3 / 4) +
      (72497166605 / 256 : ℝ) * (4 / 5 - α) ^ 4 * (α - 3 / 4) ^ 2 +
      (3677175391 / 10 : ℝ) * (4 / 5 - α) ^ 3 * (α - 3 / 4) ^ 3 +
      (21449539079 / 80 : ℝ) * (4 / 5 - α) ^ 2 * (α - 3 / 4) ^ 4 +
      104077073 * (4 / 5 - α) * (α - 3 / 4) ^ 5 := by positivity
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 20) 6]

/-- `minimalistIndiffPoly` is strictly increasing on `[3 / 4, 4 / 5]`. -/
theorem minimalistIndiffPoly_strictMonoOn :
    StrictMonoOn minimalistIndiffPoly (Set.Icc (3 / 4 : ℝ) (4 / 5)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_minimalistIndiffPoly x).continuousAt).continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_minimalistIndiffPoly x).deriv]
  exact minimalistIndiffPolyDeriv_pos (le_of_lt hx.1) (le_of_lt hx.2)

/-- Existence of a root `α⋆ ∈ (3 / 4, 4 / 5)` of `minimalistIndiffPoly` by the Intermediate
Value Theorem. -/
theorem exists_root_minimalistIndiffPoly_Ioo :
    ∃ α ∈ Set.Ioo (3 / 4 : ℝ) (4 / 5), minimalistIndiffPoly α = 0 := by
  have hcont : ContinuousOn minimalistIndiffPoly (Set.Icc (3 / 4 : ℝ) (4 / 5)) :=
    (continuous_iff_continuousAt.2 fun x ↦
      (hasDerivAt_minimalistIndiffPoly x).continuousAt).continuousOn
  obtain ⟨α, hαIcc, hα0⟩ := intermediate_value_Icc (by norm_num : (3 / 4 : ℝ) ≤ 4 / 5) hcont
    ⟨le_of_lt (minimalistIndiffPoly_neg_on_left (by norm_num) le_rfl),
      le_of_lt (minimalistIndiffPoly_pos_on_right le_rfl (by norm_num))⟩
  exact ⟨α, ⟨lt_of_le_of_ne hαIcc.1 (fun h ↦ by
      have := minimalistIndiffPoly_neg_on_left (by norm_num) le_rfl; rw [← h] at hα0; linarith),
    lt_of_le_of_ne hαIcc.2 (fun h ↦ by
      have := minimalistIndiffPoly_pos_on_right le_rfl (by norm_num); rw [h] at hα0; linarith)⟩,
    hα0⟩

/-- Uniqueness and existence of the equilibrium mixing probability `α⋆ ∈ [0, 1]` solving
`minimalistIndiffPoly α = 0` (with `α⋆ ∈ (3 / 4, 4 / 5)`). -/
theorem existsUnique_root_minimalistIndiffPoly_Icc :
    ∃! α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ minimalistIndiffPoly α = 0 := by
  obtain ⟨αStar, hαStarIoo, hαStar0⟩ := exists_root_minimalistIndiffPoly_Ioo
  refine ⟨αStar, ⟨⟨by linarith [hαStarIoo.1], by linarith [hαStarIoo.2]⟩, hαStar0⟩, ?_⟩
  intro α ⟨hαIcc, hα0⟩
  have hlo : 3 / 4 ≤ α := by
    by_contra hlt; push Not at hlt; linarith [minimalistIndiffPoly_neg_on_left hαIcc.1 hlt.le]
  have hhi : α ≤ 4 / 5 := by
    by_contra hlt; push Not at hlt; linarith [minimalistIndiffPoly_pos_on_right hlt.le hαIcc.2]
  exact minimalistIndiffPoly_strictMonoOn.injOn ⟨hlo, hhi⟩
    ⟨hαStarIoo.1.le, hαStarIoo.2.le⟩ (hα0.trans hαStar0.symm)

section MinimalistGame

open DiscreteKyleGame

/-- Insider order-size set `E_X = {0, 1}` for the minimalist two-period Kyle game. -/
@[expose] def minimalistEX : Finset ℝ := {0, 1}

/-- Noise-trader order-size set `E_Z = {-1, 0, 1}` for the minimalist two-period Kyle game. -/
@[expose] def minimalistEZ : Finset ℝ := {-1, 0, 1}

/-- Noise-trader distribution `ζ` assigning `ε` to `±1` and `1 - 2ε` to `0`. -/
@[expose] def minimalistZeta (ε : ℝ) : ↥minimalistEZ → ℝ :=
  fun z ↦ if z.1 = 0 then 1 - 2 * ε else ε

/-- Minimalist two-period Kyle game of Example `example:no_pure_equilibrium`: `T = 2`,
`v = (1, 0)` fully revealed at `t = 1` with `ν = (1/2, 1/2)`, `E_X = {0, 1}`,
`E_Z = {-1, 0, 1}`, and `ζ({±1}) = ε`, `ζ({0}) = 1 - 2ε` for `0 < ε < 1/2`. -/
@[expose] def minimalistTwoPeriodGame (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2) :
    DiscreteKyleGame where
  T := 2
  T_pos := by decide
  N := 2
  N_pos := by decide
  v := ![1, 0]
  v_antitone i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  EX := minimalistEX
  EX_nonempty := ⟨0, by simp [minimalistEX]⟩
  EZ := minimalistEZ
  EZ_nonempty := ⟨0, by simp [minimalistEZ]⟩
  infoPart := fun _ ↦ ⊥
  infoPart_antitone := fun _ _ _ ↦ le_rfl
  nu := ![1 / 2, 1 / 2]
  nu_pos i := by fin_cases i <;> norm_num
  nu_sum := by simp [Fin.sum_univ_two]; norm_num
  zeta := minimalistZeta ε
  zeta_pos := by
    intro ⟨z, hz⟩
    simp only [minimalistEZ, Finset.mem_insert, Finset.mem_singleton] at hz
    dsimp [minimalistZeta]
    rcases hz with rfl | rfl | rfl <;> split_ifs <;> norm_num at * <;> linarith
  zeta_sum := by
    let zNeg : ↥minimalistEZ := ⟨-1, by simp [minimalistEZ]⟩
    let zZero : ↥minimalistEZ := ⟨0, by simp [minimalistEZ]⟩
    let zPos : ↥minimalistEZ := ⟨1, by simp [minimalistEZ]⟩
    have h1 : zNeg ≠ zZero := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
    have h2 : zNeg ≠ zPos := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
    have h3 : zZero ≠ zPos := fun h ↦ by have := congrArg Subtype.val h; norm_num at this
    have huniv : (Finset.univ : Finset ↥minimalistEZ) = {zNeg, zZero, zPos} := by
      ext ⟨z, hz⟩
      simp only [minimalistEZ, Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hz with rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    rw [huniv, Finset.sum_insert, Finset.sum_pair h3]
    · dsimp [minimalistZeta, zNeg, zZero, zPos]
      split_ifs <;> norm_num at *; ring
    · simp [h1, h2]

section MinimalistAPI

variable {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2}

local notation "minG" => minimalistTwoPeriodGame ε hε0 hε_lt

/-- No-trade insider action `0 ∈ E_X`. -/
def ex0 : ↥(minG).EX := ⟨0, by simp [minimalistTwoPeriodGame, minimalistEX]⟩
/-- Unit buy insider action `1 ∈ E_X`. -/
def ex1 : ↥(minG).EX := ⟨1, by simp [minimalistTwoPeriodGame, minimalistEX]⟩
/-- Noise trade `-1 ∈ E_Z`. -/
def ezNeg : ↥(minG).EZ := ⟨-1, by simp [minimalistTwoPeriodGame, minimalistEZ]⟩
/-- Noise trade `0 ∈ E_Z`. -/
def ezZero : ↥(minG).EZ := ⟨0, by simp [minimalistTwoPeriodGame, minimalistEZ]⟩
/-- Noise trade `1 ∈ E_Z`. -/
def ezPos : ↥(minG).EZ := ⟨1, by simp [minimalistTwoPeriodGame, minimalistEZ]⟩

/-- Total order flow `-1 ∈ E_Y`. -/
def eyNeg (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2) :
    ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY :=
  (minimalistTwoPeriodGame ε hε0 hε_lt).addEY ex0 ezNeg
/-- Total order flow `0 ∈ E_Y`. -/
def eyZero (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2) :
    ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY :=
  (minimalistTwoPeriodGame ε hε0 hε_lt).addEY ex0 ezZero
/-- Total order flow `1 ∈ E_Y`. -/
def eyOne (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2) :
    ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY :=
  (minimalistTwoPeriodGame ε hε0 hε_lt).addEY ex0 ezPos
/-- Total order flow `2 ∈ E_Y`. -/
def eyTwo (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2) :
    ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY :=
  (minimalistTwoPeriodGame ε hε0 hε_lt).addEY ex1 ezPos

@[simp] lemma coe_ex0 : ((ex0 : ↥(minG).EX) : ℝ) = 0 := by rfl
@[simp] lemma coe_ex1 : ((ex1 : ↥(minG).EX) : ℝ) = 1 := by rfl
@[simp] lemma coe_ezNeg : ((ezNeg : ↥(minG).EZ) : ℝ) = -1 := by rfl
@[simp] lemma coe_ezZero : ((ezZero : ↥(minG).EZ) : ℝ) = 0 := by rfl
@[simp] lemma coe_ezPos : ((ezPos : ↥(minG).EZ) : ℝ) = 1 := by rfl
@[simp] lemma coe_eyNeg : (eyNeg ε hε0 hε_lt : ℝ) = -1 := by simp [eyNeg]
@[simp] lemma coe_eyZero : (eyZero ε hε0 hε_lt : ℝ) = 0 := by simp [eyZero]
@[simp] lemma coe_eyOne : (eyOne ε hε0 hε_lt : ℝ) = 1 := by simp [eyOne]
@[simp] lemma coe_eyTwo : (eyTwo ε hε0 hε_lt : ℝ) = 2 := by simp [eyTwo]; norm_num
@[simp] lemma minimalist_v0 : (minG).v 0 = 1 := by rfl
@[simp] lemma minimalist_v1 : (minG).v 1 = 0 := by rfl
@[simp] lemma minimalist_vMin : (minG).vMin = 0 := by rw [DiscreteKyleGame.vMin_def]; rfl
@[simp] lemma minimalist_vMax : (minG).vMax = 1 := by rw [DiscreteKyleGame.vMax_def]; rfl
@[simp] lemma minimalist_zeta_ezNeg : (minG).zeta ezNeg = ε := by
  dsimp [minimalistTwoPeriodGame, minimalistZeta]; simp [ezNeg]
@[simp] lemma minimalist_zeta_ezZero : (minG).zeta ezZero = 1 - 2 * ε := by
  dsimp [minimalistTwoPeriodGame, minimalistZeta]; simp [ezZero]
@[simp] lemma minimalist_zeta_ezPos : (minG).zeta ezPos = ε := by
  dsimp [minimalistTwoPeriodGame, minimalistZeta]; simp [ezPos]

lemma ex_cases (x : ↥(minG).EX) : x = ex0 ∨ x = ex1 := by
  rcases x with ⟨x, hx⟩; change x ∈ minimalistEX at hx
  simp only [minimalistEX, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> [left; right] <;> rfl

lemma ez_cases (z : ↥(minG).EZ) : z = ezNeg ∨ z = ezZero ∨ z = ezPos := by
  rcases z with ⟨z, hz⟩; change z ∈ minimalistEZ at hz
  simp only [minimalistEZ, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> [left; (right; left); (right; right)] <;> rfl

lemma ey_cases (y : ↥(minG).EY) :
    y = eyNeg ε hε0 hε_lt ∨ y = eyZero ε hε0 hε_lt ∨
    y = eyOne ε hε0 hε_lt ∨ y = eyTwo ε hε0 hε_lt := by
  have hy : (y : ℝ) ∈ Finset.image₂ (· + ·) (minG).EX (minG).EZ := by
    simpa [DiscreteKyleGame.EY_def] using y.2
  rcases Finset.mem_image₂.1 hy with ⟨x, hx, z, hz, hxz⟩
  rcases ex_cases ⟨x, hx⟩ with h | h <;> rcases ez_cases ⟨z, hz⟩ with k | k | k <;>
    have hxv := congrArg Subtype.val h <;> have hzv := congrArg Subtype.val k <;>
    dsimp at hxv hzv <;> subst hxv <;> subst hzv
  · left; exact Subtype.ext (by simp [← hxz])
  · right; left; exact Subtype.ext (by simp [← hxz])
  · right; right; left; exact Subtype.ext (by simp [← hxz])
  · right; left; exact Subtype.ext (by simp [← hxz])
  · right; right; left; exact Subtype.ext (by simp [← hxz])
  · right; right; right; exact Subtype.ext (by simp [← hxz]; norm_num)

lemma ex0_ne_ex1 : (ex0 : ↥(minG).EX) ≠ ex1 := fun h ↦ by
  have := congrArg Subtype.val h; norm_num at this

lemma ez_ne_table :
    (ezNeg : ↥(minG).EZ) ≠ ezZero ∧ (ezNeg : ↥(minG).EZ) ≠ ezPos ∧
    (ezZero : ↥(minG).EZ) ≠ ezPos := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have := congrArg Subtype.val h <;> norm_num at this

lemma ey_ne_table :
    eyNeg ε hε0 hε_lt ≠ eyZero ε hε0 hε_lt ∧ eyNeg ε hε0 hε_lt ≠ eyOne ε hε0 hε_lt ∧
    eyNeg ε hε0 hε_lt ≠ eyTwo ε hε0 hε_lt ∧ eyZero ε hε0 hε_lt ≠ eyOne ε hε0 hε_lt ∧
    eyZero ε hε0 hε_lt ≠ eyTwo ε hε0 hε_lt ∧ eyOne ε hε0 hε_lt ≠ eyTwo ε hε0 hε_lt := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have hval := congrArg Subtype.val h <;> simp at hval <;> norm_num at hval

lemma sum_minEX (f : ↥(minG).EX → ℝ) : ∑ x, f x = f ex0 + f ex1 := by
  have hu : (Finset.univ : Finset ↥(minG).EX) = {ex0, ex1} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact ex_cases x
  rw [hu, Finset.sum_pair ex0_ne_ex1]

lemma sum_minEZ (f : ↥(minG).EZ → ℝ) : ∑ z, f z = f ezNeg + f ezZero + f ezPos := by
  have hu : (Finset.univ : Finset ↥(minG).EZ) = {ezNeg, ezZero, ezPos} := by
    ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact ez_cases z
  rw [hu, Finset.sum_insert (by simp [ez_ne_table.1, ez_ne_table.2.1]),
    Finset.sum_pair ez_ne_table.2.2, add_assoc]

private lemma sum_minN (f : Fin (minG).N → ℝ) : ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two (fun i : Fin 2 ↦ f i)

lemma finN_cases (i : Fin (minG).N) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

private lemma finT_one_val : (1 : Fin (minG).T).1 = 1 := rfl
private lemma finT_one_ne_zero : (1 : Fin (minG).T) ≠ 0 := by
  intro h; have h1 := congrArg Fin.val h; change 1 = 0 at h1; omega
private lemma finN_one_ne_zero : (1 : Fin (minG).N) ≠ 0 := by
  intro h; have h1 := congrArg Fin.val h; change 1 = 0 at h1; omega
private lemma sum_minT (f : Fin (minG).T → ℝ) : ∑ t, f t = f 0 + f 1 :=
  Fin.sum_univ_two (fun t : Fin 2 ↦ f t)
private lemma prod_minT (f : Fin (minG).T → ℝ) : ∏ t, f t = f 0 * f 1 :=
  Fin.prod_univ_two (fun t : Fin 2 ↦ f t)

@[simp] lemma addEY_ex0_ezNeg : (minG).addEY ex0 ezNeg = eyNeg ε hε0 hε_lt := by rfl
@[simp] lemma addEY_ex0_ezZero : (minG).addEY ex0 ezZero = eyZero ε hε0 hε_lt := by rfl
@[simp] lemma addEY_ex0_ezPos : (minG).addEY ex0 ezPos = eyOne ε hε0 hε_lt := by rfl
@[simp] lemma addEY_ex1_ezNeg : (minG).addEY ex1 ezNeg = eyZero ε hε0 hε_lt :=
  Subtype.ext (by simp [DiscreteKyleGame.coe_addEY])
@[simp] lemma addEY_ex1_ezZero : (minG).addEY ex1 ezZero = eyOne ε hε0 hε_lt :=
  Subtype.ext (by simp [DiscreteKyleGame.coe_addEY])
@[simp] lemma addEY_ex1_ezPos : (minG).addEY ex1 ezPos = eyTwo ε hε0 hε_lt := by rfl

/-- Single-period order-flow tuple `(y_1)`. -/
def yPrefix1 {G : DiscreteKyleGame} (y₁ : ↥G.EY) : Fin ((0 : Fin G.T).1 + 1) → ↥G.EY :=
  fun _ ↦ y₁

/-- Two-period order-flow tuple `(y_1, y_2)`. -/
def yPrefix2 {G : DiscreteKyleGame} (y₁ y₂ : ↥G.EY) : Fin ((1 : Fin G.T).1 + 1) → ↥G.EY :=
  fun s ↦ if s.1 = 0 then y₁ else y₂

@[simp] lemma yPrefix1_apply {G : DiscreteKyleGame} (y₁ : ↥G.EY) (s : Fin ((0 : Fin G.T).1 + 1)) :
    yPrefix1 y₁ s = y₁ := by rfl

@[simp] lemma yPrefix2_apply_zero (y₁ y₂ : ↥(minG).EY)
    {s : Fin ((1 : Fin (minG).T).1 + 1)} (hs : s.1 = 0) :
    yPrefix2 (G := minG) y₁ y₂ s = y₁ :=
  ite_eq_left_iff.2 fun h ↦ absurd hs h

@[simp] lemma yPrefix2_apply_one (y₁ y₂ : ↥(minG).EY)
    {s : Fin ((1 : Fin (minG).T).1 + 1)} (hs : s.1 ≠ 0) :
    yPrefix2 (G := minG) y₁ y₂ s = y₂ :=
  ite_eq_right_iff.2 fun h ↦ absurd h hs

lemma yPrefix1_eq (y : Fin ((0 : Fin (minG).T).1 + 1) → ↥(minG).EY) : y = yPrefix1 (y 0) := by
  funext s
  have hs : s = 0 := Fin.ext (by have := s.2; change s.1 < 1 at this; change s.1 = 0; omega)
  subst hs; rfl

lemma yPrefix2_eq (y : Fin ((1 : Fin (minG).T).1 + 1) → ↥(minG).EY) :
    y = yPrefix2 (y 0) (y 1) := by
  funext s
  have hs : s.1 < 2 := s.2
  rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs0 | hs1
  · have h0 : s = 0 := Fin.ext (by change s.1 = 0; omega)
    rw [h0, yPrefix2_apply_zero _ _ rfl]
  · have h1 : s = 1 := Fin.ext (by change s.1 = (1 : Fin 2).1; exact hs1)
    rw [h1, yPrefix2_apply_one _ _ (by change (1 : ℕ) ≠ 0; omega)]

lemma yPrefix1_eq_iff {y₁ y₁' : ↥(minG).EY} :
    yPrefix1 (G := minG) y₁ = yPrefix1 y₁' ↔ y₁ = y₁' :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ by rw [h]⟩

lemma yPrefix2_eq_iff {y₁ y₂ y₁' y₂' : ↥(minG).EY} :
    yPrefix2 (G := minG) y₁ y₂ = yPrefix2 y₁' y₂' ↔ y₁ = y₁' ∧ y₂ = y₂' :=
  ⟨fun h ↦ ⟨by have h0 := congrFun h 0; rwa [yPrefix2_apply_zero _ _ rfl,
      yPrefix2_apply_zero _ _ rfl] at h0,
    by have h1 := congrFun h 1; rwa [yPrefix2_apply_one _ _ (by change (1 : ℕ) ≠ 0; omega),
      yPrefix2_apply_one _ _ (by change (1 : ℕ) ≠ 0; omega)] at h1⟩,
   fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Period-1 insider decision node in `minimalistTwoPeriodGame` at state `i`. -/
def minNode1 (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2)
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N) :
    TXNode (minimalistTwoPeriodGame ε hε0 hε_lt) where
  t := 0
  hist k := False.elim (Nat.not_lt_zero k.1 k.2)
  chain := InfoChain.ofState (minimalistTwoPeriodGame ε hε0 hε_lt)
    ((0 : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).T).1 + 1) i

/-- Period-2 insider decision node in `minimalistTwoPeriodGame` after `(i, x_1, z_1)`. -/
def minNode2 (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2)
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N)
    (x₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ) :
    TXNode (minimalistTwoPeriodGame ε hε0 hε_lt) where
  t := 1
  hist _ := (x₁, z₁)
  chain := InfoChain.ofState (minimalistTwoPeriodGame ε hε0 hε_lt)
    ((1 : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).T).1 + 1) i

private lemma partAt_zero_part (i : Fin (minG).N) : ((minG).partAt 0).part i = {i} := by
  rw [(minG).partAt_lt (minG).T_pos]
  exact Finpartition.part_eq_of_mem ⊥ (Finpartition.mem_bot_iff.2 ⟨i, Finset.mem_univ i, rfl⟩)
    (Finset.mem_singleton_self i)

/-- State `i ∈ {0, 1}` extracted from an insider node `τ` in `minimalistTwoPeriodGame`. -/
def minNodeState (τ : TXNode (minG)) : Fin (minG).N := if 0 ∈ τ.chain.cell 0 then 0 else 1

private lemma minNodeState_of_cell_zero {τ : TXNode (minG)} {i : Fin (minG).N}
    (hc : τ.chain.cell 0 = {i}) : minNodeState τ = i := by
  dsimp [minNodeState]; by_cases h0 : (0 : Fin (minG).N) ∈ τ.chain.cell 0
  · rw [ite_eq_left_iff.2 fun h ↦ absurd h0 h]; rw [hc, Finset.mem_singleton] at h0; exact h0
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h h0]; rw [hc, Finset.mem_singleton] at h0
    rcases finN_cases i with rfl | rfl <;> [exact absurd rfl h0; rfl]

@[simp] lemma minNodeState_minNode1 (i : Fin (minG).N) :
    minNodeState (minNode1 ε hε0 hε_lt i) = i := minNodeState_of_cell_zero (by
  change (InfoChain.ofState _ _ i).cell 0 = {i}
  rw [InfoChain.ofState_cell]; exact partAt_zero_part i)

@[simp] lemma minNodeState_minNode2 (i : Fin (minG).N) (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ) :
    minNodeState (minNode2 ε hε0 hε_lt i x₁ z₁) = i := minNodeState_of_cell_zero (by
  change (InfoChain.ofState _ _ i).cell 0 = {i}
  rw [InfoChain.ofState_cell]; exact partAt_zero_part i)

lemma minNode1_ne_minNode2 (i j : Fin (minG).N) (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ) :
    minNode1 ε hε0 hε_lt i ≠ minNode2 ε hε0 hε_lt j x₁ z₁ := fun h ↦ by
  have ht := congrArg (fun τ ↦ τ.t.1) h; change 0 = 1 at ht; omega

@[simp] lemma minNode1_inj {i j : Fin (minG).N} :
    minNode1 ε hε0 hε_lt i = minNode1 ε hε0 hε_lt j ↔ i = j :=
  ⟨fun h ↦ by simpa using congrArg minNodeState h, fun h ↦ by rw [h]⟩

@[simp] lemma minNode2_inj {i j : Fin (minG).N} {x₁ x₂ : ↥(minG).EX} {z₁ z₂ : ↥(minG).EZ} :
    minNode2 ε hε0 hε_lt i x₁ z₁ = minNode2 ε hε0 hε_lt j x₂ z₂ ↔
      i = j ∧ x₁ = x₂ ∧ z₁ = z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by rw [h1, h2, h3]⟩
  have hxz := congrArg (fun τ : TXNode (minG) ↦
    if h0 : 0 < τ.t.1 then some (τ.hist ⟨0, h0⟩) else none) h
  dsimp only [minNode2] at hxz
  have h01 : 0 < (1 : Fin (minG).T).1 := by rw [finT_one_val]; omega
  split_ifs at hxz with h1
  · have hp : (x₁, z₁) = (x₂, z₂) := Option.some.inj hxz
    exact ⟨by simpa using congrArg minNodeState h, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · exact absurd h01 h1

/-- Construct a behaviour strategy on `minimalistTwoPeriodGame` from period-1 and period-2
action distributions. -/
def mkMinStrategy (f1 : Fin (minG).N → ↥(minG).EX → ℝ)
    (f2 : Fin (minG).N → ↥(minG).EX → ↥(minG).EZ → ↥(minG).EX → ℝ) :
    BehaviourStrategySpace (minG) := fun τ ↦
  if h : τ.t.1 = 0 then f1 (minNodeState τ)
  else let hx := τ.hist ⟨0, by have := τ.t.2; change τ.t.1 < 2 at this; omega⟩
       f2 (minNodeState τ) hx.1 hx.2

@[simp] lemma mkMinStrategy_minNode1 (f1 : Fin (minG).N → ↥(minG).EX → ℝ)
    (f2 : Fin (minG).N → ↥(minG).EX → ↥(minG).EZ → ↥(minG).EX → ℝ) (i : Fin (minG).N) :
    mkMinStrategy f1 f2 (minNode1 ε hε0 hε_lt i) = f1 i := by
  dsimp only [mkMinStrategy]; split_ifs with h
  · rw [minNodeState_minNode1]
  · exfalso; exact h rfl

@[simp] lemma mkMinStrategy_minNode2 (f1 : Fin (minG).N → ↥(minG).EX → ℝ)
    (f2 : Fin (minG).N → ↥(minG).EX → ↥(minG).EZ → ↥(minG).EX → ℝ)
    (i : Fin (minG).N) (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ) :
    mkMinStrategy f1 f2 (minNode2 ε hε0 hε_lt i x₁ z₁) = f2 i x₁ z₁ := by
  dsimp only [mkMinStrategy]; split_ifs with h
  · exfalso; have ht : (minNode2 ε hε0 hε_lt i x₁ z₁).t.1 = 1 := finT_one_val; omega
  · rw [minNodeState_minNode2]; rfl

lemma mkMinStrategy_mem_Xi {f1 : Fin (minG).N → ↥(minG).EX → ℝ}
    {f2 : Fin (minG).N → ↥(minG).EX → ↥(minG).EZ → ↥(minG).EX → ℝ}
    (hf1 : ∀ i, f1 i ∈ probSimplex ↥(minG).EX)
    (hf2 : ∀ i x₁ z₁, f2 i x₁ z₁ ∈ probSimplex ↥(minG).EX) :
    mkMinStrategy f1 f2 ∈ Xi (minG) := by
  refine mem_Xi_iff.2 fun τ ↦ ?_; dsimp [mkMinStrategy]
  split_ifs <;> [exact hf1 _; exact hf2 _ _ _]

/-- Construct a pricing system on `minimalistTwoPeriodGame` from period-1 and period-2 rules. -/
def mkMinPricing (p1 : ↥(minG).EY → ℝ) (p2 : ↥(minG).EY → ↥(minG).EY → ℝ) :
    PricingSpace (minG) := fun t y ↦
  if h : t.1 = 0 then p1 (y ⟨0, Nat.succ_pos _⟩)
  else p2 (y ⟨0, Nat.succ_pos _⟩) (y ⟨1, by have := t.2; change t.1 < 2 at this; omega⟩)

@[simp] lemma mkMinPricing_zero (p1 : ↥(minG).EY → ℝ) (p2 : ↥(minG).EY → ↥(minG).EY → ℝ)
    (y₁ : ↥(minG).EY) : mkMinPricing p1 p2 0 (yPrefix1 y₁) = p1 y₁ := by rfl

@[simp] lemma mkMinPricing_one (p1 : ↥(minG).EY → ℝ) (p2 : ↥(minG).EY → ↥(minG).EY → ℝ)
    (y₁ y₂ : ↥(minG).EY) : mkMinPricing p1 p2 1 (yPrefix2 y₁ y₂) = p2 y₁ y₂ := by
  dsimp only [mkMinPricing]; split_ifs with h
  · exfalso; have ht : (1 : Fin (minG).T).1 = 1 := finT_one_val; omega
  · rw [yPrefix2_apply_zero _ _ rfl, yPrefix2_apply_one _ _ (by change (1 : ℕ) ≠ 0; omega)]

lemma mkMinPricing_mem_PricingSet {p1 : ↥(minG).EY → ℝ} {p2 : ↥(minG).EY → ↥(minG).EY → ℝ}
    (hp1 : ∀ y₁, p1 y₁ ∈ Set.Icc (0 : ℝ) 1) (hp2 : ∀ y₁ y₂, p2 y₁ y₂ ∈ Set.Icc (0 : ℝ) 1) :
    mkMinPricing p1 p2 ∈ PricingSet (minG) := by
  refine mem_PricingSet_iff.2 fun t y ↦ ?_
  rw [minimalist_vMin, minimalist_vMax]; dsimp [mkMinPricing]
  split_ifs <;> [exact hp1 _; exact hp2 _ _]

private def minOmega (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2)
    (i : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N)
    (x₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ)
    (x₂ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX)
    (z₂ : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ) :
    Omega (minimalistTwoPeriodGame ε hε0 hε_lt) :=
  Omega.ofStateHist (minimalistTwoPeriodGame ε hε0 hε_lt) i
    (fun s ↦ if s = 0 then (x₁, z₁) else (x₂, z₂))

private def minOmegaEquiv (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2) :
    Omega (minimalistTwoPeriodGame ε hε0 hε_lt) ≃
      Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N ×
        ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX × ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ ×
        ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX × ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EZ where
  toFun ω := (ω.state, (ω.hist 0).1, (ω.hist 0).2, (ω.hist 1).1, (ω.hist 1).2)
  invFun p := minOmega ε hε0 hε_lt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  left_inv ω := by
    rw [ω.eq_ofStateHist_state]
    refine Omega.ext (funext fun s ↦ ?_) (by simp [minOmega])
    dsimp [minOmega]
    rw [Omega.state_ofStateHist, Omega.hist_ofStateHist]
    fin_cases s
    · exact ite_eq_left_iff.2 fun h ↦ absurd rfl h
    · exact ite_eq_right_iff.2 fun h ↦ absurd h finT_one_ne_zero
  right_inv p := by
    rcases p with ⟨i, x₁, z₁, x₂, z₂⟩; dsimp [minOmega]
    rw [Omega.state_ofStateHist, Omega.hist_ofStateHist,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h,
      ite_eq_right_iff.2 fun h ↦ absurd h finT_one_ne_zero]

private lemma minOmega_txNodeAt_0 (i : Fin (minG).N) (x₁ x₂ : ↥(minG).EX) (z₁ z₂ : ↥(minG).EZ) :
    (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂).txNodeAt 0 = minNode1 ε hε0 hε_lt i := by
  rw [Omega.txNodeAt_eq]
  refine TXNode.ext rfl (heq_of_eq (funext fun k ↦ False.elim (Nat.not_lt_zero k.1 k.2)))
    (heq_of_eq (InfoChain.ext (funext fun s ↦ ?_)))
  dsimp only [minOmega, minNode1]
  rw [InfoChain.take_cell, Omega.chain_ofStateHist, InfoChain.ofState_cell, InfoChain.ofState_cell]

private lemma minOmega_txNodeAt_1 (i : Fin (minG).N) (x₁ x₂ : ↥(minG).EX) (z₁ z₂ : ↥(minG).EZ) :
    (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂).txNodeAt 1 = minNode2 ε hε0 hε_lt i x₁ z₁ := by
  rw [Omega.txNodeAt_eq]
  refine TXNode.ext rfl (heq_of_eq (funext fun k ↦ ?_))
    (heq_of_eq (InfoChain.ext (funext fun s ↦ ?_)))
  · have hz : (⟨k.1, lt_trans k.2 (Fin.isLt _)⟩ : Fin (minG).T) = 0 :=
      Fin.ext (by have := k.2; change k.1 < 1 at this; change k.1 = 0; omega)
    dsimp only [minOmega, minNode2]
    rw [Omega.hist_ofStateHist, hz, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
  · dsimp only [minOmega, minNode2]
    rw [InfoChain.take_cell, Omega.chain_ofStateHist, InfoChain.ofState_cell,
      InfoChain.ofState_cell]

private lemma minOmega_orderFlowPrefix_0 (i : Fin (minG).N) (x₁ x₂ : ↥(minG).EX)
    (z₁ z₂ : ↥(minG).EZ) :
    (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂).orderFlowPrefix 0 = yPrefix1 ((minG).addEY x₁ z₁) := by
  funext s; rw [Omega.orderFlowPrefix_apply]
  have hz : (⟨s.1, lt_of_lt_of_le s.2 (Fin.isLt _)⟩ : Fin (minG).T) = 0 :=
    Fin.ext (by have := s.2; change s.1 < 1 at this; change s.1 = 0; omega)
  dsimp [minOmega, yPrefix1]
  rw [Omega.hist_ofStateHist, hz, ite_eq_left_iff.2 fun h ↦ absurd rfl h]

private lemma minOmega_orderFlowPrefix_1 (i : Fin (minG).N) (x₁ x₂ : ↥(minG).EX)
    (z₁ z₂ : ↥(minG).EZ) :
    (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂).orderFlowPrefix 1 =
      yPrefix2 ((minG).addEY x₁ z₁) ((minG).addEY x₂ z₂) := by
  funext s; rw [Omega.orderFlowPrefix_apply]; dsimp [yPrefix2, minOmega]
  split_ifs with hs
  · have hz : (⟨s.1, lt_of_lt_of_le s.2 (Fin.isLt _)⟩ : Fin (minG).T) = 0 :=
      Fin.ext (by simp [hs])
    rw [Omega.hist_ofStateHist, hz, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
  · have hne : (⟨s.1, lt_of_lt_of_le s.2 (Fin.isLt _)⟩ : Fin (minG).T) ≠ 0 :=
      fun h ↦ hs (congrArg Fin.val h)
    rw [Omega.hist_ofStateHist, ite_eq_right_iff.2 fun h ↦ absurd h hne]

/-- Realisation probability of terminal path `(i, x_1, z_1, x_2, z_2)` in
`minimalistTwoPeriodGame`. -/
lemma realisationProb_minOmega (ξ : BehaviourStrategySpace (minG)) (i : Fin (minG).N)
    (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ) (x₂ : ↥(minG).EX) (z₂ : ↥(minG).EZ) :
    (minG).realisationProb ξ
        (Omega.ofStateHist (minG) i (fun s ↦ if s = 0 then (x₁, z₁) else (x₂, z₂))) =
      (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁) *
        (ξ (minNode2 ε hε0 hε_lt i x₁ z₁) x₂ * (minG).zeta z₂) := by
  change (minG).realisationProb ξ (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) = _
  rw [DiscreteKyleGame.realisationProb_def, prod_minT, minOmega_txNodeAt_0, minOmega_txNodeAt_1]
  have hnu : (minG).nu i = 1 / 2 := by rcases finN_cases i with rfl | rfl <;> rfl
  dsimp [minOmega]; rw [Omega.state_ofStateHist, hnu, Omega.hist_ofStateHist,
    ite_eq_left_iff.2 fun h ↦ absurd rfl h, ite_eq_right_iff.2 fun h ↦ absurd h finT_one_ne_zero]
  ring

private lemma payoff_minOmega (S : PricingSpace (minG)) (i : Fin (minG).N)
    (x₁ x₂ : ↥(minG).EX) (z₁ z₂ : ↥(minG).EZ) :
    (minG).payoff S (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) =
      ((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ z₁))) * x₁.1 +
        ((minG).v i - S 1 (yPrefix2 ((minG).addEY x₁ z₁) ((minG).addEY x₂ z₂))) * x₂.1 := by
  rw [DiscreteKyleGame.payoff_def, sum_minT, minOmega_orderFlowPrefix_0, minOmega_orderFlowPrefix_1]
  dsimp [minOmega]; rw [Omega.state_ofStateHist, Omega.hist_ofStateHist,
    ite_eq_left_iff.2 fun h ↦ absurd rfl h, ite_eq_right_iff.2 fun h ↦ absurd h finT_one_ne_zero]

/-- Conditional expected insider utility given state `i ∈ {0, 1}` in `minimalistTwoPeriodGame`. -/
def condUtilityMin (ξ : BehaviourStrategySpace (minG)) (S : PricingSpace (minG))
    (i : Fin (minG).N) : ℝ :=
  ∑ x₁, ξ (minNode1 ε hε0 hε_lt i) x₁ *
    ∑ z₁, (minG).zeta z₁ * (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ z₁))) * x₁.1 +
      ∑ x₂, ξ (minNode2 ε hε0 hε_lt i x₁ z₁) x₂ *
        ∑ z₂, (minG).zeta z₂ *
          (((minG).v i - S 1 (yPrefix2 ((minG).addEY x₁ z₁) ((minG).addEY x₂ z₂))) * x₂.1))

private lemma sum_minOmegaEquiv (f : Omega (minG) → ℝ) :
    ∑ ω, f ω = ∑ i, ∑ x₁, ∑ z₁, ∑ x₂, ∑ z₂, f (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) := by
  rw [Fintype.sum_equiv (minOmegaEquiv ε hε0 hε_lt) f
    (fun p ↦ f (minOmega ε hε0 hε_lt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (fun ω ↦ congrArg f ((minOmegaEquiv ε hε0 hε_lt).left_inv ω).symm)]
  simp only [Fintype.sum_prod_type]

/-- Decomposition of expected utility in `minimalistTwoPeriodGame` by initial state `i ∈ {0, 1}`. -/
lemma expectedUtility_min_of_mem_Xi {ξ : BehaviourStrategySpace (minG)} (hξ : ξ ∈ Xi (minG))
    (S : PricingSpace (minG)) :
    (minG).expectedUtility ξ S = (1 / 2 : ℝ) * (condUtilityMin ξ S 0 + condUtilityMin ξ S 1) := by
  have hinner : ∀ i, ∑ x₁, ∑ z₁, ∑ x₂, ∑ z₂,
        (minG).realisationProb ξ (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) *
          (minG).payoff S (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) =
      (1 / 2 : ℝ) * condUtilityMin ξ S i := fun i ↦ by
    change _ = (1 / 2 : ℝ) * ∑ x₁, ξ (minNode1 ε hε0 hε_lt i) x₁ * ∑ z₁, _
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦ ?_
    have hx₂ := (mem_Xi_iff_forall.1 hξ (minNode2 ε hε0 hε_lt i x₁ z₁)).2
    have hz := (minG).zeta_sum
    have hterm : ∀ x₂ z₂, (minG).realisationProb ξ (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) *
          (minG).payoff S (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) =
        (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁) *
          (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ z₁))) * x₁.1 *
            (ξ (minNode2 ε hε0 hε_lt i x₁ z₁) x₂ * (minG).zeta z₂)) +
        (1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁) *
          (ξ (minNode2 ε hε0 hε_lt i x₁ z₁) x₂ * ((minG).zeta z₂ *
            (((minG).v i - S 1 (yPrefix2 ((minG).addEY x₁ z₁) ((minG).addEY x₂ z₂))) * x₂.1))) :=
      fun x₂ z₂ ↦ by
        rw [payoff_minOmega]
        change (minG).realisationProb ξ (Omega.ofStateHist _ _ _) * _ = _
        rw [realisationProb_minOmega]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_one, hx₂, mul_one]; ring
  rw [DiscreteKyleGame.expectedUtility_def, sum_minOmegaEquiv, sum_minN, hinner 0, hinner 1]; ring

private lemma minOmega_state (a : Fin (minG).N) (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ)
    (x₂ : ↥(minG).EX) (z₂ : ↥(minG).EZ) : (minOmega ε hε0 hε_lt a x₁ z₁ x₂ z₂).state = a :=
  Omega.state_ofStateHist _ _ _

private lemma ite_state_if {a i : Fin (minG).N} (P : Prop) [Decidable P] (v : ℝ) :
    (if a = i ∧ P then v else 0) = if a = i then (if P then v else 0) else 0 := by
  by_cases ha : a = i <;> simp [ha]

/-- Period-1 joint order-flow probability in `minimalistTwoPeriodGame`. -/
lemma orderFlowJointProb_0_min_of_mem_Xi {ξ : BehaviourStrategySpace (minG)} (hξ : ξ ∈ Xi (minG))
    (i : Fin (minG).N) (y₁ : ↥(minG).EY) :
    (minG).orderFlowJointProb ξ 0 i (yPrefix1 y₁) =
      (1 / 2 : ℝ) * ∑ x₁, ∑ z₁,
        if (minG).addEY x₁ z₁ = y₁ then ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁ else 0 := by
  rw [DiscreteKyleGame.orderFlowJointProb_def, Finset.sum_filter, sum_minOmegaEquiv]
  simp_rw [minOmega_orderFlowPrefix_0, yPrefix1_eq_iff, minOmega_state, ite_state_if]
  rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦ ?_
  split_ifs with h
  · have hx₂ := (mem_Xi_iff_forall.1 hξ (minNode2 ε hε0 hε_lt i x₁ z₁)).2
    have hz := (minG).zeta_sum
    have hrew : ∀ x₂ z₂, (minG).realisationProb ξ (minOmega ε hε0 hε_lt i x₁ z₁ x₂ z₂) =
        ((1 / 2 : ℝ) * (ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁)) *
          (ξ (minNode2 ε hε0 hε_lt i x₁ z₁) x₂ * (minG).zeta z₂) := fun x₂ z₂ ↦ by
      change (minG).realisationProb ξ (Omega.ofStateHist _ _ _) = _
      rw [realisationProb_minOmega]
    simp_rw [hrew, ← Finset.mul_sum, hz, mul_one, hx₂, mul_one]
  · simp

/-- Period-2 joint order-flow probability in `minimalistTwoPeriodGame`. -/
lemma orderFlowJointProb_1_min (ξ : BehaviourStrategySpace (minG)) (i : Fin (minG).N)
    (y₁ y₂ : ↥(minG).EY) :
    (minG).orderFlowJointProb ξ 1 i (yPrefix2 y₁ y₂) =
      (1 / 2 : ℝ) * ∑ x₁, ∑ z₁, ∑ x₂, ∑ z₂,
        if (minG).addEY x₁ z₁ = y₁ ∧ (minG).addEY x₂ z₂ = y₂ then
          (ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁) *
            (ξ (minNode2 ε hε0 hε_lt i x₁ z₁) x₂ * (minG).zeta z₂)
        else 0 := by
  rw [DiscreteKyleGame.orderFlowJointProb_def, Finset.sum_filter, sum_minOmegaEquiv]
  simp_rw [minOmega_orderFlowPrefix_1, yPrefix2_eq_iff, minOmega_state, ite_state_if]
  rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [↓reduceIte, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦
    Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ ?_
  split_ifs with h
  · change (minG).realisationProb ξ (Omega.ofStateHist _ _ _) = _
    rw [realisationProb_minOmega]; ring
  · ring

/-- Period-1 marginal order-flow probability in `minimalistTwoPeriodGame`. -/
lemma orderFlowMarginalProb_0_min (ξ : BehaviourStrategySpace (minG)) (y₁ : ↥(minG).EY) :
    (minG).orderFlowMarginalProb ξ 0 (yPrefix1 y₁) =
      (minG).orderFlowJointProb ξ 0 0 (yPrefix1 y₁) +
      (minG).orderFlowJointProb ξ 0 1 (yPrefix1 y₁) := by
  rw [orderFlowMarginalProb_def, sum_minN]

/-- Period-2 marginal order-flow probability in `minimalistTwoPeriodGame`. -/
lemma orderFlowMarginalProb_1_min (ξ : BehaviourStrategySpace (minG)) (y₁ y₂ : ↥(minG).EY) :
    (minG).orderFlowMarginalProb ξ 1 (yPrefix2 y₁ y₂) =
      (minG).orderFlowJointProb ξ 1 0 (yPrefix2 y₁ y₂) +
      (minG).orderFlowJointProb ξ 1 1 (yPrefix2 y₁ y₂) := by
  rw [orderFlowMarginalProb_def, sum_minN]

lemma sum_addEY_eyNeg (f : ↥(minG).EX → ↥(minG).EZ → ℝ) :
    (∑ x₁, ∑ z₁, if (minG).addEY x₁ z₁ = eyNeg ε hε0 hε_lt then f x₁ z₁ else 0) = f ex0 ezNeg := by
  rw [sum_minEX, sum_minEZ, sum_minEZ]
  simp only [Subtype.ext_iff, DiscreteKyleGame.coe_addEY, coe_ex0, coe_ex1, coe_ezNeg, coe_ezZero,
    coe_ezPos, coe_eyNeg]
  norm_num

lemma sum_addEY_eyZero (f : ↥(minG).EX → ↥(minG).EZ → ℝ) :
    (∑ x₁, ∑ z₁, if (minG).addEY x₁ z₁ = eyZero ε hε0 hε_lt then f x₁ z₁ else 0) =
      f ex0 ezZero + f ex1 ezNeg := by
  rw [sum_minEX, sum_minEZ, sum_minEZ]
  simp only [Subtype.ext_iff, DiscreteKyleGame.coe_addEY, coe_ex0, coe_ex1, coe_ezNeg, coe_ezZero,
    coe_ezPos, coe_eyZero]
  norm_num

lemma sum_addEY_eyOne (f : ↥(minG).EX → ↥(minG).EZ → ℝ) :
    (∑ x₁, ∑ z₁, if (minG).addEY x₁ z₁ = eyOne ε hε0 hε_lt then f x₁ z₁ else 0) =
      f ex0 ezPos + f ex1 ezZero := by
  rw [sum_minEX, sum_minEZ, sum_minEZ]
  simp only [Subtype.ext_iff, DiscreteKyleGame.coe_addEY, coe_ex0, coe_ex1, coe_ezNeg, coe_ezZero,
    coe_ezPos, coe_eyOne]
  norm_num

lemma sum_addEY_eyTwo (f : ↥(minG).EX → ↥(minG).EZ → ℝ) :
    (∑ x₁, ∑ z₁, if (minG).addEY x₁ z₁ = eyTwo ε hε0 hε_lt then f x₁ z₁ else 0) = f ex1 ezPos := by
  rw [sum_minEX, sum_minEZ, sum_minEZ]
  simp only [Subtype.ext_iff, DiscreteKyleGame.coe_addEY, coe_ex0, coe_ex1, coe_ezNeg, coe_ezZero,
    coe_ezPos, coe_eyTwo]
  norm_num

/-- Single-period order-flow probability mass at outcome `y` under action weights `p`. -/
def minFlowProb (ε : ℝ) (hε0 : 0 < ε) (hε_lt : ε < 1 / 2)
    (p : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EX → ℝ)
    (y : ↥(minimalistTwoPeriodGame ε hε0 hε_lt).EY) : ℝ :=
  ∑ x, ∑ z, if (minimalistTwoPeriodGame ε hε0 hε_lt).addEY x z = y then
    p x * (minimalistTwoPeriodGame ε hε0 hε_lt).zeta z else 0

@[simp] lemma minFlowProb_eyNeg (p : ↥(minG).EX → ℝ) :
    minFlowProb ε hε0 hε_lt p (eyNeg ε hε0 hε_lt) = p ex0 * ε := by
  change (∑ x, ∑ z, _) = _; rw [sum_addEY_eyNeg, minimalist_zeta_ezNeg]

@[simp] lemma minFlowProb_eyZero (p : ↥(minG).EX → ℝ) :
    minFlowProb ε hε0 hε_lt p (eyZero ε hε0 hε_lt) = p ex0 * (1 - 2 * ε) + p ex1 * ε := by
  change (∑ x, ∑ z, _) = _; rw [sum_addEY_eyZero, minimalist_zeta_ezZero, minimalist_zeta_ezNeg]

@[simp] lemma minFlowProb_eyOne (p : ↥(minG).EX → ℝ) :
    minFlowProb ε hε0 hε_lt p (eyOne ε hε0 hε_lt) = p ex0 * ε + p ex1 * (1 - 2 * ε) := by
  change (∑ x, ∑ z, _) = _; rw [sum_addEY_eyOne, minimalist_zeta_ezPos, minimalist_zeta_ezZero]

@[simp] lemma minFlowProb_eyTwo (p : ↥(minG).EX → ℝ) :
    minFlowProb ε hε0 hε_lt p (eyTwo ε hε0 hε_lt) = p ex1 * ε := by
  change (∑ x, ∑ z, _) = _; rw [sum_addEY_eyTwo, minimalist_zeta_ezPos]

lemma orderFlowJointProb_0_min_eq {ξ : BehaviourStrategySpace (minG)} (hξ : ξ ∈ Xi (minG))
    (i : Fin (minG).N) (y₁ : ↥(minG).EY) :
    (minG).orderFlowJointProb ξ 0 i (yPrefix1 y₁) =
      (1 / 2 : ℝ) * minFlowProb ε hε0 hε_lt (ξ (minNode1 ε hε0 hε_lt i)) y₁ :=
  orderFlowJointProb_0_min_of_mem_Xi hξ i y₁

lemma orderFlowJointProb_1_min_eq (ξ : BehaviourStrategySpace (minG)) (i : Fin (minG).N)
    (y₁ y₂ : ↥(minG).EY) :
    (minG).orderFlowJointProb ξ 1 i (yPrefix2 y₁ y₂) =
      (1 / 2 : ℝ) * ∑ x₁, ∑ z₁,
        if (minG).addEY x₁ z₁ = y₁ then
          (ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁) *
            minFlowProb ε hε0 hε_lt (ξ (minNode2 ε hε0 hε_lt i x₁ z₁)) y₂
        else 0 := by
  rw [orderFlowJointProb_1_min]; congr 1
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦ ?_
  by_cases h1 : (minG).addEY x₁ z₁ = y₁
  · simp [h1, minFlowProb, Finset.mul_sum]
  · simp [h1]

/-- Coordinate characterization of rational pricing in `minimalistTwoPeriodGame`. -/
lemma isRationalPricing_min_iff {ξ : BehaviourStrategySpace (minG)} {S : PricingSpace (minG)} :
    (minG).IsRationalPricing ξ S ↔
      (∀ y₁, S 0 (yPrefix1 y₁) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y₁ y₂, S 1 (yPrefix2 y₁ y₂) ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y₁, 0 < (minG).orderFlowMarginalProb ξ 0 (yPrefix1 y₁) →
        S 0 (yPrefix1 y₁) =
          (minG).orderFlowJointProb ξ 0 0 (yPrefix1 y₁) /
            (minG).orderFlowMarginalProb ξ 0 (yPrefix1 y₁)) ∧
      (∀ y₁ y₂, 0 < (minG).orderFlowMarginalProb ξ 1 (yPrefix2 y₁ y₂) →
        S 1 (yPrefix2 y₁ y₂) =
          (minG).orderFlowJointProb ξ 1 0 (yPrefix2 y₁ y₂) /
            (minG).orderFlowMarginalProb ξ 1 (yPrefix2 y₁ y₂)) := by
  rw [DiscreteKyleGame.isRationalPricing_iff, DiscreteKyleGame.mem_PricingSet_iff]
  have hsum : ∀ t y, ∑ i : Fin (minG).N, (minG).condBeliefProb ξ t i y * (minG).v i =
      (minG).orderFlowJointProb ξ t 0 y / (minG).orderFlowMarginalProb ξ t y := fun t y ↦ by
    rw [sum_minN, DiscreteKyleGame.condBeliefProb_def, minimalist_v0, minimalist_v1]; ring
  simp_rw [hsum, minimalist_vMin, minimalist_vMax]
  refine ⟨fun ⟨hS, hrat⟩ ↦ ⟨fun _ ↦ hS 0 _, fun _ _ ↦ hS 1 _,
    fun _ hm ↦ hrat 0 _ hm, fun _ _ hm ↦ hrat 1 _ hm⟩, fun ⟨h1, h2, hr1, hr2⟩ ↦ ⟨?_, ?_⟩⟩
  · intro t y; fin_cases t
    · rw [yPrefix1_eq y]; exact h1 _
    · rw [yPrefix2_eq y]; exact h2 _ _
  · intro t y hm; fin_cases t
    · rw [yPrefix1_eq y] at hm ⊢; exact hr1 _ hm
    · rw [yPrefix2_eq y] at hm ⊢; exact hr2 _ _ hm

/-- Expected period-2 payoff from buying (`x_2 = 1`) at `(i, x_1, z_1)`. -/
def period2BuyPayoffMin (S : PricingSpace (minG)) (i : Fin (minG).N)
    (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ) : ℝ :=
  ∑ z₂, (minG).zeta z₂ * ((minG).v i - S 1 (yPrefix2 ((minG).addEY x₁ z₁) ((minG).addEY ex1 z₂)))

lemma period2BuyPayoffMin_eq (S : PricingSpace (minG)) (i : Fin (minG).N)
    (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ) :
    period2BuyPayoffMin S i x₁ z₁ =
      ε * ((minG).v i - S 1 (yPrefix2 ((minG).addEY x₁ z₁) (eyZero ε hε0 hε_lt))) +
      (1 - 2 * ε) * ((minG).v i - S 1 (yPrefix2 ((minG).addEY x₁ z₁) (eyOne ε hε0 hε_lt))) +
      ε * ((minG).v i - S 1 (yPrefix2 ((minG).addEY x₁ z₁) (eyTwo ε hε0 hε_lt))) := by
  change (∑ z₂, _) = _; rw [sum_minEZ]; simp

/-- Bellman optimal value from period 1 onwards in state `i` for initial order `x_1`. -/
def period1BestValMin (S : PricingSpace (minG)) (i : Fin (minG).N) (x₁ : ↥(minG).EX) : ℝ :=
  ∑ z₁, (minG).zeta z₁ *
    (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ z₁))) * x₁.1 +
      max (period2BuyPayoffMin S i x₁ z₁) 0)

lemma period1BestValMin_eq (S : PricingSpace (minG)) (i : Fin (minG).N) (x₁ : ↥(minG).EX) :
    period1BestValMin S i x₁ =
      ε * (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ ezNeg))) * x₁.1 +
        max (period2BuyPayoffMin S i x₁ ezNeg) 0) +
      (1 - 2 * ε) * (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ ezZero))) * x₁.1 +
        max (period2BuyPayoffMin S i x₁ ezZero) 0) +
      ε * (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ ezPos))) * x₁.1 +
        max (period2BuyPayoffMin S i x₁ ezPos) 0) := by
  change (∑ z₁, _) = _; rw [sum_minEZ]; simp

lemma condUtilityMin_eq (ξ : BehaviourStrategySpace (minG)) (S : PricingSpace (minG))
    (i : Fin (minG).N) :
    condUtilityMin ξ S i =
      ∑ x₁, ξ (minNode1 ε hε0 hε_lt i) x₁ *
        ∑ z₁, (minG).zeta z₁ *
          (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ z₁))) * x₁.1 +
            ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 * period2BuyPayoffMin S i x₁ z₁) := by
  change (∑ x₁, ξ (minNode1 ε hε0 hε_lt i) x₁ * ∑ z₁, _) = _
  refine Finset.sum_congr rfl fun x₁ _ ↦ congrArg (ξ _ x₁ * ·)
    (Finset.sum_congr rfl fun z₁ _ ↦ congrArg (_ * ·) ?_)
  congr 1; rw [sum_minEX, coe_ex0, coe_ex1]
  simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_one]; rfl

private lemma prob_mul_le_max_zero {q b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : q * b ≤ max b 0 := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_left hb]; exact mul_le_of_le_one_left hb hq1
  · rw [max_eq_right hb]; exact mul_nonpos_of_nonneg_of_nonpos hq0 hb

private lemma convex_two_le_max {p0 p1 v0 v1 : ℝ} (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1)
    (hp : p0 + p1 = 1) : p0 * v0 + p1 * v1 ≤ max v0 v1 := by
  have hm : (p0 + p1) * max v0 v1 = max v0 v1 := by rw [hp, one_mul]
  linarith [mul_le_mul_of_nonneg_left (le_max_left v0 v1) hp0,
    mul_le_mul_of_nonneg_left (le_max_right v0 v1) hp1]

lemma condUtilityMin_le_max {ξ : BehaviourStrategySpace (minG)} (hξ : ξ ∈ Xi (minG))
    (S : PricingSpace (minG)) (i : Fin (minG).N) :
    condUtilityMin ξ S i ≤ max (period1BestValMin S i ex0) (period1BestValMin S i ex1) := by
  rw [condUtilityMin_eq]
  have hp := mem_Xi_iff_forall.1 hξ (minNode1 ε hε0 hε_lt i)
  have h1 : ∀ x₁, ∑ z₁, (minG).zeta z₁ *
        (((minG).v i - S 0 (yPrefix1 ((minG).addEY x₁ z₁))) * x₁.1 +
          ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 * period2BuyPayoffMin S i x₁ z₁) ≤
      period1BestValMin S i x₁ := fun x₁ ↦ Finset.sum_le_sum fun z₁ _ ↦
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (prob_mul_le_max_zero
      ((mem_Xi_iff_forall.1 hξ _).1 ex1) (le_one_of_mem_probSimplex (mem_Xi_iff.1 hξ _) ex1)))
      (le_of_lt ((minG).zeta_pos z₁))
  calc
    _ ≤ ∑ x₁, ξ (minNode1 ε hε0 hε_lt i) x₁ * period1BestValMin S i x₁ :=
      Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left (h1 x₁) (hp.1 x₁)
    _ ≤ max (period1BestValMin S i ex0) (period1BestValMin S i ex1) := by
      have hp2 := hp.2; rw [sum_minEX] at hp2 ⊢
      exact convex_two_le_max (hp.1 ex0) (hp.1 ex1) hp2

private lemma condUtilityMin_update_minNode2 (ξ : BehaviourStrategySpace (minG))
    (S : PricingSpace (minG)) (i : Fin (minG).N) (x₁ : ↥(minG).EX) (z₁ : ↥(minG).EZ)
    (q : ↥(minG).EX → ℝ) :
    let ξ' := updateAtNode ξ (minNode2 ε hε0 hε_lt i x₁ z₁) q
    (∀ j, j ≠ i → condUtilityMin ξ' S j = condUtilityMin ξ S j) ∧
      condUtilityMin ξ' S i - condUtilityMin ξ S i =
        ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁ *
          ((q ex1 - ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1) * period2BuyPayoffMin S i x₁ z₁) := by
  intro ξ'
  refine ⟨fun j hji ↦ ?_, ?_⟩
  · rw [condUtilityMin_eq, condUtilityMin_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [ξ']; rw [updateAtNode_ne ξ (minNode1_ne_minNode2 j i x₁ z₁) q]
    congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
    congr 1; congr 1; congr 1
    rw [updateAtNode_ne ξ (fun h ↦ hji (minNode2_inj.1 h).1) q]
  · rw [condUtilityMin_eq, condUtilityMin_eq, ← Finset.sum_sub_distrib]
    have h1 : ξ' (minNode1 ε hε0 hε_lt i) = ξ (minNode1 ε hε0 hε_lt i) :=
      updateAtNode_ne ξ (minNode1_ne_minNode2 i i x₁ z₁) q
    simp_rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single x₁]
    · rw [mul_assoc]; congr 1; rw [Finset.sum_eq_single z₁]
      · dsimp [ξ']; rw [updateAtNode_self]; ring
      · intro z _ hzn
        dsimp [ξ']; rw [updateAtNode_ne ξ (fun h ↦ hzn (minNode2_inj.1 h).2.2) q, sub_self]
      · exact fun h ↦ absurd (Finset.mem_univ z₁) h
    · intro x _ hxn
      suffices hzero : ∑ z, ((minG).zeta z * (((minG).v i - S 0 (yPrefix1 ((minG).addEY x z))) *
            x.1 + ξ' (minNode2 ε hε0 hε_lt i x z) ex1 * period2BuyPayoffMin S i x z) -
          (minG).zeta z * (((minG).v i - S 0 (yPrefix1 ((minG).addEY x z))) * x.1 +
            ξ (minNode2 ε hε0 hε_lt i x z) ex1 * period2BuyPayoffMin S i x z)) = 0 by
        rw [hzero, mul_zero]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      dsimp [ξ']; rw [updateAtNode_ne ξ (fun h ↦ hxn (minNode2_inj.1 h).2.1) q, sub_self]
    · exact fun h ↦ absurd (Finset.mem_univ x₁) h

private lemma condUtilityMin_mkPure1 (ξ : BehaviourStrategySpace (minG)) (S : PricingSpace (minG))
    (i : Fin (minG).N) (xStar : ↥(minG).EX) :
    let f1 : Fin (minG).N → ↥(minG).EX → ℝ :=
      fun j ↦ if j = i then diracSimplex xStar else ξ (minNode1 ε hε0 hε_lt j)
    let f2 : Fin (minG).N → ↥(minG).EX → ↥(minG).EZ → ↥(minG).EX → ℝ :=
      fun j x z ↦ if j = i then diracSimplex (if 0 ≤ period2BuyPayoffMin S j x z then ex1 else ex0)
      else ξ (minNode2 ε hε0 hε_lt j x z)
    let ξ' := mkMinStrategy f1 f2
    (∀ j, j ≠ i → condUtilityMin ξ' S j = condUtilityMin ξ S j) ∧
      condUtilityMin ξ' S i = period1BestValMin S i xStar := by
  intro f1 f2 ξ'
  refine ⟨fun j hji ↦ ?_, ?_⟩
  · have hf1 : f1 j = ξ (minNode1 ε hε0 hε_lt j) := ite_eq_right_iff.2 fun h ↦ absurd h hji
    have hf2 : ∀ x z, f2 j x z = ξ (minNode2 ε hε0 hε_lt j x z) :=
      fun x z ↦ ite_eq_right_iff.2 fun h ↦ absurd h hji
    rw [condUtilityMin_eq, condUtilityMin_eq]
    simp only [ξ', mkMinStrategy_minNode1, mkMinStrategy_minNode2, hf1, hf2]
  · rw [condUtilityMin_eq]
    have hf1 : f1 i = diracSimplex xStar := ite_eq_left_iff.2 fun h ↦ absurd rfl h
    have hf2 : ∀ x z, f2 i x z ex1 * period2BuyPayoffMin S i x z =
        max (period2BuyPayoffMin S i x z) 0 := fun x z ↦ by
      dsimp [f2]; rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h]; split_ifs with hb
      · simp [diracSimplex_apply, max_eq_left hb]
      · simp [diracSimplex_apply, ex0_ne_ex1.symm, max_eq_right (le_of_not_ge hb)]
    simp_rw [ξ', mkMinStrategy_minNode1, mkMinStrategy_minNode2, hf1, hf2, sum_minEX]
    change diracSimplex xStar ex0 * period1BestValMin S i ex0 +
      diracSimplex xStar ex1 * period1BestValMin S i ex1 = _
    rcases ex_cases xStar with rfl | rfl <;> simp [diracSimplex_apply, ex0_ne_ex1, ex0_ne_ex1.symm]

/-- Exact Bellman optimality criterion for `minimalistTwoPeriodGame`. -/
lemma optimal_min_iff {ξ : BehaviourStrategySpace (minG)} (hξ : ξ ∈ Xi (minG))
    {S : PricingSpace (minG)} :
    (∀ ξ' ∈ Xi (minG), (minG).expectedUtility ξ' S ≤ (minG).expectedUtility ξ S) ↔
      (∀ i : Fin (minG).N,
        (0 < ξ (minNode1 ε hε0 hε_lt i) ex0 →
          period1BestValMin S i ex1 ≤ period1BestValMin S i ex0) ∧
        (0 < ξ (minNode1 ε hε0 hε_lt i) ex1 →
          period1BestValMin S i ex0 ≤ period1BestValMin S i ex1) ∧
        (∀ x₁ z₁, 0 < ξ (minNode1 ε hε0 hε_lt i) x₁ →
          (0 < period2BuyPayoffMin S i x₁ z₁ → ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 = 1) ∧
          (period2BuyPayoffMin S i x₁ z₁ < 0 → ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 = 0))) := by
  have hcond_eq : ∀ i, (∀ x₁ z₁, 0 < ξ (minNode1 ε hε0 hε_lt i) x₁ →
        (0 < period2BuyPayoffMin S i x₁ z₁ → ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 = 1) ∧
        (period2BuyPayoffMin S i x₁ z₁ < 0 → ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 = 0)) →
      condUtilityMin ξ S i =
        ξ (minNode1 ε hε0 hε_lt i) ex0 * period1BestValMin S i ex0 +
          ξ (minNode1 ε hε0 hε_lt i) ex1 * period1BestValMin S i ex1 := by
    intro i hc2; rw [condUtilityMin_eq, sum_minEX]; congr 1
    · rcases eq_or_lt_of_le ((mem_Xi_iff_forall.1 hξ _).1 ex0) with hx0 | hxpos
      · rw [← hx0, zero_mul, zero_mul]
      · congr 1; refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
        rcases lt_trichotomy (period2BuyPayoffMin S i ex0 z₁) 0 with hb | hb | hb
        · rw [(hc2 ex0 z₁ hxpos).2 hb, zero_mul, max_eq_right (le_of_lt hb)]
        · rw [hb, mul_zero, max_self]
        · rw [(hc2 ex0 z₁ hxpos).1 hb, one_mul, max_eq_left (le_of_lt hb)]
    · rcases eq_or_lt_of_le ((mem_Xi_iff_forall.1 hξ _).1 ex1) with hx0 | hxpos
      · rw [← hx0, zero_mul, zero_mul]
      · congr 1; refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
        rcases lt_trichotomy (period2BuyPayoffMin S i ex1 z₁) 0 with hb | hb | hb
        · rw [(hc2 ex1 z₁ hxpos).2 hb, zero_mul, max_eq_right (le_of_lt hb)]
        · rw [hb, mul_zero, max_self]
        · rw [(hc2 ex1 z₁ hxpos).1 hb, one_mul, max_eq_left (le_of_lt hb)]
  refine ⟨fun hopt i ↦ ?_, fun hcond ξ' hξ' ↦ ?_⟩
  · have hc2 : ∀ x₁ z₁, 0 < ξ (minNode1 ε hε0 hε_lt i) x₁ →
        (0 < period2BuyPayoffMin S i x₁ z₁ → ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 = 1) ∧
        (period2BuyPayoffMin S i x₁ z₁ < 0 → ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 = 0) := by
      intro x₁ z₁ hx₁
      have hdev : ∀ q ∈ probSimplex ↥(minG).EX,
          ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁ *
            ((q ex1 - ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1) * period2BuyPayoffMin S i x₁ z₁) ≤
            0 := by
        intro q hq
        have hξ' := updateAtNode_mem_Xi hξ (minNode2 ε hε0 hε_lt i x₁ z₁) hq
        have heu := hopt _ hξ'
        rw [expectedUtility_min_of_mem_Xi hξ' S, expectedUtility_min_of_mem_Xi hξ S] at heu
        obtain ⟨hother, hdiff⟩ := condUtilityMin_update_minNode2 ξ S i x₁ z₁ q
        rcases finN_cases i with rfl | rfl
        · linarith [hother 1 finN_one_ne_zero]
        · linarith [hother 0 finN_one_ne_zero.symm]
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · have hle := hdev (diracSimplex ex1) (diracSimplex_mem_probSimplex ex1)
        simp only [diracSimplex_apply, ↓reduceIte] at hle
        have hpos : 0 < ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁ *
            period2BuyPayoffMin S i x₁ z₁ :=
          mul_pos (mul_pos hx₁ ((minG).zeta_pos z₁)) hb
        have hge : 1 ≤ ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 := by
          nlinarith [show ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁ *
            ((1 - ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1) * period2BuyPayoffMin S i x₁ z₁) =
            (1 - ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1) * (ξ (minNode1 ε hε0 hε_lt i) x₁ *
            (minG).zeta z₁ * period2BuyPayoffMin S i x₁ z₁) by ring]
        exact le_antisymm (le_one_of_mem_probSimplex (mem_Xi_iff.1 hξ _) ex1) hge
      · have hle := hdev (diracSimplex ex0) (diracSimplex_mem_probSimplex ex0)
        simp only [diracSimplex_apply, ex0_ne_ex1.symm, ↓reduceIte] at hle
        have hneg : ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁ *
            period2BuyPayoffMin S i x₁ z₁ < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hx₁ ((minG).zeta_pos z₁)) hb
        have hle0 : ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1 ≤ 0 := by
          nlinarith [show ξ (minNode1 ε hε0 hε_lt i) x₁ * (minG).zeta z₁ *
            ((0 - ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1) * period2BuyPayoffMin S i x₁ z₁) =
            (-ξ (minNode2 ε hε0 hε_lt i x₁ z₁) ex1) * (ξ (minNode1 ε hε0 hε_lt i) x₁ *
            (minG).zeta z₁ * period2BuyPayoffMin S i x₁ z₁) by ring]
        exact le_antisymm hle0 ((mem_Xi_iff_forall.1 hξ _).1 ex1)
    have hXi1 := mem_Xi_iff_forall.1 hξ (minNode1 ε hε0 hε_lt i)
    have hp01 := hXi1.2; rw [sum_minEX] at hp01
    have hpure1 : ∀ xStar : ↥(minG).EX, period1BestValMin S i xStar ≤ condUtilityMin ξ S i :=
      fun xStar ↦ by
      have hξ' : mkMinStrategy
          (fun j ↦ if j = i then diracSimplex xStar else ξ (minNode1 ε hε0 hε_lt j))
          (fun j x z ↦ if j = i then
            diracSimplex (if 0 ≤ period2BuyPayoffMin S j x z then ex1 else ex0)
          else ξ (minNode2 ε hε0 hε_lt j x z)) ∈ Xi (minG) :=
        mkMinStrategy_mem_Xi
          (fun j ↦ by by_cases hj : j = i <;>
            simp [hj, diracSimplex_mem_probSimplex, mem_Xi_iff.1 hξ])
          (fun j x z ↦ by by_cases hj : j = i <;>
            simp [hj, diracSimplex_mem_probSimplex, mem_Xi_iff.1 hξ])
      have heu := hopt _ hξ'
      rw [expectedUtility_min_of_mem_Xi hξ' S, expectedUtility_min_of_mem_Xi hξ S] at heu
      obtain ⟨hother, hval'⟩ := condUtilityMin_mkPure1 ξ S i xStar
      rcases finN_cases i with rfl | rfl
      · linarith [hother 1 finN_one_ne_zero]
      · linarith [hother 0 finN_one_ne_zero.symm]
    have hval := hcond_eq i hc2
    refine ⟨fun hp0 ↦ ?_, fun hp1 ↦ ?_, hc2⟩
    · have hle1 := hpure1 ex1
      nlinarith [show (ξ (minNode1 ε hε0 hε_lt i) ex0 + ξ (minNode1 ε hε0 hε_lt i) ex1) *
        period1BestValMin S i ex1 = period1BestValMin S i ex1 by rw [hp01, one_mul]]
    · have hle0 := hpure1 ex0
      nlinarith [show (ξ (minNode1 ε hε0 hε_lt i) ex0 + ξ (minNode1 ε hε0 hε_lt i) ex1) *
        period1BestValMin S i ex0 = period1BestValMin S i ex0 by rw [hp01, one_mul]]
  · have heq_i : ∀ i, condUtilityMin ξ S i =
        max (period1BestValMin S i ex0) (period1BestValMin S i ex1) := fun i ↦ by
      rcases hcond i with ⟨hc0, hc1, hc2⟩
      have hXi1 := mem_Xi_iff_forall.1 hξ (minNode1 ε hε0 hε_lt i)
      have hp01 := hXi1.2; rw [sum_minEX] at hp01; rw [hcond_eq i hc2]
      rcases eq_or_lt_of_le (hXi1.1 ex0) with hp0 | hp0
      · have hp1 : ξ (minNode1 ε hε0 hε_lt i) ex1 = 1 := by linarith
        rw [← hp0, hp1, zero_mul, one_mul, zero_add, max_eq_right (hc1 (by linarith))]
      · rcases eq_or_lt_of_le (hXi1.1 ex1) with hp1 | hp1
        · have hp0' : ξ (minNode1 ε hε0 hε_lt i) ex0 = 1 := by linarith
          rw [← hp1, hp0', zero_mul, one_mul, add_zero, max_eq_left (hc0 hp0)]
        · have heqv : period1BestValMin S i ex0 = period1BestValMin S i ex1 :=
            le_antisymm (hc1 hp1) (hc0 hp0)
          rw [heqv, max_self, ← add_mul, hp01, one_mul]
    rw [expectedUtility_min_of_mem_Xi hξ' S, expectedUtility_min_of_mem_Xi hξ S,
      heq_i 0, heq_i 1]
    linarith [condUtilityMin_le_max hξ' S 0, condUtilityMin_le_max hξ' S 1]

/-- Exhaustion of insider decision nodes in `minimalistTwoPeriodGame`. -/
lemma txNode_cases_min (τ : TXNode (minG)) :
    (∃ i : Fin (minG).N, τ = minNode1 ε hε0 hε_lt i) ∨
      (∃ i : Fin (minG).N, ∃ x₁ : ↥(minG).EX, ∃ z₁ : ↥(minG).EZ,
        τ = minNode2 ε hε0 hε_lt i x₁ z₁) := by
  rcases τ with ⟨t, hist, chain⟩
  have ht : t = 0 ∨ t = 1 := by fin_cases t <;> [left; right] <;> rfl
  rcases ht with rfl | rfl
  · obtain ⟨i, hi⟩ := chain.last_nonempty (Nat.succ_pos 0)
    have hchain := chain.eq_ofState_of_mem (Nat.succ_pos 0) hi
    refine Or.inl ⟨i, TXNode.ext rfl ?_ (heq_of_eq hchain)⟩
    exact heq_of_eq (funext fun k ↦ False.elim (Nat.not_lt_zero k.1 k.2))
  · have h01 : 0 < (1 : Fin (minG).T).1 := by rw [finT_one_val]; omega
    obtain ⟨i, hi⟩ := chain.last_nonempty (Nat.succ_pos _)
    have hchain := chain.eq_ofState_of_mem (Nat.succ_pos _) hi
    refine Or.inr ⟨i, (hist ⟨0, h01⟩).1, (hist ⟨0, h01⟩).2, TXNode.ext rfl ?_ (heq_of_eq hchain)⟩
    refine heq_of_eq (funext fun k ↦ ?_)
    have hk : k.1 < 1 := k.2
    have hk0 : k = ⟨0, h01⟩ := Fin.ext (by change k.1 = 0; omega)
    subst hk0; rfl

/-- Any behaviour strategy on `minimalistTwoPeriodGame` equals `mkMinStrategy` of its
node values. -/
lemma strategy_eq_mkMinStrategy (ξ : BehaviourStrategySpace (minG)) :
    ξ = mkMinStrategy (fun i ↦ ξ (minNode1 ε hε0 hε_lt i))
      (fun i x₁ z₁ ↦ ξ (minNode2 ε hε0 hε_lt i x₁ z₁)) := by
  funext τ
  rcases txNode_cases_min τ with ⟨i, rfl⟩ | ⟨i, x₁, z₁, rfl⟩
  · rw [mkMinStrategy_minNode1]
  · rw [mkMinStrategy_minNode2]

end MinimalistAPI

end MinimalistGame

end Papers.arxiv_2312_00904
