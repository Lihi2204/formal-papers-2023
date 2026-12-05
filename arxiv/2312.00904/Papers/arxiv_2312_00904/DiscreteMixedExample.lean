module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v1),
   https://arxiv.org/abs/2312.00904v1, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00904.DiscreteDefs
public import Papers.arxiv_2312_00904.DiscreteExamples
public import Papers.arxiv_2312_00904.MinimalistPoly

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Kyle Games: Mixed-Strategy Equilibrium at ε = 1 / 8

This file formalizes the mixed-strategy equilibrium family at `ε = 1 / 8` for the two-period
minimalist Kyle game in Example `example:no_pure_equilibrium` of Kühn and Lorenz,
*Insider trading in discrete time Kyle games* (`arXiv:2312.00904v1`):

- `minimalistMixedStrategy` and `minimalistRationalPrice`: candidate mixed behaviour strategy
  family and associated rational pricing system at `ε = 1 / 8`.
- `indifference_poly_at_one_eighth`, `exists_mixed_kyle_equilibrium_one_eighth`: matching the
  exact `plot1.table` / `plot2.table` rational profit curves and degree-7 indifference polynomial
  `minimalistIndiffPoly` with unique root `α⋆ ∈ (3 / 4, 4 / 5)` on `[0, 1]`.

## Formalization Notes

None for the formalized statements; note that in the mixed equilibrium family at `ε = 1 / 8`,
when `β = 0` (`α⋆ > 0`), rational pricing leaves `S_2(2, 2)` unconstrained since `(2, 2)` has
zero probability, whereas insider optimality at the positive-probability node `(1, 1, 1)` still
forces `S_2(2, 2) = 1`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2312_00904

section MinimalistExamples

open DiscreteKyleGame

section MixedEquilibriumOneEighth

private lemma div_add_self_right {a b : ℝ} (ha : 0 < a) (hb : b = 0) : a / (a + b) = 1 := by
  subst hb
  rw [add_zero, div_self ha.ne']

private lemma zero_div_add {a b : ℝ} (ha : a = 0) : a / (a + b) = 0 := by
  subst ha
  exact zero_div _

lemma one_eighth_pos : (0 : ℝ) < 1 / 8 := by norm_num
lemma one_eighth_lt : (1 / 8 : ℝ) < 1 / 2 := by norm_num

private lemma finN_one_ne_zero {ε : ℝ} {hε0 : 0 < ε} {hε_lt : ε < 1 / 2} :
    (1 : Fin (minimalistTwoPeriodGame ε hε0 hε_lt).N) ≠ 0 := by
  intro h
  have hv := congrArg (minimalistTwoPeriodGame ε hε0 hε_lt).v h
  rw [minimalist_v1, minimalist_v0] at hv
  norm_num at hv

/-- Candidate mixed behaviour strategy family `ξ_{α, β}` at `ε = 1 / 8` from
Example `example:no_pure_equilibrium`: in state `v = 1` (`i = 0`), the insider buys with
probability `α` in period 1, buys with probability `β` at node `(1, 1, 1)` (`x_1 = 1, z_1 = 1`),
and buys with probability `1` at all other period-2 nodes after `v = 1`; in state `v = 0` (`i = 1`),
the insider always plays `0`. -/
def minimalistMixedStrategy (α β : ℝ) :
    BehaviourStrategySpace (minimalistTwoPeriodGame (1 / 8) (by norm_num) (by norm_num)) :=
  mkMinStrategy
    (fun i x ↦
      if i = 0 then (if x = ex1 then α else 1 - α)
      else (if x = ex1 then 0 else 1))
    (fun i x₁ z₁ x ↦
      if i = 0 then
        if x₁ = ex1 ∧ z₁ = ezPos then (if x = ex1 then β else 1 - β)
        else (if x = ex1 then 1 else 0)
      else (if x = ex1 then 0 else 1))

lemma minimalistMixedStrategy_def (α β : ℝ) :
    minimalistMixedStrategy α β =
      mkMinStrategy
        (fun i x ↦
          if i = 0 then (if x = ex1 then α else 1 - α)
          else (if x = ex1 then 0 else 1))
        (fun i x₁ z₁ x ↦
          if i = 0 then
            if x₁ = ex1 ∧ z₁ = ezPos then (if x = ex1 then β else 1 - β)
            else (if x = ex1 then 1 else 0)
          else (if x = ex1 then 0 else 1)) := by
  rfl

@[simp]
lemma minimalistMixedStrategy_minNode1_zero_ex0 (α β : ℝ) :
    minimalistMixedStrategy α β (minNode1 (1 / 8) one_eighth_pos one_eighth_lt 0) ex0 = 1 - α := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode1]
  simp [ex0_ne_ex1]

@[simp]
lemma minimalistMixedStrategy_minNode1_zero_ex1 (α β : ℝ) :
    minimalistMixedStrategy α β (minNode1 (1 / 8) one_eighth_pos one_eighth_lt 0) ex1 = α := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode1]
  simp

@[simp]
lemma minimalistMixedStrategy_minNode1_one_ex0 (α β : ℝ) :
    minimalistMixedStrategy α β (minNode1 (1 / 8) one_eighth_pos one_eighth_lt 1) ex0 = 1 := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode1]
  simp only [finN_one_ne_zero, ↓reduceIte, ex0_ne_ex1]

@[simp]
lemma minimalistMixedStrategy_minNode1_one_ex1 (α β : ℝ) :
    minimalistMixedStrategy α β (minNode1 (1 / 8) one_eighth_pos one_eighth_lt 1) ex1 = 0 := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode1]
  simp only [finN_one_ne_zero, ↓reduceIte]

@[simp]
lemma minimalistMixedStrategy_minNode2_one_ex0 (α β : ℝ)
    (x₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) :
    minimalistMixedStrategy α β (minNode2 (1 / 8) one_eighth_pos one_eighth_lt 1 x₁ z₁) ex0 =
      1 := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode2]
  simp only [finN_one_ne_zero, ↓reduceIte, ex0_ne_ex1]

@[simp]
lemma minimalistMixedStrategy_minNode2_one_ex1 (α β : ℝ)
    (x₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) :
    minimalistMixedStrategy α β (minNode2 (1 / 8) one_eighth_pos one_eighth_lt 1 x₁ z₁) ex1 =
      0 := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode2]
  simp only [finN_one_ne_zero, ↓reduceIte]

@[simp]
lemma minimalistMixedStrategy_minNode2_zero_ex1_ezPos_ex0 (α β : ℝ) :
    minimalistMixedStrategy α β
        (minNode2 (1 / 8) one_eighth_pos one_eighth_lt 0 ex1 ezPos) ex0 =
      1 - β := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode2]
  simp [ex0_ne_ex1]

@[simp]
lemma minimalistMixedStrategy_minNode2_zero_ex1_ezPos_ex1 (α β : ℝ) :
    minimalistMixedStrategy α β
        (minNode2 (1 / 8) one_eighth_pos one_eighth_lt 0 ex1 ezPos) ex1 =
      β := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode2]
  simp

private lemma minimalistMixedStrategy_minNode2_zero_of_ne (α β : ℝ)
    (x₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ)
    (hne : ¬ (x₁ = ex1 ∧ z₁ = ezPos)) :
    minimalistMixedStrategy α β (minNode2 (1 / 8) one_eighth_pos one_eighth_lt 0 x₁ z₁) ex0 = 0 ∧
    minimalistMixedStrategy α β (minNode2 (1 / 8) one_eighth_pos one_eighth_lt 0 x₁ z₁) ex1 =
      1 := by
  rw [minimalistMixedStrategy, mkMinStrategy_minNode2]
  simp [hne, ex0_ne_ex1]

private lemma twoAction_mem_probSimplex {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (fun x : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX ↦
      if x = ex1 then p else 1 - p) ∈
      probSimplex ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX := by
  rw [mem_probSimplex_iff]
  refine ⟨fun x ↦ by split_ifs <;> linarith, ?_⟩
  rw [sum_minEX]
  simp [ex0_ne_ex1]

private lemma minimalistMixedStrategy_mem_Xi {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    minimalistMixedStrategy α β ∈
      Xi (minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt) := by
  rw [minimalistMixedStrategy]
  refine mkMinStrategy_mem_Xi (fun i ↦ ?_) (fun i x₁ z₁ ↦ ?_)
  · rcases finN_cases i with rfl | rfl
    · simpa using twoAction_mem_probSimplex hα0 hα1
    · simpa only [finN_one_ne_zero, ↓reduceIte, sub_zero] using
        twoAction_mem_probSimplex le_rfl zero_le_one
  · rcases finN_cases i with rfl | rfl
    · by_cases h : x₁ = ex1 ∧ z₁ = ezPos
      · simpa [h] using twoAction_mem_probSimplex hβ0 hβ1
      · simpa [h] using twoAction_mem_probSimplex zero_le_one le_rfl
    · simpa only [finN_one_ne_zero, ↓reduceIte, sub_zero] using
        twoAction_mem_probSimplex le_rfl zero_le_one

/-- Rational pricing system `S(α)` at `ε = 1 / 8` associated with `minimalistMixedStrategy α β`
(independent of `β`, setting `S_2(2, y_2) = 1` for all `y_2` including off-path nodes when
`β = 0` or `β = 1`). -/
def minimalistRationalPrice (α : ℝ) :
    PricingSpace (minimalistTwoPeriodGame (1 / 8) (by norm_num) (by norm_num)) :=
  mkMinPricing
    (fun y₁ ↦
      if y₁ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then (1 - α) / (2 - α)
      else if y₁ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then (6 - 5 * α) / (12 - 5 * α)
      else if y₁ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then (1 + 5 * α) / (2 + 5 * α)
      else 1)
    (fun y₁ y₂ ↦
      if y₁ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then
        if y₂ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then 0
        else if y₂ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then (1 - α) / (7 - α)
        else if y₂ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then (6 - 6 * α) / (7 - 6 * α)
        else 1
      else if y₁ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then
        if y₂ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then 0
        else if y₂ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then (6 - 5 * α) / (42 - 5 * α)
        else if y₂ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then (6 - 5 * α) / (7 - 5 * α)
        else 1
      else if y₁ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then
        if y₂ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then 0
        else if y₂ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then (1 + 5 * α) / (7 + 5 * α)
        else if y₂ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then (6 + 30 * α) / (7 + 30 * α)
        else 1
      else 1)

lemma minimalistRationalPrice_def (α : ℝ) :
    minimalistRationalPrice α =
      mkMinPricing
        (fun y₁ ↦
          if y₁ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then (1 - α) / (2 - α)
          else if y₁ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then (6 - 5 * α) / (12 - 5 * α)
          else if y₁ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then (1 + 5 * α) / (2 + 5 * α)
          else 1)
        (fun y₁ y₂ ↦
          if y₁ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then
            if y₂ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then 0
            else if y₂ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then (1 - α) / (7 - α)
            else if y₂ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then (6 - 6 * α) / (7 - 6 * α)
            else 1
          else if y₁ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then
            if y₂ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then 0
            else if y₂ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then
              (6 - 5 * α) / (42 - 5 * α)
            else if y₂ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then (6 - 5 * α) / (7 - 5 * α)
            else 1
          else if y₁ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then
            if y₂ = eyNeg (1 / 8) one_eighth_pos one_eighth_lt then 0
            else if y₂ = eyZero (1 / 8) one_eighth_pos one_eighth_lt then (1 + 5 * α) / (7 + 5 * α)
            else if y₂ = eyOne (1 / 8) one_eighth_pos one_eighth_lt then
              (6 + 30 * α) / (7 + 30 * α)
            else 1
          else 1) := by
  rfl

@[simp]
lemma minimalistRationalPrice_zero_eyNeg (α : ℝ) :
    minimalistRationalPrice α 0 (yPrefix1 (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)) =
      (1 - α) / (2 - α) := by
  rw [minimalistRationalPrice, mkMinPricing_zero]; simp

@[simp]
lemma minimalistRationalPrice_zero_eyZero (α : ℝ) :
    minimalistRationalPrice α 0 (yPrefix1 (eyZero (1 / 8) one_eighth_pos one_eighth_lt)) =
      (6 - 5 * α) / (12 - 5 * α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_zero]
  simp [h.1.symm]

@[simp]
lemma minimalistRationalPrice_zero_eyOne (α : ℝ) :
    minimalistRationalPrice α 0 (yPrefix1 (eyOne (1 / 8) one_eighth_pos one_eighth_lt)) =
      (1 + 5 * α) / (2 + 5 * α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_zero]
  simp [h.2.1.symm, h.2.2.2.1.symm]

@[simp]
lemma minimalistRationalPrice_zero_eyTwo (α : ℝ) :
    minimalistRationalPrice α 0 (yPrefix1 (eyTwo (1 / 8) one_eighth_pos one_eighth_lt)) = 1 := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_zero]
  simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

@[simp]
lemma minimalistRationalPrice_one_eyNeg_eyNeg (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)
          (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)) = 0 := by
  rw [minimalistRationalPrice, mkMinPricing_one]; simp

@[simp]
lemma minimalistRationalPrice_one_eyNeg_eyZero (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)
          (eyZero (1 / 8) one_eighth_pos one_eighth_lt)) = (1 - α) / (7 - α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyNeg_eyOne (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)
          (eyOne (1 / 8) one_eighth_pos one_eighth_lt)) = (6 - 6 * α) / (7 - 6 * α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.2.1.symm, h.2.2.2.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyNeg_eyTwo (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)
          (eyTwo (1 / 8) one_eighth_pos one_eighth_lt)) = 1 := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

@[simp]
lemma minimalistRationalPrice_one_eyZero_eyNeg (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyZero (1 / 8) one_eighth_pos one_eighth_lt)
          (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)) = 0 := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyZero_eyZero (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyZero (1 / 8) one_eighth_pos one_eighth_lt)
          (eyZero (1 / 8) one_eighth_pos one_eighth_lt)) = (6 - 5 * α) / (42 - 5 * α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyZero_eyOne (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyZero (1 / 8) one_eighth_pos one_eighth_lt)
          (eyOne (1 / 8) one_eighth_pos one_eighth_lt)) = (6 - 5 * α) / (7 - 5 * α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.1.symm, h.2.1.symm, h.2.2.2.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyZero_eyTwo (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyZero (1 / 8) one_eighth_pos one_eighth_lt)
          (eyTwo (1 / 8) one_eighth_pos one_eighth_lt)) = 1 := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.1.symm, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

@[simp]
lemma minimalistRationalPrice_one_eyOne_eyNeg (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyOne (1 / 8) one_eighth_pos one_eighth_lt)
          (eyNeg (1 / 8) one_eighth_pos one_eighth_lt)) = 0 := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.2.1.symm, h.2.2.2.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyOne_eyZero (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyOne (1 / 8) one_eighth_pos one_eighth_lt)
          (eyZero (1 / 8) one_eighth_pos one_eighth_lt)) = (1 + 5 * α) / (7 + 5 * α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.1.symm, h.2.1.symm, h.2.2.2.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyOne_eyOne (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyOne (1 / 8) one_eighth_pos one_eighth_lt)
          (eyOne (1 / 8) one_eighth_pos one_eighth_lt)) = (6 + 30 * α) / (7 + 30 * α) := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.2.1.symm, h.2.2.2.1.symm]

@[simp]
lemma minimalistRationalPrice_one_eyOne_eyTwo (α : ℝ) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyOne (1 / 8) one_eighth_pos one_eighth_lt)
          (eyTwo (1 / 8) one_eighth_pos one_eighth_lt)) = 1 := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

@[simp]
lemma minimalistRationalPrice_one_eyTwo (α : ℝ)
    (y₂ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EY) :
    minimalistRationalPrice α 1
        (yPrefix2 (eyTwo (1 / 8) one_eighth_pos one_eighth_lt) y₂) = 1 := by
  have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
  rw [minimalistRationalPrice, mkMinPricing_one]
  simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

private lemma div_mem_Icc_of_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    a / b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ha hb.le, (div_le_one hb).2 hab⟩

private lemma minimalistRationalPrice_mem_PricingSet {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    minimalistRationalPrice α ∈
      PricingSet (minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt) := by
  rw [minimalistRationalPrice]
  refine mkMinPricing_mem_PricingSet (fun y₁ ↦ ?_) (fun y₁ y₂ ↦ ?_)
  · rcases ey_cases y₁ with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte]
      exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
    · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
      simp only [h.1.symm, ↓reduceIte]
      exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
    · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
      simp only [h.2.1.symm, h.2.2.2.1.symm, ↓reduceIte]
      exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
    · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
      simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]
  · rcases ey_cases y₁ with rfl | rfl | rfl | rfl
    · simp only [↓reduceIte]
      rcases ey_cases y₂ with rfl | rfl | rfl | rfl
      · simp
      · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
        simp only [h.1.symm, ↓reduceIte]
        exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
      · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
        simp only [h.2.1.symm, h.2.2.2.1.symm, ↓reduceIte]
        exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
      · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
        simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]
    · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
      simp only [h.1.symm, ↓reduceIte]
      rcases ey_cases y₂ with rfl | rfl | rfl | rfl
      · simp
      · simp only [h.1.symm, ↓reduceIte]
        exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
      · simp only [h.2.1.symm, h.2.2.2.1.symm, ↓reduceIte]
        exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
      · simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]
    · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
      simp only [h.2.1.symm, h.2.2.2.1.symm, ↓reduceIte]
      rcases ey_cases y₂ with rfl | rfl | rfl | rfl
      · simp
      · simp only [h.1.symm, ↓reduceIte]
        exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
      · simp only [h.2.1.symm, h.2.2.2.1.symm, ↓reduceIte]
        exact div_mem_Icc_of_nonneg_of_le (by linarith) (by linarith) (by linarith)
      · simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]
    · have h := ey_ne_table (ε := 1 / 8) (hε0 := one_eighth_pos) (hε_lt := one_eighth_lt)
      simp [h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm]

/-- Figure 2(a) equal-weight `(0, 1)^\star` node property at `ε = 1 / 8` for the pure
strategy `minimalistMixedStrategy 1 1` and its rational pricing `minimalistRationalPrice 1`. -/
theorem figure2a_equal_weight_node :
    (minimalistTwoPeriodGame (1 / 8) (by norm_num) (by norm_num)).orderFlowJointProb
        (minimalistMixedStrategy 1 1) 1 0
        (yPrefix2 (eyZero (1 / 8) (by norm_num) (by norm_num))
          (eyOne (1 / 8) (by norm_num) (by norm_num))) =
      (1 - 2 * (1 / 8)) * (1 / 8) / 2 ∧
    (minimalistTwoPeriodGame (1 / 8) (by norm_num) (by norm_num)).orderFlowJointProb
        (minimalistMixedStrategy 1 1) 1 1
        (yPrefix2 (eyZero (1 / 8) (by norm_num) (by norm_num))
          (eyOne (1 / 8) (by norm_num) (by norm_num))) =
      (1 - 2 * (1 / 8)) * (1 / 8) / 2 ∧
    minimalistRationalPrice 1 1
        (yPrefix2 (eyZero (1 / 8) (by norm_num) (by norm_num))
          (eyOne (1 / 8) (by norm_num) (by norm_num))) = 1 / 2 := by
  have hne : ¬ ((ex1 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
      ex1 ∧ (ezNeg : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
      ezPos) := fun h ↦ ez_ne_table.2.1 h.2
  obtain ⟨h0_ex0, h0_ex1⟩ := minimalistMixedStrategy_minNode2_zero_of_ne 1 1 ex1 ezNeg hne
  refine ⟨?_, ?_, ?_⟩
  · rw [orderFlowJointProb_1_eyZero, minFlowProb_eyOne, minFlowProb_eyOne,
      minimalistMixedStrategy_minNode1_zero_ex0, minimalistMixedStrategy_minNode1_zero_ex1,
      h0_ex0, h0_ex1]
    norm_num
  · rw [orderFlowJointProb_1_eyZero, minFlowProb_eyOne, minFlowProb_eyOne,
      minimalistMixedStrategy_minNode1_one_ex0, minimalistMixedStrategy_minNode1_one_ex1,
      minimalistMixedStrategy_minNode2_one_ex0, minimalistMixedStrategy_minNode2_one_ex1]
    norm_num
  · rw [minimalistRationalPrice_one_eyZero_eyOne]
    norm_num

private lemma period2BuyPayoffMin_rat_state0_eyNeg (α : ℝ) :
    period2BuyPayoffMin (minimalistRationalPrice α) 0 ex0 ezNeg =
      (1 / 8 : ℝ) * (1 - (1 - α) / (7 - α)) + (3 / 4 : ℝ) * (1 - (6 - 6 * α) / (7 - 6 * α)) := by
  rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex0_ezNeg]
  simp only [minimalistRationalPrice_one_eyNeg_eyZero, minimalistRationalPrice_one_eyNeg_eyOne,
    minimalistRationalPrice_one_eyNeg_eyTwo]
  ring

private lemma period2BuyPayoffMin_rat_state0_eyZero (α : ℝ)
    (x₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ)
    (hadd : (minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).addEY x₁ z₁ =
      eyZero (1 / 8) one_eighth_pos one_eighth_lt) :
    period2BuyPayoffMin (minimalistRationalPrice α) 0 x₁ z₁ =
      (1 / 8 : ℝ) * (1 - (6 - 5 * α) / (42 - 5 * α)) +
        (3 / 4 : ℝ) * (1 - (6 - 5 * α) / (7 - 5 * α)) := by
  rw [period2BuyPayoffMin_eq, minimalist_v0, hadd]
  simp only [minimalistRationalPrice_one_eyZero_eyZero, minimalistRationalPrice_one_eyZero_eyOne,
    minimalistRationalPrice_one_eyZero_eyTwo]
  ring

private lemma period2BuyPayoffMin_rat_state0_eyOne (α : ℝ)
    (x₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ)
    (hadd : (minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).addEY x₁ z₁ =
      eyOne (1 / 8) one_eighth_pos one_eighth_lt) :
    period2BuyPayoffMin (minimalistRationalPrice α) 0 x₁ z₁ =
      (1 / 8 : ℝ) * (1 - (1 + 5 * α) / (7 + 5 * α)) +
        (3 / 4 : ℝ) * (1 - (6 + 30 * α) / (7 + 30 * α)) := by
  rw [period2BuyPayoffMin_eq, minimalist_v0, hadd]
  simp only [minimalistRationalPrice_one_eyOne_eyZero, minimalistRationalPrice_one_eyOne_eyOne,
    minimalistRationalPrice_one_eyOne_eyTwo]
  ring

private lemma period2BuyPayoffMin_rat_state0_eyTwo (α : ℝ) :
    period2BuyPayoffMin (minimalistRationalPrice α) 0 ex1 ezPos = 0 := by
  rw [period2BuyPayoffMin_eq, minimalist_v0, addEY_ex1_ezPos]
  simp only [minimalistRationalPrice_one_eyTwo]
  ring

private lemma period2BuyPayoffMin_rat_state0_eyNeg_pos {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 < period2BuyPayoffMin (minimalistRationalPrice α) 0 ex0 ezNeg := by
  rw [period2BuyPayoffMin_rat_state0_eyNeg]
  have hd1 : 0 < 7 - α := by linarith
  have hd2 : 0 < 7 - 6 * α := by linarith
  have h1 : 1 - (1 - α) / (7 - α) = 6 / (7 - α) := by
    have := hd1.ne'; field_simp; ring
  have h2 : 1 - (6 - 6 * α) / (7 - 6 * α) = 1 / (7 - 6 * α) := by
    have := hd2.ne'; field_simp; ring
  rw [h1, h2]
  positivity

private lemma period2BuyPayoffMin_rat_state0_eyZero_pos {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ)
    (hadd : (minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).addEY x₁ z₁ =
      eyZero (1 / 8) one_eighth_pos one_eighth_lt) :
    0 < period2BuyPayoffMin (minimalistRationalPrice α) 0 x₁ z₁ := by
  rw [period2BuyPayoffMin_rat_state0_eyZero α x₁ z₁ hadd]
  have hd1 : 0 < 42 - 5 * α := by linarith
  have hd2 : 0 < 7 - 5 * α := by linarith
  have h1 : 1 - (6 - 5 * α) / (42 - 5 * α) = 36 / (42 - 5 * α) := by
    have := hd1.ne'; field_simp; ring
  have h2 : 1 - (6 - 5 * α) / (7 - 5 * α) = 1 / (7 - 5 * α) := by
    have := hd2.ne'; field_simp; ring
  rw [h1, h2]
  positivity

private lemma period2BuyPayoffMin_rat_state0_eyOne_pos {α : ℝ} (hα0 : 0 ≤ α) (_hα1 : α ≤ 1)
    (x₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX)
    (z₁ : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ)
    (hadd : (minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).addEY x₁ z₁ =
      eyOne (1 / 8) one_eighth_pos one_eighth_lt) :
    0 < period2BuyPayoffMin (minimalistRationalPrice α) 0 x₁ z₁ := by
  rw [period2BuyPayoffMin_rat_state0_eyOne α x₁ z₁ hadd]
  have hd1 : 0 < 7 + 5 * α := by linarith
  have hd2 : 0 < 7 + 30 * α := by linarith
  have h1 : 1 - (1 + 5 * α) / (7 + 5 * α) = 6 / (7 + 5 * α) := by
    have := hd1.ne'; field_simp; ring
  have h2 : 1 - (6 + 30 * α) / (7 + 30 * α) = 1 / (7 + 30 * α) := by
    have := hd2.ne'; field_simp; ring
  rw [h1, h2]
  positivity

/-- Exact rational formulas (`plot1.table` and `plot2.table`) and degree-7 polynomial indifference
condition at `ε = 1 / 8` from Example `example:no_pure_equilibrium`. -/
theorem indifference_poly_at_one_eighth {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    period1BestValMin (minimalistRationalPrice α) 0 ex1 = plot1Num α / plot1Den α ∧
    period1BestValMin (minimalistRationalPrice α) 0 ex0 = plot2Num α / plot2Den α ∧
    (period1BestValMin (minimalistRationalPrice α) 0 ex1 =
      period1BestValMin (minimalistRationalPrice α) 0 ex0 ↔ minimalistIndiffPoly α = 0) := by
  have h1 : period1BestValMin (minimalistRationalPrice α) 0 ex1 = plot1Num α / plot1Den α := by
    have hp_neg := period2BuyPayoffMin_rat_state0_eyZero_pos hα0 hα1 ex1 ezNeg addEY_ex1_ezNeg
    have hp_zero := period2BuyPayoffMin_rat_state0_eyOne_pos hα0 hα1 ex1 ezZero addEY_ex1_ezZero
    rw [period1BestValMin_eq, minimalist_v0, coe_ex1, addEY_ex1_ezNeg, addEY_ex1_ezZero,
      addEY_ex1_ezPos, max_eq_left hp_neg.le, max_eq_left hp_zero.le,
      period2BuyPayoffMin_rat_state0_eyTwo, max_self,
      period2BuyPayoffMin_rat_state0_eyZero α ex1 ezNeg addEY_ex1_ezNeg,
      period2BuyPayoffMin_rat_state0_eyOne α ex1 ezZero addEY_ex1_ezZero]
    simp only [minimalistRationalPrice_zero_eyZero, minimalistRationalPrice_zero_eyOne,
      minimalistRationalPrice_zero_eyTwo]
    rw [plot1Num_def, plot1Den_def]
    have hd1 : 12 - 5 * α ≠ 0 := by linarith
    have hd2 : 42 - 5 * α ≠ 0 := by linarith
    have hd3 : 7 - 5 * α ≠ 0 := by linarith
    have hd4 : 2 + 5 * α ≠ 0 := by linarith
    have hd5 : 7 + 5 * α ≠ 0 := by linarith
    have hd6 : 7 + 30 * α ≠ 0 := by linarith
    have hden : (3000000 * α ^ 6 - 30500000 * α ^ 5 + 34360000 * α ^ 4 + 95060000 * α ^ 3 -
        73225600 * α ^ 2 - 69148800 * α - 11063808) ≠ 0 := by
      simpa [plot1Den_def] using (plot1Den_neg hα0 hα1).ne
    rw [eq_div_iff hden]
    field_simp [hd1, hd2, hd3, hd4, hd5, hd6]
    ring
  have h0 : period1BestValMin (minimalistRationalPrice α) 0 ex0 = plot2Num α / plot2Den α := by
    have hp_neg := period2BuyPayoffMin_rat_state0_eyNeg_pos hα0 hα1
    have hp_zero :=
      period2BuyPayoffMin_rat_state0_eyZero_pos hα0 hα1 ex0 ezZero addEY_ex0_ezZero
    have hp_pos := period2BuyPayoffMin_rat_state0_eyOne_pos hα0 hα1 ex0 ezPos addEY_ex0_ezPos
    rw [period1BestValMin_eq, coe_ex0, max_eq_left hp_neg.le, max_eq_left hp_zero.le,
      max_eq_left hp_pos.le, period2BuyPayoffMin_rat_state0_eyNeg,
      period2BuyPayoffMin_rat_state0_eyZero α ex0 ezZero addEY_ex0_ezZero,
      period2BuyPayoffMin_rat_state0_eyOne α ex0 ezPos addEY_ex0_ezPos]
    rw [plot2Num_def, plot2Den_def]
    have hd1 : 7 - α ≠ 0 := by linarith
    have hd2 : 7 - 6 * α ≠ 0 := by linarith
    have hd3 : 42 - 5 * α ≠ 0 := by linarith
    have hd4 : 7 - 5 * α ≠ 0 := by linarith
    have hd5 : 7 + 5 * α ≠ 0 := by linarith
    have hd6 : 7 + 30 * α ≠ 0 := by linarith
    have hs1 : 1 - (1 - α) / (7 - α) = 6 / (7 - α) := by field_simp; ring
    have hs2 : 1 - (6 - 6 * α) / (7 - 6 * α) = 1 / (7 - 6 * α) := by field_simp; ring
    have hs3 : 1 - (6 - 5 * α) / (42 - 5 * α) = 36 / (42 - 5 * α) := by field_simp; ring
    have hs4 : 1 - (6 - 5 * α) / (7 - 5 * α) = 1 / (7 - 5 * α) := by field_simp; ring
    have hs5 : 1 - (1 + 5 * α) / (7 + 5 * α) = 6 / (7 + 5 * α) := by field_simp; ring
    have hs6 : 1 - (6 + 30 * α) / (7 + 30 * α) = 1 / (7 + 30 * α) := by field_simp; ring
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    have hfac : (360000 * α ^ 6 - 5880000 * α ^ 5 + 25538800 * α ^ 4 - 6722800 * α ^ 3 -
        57201424 * α ^ 2 + 35765296 * α + 11294304) =
        16 * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) *
          (7 + 30 * α) := by
      ring
    have hden : (360000 * α ^ 6 - 5880000 * α ^ 5 + 25538800 * α ^ 4 - 6722800 * α ^ 3 -
        57201424 * α ^ 2 + 35765296 * α + 11294304) ≠ 0 := by
      simpa [plot2Den_def] using (plot2Den_pos hα0 hα1).ne'
    rw [eq_div_iff hden, hfac]
    have hmul :
        (1 / 8 * (1 / 8 * (6 / (7 - α)) + 3 / 4 * (1 / (7 - 6 * α))) +
          (1 - 2 * (1 / 8)) * (1 / 8 * (36 / (42 - 5 * α)) + 3 / 4 * (1 / (7 - 5 * α))) +
          1 / 8 * (1 / 8 * (6 / (7 + 5 * α)) + 3 / 4 * (1 / (7 + 30 * α)))) *
        (16 * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) *
          (7 + 30 * α)) =
        (3 / 2) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
        (3 / 2) * (7 - α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
        54 * (7 - α) * (7 - 6 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
        9 * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
        (3 / 2) * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 30 * α) +
        (3 / 2) * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) := by
      have hc1 : (6 / (7 - α)) * (7 - α) = 6 := div_mul_cancel₀ 6 hd1
      have hc2 : (1 / (7 - 6 * α)) * (7 - 6 * α) = 1 := div_mul_cancel₀ 1 hd2
      have hc3 : (36 / (42 - 5 * α)) * (42 - 5 * α) = 36 := div_mul_cancel₀ 36 hd3
      have hc4 : (1 / (7 - 5 * α)) * (7 - 5 * α) = 1 := div_mul_cancel₀ 1 hd4
      have hc5 : (6 / (7 + 5 * α)) * (7 + 5 * α) = 6 := div_mul_cancel₀ 6 hd5
      have hc6 : (1 / (7 + 30 * α)) * (7 + 30 * α) = 1 := div_mul_cancel₀ 1 hd6
      linear_combination
        (1 / 4) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) * hc1 +
        (3 / 2) * (7 - α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) * hc2 +
        (3 / 2) * (7 - α) * (7 - 6 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) * hc3 +
        9 * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) * hc4 +
        (1 / 4) * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 30 * α) * hc5 +
        (3 / 2) * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) * hc6
    linarith [hmul, (by ring :
      (3 / 2 : ℝ) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
      (3 / 2) * (7 - α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
      54 * (7 - α) * (7 - 6 * α) * (7 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
      9 * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 + 5 * α) * (7 + 30 * α) +
      (3 / 2) * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 30 * α) +
      (3 / 2) * (7 - α) * (7 - 6 * α) * (42 - 5 * α) * (7 - 5 * α) * (7 + 5 * α) =
      2420208 + 7815255 * α - 8332842 * α ^ 2 - 2829750 * α ^ 3 + 2794575 * α ^ 4 -
        315000 * α ^ 5)]
  refine ⟨h1, h0, ?_⟩
  rw [h1, h0, plot1_sub_plot2_iff hα0 hα1]

private lemma minimalistRationalPrice_isRational {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (minimalistTwoPeriodGame (1 / 8) (by norm_num) (by norm_num)).IsRationalPricing
      (minimalistMixedStrategy α β) (minimalistRationalPrice α) := by
  have hξ := minimalistMixedStrategy_mem_Xi hα0 hα1 hβ0 hβ1
  have hS := minimalistRationalPrice_mem_PricingSet hα0 hα1
  rw [isRationalPricing_min_iff]
  refine ⟨fun y₁ ↦ minPricing_mem_Icc hS 0 (yPrefix1 y₁),
    fun y₁ y₂ ↦ minPricing_mem_Icc hS 1 (yPrefix2 y₁ y₂), fun y₁ hm ↦ ?_,
    fun y₁ y₂ hm ↦ ?_⟩
  · rcases ey_cases y₁ with rfl | rfl | rfl | rfl
    · rw [minimalistRationalPrice_zero_eyNeg, orderFlowMarginalProb_0_min,
        orderFlowJointProb_0_eyNeg hξ 0, orderFlowJointProb_0_eyNeg hξ 1]
      simp only [minimalistMixedStrategy_minNode1_zero_ex0,
        minimalistMixedStrategy_minNode1_one_ex0]
      have hd : 2 - α ≠ 0 := by linarith
      field_simp
      ring
    · rw [minimalistRationalPrice_zero_eyZero, orderFlowMarginalProb_0_min,
        orderFlowJointProb_0_eyZero hξ 0, orderFlowJointProb_0_eyZero hξ 1]
      simp only [minimalistMixedStrategy_minNode1_zero_ex0,
        minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
        minimalistMixedStrategy_minNode1_one_ex1]
      have hd : 12 - 5 * α ≠ 0 := by linarith
      field_simp
      ring
    · rw [minimalistRationalPrice_zero_eyOne, orderFlowMarginalProb_0_min,
        orderFlowJointProb_0_eyOne hξ 0, orderFlowJointProb_0_eyOne hξ 1]
      simp only [minimalistMixedStrategy_minNode1_zero_ex0,
        minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
        minimalistMixedStrategy_minNode1_one_ex1]
      have hd : 2 + 5 * α ≠ 0 := by linarith
      field_simp
      ring
    · rw [minimalistRationalPrice_zero_eyTwo, orderFlowMarginalProb_0_min,
        orderFlowJointProb_0_eyTwo hξ 0, orderFlowJointProb_0_eyTwo hξ 1]
      simp only [minimalistMixedStrategy_minNode1_zero_ex1,
        minimalistMixedStrategy_minNode1_one_ex1]
      rw [orderFlowMarginalProb_0_min, orderFlowJointProb_0_eyTwo hξ 0,
        orderFlowJointProb_0_eyTwo hξ 1] at hm
      simp only [minimalistMixedStrategy_minNode1_zero_ex1,
        minimalistMixedStrategy_minNode1_one_ex1] at hm
      have hα_pos : 0 < α := by linarith
      exact (div_add_self_right (by positivity) (by ring)).symm
  · have hne0 : ¬ ((ex0 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
        ex1 ∧ (ezNeg : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
        ezPos) := fun h ↦ ex0_ne_ex1 h.1
    have hne1 : ¬ ((ex0 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
        ex1 ∧ (ezZero : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
        ezPos) := fun h ↦ ex0_ne_ex1 h.1
    have hne2 : ¬ ((ex0 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
        ex1 ∧ (ezPos : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
        ezPos) := fun h ↦ ex0_ne_ex1 h.1
    have hne3 : ¬ ((ex1 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
        ex1 ∧ (ezNeg : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
        ezPos) := fun h ↦ ez_ne_table.2.1 h.2
    have hne4 : ¬ ((ex1 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
        ex1 ∧ (ezZero : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
        ezPos) := fun h ↦ ez_ne_table.2.2 h.2
    obtain ⟨h000, h001⟩ := minimalistMixedStrategy_minNode2_zero_of_ne α β ex0 ezNeg hne0
    obtain ⟨h010, h011⟩ := minimalistMixedStrategy_minNode2_zero_of_ne α β ex0 ezZero hne1
    obtain ⟨h020, h021⟩ := minimalistMixedStrategy_minNode2_zero_of_ne α β ex0 ezPos hne2
    obtain ⟨h100, h101⟩ := minimalistMixedStrategy_minNode2_zero_of_ne α β ex1 ezNeg hne3
    obtain ⟨h110, h111⟩ := minimalistMixedStrategy_minNode2_zero_of_ne α β ex1 ezZero hne4
    rcases ey_cases y₁ with rfl | rfl | rfl | rfl
    · rcases ey_cases y₂ with rfl | rfl | rfl | rfl
      · rw [minimalistRationalPrice_one_eyNeg_eyNeg, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyNeg _ 0]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0, minFlowProb_eyNeg, h000]
        exact (zero_div_add (by ring)).symm
      · rw [minimalistRationalPrice_one_eyNeg_eyZero, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyNeg _ 0, orderFlowJointProb_1_eyNeg _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_one_ex0, minFlowProb_eyZero, h000, h001,
          minimalistMixedStrategy_minNode2_one_ex0, minimalistMixedStrategy_minNode2_one_ex1]
        have hd : 7 - α ≠ 0 := by linarith
        field_simp
        ring
      · rw [minimalistRationalPrice_one_eyNeg_eyOne, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyNeg _ 0, orderFlowJointProb_1_eyNeg _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_one_ex0, minFlowProb_eyOne, h000, h001,
          minimalistMixedStrategy_minNode2_one_ex0, minimalistMixedStrategy_minNode2_one_ex1]
        have hd : 7 - 6 * α ≠ 0 := by linarith
        field_simp
        ring
      · rw [minimalistRationalPrice_one_eyNeg_eyTwo, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyNeg _ 0, orderFlowJointProb_1_eyNeg _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_one_ex0, minFlowProb_eyTwo, h001,
          minimalistMixedStrategy_minNode2_one_ex1]
        rw [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyNeg _ 0,
          orderFlowJointProb_1_eyNeg _ 1] at hm
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_one_ex0, minFlowProb_eyTwo, h001,
          minimalistMixedStrategy_minNode2_one_ex1] at hm
        have hlt1 : α < 1 := by linarith
        exact (div_add_self_right (by linarith) (by ring)).symm
    · rcases ey_cases y₂ with rfl | rfl | rfl | rfl
      · rw [minimalistRationalPrice_one_eyZero_eyNeg, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyZero _ 0]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minFlowProb_eyNeg, h010, h100]
        exact (zero_div_add (by ring)).symm
      · rw [minimalistRationalPrice_one_eyZero_eyZero, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyZero _ 0, orderFlowJointProb_1_eyZero _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
          minimalistMixedStrategy_minNode1_one_ex1, minFlowProb_eyZero, h010, h011, h100, h101,
          minimalistMixedStrategy_minNode2_one_ex0, minimalistMixedStrategy_minNode2_one_ex1]
        have hd : 42 - 5 * α ≠ 0 := by linarith
        field_simp
        ring
      · rw [minimalistRationalPrice_one_eyZero_eyOne, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyZero _ 0, orderFlowJointProb_1_eyZero _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
          minimalistMixedStrategy_minNode1_one_ex1, minFlowProb_eyOne, h010, h011, h100, h101,
          minimalistMixedStrategy_minNode2_one_ex0, minimalistMixedStrategy_minNode2_one_ex1]
        have hd : 7 - 5 * α ≠ 0 := by linarith
        field_simp
        ring
      · rw [minimalistRationalPrice_one_eyZero_eyTwo, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyZero _ 0, orderFlowJointProb_1_eyZero _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
          minimalistMixedStrategy_minNode1_one_ex1, minFlowProb_eyTwo, h011, h101,
          minimalistMixedStrategy_minNode2_one_ex1]
        exact (div_add_self_right (by linarith) (by ring)).symm
    · rcases ey_cases y₂ with rfl | rfl | rfl | rfl
      · rw [minimalistRationalPrice_one_eyOne_eyNeg, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyOne _ 0]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minFlowProb_eyNeg, h020, h110]
        exact (zero_div_add (by ring)).symm
      · rw [minimalistRationalPrice_one_eyOne_eyZero, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyOne _ 0, orderFlowJointProb_1_eyOne _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
          minimalistMixedStrategy_minNode1_one_ex1, minFlowProb_eyZero, h020, h021, h110, h111,
          minimalistMixedStrategy_minNode2_one_ex0, minimalistMixedStrategy_minNode2_one_ex1]
        have hd : 7 + 5 * α ≠ 0 := by linarith
        field_simp
        ring
      · rw [minimalistRationalPrice_one_eyOne_eyOne, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyOne _ 0, orderFlowJointProb_1_eyOne _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
          minimalistMixedStrategy_minNode1_one_ex1, minFlowProb_eyOne, h020, h021, h110, h111,
          minimalistMixedStrategy_minNode2_one_ex0, minimalistMixedStrategy_minNode2_one_ex1]
        have hd : 7 + 30 * α ≠ 0 := by linarith
        field_simp
        ring
      · rw [minimalistRationalPrice_one_eyOne_eyTwo, orderFlowMarginalProb_1_min,
          orderFlowJointProb_1_eyOne _ 0, orderFlowJointProb_1_eyOne _ 1]
        simp only [minimalistMixedStrategy_minNode1_zero_ex0,
          minimalistMixedStrategy_minNode1_zero_ex1, minimalistMixedStrategy_minNode1_one_ex0,
          minimalistMixedStrategy_minNode1_one_ex1, minFlowProb_eyTwo, h021, h111,
          minimalistMixedStrategy_minNode2_one_ex1]
        exact (div_add_self_right (by linarith) (by ring)).symm
    · rw [minimalistRationalPrice_one_eyTwo]
      rw [orderFlowMarginalProb_1_min, orderFlowJointProb_1_eyTwo _ 1,
        minimalistMixedStrategy_minNode1_one_ex1] at hm ⊢
      simp only [zero_mul, mul_zero, add_zero] at hm ⊢
      exact (div_self hm.ne').symm

/-- Existence and essential uniqueness of the mixed-strategy Kyle equilibrium family
`(minimalistMixedStrategy αStar β, minimalistRationalPrice αStar)` at `ε = 1 / 8`, with
`αStar ∈ (3 / 4, 4 / 5)` unique on `[0, 1]` and arbitrary `β ∈ [0, 1]` at node `(1, 1, 1)`
(Example `example:no_pure_equilibrium`, Figure 2(b)). -/
theorem exists_mixed_kyle_equilibrium_one_eighth :
    ∃ αStar ∈ Set.Ioo (3 / 4 : ℝ) (4 / 5),
      (∀ α ∈ Set.Icc (0 : ℝ) 1, minimalistIndiffPoly α = 0 → α = αStar) ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        (minimalistTwoPeriodGame (1 / 8) (by norm_num) (by norm_num)).IsKyleEquilibrium
          (minimalistMixedStrategy αStar β) (minimalistRationalPrice αStar) := by
  obtain ⟨αStar, hαStarIoo, hαStar0⟩ := exists_root_minimalistIndiffPoly_Ioo
  obtain ⟨αUniq, _, hUniq⟩ := existsUnique_root_minimalistIndiffPoly_Icc
  have hαStarIcc : αStar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hαStarIoo.1], by linarith [hαStarIoo.2]⟩
  have huniq : ∀ α ∈ Set.Icc (0 : ℝ) 1, minimalistIndiffPoly α = 0 → α = αStar := by
    intro α hαIcc hα0
    exact (hUniq α ⟨hαIcc, hα0⟩).trans (hUniq αStar ⟨hαStarIcc, hαStar0⟩).symm
  refine ⟨αStar, hαStarIoo, huniq, fun β hβIcc ↦ ?_⟩
  have hξ := minimalistMixedStrategy_mem_Xi hαStarIcc.1 hαStarIcc.2 hβIcc.1 hβIcc.2
  have hS := minimalistRationalPrice_mem_PricingSet hαStarIcc.1 hαStarIcc.2
  have hrat := minimalistRationalPrice_isRational hαStarIcc.1 hαStarIcc.2 hβIcc.1 hβIcc.2
  rw [isKyleEquilibrium_iff]
  refine ⟨hξ, hS, (optimal_min_iff hξ).2 fun i ↦ ?_, hrat⟩
  rcases finN_cases i with rfl | rfl
  · obtain ⟨_, _, hind⟩ := indifference_poly_at_one_eighth hαStarIcc.1 hαStarIcc.2
    have heq_val := hind.2 hαStar0
    refine ⟨fun _ ↦ heq_val.le, fun _ ↦ heq_val.ge, fun x₁ z₁ _ ↦ ?_⟩
    rcases ex_cases x₁ with rfl | rfl <;> rcases ez_cases z₁ with rfl | rfl | rfl
    · have hp := period2BuyPayoffMin_rat_state0_eyNeg_pos hαStarIcc.1 hαStarIcc.2
      have hne : ¬ ((ex0 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
          ex1 ∧ (ezNeg : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
          ezPos) := fun h ↦ ex0_ne_ex1 h.1
      exact ⟨fun _ ↦ (minimalistMixedStrategy_minNode2_zero_of_ne αStar β ex0 ezNeg hne).2,
        fun hlt ↦ absurd hlt (not_lt.2 hp.le)⟩
    · have hp := period2BuyPayoffMin_rat_state0_eyZero_pos hαStarIcc.1 hαStarIcc.2
        ex0 ezZero addEY_ex0_ezZero
      have hne : ¬ ((ex0 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
          ex1 ∧ (ezZero : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
          ezPos) := fun h ↦ ex0_ne_ex1 h.1
      exact ⟨fun _ ↦ (minimalistMixedStrategy_minNode2_zero_of_ne αStar β ex0 ezZero hne).2,
        fun hlt ↦ absurd hlt (not_lt.2 hp.le)⟩
    · have hp := period2BuyPayoffMin_rat_state0_eyOne_pos hαStarIcc.1 hαStarIcc.2
        ex0 ezPos addEY_ex0_ezPos
      have hne : ¬ ((ex0 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
          ex1 ∧ (ezPos : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
          ezPos) := fun h ↦ ex0_ne_ex1 h.1
      exact ⟨fun _ ↦ (minimalistMixedStrategy_minNode2_zero_of_ne αStar β ex0 ezPos hne).2,
        fun hlt ↦ absurd hlt (not_lt.2 hp.le)⟩
    · have hp := period2BuyPayoffMin_rat_state0_eyZero_pos hαStarIcc.1 hαStarIcc.2
        ex1 ezNeg addEY_ex1_ezNeg
      have hne : ¬ ((ex1 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
          ex1 ∧ (ezNeg : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
          ezPos) := fun h ↦ ez_ne_table.2.1 h.2
      exact ⟨fun _ ↦ (minimalistMixedStrategy_minNode2_zero_of_ne αStar β ex1 ezNeg hne).2,
        fun hlt ↦ absurd hlt (not_lt.2 hp.le)⟩
    · have hp := period2BuyPayoffMin_rat_state0_eyOne_pos hαStarIcc.1 hαStarIcc.2
        ex1 ezZero addEY_ex1_ezZero
      have hne : ¬ ((ex1 : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EX) =
          ex1 ∧ (ezZero : ↥(minimalistTwoPeriodGame (1 / 8) one_eighth_pos one_eighth_lt).EZ) =
          ezPos) := fun h ↦ ez_ne_table.2.2 h.2
      exact ⟨fun _ ↦ (minimalistMixedStrategy_minNode2_zero_of_ne αStar β ex1 ezZero hne).2,
        fun hlt ↦ absurd hlt (not_lt.2 hp.le)⟩
    · rw [period2BuyPayoffMin_rat_state0_eyTwo]
      exact ⟨fun hlt ↦ absurd hlt (lt_irrefl 0), fun hlt ↦ absurd hlt (lt_irrefl 0)⟩
  · refine ⟨fun _ ↦ ?_, fun hpos ↦ ?_, fun x₁ z₁ _ ↦ ⟨fun hpos ↦ ?_, fun _ ↦ ?_⟩⟩
    · rw [period1BestValMin_state1_ex0 hS, period1BestValMin_state1_ex1 hS]
      have h0 := (minPricing_mem_Icc hS 0 (yPrefix1 (eyZero _ _ _))).1
      have h1 := (minPricing_mem_Icc hS 0 (yPrefix1 (eyOne _ _ _))).1
      have h2 := (minPricing_mem_Icc hS 0 (yPrefix1 (eyTwo _ _ _))).1
      linarith
    · simp at hpos
    · exact absurd hpos (not_lt.2 (period2BuyPayoffMin_state1_nonpos hS x₁ z₁))
    · simp

end MixedEquilibriumOneEighth

end MinimalistExamples

end Papers.arxiv_2312_00904
