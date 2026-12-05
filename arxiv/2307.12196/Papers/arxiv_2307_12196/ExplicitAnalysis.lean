module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice,
"Error propagation in an explicit and an implicit numerical method for Volterra
integro-differential equations", arXiv:2307.12196v1, https://arxiv.org/abs/2307.12196v1.
Original paper copyright (c) 2023 J. S. C. Prentice, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_12196.Defs

import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Error Propagation, Upper Bounds, and Convergence of the Explicit Volterra IDE Method

This module formalizes error propagation, geometric-series upper bounds across positive, negative,
and zero Jacobian regimes, step-ratio scaling, unconditional closed-loop first-order convergence,
local-error reconstruction recurrences, consistency, roundoff bounds, and smooth counterexample
witnesses for the explicit Euler-trapezium method on scalar Volterra integro-differential equations
$$y'(x) = f(x, y(x)) + \int_{x_0}^x K(x, y(t), t)\,dt, \qquad x \in [x_0, x_f].$$

## Main declarations

* **Error propagation**: `Papers.arxiv_2307_12196.explicitGlobalError_one`,
  `explicitGlobalError_one_of_zero`, `explicitAlpha`,
  `explicitModifiedErrorGen`, `explicitModifiedError`,
  `Papers.arxiv_2307_12196.explicitTwoSum_eq`,
  `Papers.arxiv_2307_12196.explicitModifiedErrorGen_eq_two_sum`,
  `Papers.arxiv_2307_12196.explicitModifiedErrorGen_eq_double_sum_sub`,
  `Papers.arxiv_2307_12196.explicitModifiedError_eq_mul_sq`,
  `Papers.arxiv_2307_12196.explicitGlobalError_succ`,
  `Papers.arxiv_2307_12196.explicitGlobalError_succ_of_zero`,
  `explicitGlobalError_two`, `explicitGlobalError_three`,
  `Papers.arxiv_2307_12196.explicitGlobalError_succ_xIndep`.
* **Upper bounds and limits**: `Papers.arxiv_2307_12196.abs_explicitRecurrence_le_geom_sum`,
  `Papers.arxiv_2307_12196.abs_explicitBound_pos_jacobian`,
  `Papers.arxiv_2307_12196.tendsto_explicitBound_pos_jacobian`,
  `Papers.arxiv_2307_12196.abs_explicitBound_neg_jacobian`,
  `Papers.arxiv_2307_12196.abs_explicitBound_neg_const_jacobian`,
  `Papers.arxiv_2307_12196.tendsto_explicitBound_neg_jacobian`,
  `Papers.arxiv_2307_12196.tendsto_explicitBound_neg_jacobian_atTop_time`,
  `Papers.arxiv_2307_12196.abs_explicitBound_zero_jacobian`.
* **Order scaling and closed-loop convergence**: `explicitLeadingOrderError`,
  `Papers.arxiv_2307_12196.explicitLinearizedRecurrence_eq`,
  `Papers.arxiv_2307_12196.explicitStepRatio_eq`,
  `Papers.arxiv_2307_12196.explicitLeadingOrder_scaling`,
  `Papers.arxiv_2307_12196.explicitMaxGlobalError`,
  `Papers.arxiv_2307_12196.abs_explicitGlobalError_le_closedLoop`,
  `Papers.arxiv_2307_12196.abs_explicitGlobalError_le_of_c2`,
  `Papers.arxiv_2307_12196.tendsto_max_explicitGlobalError_zero`.
* **Fourth-step expansion and reconstruction**: `explicitGlobalError_four_eq`,
  `Papers.arxiv_2307_12196.explicitGlobalError_four_xIndep_eq`,
  `Papers.arxiv_2307_12196.explicitGlobalError_four_of_xIndep`,
  `Papers.arxiv_2307_12196.explicitLocalError_reconstruct_one`,
  `Papers.arxiv_2307_12196.explicitLocalError_reconstruct_two`,
  `Papers.arxiv_2307_12196.explicitLocalError_reconstruct_three`,
  `Papers.arxiv_2307_12196.explicitLocalError_reconstruct_four`,
  `Papers.arxiv_2307_12196.explicitLocalError_reconstruct_succ`.
* **Consistency and roundoff**: `Papers.arxiv_2307_12196.tendsto_explicitLocalError_zero`,
  `Papers.arxiv_2307_12196.abs_explicitRoundoffBound`.
* **Counterexample witnesses**: `Papers.arxiv_2307_12196.explicit_errata_outer_node_counterexample`,
  `Papers.arxiv_2307_12196.explicit_errata_delta0_coeff_counterexample`,
  `Papers.arxiv_2307_12196.explicit_errata_neg_jacobian_counterexample`,
  `Papers.arxiv_2307_12196.explicit_errata_delta4_formula_counterexample`,
  `Papers.arxiv_2307_12196.explicit_errata_appendix_trapezium_split_counterexample`.

## Source correspondence

`arXiv:2307.12196v1` (`Volterra_IDE_general_error_prop.tex`):
* Section 3.1 (eq. (4)): `Papers.arxiv_2307_12196.explicitGlobalError_one`,
  `Papers.arxiv_2307_12196.explicitAlpha`, `Papers.arxiv_2307_12196.explicitModifiedErrorGen`,
  `explicitModifiedError`, `explicitGlobalError_succ`,
  `Papers.arxiv_2307_12196.explicitGlobalError_succ_of_zero`,
  `Papers.arxiv_2307_12196.explicitGlobalError_succ_xIndep`.
* Section 3.2 (eqs. (5)–(6)):
  `Papers.arxiv_2307_12196.abs_explicitRecurrence_le_geom_sum`,
  `Papers.arxiv_2307_12196.abs_explicitBound_pos_jacobian`,
  `Papers.arxiv_2307_12196.tendsto_explicitBound_pos_jacobian`,
  `Papers.arxiv_2307_12196.abs_explicitBound_neg_jacobian`,
  `Papers.arxiv_2307_12196.tendsto_explicitBound_neg_jacobian_atTop_time`,
  `Papers.arxiv_2307_12196.abs_explicitBound_zero_jacobian`.
* Section 3.3 (order and convergence): `Papers.arxiv_2307_12196.explicitStepRatio_eq`,
  `Papers.arxiv_2307_12196.explicitLeadingOrder_scaling`,
  `Papers.arxiv_2307_12196.abs_explicitGlobalError_le_closedLoop`,
  `Papers.arxiv_2307_12196.abs_explicitGlobalError_le_of_c2`,
  `Papers.arxiv_2307_12196.tendsto_max_explicitGlobalError_zero`.
* Section 5 (eq. (9)): `Papers.arxiv_2307_12196.explicitGlobalError_four_eq`,
  `Papers.arxiv_2307_12196.explicitGlobalError_four_xIndep_eq`,
  `Papers.arxiv_2307_12196.explicitLocalError_reconstruct_succ`.
* Section 8.1 and Section 8.2 (Appendix): `Papers.arxiv_2307_12196.tendsto_explicitLocalError_zero`,
  `Papers.arxiv_2307_12196.abs_explicitRoundoffBound`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2307_12196

/-! ### 1. Explicit Error Propagation -/

section ErrorPropagation

private lemma exists_mem_uIcc_hasDerivAt_explicit {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ u ∈ Set.uIcc a b, HasDerivAt g (g' u) u) :
    ∃ c ∈ Set.uIcc a b, g b - g a = (b - a) * g' c := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · have hmM : min a b < max a b := min_lt_max.mpr hab
    have huIcc : Set.uIcc a b = Set.Icc (min a b) (max a b) := rfl
    have hcont : ContinuousOn g (Set.Icc (min a b) (max a b)) := fun u hu ↦
      (hg u (huIcc.symm ▸ hu)).continuousAt.continuousWithinAt
    have hderiv : ∀ u ∈ Set.Ioo (min a b) (max a b), HasDerivAt g (g' u) u := fun u hu ↦
      hg u (huIcc.symm ▸ Set.Ioo_subset_Icc_self hu)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hmM hcont hderiv
    refine ⟨c, huIcc.symm ▸ Set.Ioo_subset_Icc_self hc_mem, ?_⟩
    rcases hab.lt_or_gt with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hc_eq
      rw [hc_eq, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hc_eq
      have hne := sub_ne_zero.mpr hgt.ne'; rw [hc_eq]; field_simp; ring

/-- First-step global error propagation: if `u ↦ f x₀ u` has derivative `f_y x₀ u` on
`Set.uIcc (y x₀) (w 0)`, then `Δ₁ = ε₁ + Δ₀ * (1 + h * f_y x₀ ξ₀)` for some `ξ₀` therein. -/
theorem explicitGlobalError_one {f f_y : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} (hw : IsExplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y x₀) (w 0), HasDerivAt (f x₀) (f_y x₀ u) u) :
    ∃ ξ₀ ∈ Set.uIcc (y x₀) (w 0), volterraGlobalError w y x₀ h 1 =
      explicitLocalError f K y x₀ h 0 + volterraGlobalError w y x₀ h 0 * (1 + h * f_y x₀ ξ₀) := by
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := exists_mem_uIcc_hasDerivAt_explicit hf
  have hdiff := volterraGlobalError_succ_sub_explicitLocalError hw y 0
  rw [explicitVolterraStep_zero, explicitVolterraStep_zero, volterraExactSeq_apply,
    volterraNode_zero] at hdiff
  exact ⟨ξ₀, hξ₀_mem, by
    linear_combination hdiff + h * hξ₀_eq - (1 + h * f_y x₀ ξ₀) * volterraGlobalError_zero w y x₀ h⟩

/-- When `Δ₀ = 0`, the first-step global error `Δ₁` equals `ε₁` without differentiability. -/
theorem explicitGlobalError_one_of_zero {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} (hw : IsExplicitVolterraSeq f K x₀ h w)
    (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0) :
    volterraGlobalError w y x₀ h 1 = explicitLocalError f K y x₀ h 0 := by
  have hw₀ : w 0 = y x₀ := sub_eq_zero.mp ((volterraGlobalError_zero w y x₀ h).symm.trans hΔ₀)
  have hdiff := volterraGlobalError_succ_sub_explicitLocalError hw y 0
  rw [explicitVolterraStep_zero, explicitVolterraStep_zero, volterraExactSeq_apply,
    volterraNode_zero, hw₀] at hdiff
  linear_combination hdiff

/-- Step-`i` amplification factor `1 + h * f_y x_i ξ + (h ^ 2 / 2) * K_y x_i η_i x_i`. -/
noncomputable def explicitAlpha (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (i : ℕ) (ξ η_i : ℝ) : ℝ :=
  1 + h * f_y (volterraNode x₀ h i) ξ +
    (h ^ 2 / 2) * K_y (volterraNode x₀ h i) η_i (volterraNode x₀ h i)

/-- Definitional unfolding of `explicitAlpha`. -/
theorem explicitAlpha_def (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (i : ℕ) (ξ η_i : ℝ) :
    explicitAlpha f_y K_y x₀ h i ξ η_i = 1 + h * f_y (volterraNode x₀ h i) ξ +
      (h ^ 2 / 2) * K_y (volterraNode x₀ h i) η_i (volterraNode x₀ h i) := rfl

/-- Factored representation `1 + h * (f_y x_i ξ + (h / 2) * K_y x_i η_i x_i)` of `explicitAlpha`. -/
theorem explicitAlpha_eq_one_add_mul (f_y : ℝ → ℝ → ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (i : ℕ) (ξ η_i : ℝ) :
    explicitAlpha f_y K_y x₀ h i ξ η_i = 1 + h * (f_y (volterraNode x₀ h i) ξ +
      (h / 2) * K_y (volterraNode x₀ h i) η_i (volterraNode x₀ h i)) := by
  rw [explicitAlpha_def]; ring

/-- Modified error term `ε_loc + (h ^ 2 / 2) * Δ 0 * K_y x_i (η 0) x₀ + h ^ 2 * ∑_{j=1}^{i-1} ...`
for general initial global error `Δ 0`. -/
noncomputable def explicitModifiedErrorGen (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) : ℝ :=
  ε_loc + (h ^ 2 / 2) * Δ 0 * K_y (volterraNode x₀ h i) (η 0) x₀ +
    h ^ 2 * ∑ j ∈ Finset.Ico 1 i, Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j)

/-- Definitional unfolding of `explicitModifiedErrorGen`. -/
theorem explicitModifiedErrorGen_def (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) :
    explicitModifiedErrorGen ε_loc K_y x₀ h Δ η i =
      ε_loc + (h ^ 2 / 2) * Δ 0 * K_y (volterraNode x₀ h i) (η 0) x₀ +
        h ^ 2 * ∑ j ∈ Finset.Ico 1 i,
          Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j) := rfl

@[simp, grind =]
theorem explicitModifiedErrorGen_one (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) :
    explicitModifiedErrorGen ε_loc K_y x₀ h Δ η 1 =
      ε_loc + (h ^ 2 / 2) * Δ 0 * K_y (volterraNode x₀ h 1) (η 0) x₀ := by
  simp [explicitModifiedErrorGen]

/-- Modified error term `ε_loc + h ^ 2 * ∑_{j=1}^{i-1} Δ j * K_y x_i (η j) x_j` when `Δ 0 = 0`. -/
noncomputable def explicitModifiedError (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) : ℝ :=
  ε_loc + h ^ 2 * ∑ j ∈ Finset.Ico 1 i, Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j)

/-- Definitional unfolding of `explicitModifiedError`. -/
theorem explicitModifiedError_def (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) (i : ℕ) :
    explicitModifiedError ε_loc K_y x₀ h Δ η i = ε_loc + h ^ 2 * ∑ j ∈ Finset.Ico 1 i,
      Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j) := rfl

@[simp, grind =]
theorem explicitModifiedError_zero (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) :
    explicitModifiedError ε_loc K_y x₀ h Δ η 0 = ε_loc := by simp [explicitModifiedError]

@[simp, grind =]
theorem explicitModifiedError_one (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) :
    explicitModifiedError ε_loc K_y x₀ h Δ η 1 = ε_loc := by simp [explicitModifiedError]

/-- Evaluation of `explicitModifiedError` at `i = 2` (single interior history node `j = 1`). -/
theorem explicitModifiedError_two (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) :
    explicitModifiedError ε_loc K_y x₀ h Δ η 2 =
      ε_loc + h ^ 2 * (Δ 1 * K_y (volterraNode x₀ h 2) (η 1) (volterraNode x₀ h 1)) := by
  rw [explicitModifiedError_def, Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- When `Δ 0 = 0`, `explicitModifiedErrorGen` reduces to `explicitModifiedError`. -/
theorem explicitModifiedErrorGen_eq_of_zero (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) {Δ : ℕ → ℝ} (η : ℕ → ℝ) (i : ℕ) (hΔ₀ : Δ 0 = 0) :
    explicitModifiedErrorGen ε_loc K_y x₀ h Δ η i =
      explicitModifiedError ε_loc K_y x₀ h Δ η i := by
  rw [explicitModifiedErrorGen_def, explicitModifiedError_def, hΔ₀]; ring

/-- Two-sum identity rewriting `(∑_{j=0}^{i-1} a j) + ∑_{j=1}^{i-1} a j` as
`(∑_{j=0}^{i-1} 2 * a j) - a 0` after scaling by `h ^ 2 / 2` for `1 ≤ i`. -/
theorem explicitTwoSum_eq (h : ℝ) (a : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    (h ^ 2 / 2) * ((∑ j ∈ Finset.range i, a j) + ∑ j ∈ Finset.Ico 1 i, a j) =
      (h ^ 2 / 2) * ((∑ j ∈ Finset.range i, 2 * a j) - a 0) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hi,
    Finset.sum_eq_sum_Ico_succ_bot hi, ← Finset.mul_sum]; ring

/-- Two-sum representation of `explicitModifiedErrorGen` for `1 ≤ i`. -/
theorem explicitModifiedErrorGen_eq_two_sum (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    explicitModifiedErrorGen ε_loc K_y x₀ h Δ η i = ε_loc + (h ^ 2 / 2) *
      ((∑ j ∈ Finset.range i, Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j)) +
        ∑ j ∈ Finset.Ico 1 i, Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j)) := by
  rw [explicitModifiedErrorGen_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hi,
    volterraNode_zero]; ring

/-- Doubled-sum minus `Δ 0 * K_y x_i (η 0) x₀` representation of `explicitModifiedErrorGen`. -/
theorem explicitModifiedErrorGen_eq_double_sum_sub (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (Δ η : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    explicitModifiedErrorGen ε_loc K_y x₀ h Δ η i = ε_loc + (h ^ 2 / 2) *
      ((∑ j ∈ Finset.range i, 2 * (Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j))) -
        Δ 0 * K_y (volterraNode x₀ h i) (η 0) x₀) := by
  rw [explicitModifiedErrorGen_eq_two_sum ε_loc K_y x₀ h Δ η hi, explicitTwoSum_eq h _ hi,
    volterraNode_zero]

/-- Factoring `h ^ 2` out of `explicitModifiedError` when `h ≠ 0`. -/
theorem explicitModifiedError_eq_mul_sq (ε_loc : ℝ) (K_y : ℝ → ℝ → ℝ → ℝ)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (Δ η : ℕ → ℝ) (i : ℕ) :
    explicitModifiedError ε_loc K_y x₀ h Δ η i =
      (ε_loc / h ^ 2 + ∑ j ∈ Finset.Ico 1 i,
        Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j)) * h ^ 2 := by
  rw [explicitModifiedError_def, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hh), mul_comm (h ^ 2)]

/-- Mean-value global error propagation for the explicit Volterra IDE method at step `i ≥ 1`. -/
theorem explicitGlobalError_succ {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hw : IsExplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h i)) (w i),
      HasDerivAt (f (volterraNode x₀ h i)) (f_y (volterraNode x₀ h i) u) u)
    (hK : ∀ j ≤ i, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivAt (fun u ↦ K (volterraNode x₀ h i) u (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h i) u (volterraNode x₀ h j)) u) :
    ∃ ξ_i ∈ Set.uIcc (y (volterraNode x₀ h i)) (w i),
      ∃ η : ℕ → ℝ, (∀ j ≤ i, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
        volterraGlobalError w y x₀ h (i + 1) =
          explicitModifiedErrorGen (explicitLocalError f K y x₀ h i) K_y x₀ h
            (volterraGlobalError w y x₀ h) η i +
          explicitAlpha f_y K_y x₀ h i ξ_i (η i) * volterraGlobalError w y x₀ h i := by
  classical
  obtain ⟨ξ_i, hξ_mem, hξ_eq⟩ := exists_mem_uIcc_hasDerivAt_explicit hf
  have hK_mvt : ∀ j ≤ i, ∃ c ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      K (volterraNode x₀ h i) (w j) (volterraNode x₀ h j) -
        K (volterraNode x₀ h i) (y (volterraNode x₀ h j)) (volterraNode x₀ h j) =
      volterraGlobalError w y x₀ h j * K_y (volterraNode x₀ h i) c (volterraNode x₀ h j) := by
    intro j hj; obtain ⟨c, hc_m, hc_e⟩ := exists_mem_uIcc_hasDerivAt_explicit (hK j hj)
    exact ⟨c, hc_m, by rw [hc_e, volterraGlobalError_def]⟩
  let η : ℕ → ℝ := fun j ↦ if hj : j ≤ i then (hK_mvt j hj).choose else 0
  have hη_mem : ∀ j ≤ i, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j) := fun j hj ↦ by
    dsimp only [η]; simp only [hj, ↓reduceDIte]; exact (hK_mvt j hj).choose_spec.1
  have hη_eq : ∀ j ≤ i, K (volterraNode x₀ h i) (w j) (volterraNode x₀ h j) -
      K (volterraNode x₀ h i) (y (volterraNode x₀ h j)) (volterraNode x₀ h j) =
      volterraGlobalError w y x₀ h j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j) :=
    fun j hj ↦ by dsimp only [η]; simp only [hj, ↓reduceDIte]; exact (hK_mvt j hj).choose_spec.2
  refine ⟨ξ_i, hξ_mem, η, hη_mem, ?_⟩
  rcases i with _ | m; · omega
  have hdiff := volterraGlobalError_succ_sub_explicitLocalError hw y (m + 1)
  rw [explicitVolterraStep_sub, volterraTrapeziumSum_sub_succ] at hdiff
  simp only [volterraExactSeq_apply, volterraNode_zero] at hdiff
  have h0 := hη_eq 0 (Nat.zero_le (m + 1)); rw [volterraNode_zero] at h0
  have hsum : ∑ j ∈ Finset.Ico 1 (m + 1), 2 * (K (volterraNode x₀ h (m + 1)) (w j)
      (volterraNode x₀ h j) - K (volterraNode x₀ h (m + 1)) (y (volterraNode x₀ h j))
        (volterraNode x₀ h j)) = 2 * ∑ j ∈ Finset.Ico 1 (m + 1), volterraGlobalError w y x₀ h j *
          K_y (volterraNode x₀ h (m + 1)) (η j) (volterraNode x₀ h j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hη_eq j (Finset.mem_Ico.mp hj).2.le]
  rw [h0, hη_eq (m + 1) le_rfl, hsum, hξ_eq, ← volterraGlobalError_def] at hdiff
  rw [explicitModifiedErrorGen_def, explicitAlpha_def]; linear_combination hdiff

/-- Mean-value global error propagation at step `i ≥ 1` under `Δ₀ = 0`. -/
theorem explicitGlobalError_succ_of_zero {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hw : IsExplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h i)) (w i),
      HasDerivAt (f (volterraNode x₀ h i)) (f_y (volterraNode x₀ h i) u) u)
    (hK : ∀ j ≤ i, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivAt (fun u ↦ K (volterraNode x₀ h i) u (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h i) u (volterraNode x₀ h j)) u) :
    ∃ ξ_i ∈ Set.uIcc (y (volterraNode x₀ h i)) (w i),
      ∃ η : ℕ → ℝ, (∀ j ≤ i, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
        volterraGlobalError w y x₀ h (i + 1) =
          explicitModifiedError (explicitLocalError f K y x₀ h i) K_y x₀ h
            (volterraGlobalError w y x₀ h) η i +
          explicitAlpha f_y K_y x₀ h i ξ_i (η i) * volterraGlobalError w y x₀ h i := by
  obtain ⟨ξ_i, hξ_mem, η, hη_mem, heq⟩ := explicitGlobalError_succ hi hw hf hK
  exact ⟨ξ_i, hξ_mem, η, hη_mem, by
    rwa [explicitModifiedErrorGen_eq_of_zero _ _ _ _ _ _ hΔ₀] at heq⟩

/-- Second-step (`x₂`, `i = 1`) mean-value global error propagation. -/
theorem explicitGlobalError_two {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} (hw : IsExplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      HasDerivAt (f (volterraNode x₀ h 1)) (f_y (volterraNode x₀ h 1) u) u)
    (hK : ∀ j ≤ 1, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivAt (fun u ↦ K (volterraNode x₀ h 1) u (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h 1) u (volterraNode x₀ h j)) u) :
    ∃ ξ₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1), ∃ η₀ ∈ Set.uIcc (y x₀) (w 0),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        volterraGlobalError w y x₀ h 2 = explicitLocalError f K y x₀ h 1 +
          volterraGlobalError w y x₀ h 1 * explicitAlpha f_y K_y x₀ h 1 ξ₁ η₁ +
          (h ^ 2 / 2) * volterraGlobalError w y x₀ h 0 * K_y (volterraNode x₀ h 1) η₀ x₀ := by
  obtain ⟨ξ₁, hξ₁, η, hη, heq⟩ := explicitGlobalError_succ (le_refl 1) hw hf hK
  exact ⟨ξ₁, hξ₁, η 0, by simpa only [volterraNode_zero] using hη 0 (Nat.zero_le 1),
    η 1, hη 1 le_rfl, by rw [heq, explicitModifiedErrorGen_one]; ring⟩

/-- Third-step (`x₃`, `i = 2`) mean-value global error propagation. -/
theorem explicitGlobalError_three {f f_y : ℝ → ℝ → ℝ} {K K_y : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} (hw : IsExplicitVolterraSeq f K x₀ h w)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
      HasDerivAt (f (volterraNode x₀ h 2)) (f_y (volterraNode x₀ h 2) u) u)
    (hK : ∀ j ≤ 2, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivAt (fun u ↦ K (volterraNode x₀ h 2) u (volterraNode x₀ h j))
        (K_y (volterraNode x₀ h 2) u (volterraNode x₀ h j)) u) :
    ∃ ξ₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2), ∃ η₀ ∈ Set.uIcc (y x₀) (w 0),
      ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
        ∃ η₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
          volterraGlobalError w y x₀ h 3 = explicitLocalError f K y x₀ h 2 +
            volterraGlobalError w y x₀ h 2 * explicitAlpha f_y K_y x₀ h 2 ξ₂ η₂ +
            h ^ 2 * volterraGlobalError w y x₀ h 1 *
              K_y (volterraNode x₀ h 2) η₁ (volterraNode x₀ h 1) +
            (h ^ 2 / 2) * volterraGlobalError w y x₀ h 0 * K_y (volterraNode x₀ h 2) η₀ x₀ := by
  obtain ⟨ξ₂, hξ₂, η, hη, heq⟩ := explicitGlobalError_succ (by decide : 1 ≤ 2) hw hf hK
  exact ⟨ξ₂, hξ₂, η 0, by simpa only [volterraNode_zero] using hη 0 (Nat.zero_le 2),
    η 1, hη 1 (by decide), η 2, hη 2 le_rfl,
    by rw [heq, explicitModifiedErrorGen_def, Nat.Ico_succ_singleton, Finset.sum_singleton]; ring⟩

/-- Specialization of `explicitGlobalError_succ_of_zero` to an `x`-independent kernel
`K = fun _ u t ↦ κ u t`, where `K_y x_i (η j) x_j` and `K_y x_j (η j) x_j` both equal
`κ_y (η j) x_j`. -/
theorem explicitGlobalError_succ_xIndep {f f_y : ℝ → ℝ → ℝ} {κ κ_y : ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hw : IsExplicitVolterraSeq f (fun _ u t ↦ κ u t) x₀ h w)
    (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ u ∈ Set.uIcc (y (volterraNode x₀ h i)) (w i),
      HasDerivAt (f (volterraNode x₀ h i)) (f_y (volterraNode x₀ h i) u) u)
    (hκ : ∀ j ≤ i, ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivAt (fun u ↦ κ u (volterraNode x₀ h j)) (κ_y u (volterraNode x₀ h j)) u) :
    ∃ ξ_i ∈ Set.uIcc (y (volterraNode x₀ h i)) (w i),
      ∃ η : ℕ → ℝ, (∀ j ≤ i, η j ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j)) ∧
        volterraGlobalError w y x₀ h (i + 1) =
          explicitLocalError f (fun _ u t ↦ κ u t) y x₀ h i +
            h ^ 2 * (∑ j ∈ Finset.Ico 1 i,
              volterraGlobalError w y x₀ h j * κ_y (η j) (volterraNode x₀ h j)) +
            (1 + h * f_y (volterraNode x₀ h i) ξ_i +
              (h ^ 2 / 2) * κ_y (η i) (volterraNode x₀ h i)) *
              volterraGlobalError w y x₀ h i := by
  obtain ⟨ξ_i, hξ_mem, η, hη_mem, heq⟩ :=
    explicitGlobalError_succ_of_zero (K_y := fun _ u t ↦ κ_y u t) hi hw hΔ₀ hf hκ
  exact ⟨ξ_i, hξ_mem, η, hη_mem, by rw [heq, explicitModifiedError_def, explicitAlpha_def]⟩

end ErrorPropagation

/-! ### 2. Explicit Upper Bounds and Asymptotic Regimes -/

section UpperBounds

private lemma explicit_one_add_mul_pow_le_exp {x₀ h L : ℝ} (hnn : 0 ≤ 1 + h * L) (i : ℕ) :
    (1 + h * L) ^ (i + 1) ≤ Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) := by
  refine (pow_le_pow_left₀ (b := Real.exp (h * L)) hnn
    (by linarith [Real.add_one_le_exp (h * L)]) (i + 1)).trans_eq ?_
  rw [← Real.exp_nat_mul (h * L) (i + 1), volterraNode_sub_x₀]; ring_nf

private lemma tendsto_explicit_one_add_div_pow_exp (c : ℝ) :
    Tendsto (fun i : ℕ ↦ (1 + c / ((i : ℝ) + 1)) ^ (i + 1)) atTop (𝓝 (Real.exp c)) :=
  ((Real.tendsto_one_add_div_pow_exp c).comp (tendsto_add_atTop_nat 1)).congr fun i ↦ by
    simp [Nat.cast_add]

/-- Geometric-sum upper bound for `Δ 1 = ε_tilde 0`, `Δ (k + 1) = ε_tilde k + α k * Δ k` with
`|ε_tilde k| ≤ ε_max` and `|α k| ≤ α_bar`. -/
theorem abs_explicitRecurrence_le_geom_sum {Δ ε_tilde α : ℕ → ℝ} {ε_max α_bar : ℝ} {i : ℕ}
    (hΔ₁ : Δ 1 = ε_tilde 0)
    (hrec : ∀ k, 1 ≤ k → k < i + 1 → Δ (k + 1) = ε_tilde k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tilde k| ≤ ε_max) (hα_nn : 0 ≤ α_bar)
    (hα : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ α_bar) :
    |Δ (i + 1)| ≤ ε_max * ∑ m ∈ Finset.range (i + 1), α_bar ^ m := by
  suffices hmain : ∀ n ≤ i, |Δ (n + 1)| ≤ ε_max * ∑ m ∈ Finset.range (n + 1), α_bar ^ m from
    hmain i le_rfl
  intro n; induction n with
  | zero => intro hn; rw [Finset.sum_range_one, pow_zero, mul_one, hΔ₁]; exact hε 0 hn
  | succ k ih =>
    intro hk1
    have h1 : |Δ (k + 2)| ≤ |ε_tilde (k + 1)| + |α (k + 1)| * |Δ (k + 1)| := by
      rw [hrec (k + 1) (Nat.succ_pos k) (Nat.lt_succ_of_le hk1), ← abs_mul]; exact abs_add_le _ _
    have h2 := add_le_add (hε (k + 1) hk1) (mul_le_mul (hα (k + 1) (Nat.succ_pos k) hk1)
      (ih (Nat.le_of_succ_le hk1)) (abs_nonneg _) hα_nn)
    refine h1.trans (h2.trans_eq ?_)
    rw [Finset.sum_range_succ' _ (k + 1)]; simp only [pow_succ', pow_zero, ← Finset.mul_sum]; ring

/-- Finite-step and exponential bounds on `|Δ (i + 1)|` when `0 ≤ g k ≤ L` (`0 < L`, `0 < h`). -/
theorem abs_explicitBound_pos_jacobian {Δ ε_tilde α g : ℕ → ℝ} {h L C_tilde : ℝ} (x₀ : ℝ) {i : ℕ}
    (hh : 0 < h) (hL : 0 < L) (hΔ₁ : Δ 1 = ε_tilde 0)
    (hrec : ∀ k, 1 ≤ k → k < i + 1 → Δ (k + 1) = ε_tilde k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tilde k| ≤ C_tilde * h ^ 2)
    (hα_eq : ∀ k, 1 ≤ k → k ≤ i → α k = 1 + h * g k)
    (hg : ∀ k, 1 ≤ k → k ≤ i → 0 ≤ g k ∧ g k ≤ L) :
    |Δ (i + 1)| ≤ (C_tilde * h / L) *
        ((1 + (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1) ∧
      |Δ (i + 1)| ≤ (C_tilde * h / L) * (Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) - 1) := by
  have hhL_pos : 0 < h * L := mul_pos hh hL
  have hC_nn :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hε 0 (Nat.zero_le i))) (sq_pos_of_pos hh)
  have hα_bound : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ 1 + h * L := fun k hk1 hki ↦ by
    obtain ⟨hgk0, hgkL⟩ := hg k hk1 hki
    rw [hα_eq k hk1 hki, abs_of_nonneg (by nlinarith)]; nlinarith
  have hgeom := abs_explicitRecurrence_le_geom_sum hΔ₁ hrec hε (by linarith) hα_bound
  have hsum : ∑ m ∈ Finset.range (i + 1), (1 + h * L) ^ m =
      ((1 + h * L) ^ (i + 1) - 1) / (h * L) := by
    rw [geom_sum_eq (by linarith : 1 + h * L ≠ 1)]; ring
  have hnode : (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1) = h * L := by
    have hi1_ne : (i : ℝ) + 1 ≠ 0 := by positivity
    rw [volterraNode_sub_x₀, Nat.cast_add, Nat.cast_one]; field_simp
  have hpow : |Δ (i + 1)| ≤ (C_tilde * h / L) *
      ((1 + (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1) := by
    refine hgeom.trans_eq ?_
    rw [hsum, hnode]; have hh_ne := hh.ne'; have hL_ne := hL.ne'; field_simp
  refine ⟨hpow, hpow.trans ?_⟩; rw [hnode]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (explicit_one_add_mul_pow_le_exp (by linarith) i) 1)
    (div_nonneg (mul_nonneg hC_nn hh.le) hL.le)

/-- Large-`i` limit of the finite-step positive-Jacobian bound towards
`(C_tilde * h / L) * (exp (t * L) - 1)`. -/
theorem tendsto_explicitBound_pos_jacobian (C_tilde h L t : ℝ) :
    Tendsto (fun i : ℕ ↦ (C_tilde * h / L) * ((1 + t * L / ((i : ℝ) + 1)) ^ (i + 1) - 1)) atTop
      (𝓝 ((C_tilde * h / L) * (Real.exp (t * L) - 1))) :=
  ((tendsto_explicit_one_add_div_pow_exp (t * L)).sub_const 1).const_mul (C_tilde * h / L)

/-- Repaired finite-step and uniform `O(h)` upper bounds on `|Δ (i + 1)|` when
`L_min ≤ g k ≤ L_max < 0` and `0 ≤ 1 + h * L_min` (`0 < h`). -/
theorem abs_explicitBound_neg_jacobian {Δ ε_tilde α g : ℕ → ℝ} {h L_min L_max C_tilde : ℝ}
    (x₀ : ℝ) {i : ℕ} (hh : 0 < h) (hL_le : L_min ≤ L_max) (hL_max : L_max < 0)
    (hstab : 0 ≤ 1 + h * L_min) (hΔ₁ : Δ 1 = ε_tilde 0)
    (hrec : ∀ k, 1 ≤ k → k < i + 1 → Δ (k + 1) = ε_tilde k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tilde k| ≤ C_tilde * h ^ 2)
    (hα_eq : ∀ k, 1 ≤ k → k ≤ i → α k = 1 + h * g k)
    (hg : ∀ k, 1 ≤ k → k ≤ i → L_min ≤ g k ∧ g k ≤ L_max) :
    |Δ (i + 1)| ≤ (C_tilde * h / |L_max|) *
        (1 - (1 + (volterraNode x₀ h (i + 1) - x₀) * L_max / ((i : ℝ) + 1)) ^ (i + 1)) ∧
      |Δ (i + 1)| ≤ |-(C_tilde / L_max)| * h := by
  have hC_nn :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hε 0 (Nat.zero_le i))) (sq_pos_of_pos hh)
  have hα_bar_nn : 0 ≤ 1 + h * L_max := by nlinarith
  have hα_bar_lt : 1 + h * L_max < 1 := by nlinarith
  have hα_bound : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ 1 + h * L_max := fun k hk1 hki ↦ by
    obtain ⟨hmin, hmax⟩ := hg k hk1 hki
    rw [hα_eq k hk1 hki, abs_of_nonneg (by nlinarith)]; nlinarith
  have hgeom := abs_explicitRecurrence_le_geom_sum hΔ₁ hrec hε hα_bar_nn hα_bound
  have hsum : ∑ m ∈ Finset.range (i + 1), (1 + h * L_max) ^ m =
      (1 - (1 + h * L_max) ^ (i + 1)) / (h * |L_max|) := by
    rw [geom_sum_eq hα_bar_lt.ne, abs_of_neg hL_max, ← neg_div_neg_eq]; congr 1 <;> ring
  have hnode : (volterraNode x₀ h (i + 1) - x₀) * L_max / ((i : ℝ) + 1) = h * L_max := by
    have hi1_ne : (i : ℝ) + 1 ≠ 0 := by positivity
    rw [volterraNode_sub_x₀, Nat.cast_add, Nat.cast_one]; field_simp
  have hpow : |Δ (i + 1)| ≤ (C_tilde * h / |L_max|) *
      (1 - (1 + (volterraNode x₀ h (i + 1) - x₀) * L_max / ((i : ℝ) + 1)) ^ (i + 1)) := by
    refine hgeom.trans_eq ?_
    rw [hsum, hnode]; have hh_ne := hh.ne'; have hLabs_ne := abs_ne_zero.mpr hL_max.ne; field_simp
  refine ⟨hpow, hpow.trans ?_⟩; rw [hnode]
  have h1 : 1 - (1 + h * L_max) ^ (i + 1) ≤ 1 := sub_le_self 1 (pow_nonneg hα_bar_nn (i + 1))
  have h2 : (C_tilde * h / |L_max|) * (1 - (1 + h * L_max) ^ (i + 1)) ≤ C_tilde * h / |L_max| := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hC_nn hh.le) (abs_nonneg L_max))
  exact h2.trans_eq (by rw [abs_neg, abs_div, abs_of_nonneg hC_nn]; ring)

/-- Specialization of `abs_explicitBound_neg_jacobian` to constant `g k = L < 0`. -/
theorem abs_explicitBound_neg_const_jacobian {Δ ε_tilde α : ℕ → ℝ} {h L C_tilde : ℝ}
    (x₀ : ℝ) {i : ℕ} (hh : 0 < h) (hL : L < 0) (hstab : 0 ≤ 1 + h * L)
    (hΔ₁ : Δ 1 = ε_tilde 0)
    (hrec : ∀ k, 1 ≤ k → k < i + 1 → Δ (k + 1) = ε_tilde k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tilde k| ≤ C_tilde * h ^ 2)
    (hα_eq : ∀ k, 1 ≤ k → k ≤ i → α k = 1 + h * L) :
    |Δ (i + 1)| ≤ (C_tilde * h / |L|) *
        (1 - (1 + (volterraNode x₀ h (i + 1) - x₀) * L / ((i : ℝ) + 1)) ^ (i + 1)) ∧
      |Δ (i + 1)| ≤ |-(C_tilde / L)| * h :=
  abs_explicitBound_neg_jacobian (g := fun _ ↦ L) x₀ hh le_rfl hL hstab hΔ₁ hrec hε hα_eq
    fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩

/-- Large-`i` limit of the finite-step negative-Jacobian error bound. -/
theorem tendsto_explicitBound_neg_jacobian {C_tilde h L_max t : ℝ}
    (hC : 0 ≤ C_tilde) (hh : 0 ≤ h) (ht : 0 ≤ t) (hL : L_max < 0) :
    Tendsto (fun i : ℕ ↦ (C_tilde * h / |L_max|) *
      (1 - (1 + t * L_max / ((i : ℝ) + 1)) ^ (i + 1))) atTop
      (𝓝 |(C_tilde * h / L_max) * (Real.exp (t * L_max) - 1)|) := by
  have hexp_le_one := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht hL.le)
  have hlim_eq : (C_tilde * h / |L_max|) * (1 - Real.exp (t * L_max)) =
      |(C_tilde * h / L_max) * (Real.exp (t * L_max) - 1)| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hC, abs_of_nonneg hh,
      abs_of_nonpos (sub_nonpos.mpr hexp_le_one), neg_sub]
  rw [← hlim_eq]
  exact (tendsto_const_nhds.sub (tendsto_explicit_one_add_div_pow_exp (t * L_max))).const_mul _

/-- Long-time limit (`t → ∞`) of `|(C_tilde * h / L) * (exp (t * L) - 1)|` for `L < 0`, `0 ≤ h`. -/
theorem tendsto_explicitBound_neg_jacobian_atTop_time {C_tilde h L : ℝ}
    (hh : 0 ≤ h) (hL : L < 0) :
    Tendsto (fun t : ℝ ↦ |(C_tilde * h / L) * (Real.exp (t * L) - 1)|) atTop
      (𝓝 (|-(C_tilde / L)| * h)) := by
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hL)
  have hlim : |(C_tilde * h / L) * (0 - 1)| = |-(C_tilde / L)| * h := by
    rw [zero_sub, mul_neg_one, ← neg_div, abs_div, abs_neg, abs_mul, abs_of_nonneg hh,
      abs_neg, abs_div]; ring
  rw [← hlim]; exact ((hexp.sub_const 1).const_mul (C_tilde * h / L)).abs

/-- Upper bound `|Δ (i + 1)| ≤ C_tilde * (x_{i+1} - x₀) * h` when `α k = 1`. -/
theorem abs_explicitBound_zero_jacobian {Δ ε_tilde α : ℕ → ℝ} {h C_tilde : ℝ} (x₀ : ℝ) {i : ℕ}
    (hΔ₁ : Δ 1 = ε_tilde 0)
    (hrec : ∀ k, 1 ≤ k → k < i + 1 → Δ (k + 1) = ε_tilde k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tilde k| ≤ C_tilde * h ^ 2)
    (hα_eq : ∀ k, 1 ≤ k → k ≤ i → α k = 1) :
    |Δ (i + 1)| ≤ C_tilde * (volterraNode x₀ h (i + 1) - x₀) * h := by
  have hα_bound : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ 1 := fun k hk1 hki ↦ by
    rw [hα_eq k hk1 hki, abs_one]
  refine (abs_explicitRecurrence_le_geom_sum hΔ₁ hrec hε zero_le_one hα_bound).trans_eq ?_
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    volterraNode_sub_x₀, Nat.cast_add, Nat.cast_one]; ring

end UpperBounds

/-! ### 3. Step-Ratio Scaling and Unconditional Closed-Loop First-Order Convergence -/

section OrderAndConvergence

/-- Leading-order global error functional `C_avg * (x_d - x₀) * h` at target point `x_d`. -/
noncomputable def explicitLeadingOrderError (C_avg x₀ x_d h : ℝ) : ℝ := C_avg * (x_d - x₀) * h

/-- Definitional unfolding of `explicitLeadingOrderError`. -/
theorem explicitLeadingOrderError_def (C_avg x₀ x_d h : ℝ) :
    explicitLeadingOrderError C_avg x₀ x_d h = C_avg * (x_d - x₀) * h := rfl

/-- Exact solution of the small-`h` linearized model recurrence `Δ_lin 0 = 0`,
`Δ_lin (k + 1) = C₁ k * h ^ 2 + Δ_lin k` at `m ≠ 0` steps via `explicitLeadingOrderError`. -/
theorem explicitLinearizedRecurrence_eq {Δ_lin C₁ : ℕ → ℝ} {x₀ h : ℝ} {m : ℕ}
    (h0 : Δ_lin 0 = 0) (hstep : ∀ k, Δ_lin (k + 1) = C₁ k * h ^ 2 + Δ_lin k) (hm : m ≠ 0) :
    Δ_lin m = explicitLeadingOrderError ((∑ k ∈ Finset.range m, C₁ k) / (m : ℝ))
      x₀ (volterraNode x₀ h m) h := by
  have hsum : ∀ n, Δ_lin n = (∑ k ∈ Finset.range n, C₁ k) * h ^ 2 := fun n ↦ by
    induction n with
    | zero => simp [h0]
    | succ k ih => rw [hstep k, ih, Finset.sum_range_succ]; ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [hsum m, explicitLeadingOrderError_def, volterraNode_sub_x₀]; field_simp

/-- Step-ratio identity `h₂ = (m₁ / m₂) * h₁` for two uniform grids reaching `x_d`. -/
theorem explicitStepRatio_eq {x₀ x_d h₁ h₂ : ℝ} {m₁ m₂ : ℕ}
    (hm₁ : volterraNode x₀ h₁ m₁ = x_d) (hm₂ : volterraNode x₀ h₂ m₂ = x_d) (hm₂_ne : m₂ ≠ 0) :
    h₂ = ((m₁ : ℝ) / (m₂ : ℝ)) * h₁ := by
  have heq : (m₂ : ℝ) * h₂ = (m₁ : ℝ) * h₁ := by
    simpa only [volterraNode_sub_x₀] using congrArg (· - x₀) (hm₂.trans hm₁.symm)
  rw [← mul_div_cancel_left₀ h₂ (Nat.cast_ne_zero.mpr hm₂_ne), heq, div_mul_eq_mul_div]

/-- First-order scaling of `explicitLeadingOrderError` across two uniform grids reaching `x_d`. -/
theorem explicitLeadingOrder_scaling (C_avg : ℝ) {x₀ x_d h₁ h₂ : ℝ} {m₁ m₂ : ℕ}
    (hm₁ : volterraNode x₀ h₁ m₁ = x_d) (hm₂ : volterraNode x₀ h₂ m₂ = x_d) (hm₂_ne : m₂ ≠ 0) :
    explicitLeadingOrderError C_avg x₀ x_d h₂ =
      ((m₁ : ℝ) / (m₂ : ℝ)) * explicitLeadingOrderError C_avg x₀ x_d h₁ := by
  rw [explicitLeadingOrderError_def, explicitLeadingOrderError_def,
    explicitStepRatio_eq hm₁ hm₂ hm₂_ne]; ring

/-- Maximum absolute global discretization error `max_{0 ≤ i ≤ N} |Δ_i|` on an `N`-step grid. -/
noncomputable def explicitMaxGlobalError (w : ℕ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun i ↦ |volterraGlobalError w y x₀ h i|)

/-- Definitional unfolding of `explicitMaxGlobalError`. -/
theorem explicitMaxGlobalError_def (w : ℕ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) :
    explicitMaxGlobalError w y x₀ h N = (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ |volterraGlobalError w y x₀ h i|) := rfl

/-- Pointwise bound `|Δ_i| ≤ explicitMaxGlobalError w y x₀ h N` for every `i ≤ N`. -/
theorem abs_volterraGlobalError_le_explicitMaxGlobalError (w : ℕ → ℝ) (y : ℝ → ℝ)
    (x₀ h : ℝ) {i N : ℕ} (hi : i ≤ N) :
    |volterraGlobalError w y x₀ h i| ≤ explicitMaxGlobalError w y x₀ h N :=
  Finset.le_sup' (f := fun j ↦ |volterraGlobalError w y x₀ h j|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Nonnegativity of `explicitMaxGlobalError`. -/
theorem explicitMaxGlobalError_nonneg (w : ℕ → ℝ) (y : ℝ → ℝ) (x₀ h : ℝ) (N : ℕ) :
    0 ≤ explicitMaxGlobalError w y x₀ h N :=
  (abs_nonneg _).trans (abs_volterraGlobalError_le_explicitMaxGlobalError w y x₀ h (Nat.zero_le N))

/-- **Unconditional Closed-Loop First-Order Global Error Bound** for the explicit Volterra IDE
method on `[x₀, x_f]` with `N > 0` steps `h = (x_f - x₀) / N` and `Δ₀ = 0`. -/
theorem abs_explicitGlobalError_le_closedLoop
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    {x₀ x_f h L_f L_K C_loc : ℝ} {N : ℕ} {w : ℕ → ℝ}
    (hx : x₀ ≤ x_f) (hN : 0 < N) (hh_eq : h = (x_f - x₀) / (N : ℝ))
    (hw : IsExplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hloc : ∀ i < N, |explicitLocalError f K y x₀ h i| ≤ C_loc * h ^ 2)
    (hf_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ u v, |f x u - f x v| ≤ L_f * |u - v|)
    (hK_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x_f, ∀ u v,
      |K x u t - K x v t| ≤ L_K * |u - v|) :
    ∀ i ≤ N, |volterraGlobalError w y x₀ h i| ≤
      C_loc * (x_f - x₀) * Real.exp ((L_f + (x_f - x₀) * L_K) * (x_f - x₀)) * h := by
  have hLf : 0 ≤ L_f := by
    have h01 := hf_lip x₀ ⟨le_rfl, hx⟩ 0 1; norm_num at h01; exact (abs_nonneg _).trans h01
  have hLK : 0 ≤ L_K := by
    have h01 := hK_lip x₀ ⟨le_rfl, hx⟩ x₀ ⟨le_rfl, hx⟩ 0 1
    norm_num at h01; exact (abs_nonneg _).trans h01
  rcases hx.eq_or_lt with rfl | hx_lt
  · subst hh_eq
    have hw_const : ∀ i, volterraGlobalError w y x₀ ((x₀ - x₀) / (N : ℝ)) i = 0 := fun i ↦ by
      rw [sub_self, zero_div] at hΔ₀ hw ⊢
      induction i with
      | zero => exact hΔ₀
      | succ k ih =>
        simp only [volterraGlobalError_def, hw k, explicitVolterraStep_def, volterraNode_def,
          mul_zero, add_zero] at ih ⊢; linear_combination ih
    intro i _; rw [hw_const i]; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hh_pos : 0 < h := by rw [hh_eq]; exact div_pos (sub_pos.mpr hx_lt) hN_pos
    have hNh : (N : ℝ) * h = x_f - x₀ := by rw [hh_eq, mul_div_cancel₀ _ hN_pos.ne']
    have hnode_N : volterraNode x₀ h N = x_f := by rw [volterraNode_def, hNh]; ring
    have hmem_grid : ∀ j ≤ N, volterraNode x₀ h j ∈ Set.Icc x₀ x_f := fun j hj ↦
      volterraNode_mem_Icc hh_pos.le hj hnode_N.le
    have hC_nn :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hloc 0 hN)) (sq_pos_of_pos hh_pos)
    have hw₀ : w 0 = y x₀ := sub_eq_zero.mp ((volterraGlobalError_zero w y x₀ h).symm.trans hΔ₀)
    let B : ℕ → ℝ := fun k ↦ explicitMaxGlobalError w y x₀ h k
    have hB0 : B 0 = 0 := by simp [B, explicitMaxGlobalError_def, Finset.range_one, hΔ₀]
    have hB_nn : ∀ k, 0 ≤ B k := fun k ↦ explicitMaxGlobalError_nonneg w y x₀ h k
    let c : ℝ := h * (L_f + (x_f - x₀) * L_K)
    have hc_nn := mul_nonneg hh_pos.le (add_nonneg hLf (mul_nonneg (sub_nonneg.mpr hx_lt.le) hLK))
    have hstep_Δ : ∀ k < N,
        |volterraGlobalError w y x₀ h (k + 1)| ≤ (1 + c) * B k + C_loc * h ^ 2 := by
      intro k hk; set xk := volterraNode x₀ h k
      have hxk_mem : xk ∈ Set.Icc x₀ x_f := hmem_grid k hk.le
      have hdiff := volterraGlobalError_succ_sub_explicitLocalError hw y k
      rw [explicitVolterraStep_sub, volterraExactSeq_apply] at hdiff
      have heq_k : volterraGlobalError w y x₀ h (k + 1) = explicitLocalError f K y x₀ h k +
          (volterraGlobalError w y x₀ h k + h * (f xk (w k) - f xk (y xk))) +
          (h ^ 2 / 2) * (volterraTrapeziumSum K x₀ h xk w k -
            volterraTrapeziumSum K x₀ h xk (volterraExactSeq y x₀ h) k) := by
        have hΔk := volterraGlobalError_def w y x₀ h k; linarith
      have hf_part : |volterraGlobalError w y x₀ h k + h * (f xk (w k) - f xk (y xk))| ≤
          (1 + h * L_f) * B k := by
        have h1 : |f xk (w k) - f xk (y xk)| ≤ L_f * |volterraGlobalError w y x₀ h k| := by
          rw [volterraGlobalError_def]; exact hf_lip _ hxk_mem _ _
        have hΔk_le := abs_volterraGlobalError_le_explicitMaxGlobalError w y x₀ h (le_refl k)
        have ha : |volterraGlobalError w y x₀ h k + h * (f xk (w k) - f xk (y xk))| ≤
            |volterraGlobalError w y x₀ h k| + h * |f xk (w k) - f xk (y xk)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg hh_pos.le]
        exact ha.trans ((add_le_add hΔk_le (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left hΔk_le hLf)) hh_pos.le)).trans_eq (by ring))
      have hK_part : |(h ^ 2 / 2) * (volterraTrapeziumSum K x₀ h xk w k -
          volterraTrapeziumSum K x₀ h xk (volterraExactSeq y x₀ h) k)| ≤
          h * ((x_f - x₀) * L_K) * B k := by
        rcases k with _ | m
        · simp only [volterraTrapeziumSum_zero, sub_self, mul_zero, abs_zero]
          exact mul_nonneg (mul_nonneg hh_pos.le (mul_nonneg (sub_nonneg.mpr hx_lt.le) hLK))
            (hB_nn 0)
        · rw [volterraTrapeziumSum_sub_succ]
          simp only [volterraExactSeq_apply, volterraNode_zero, hw₀, sub_self, zero_add]
          have hsum_le : |∑ j ∈ Finset.Ico 1 (m + 1), 2 * (K xk (w j) (volterraNode x₀ h j) -
              K xk (y (volterraNode x₀ h j)) (volterraNode x₀ h j))| ≤
              (m : ℝ) * (2 * L_K * B (m + 1)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum (g := fun _ ↦ 2 * L_K * B (m + 1)) fun j hj ↦ ?_).trans_eq
                (by simp [Finset.sum_const, Nat.card_Ico]))
            have hj_le := (Finset.mem_Ico.mp hj).2.le
            have hKj := hK_lip _ hxk_mem _ (hmem_grid j (hj_le.trans hk.le)) (w j)
              (y (volterraNode x₀ h j))
            rw [← volterraGlobalError_def] at hKj
            have hΔj := abs_volterraGlobalError_le_explicitMaxGlobalError w y x₀ h hj_le
            rw [abs_mul, abs_of_nonneg zero_le_two, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (hKj.trans (mul_le_mul_of_nonneg_left hΔj hLK)) zero_le_two
          have hend_le : |K xk (w (m + 1)) xk - K xk (y xk) xk| ≤ L_K * B (m + 1) := by
            have hKm := hK_lip _ hxk_mem _ hxk_mem (w (m + 1)) (y xk)
            rw [← volterraGlobalError_def] at hKm
            exact hKm.trans (mul_le_mul_of_nonneg_left
              (abs_volterraGlobalError_le_explicitMaxGlobalError w y x₀ h le_rfl) hLK)
          have htot_trap : |(∑ j ∈ Finset.Ico 1 (m + 1), 2 * (K xk (w j) (volterraNode x₀ h j) -
              K xk (y (volterraNode x₀ h j)) (volterraNode x₀ h j))) +
              (K xk (w (m + 1)) xk - K xk (y xk) xk)| ≤
              2 * ((m + 1 : ℕ) : ℝ) * L_K * B (m + 1) := by
            refine ((abs_add_le _ _).trans (add_le_add hsum_le hend_le)).trans ?_
            have hLK_B := mul_nonneg hLK (hB_nn (m + 1)); push_cast; nlinarith
          have hh2_nn : 0 ≤ h ^ 2 / 2 := div_nonneg (sq_nonneg h) zero_le_two
          have hkh_le : ((m + 1 : ℕ) : ℝ) * h ≤ x_f - x₀ := by
            rw [← hNh]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hh_pos.le
          rw [abs_mul, abs_of_nonneg hh2_nn]
          refine (mul_le_mul_of_nonneg_left htot_trap hh2_nn).trans ?_
          have hmul_kh := mul_le_mul_of_nonneg_right hkh_le
            (mul_nonneg (mul_nonneg hh_pos.le hLK) (hB_nn (m + 1)))
          linarith
      rw [heq_k]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add (hloc k hk) hf_part) hK_part).trans_eq (by dsimp only [c]; ring))
    have hB_step : ∀ k < N, B (k + 1) ≤ (1 + c) * B k + C_loc * h ^ 2 := by
      intro k hk; dsimp only [B]; rw [explicitMaxGlobalError_def]
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hj_lt | rfl
      · refine (abs_volterraGlobalError_le_explicitMaxGlobalError w y x₀ h
          (Nat.lt_succ_iff.mp hj_lt)).trans ?_
        nlinarith [hc_nn, hB_nn k, mul_nonneg hC_nn (sq_nonneg h)]
      · exact hstep_Δ k hk
    let u : ℕ → ℝ := fun n ↦ B (min n N)
    let c_seq : ℕ → ℝ := fun n ↦ if n < N then c else 0
    let b_seq : ℕ → ℝ := fun n ↦ if n < N then C_loc * h ^ 2 else 0
    have hu_rec : ∀ n ≥ 0, u (n + 1) ≤ (1 + c_seq n) * u n + b_seq n := fun n _ ↦ by
      dsimp only [u, c_seq, b_seq]; split_ifs with hn
      · rw [min_eq_left (Nat.succ_le_of_lt hn), min_eq_left hn.le]; exact hB_step n hn
      · have hN_le := Nat.le_of_not_lt hn
        rw [min_eq_right (hN_le.trans (Nat.le_succ n)), min_eq_right hN_le]; linarith
    have hc_seq_nn : ∀ n ≥ 0, 0 ≤ c_seq n := fun _ _ ↦ by
      dsimp only [c_seq]; split_ifs <;> [exact hc_nn; exact le_rfl]
    have hb_seq_nn : ∀ n ≥ 0, 0 ≤ b_seq n := fun _ _ ↦ by
      dsimp only [b_seq]; split_ifs <;> [exact mul_nonneg hC_nn (sq_nonneg h); exact le_rfl]
    have hgron := discrete_gronwall (by simp [u, hB0]) hu_rec hc_seq_nn hb_seq_nn (Nat.zero_le N)
    have hsum_b : ∑ k ∈ Finset.Ico 0 N, b_seq k = C_loc * (x_f - x₀) * h := by
      rw [Finset.sum_congr (g := fun _ ↦ C_loc * h ^ 2) rfl fun k hk ↦
        by simp [b_seq, (Finset.mem_Ico.mp hk).2],
        Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, ← hNh]; ring
    have hsum_c : ∑ k ∈ Finset.Ico 0 N, c_seq k = (L_f + (x_f - x₀) * L_K) * (x_f - x₀) := by
      rw [Finset.sum_congr (g := fun _ ↦ c) rfl fun k hk ↦
        by simp [c_seq, (Finset.mem_Ico.mp hk).2],
        Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      dsimp only [c]; rw [← hNh]; ring
    rw [show u N = B N by simp [u], show u 0 = 0 by simp [u, hB0], zero_add, hsum_b, hsum_c]
      at hgron
    exact fun i hi ↦ (abs_volterraGlobalError_le_explicitMaxGlobalError w y x₀ h hi).trans
      (hgron.trans_eq (by ring))

/-- Quantitative $C^2$ closed-loop first-order global error bound for the explicit Volterra IDE
method on `[x₀, x_f]` with `N > 0` uniform steps `h = (x_f - x₀) / N` and `Δ₀ = 0`. -/
theorem abs_explicitGlobalError_le_of_c2
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y y' y'' : ℝ → ℝ} {g' g'' : ℝ → ℝ → ℝ}
    {x₀ x_f h L_f L_K M_D M_Q : ℝ} {N : ℕ} {w : ℕ → ℝ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y)
    (hx : x₀ ≤ x_f) (hN : 0 < N) (hh_eq : h = (x_f - x₀) / (N : ℝ))
    (hw : IsExplicitVolterraSeq f K x₀ h w) (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ u v, |f x u - f x v| ≤ L_f * |u - v|)
    (hK_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x_f, ∀ u v,
      |K x u t - K x v t| ≤ L_K * |u - v|)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' x t) t)
    (hg' : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (g' x) (g'' x t) t)
    (hg'' : ∀ x ∈ Set.Icc x₀ x_f, IntervalIntegrable (g'' x) MeasureTheory.volume x₀ x)
    (hM_Q : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, |g'' x t| ≤ M_Q) :
    ∀ i ≤ N, |volterraGlobalError w y x₀ h i| ≤
      (M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * (x_f - x₀) *
        Real.exp ((L_f + (x_f - x₀) * L_K) * (x_f - x₀)) * h := by
  have hh_nn : 0 ≤ h := by rw [hh_eq]; exact div_nonneg (sub_nonneg.mpr hx) (Nat.cast_nonneg N)
  have hnode_N : volterraNode x₀ h N = x_f := by
    rw [volterraNode_def, hh_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; ring
  refine abs_explicitGlobalError_le_closedLoop hx hN hh_eq hw hΔ₀ (fun i hi ↦ ?_) hf_lip hK_lip
  have hxi1 := (volterraNode_mono hh_nn (Nat.succ_le_of_lt hi)).trans_eq hnode_N
  have hxi_mem := volterraNode_mem_Icc hh_nn hi.le hnode_N.le
  exact abs_explicitLocalError_le_mul_sq hy_sol hh_nn hxi1 hy hy' hM_D
    (hg _ hxi_mem) (hg' _ hxi_mem) (hg'' _ hxi_mem) (hM_Q _ hxi_mem)

/-- **Global Convergence** of the explicit Volterra IDE method: under Lipschitz regularity of `f`
and `K` and $C^2$ regularity of `y` and the kernel slices on `[x₀, x_f]`, `explicitMaxGlobalError`
over `[0, ..., N]` converges to `0` as `N → ∞`. -/
theorem tendsto_max_explicitGlobalError_zero
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y y' y'' : ℝ → ℝ} {g' g'' : ℝ → ℝ → ℝ}
    {x₀ x_f L_f L_K M_D M_Q : ℝ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y) (hx : x₀ ≤ x_f)
    (hf_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ u v, |f x u - f x v| ≤ L_f * |u - v|)
    (hK_lip : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x_f, ∀ u v,
      |K x u t - K x v t| ≤ L_K * |u - v|)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' x t) t)
    (hg' : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (g' x) (g'' x t) t)
    (hg'' : ∀ x ∈ Set.Icc x₀ x_f, IntervalIntegrable (g'' x) MeasureTheory.volume x₀ x)
    (hM_Q : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, |g'' x t| ≤ M_Q) :
    Tendsto (fun N : ℕ ↦ explicitMaxGlobalError
      (explicitVolterraSeq f K x₀ ((x_f - x₀) / (N : ℝ)) (y x₀))
      y x₀ ((x_f - x₀) / (N : ℝ)) N) atTop (𝓝 0) := by
  let C_tot : ℝ := (M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12) * (x_f - x₀) *
    Real.exp ((L_f + (x_f - x₀) * L_K) * (x_f - x₀))
  have hupper : Tendsto (fun N : ℕ ↦ C_tot * ((x_f - x₀) / (N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).const_mul C_tot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ explicitMaxGlobalError_nonneg _ _ _ _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [explicitMaxGlobalError_def]; refine Finset.sup'_le _ _ fun i hi ↦ ?_
  have hw := isExplicitVolterraSeq_explicitVolterraSeq f K x₀ ((x_f - x₀) / (N : ℝ)) (y x₀)
  have hΔ₀ : volterraGlobalError (explicitVolterraSeq f K x₀ ((x_f - x₀) / (N : ℝ)) (y x₀))
      y x₀ ((x_f - x₀) / (N : ℝ)) 0 = 0 := by
    rw [volterraGlobalError_zero, explicitVolterraSeq_zero, sub_self]
  exact abs_explicitGlobalError_le_of_c2 hy_sol hx hN rfl hw hΔ₀ hf_lip hK_lip hy hy' hM_D
    hg hg' hg'' hM_Q i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

end OrderAndConvergence

/-! ### 4. Fourth-Step Expansion and Inverse Local-Error Reconstruction -/

section CommentsAndReconstruction

/-- Repaired closed-form expansion of `Δ 4` in terms of `ε₁..ε₄`, `α₁..α₃`, and `K₂₁, K₃₁, K₃₂`. -/
theorem explicitGlobalError_four_eq {Δ : ℕ → ℝ} {ε₁ ε₂ ε₃ ε₄ α₁ α₂ α₃ h K₂₁ K₃₁ K₃₂ : ℝ}
    (h1 : Δ 1 = ε₁) (h2 : Δ 2 = ε₂ + α₁ * Δ 1) (h3 : Δ 3 = ε₃ + α₂ * Δ 2 + h ^ 2 * Δ 1 * K₂₁)
    (h4 : Δ 4 = ε₄ + α₃ * Δ 3 + h ^ 2 * (Δ 1 * K₃₁ + Δ 2 * K₃₂)) :
    Δ 4 = ε₄ + α₃ * ε₃ + α₃ * α₂ * ε₂ + α₃ * α₂ * α₁ * ε₁ +
      h ^ 2 * ((α₃ * K₂₁ + K₃₁) * ε₁ + (ε₂ + α₁ * ε₁) * K₃₂) := by
  rw [h4, h3, h2, h1]; ring

/-- Specialization of `explicitGlobalError_four_eq` when `K₂₁ = K₃₁ = K_y₁`, yielding
`(1 + α₃) * ε₁ * K_y₁`. -/
theorem explicitGlobalError_four_xIndep_eq {Δ : ℕ → ℝ} {ε₁ ε₂ ε₃ ε₄ α₁ α₂ α₃ h K_y₁ K_y₂ : ℝ}
    (h1 : Δ 1 = ε₁) (h2 : Δ 2 = ε₂ + α₁ * Δ 1) (h3 : Δ 3 = ε₃ + α₂ * Δ 2 + h ^ 2 * Δ 1 * K_y₁)
    (h4 : Δ 4 = ε₄ + α₃ * Δ 3 + h ^ 2 * (Δ 1 * K_y₁ + Δ 2 * K_y₂)) :
    Δ 4 = ε₄ + α₃ * ε₃ + α₃ * α₂ * ε₂ + α₃ * α₂ * α₁ * ε₁ +
      h ^ 2 * ((1 + α₃) * ε₁ * K_y₁ + (ε₂ + α₁ * ε₁) * K_y₂) := by
  rw [explicitGlobalError_four_eq h1 h2 h3 h4]; ring

private lemma explicitGlobalError_step_xIndep {f f_y : ℝ → ℝ → ℝ} {κ κ_y : ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w η : ℕ → ℝ} {y : ℝ → ℝ} {m : ℕ} {ξ : ℝ}
    (hw : IsExplicitVolterraSeq f (fun _ u t ↦ κ u t) x₀ h w) (hw₀ : w 0 = y x₀)
    (hξ : f (volterraNode x₀ h (m + 1)) (w (m + 1)) -
      f (volterraNode x₀ h (m + 1)) (y (volterraNode x₀ h (m + 1))) =
      (w (m + 1) - y (volterraNode x₀ h (m + 1))) * f_y (volterraNode x₀ h (m + 1)) ξ)
    (hη : ∀ j ∈ Finset.Icc 1 (m + 1),
      κ (w j) (volterraNode x₀ h j) - κ (y (volterraNode x₀ h j)) (volterraNode x₀ h j) =
      (w j - y (volterraNode x₀ h j)) * κ_y (η j) (volterraNode x₀ h j)) :
    volterraGlobalError w y x₀ h (m + 2) =
      explicitModifiedError (explicitLocalError f (fun _ u t ↦ κ u t) y x₀ h (m + 1))
        (fun _ u t ↦ κ_y u t) x₀ h (volterraGlobalError w y x₀ h) η (m + 1) +
      explicitAlpha f_y (fun _ u t ↦ κ_y u t) x₀ h (m + 1) ξ (η (m + 1)) *
        volterraGlobalError w y x₀ h (m + 1) := by
  have hd := volterraGlobalError_succ_sub_explicitLocalError hw y (m + 1)
  rw [explicitVolterraStep_sub, volterraTrapeziumSum_sub_succ] at hd
  simp only [volterraExactSeq_apply, volterraNode_zero, hw₀, sub_self, zero_add] at hd
  have hsum : ∑ j ∈ Finset.Ico 1 (m + 1),
      2 * (κ (w j) (volterraNode x₀ h j) - κ (y (volterraNode x₀ h j)) (volterraNode x₀ h j)) =
      2 * ∑ j ∈ Finset.Ico 1 (m + 1),
        volterraGlobalError w y x₀ h j * κ_y (η j) (volterraNode x₀ h j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hη j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.le⟩),
      volterraGlobalError_def]
  rw [hsum, hη (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩), hξ,
    ← volterraGlobalError_def] at hd
  rw [explicitModifiedError_def, explicitAlpha_def]; linear_combination hd

/-- Fourth-step mean-value expansion of `volterraGlobalError w y x₀ h 4` for an `x`-independent
kernel `K = fun _ u t ↦ κ u t` with `Δ₀ = 0` and coherent witnesses `ξ₁..ξ₃`, `η₁..η₃`. -/
theorem explicitGlobalError_four_of_xIndep {f f_y : ℝ → ℝ → ℝ} {κ κ_y : ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ}
    (hw : IsExplicitVolterraSeq f (fun _ u t ↦ κ u t) x₀ h w)
    (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0)
    (hf : ∀ k ∈ ({1, 2, 3} : Finset ℕ), ∀ u ∈ Set.uIcc (y (volterraNode x₀ h k)) (w k),
      HasDerivAt (f (volterraNode x₀ h k)) (f_y (volterraNode x₀ h k) u) u)
    (hκ : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ∀ u ∈ Set.uIcc (y (volterraNode x₀ h j)) (w j),
      HasDerivAt (fun u ↦ κ u (volterraNode x₀ h j)) (κ_y u (volterraNode x₀ h j)) u) :
    ∃ ξ₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
      ∃ ξ₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
        ∃ ξ₃ ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
          ∃ η₁ ∈ Set.uIcc (y (volterraNode x₀ h 1)) (w 1),
            ∃ η₂ ∈ Set.uIcc (y (volterraNode x₀ h 2)) (w 2),
              ∃ η₃ ∈ Set.uIcc (y (volterraNode x₀ h 3)) (w 3),
                let K_y : ℝ → ℝ → ℝ → ℝ := fun _ u t ↦ κ_y u t
                let α₁ := explicitAlpha f_y K_y x₀ h 1 ξ₁ η₁
                let α₂ := explicitAlpha f_y K_y x₀ h 2 ξ₂ η₂
                let α₃ := explicitAlpha f_y K_y x₀ h 3 ξ₃ η₃
                let ε := explicitLocalError f (fun _ u t ↦ κ u t) y x₀ h
                volterraGlobalError w y x₀ h 4 =
                  ε 3 + α₃ * ε 2 + α₃ * α₂ * ε 1 + α₃ * α₂ * α₁ * ε 0 +
                    h ^ 2 * ((1 + α₃) * ε 0 * κ_y η₁ (volterraNode x₀ h 1) +
                      (ε 1 + α₁ * ε 0) * κ_y η₂ (volterraNode x₀ h 2)) := by
  obtain ⟨ξ₁, hξ₁_m, hξ₁_e⟩ := exists_mem_uIcc_hasDerivAt_explicit (hf 1 (by simp))
  obtain ⟨ξ₂, hξ₂_m, hξ₂_e⟩ := exists_mem_uIcc_hasDerivAt_explicit (hf 2 (by simp))
  obtain ⟨ξ₃, hξ₃_m, hξ₃_e⟩ := exists_mem_uIcc_hasDerivAt_explicit (hf 3 (by simp))
  obtain ⟨η₁, hη₁_m, hη₁_e⟩ := exists_mem_uIcc_hasDerivAt_explicit (hκ 1 (by simp))
  obtain ⟨η₂, hη₂_m, hη₂_e⟩ := exists_mem_uIcc_hasDerivAt_explicit (hκ 2 (by simp))
  obtain ⟨η₃, hη₃_m, hη₃_e⟩ := exists_mem_uIcc_hasDerivAt_explicit (hκ 3 (by simp))
  refine ⟨ξ₁, hξ₁_m, ξ₂, hξ₂_m, ξ₃, hξ₃_m, η₁, hη₁_m, η₂, hη₂_m, η₃, hη₃_m, ?_⟩
  let η : ℕ → ℝ := fun j ↦ if j = 1 then η₁ else if j = 2 then η₂ else η₃
  have hη_all : ∀ j ∈ Finset.Icc 1 3,
      κ (w j) (volterraNode x₀ h j) - κ (y (volterraNode x₀ h j)) (volterraNode x₀ h j) =
      (w j - y (volterraNode x₀ h j)) * κ_y (η j) (volterraNode x₀ h j) := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
    interval_cases j <;> simp [η, hη₁_e, hη₂_e, hη₃_e]
  have hw₀ : w 0 = y x₀ := sub_eq_zero.mp ((volterraGlobalError_zero w y x₀ h).symm.trans hΔ₀)
  have h2 := explicitGlobalError_step_xIndep (m := 0) hw hw₀ hξ₁_e
    (fun j hj ↦ hη_all j (Finset.Icc_subset_Icc_right (by decide) hj))
  have h3 := explicitGlobalError_step_xIndep (m := 1) hw hw₀ hξ₂_e
    (fun j hj ↦ hη_all j (Finset.Icc_subset_Icc_right (by decide) hj))
  have h4 := explicitGlobalError_step_xIndep (m := 2) hw hw₀ hξ₃_e hη_all
  rw [explicitModifiedError_one] at h2
  rw [explicitModifiedError_two] at h3
  rw [explicitModifiedError_def, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by decide)] at h4
  simp only [η, ↓reduceIte, (by decide : (2 : ℕ) ≠ 1),
    (by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2)] at h2 h3 h4
  exact explicitGlobalError_four_xIndep_eq (explicitGlobalError_one_of_zero hw hΔ₀) h2
    (by linarith [h3]) (by linarith [h4])

/-- Inverse reconstruction of `ε_loc` from global errors `Δ` and Jacobians under `Δ 0 = 0`. -/
theorem explicitLocalError_reconstruct_succ {ε_loc x₀ h α_i : ℝ}
    {K_y : ℝ → ℝ → ℝ → ℝ} {Δ η : ℕ → ℝ} {i : ℕ}
    (hrec : Δ (i + 1) = explicitModifiedError ε_loc K_y x₀ h Δ η i + α_i * Δ i) :
    ε_loc = Δ (i + 1) - α_i * Δ i - h ^ 2 * ∑ j ∈ Finset.Ico 1 i,
      Δ j * K_y (volterraNode x₀ h i) (η j) (volterraNode x₀ h j) := by
  rw [explicitModifiedError_def] at hrec; linarith

/-- First-step local-error reconstruction `ε₁ = Δ₁` when `Δ₀ = 0`. -/
theorem explicitLocalError_reconstruct_one {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {w : ℕ → ℝ} {y : ℝ → ℝ} (hw : IsExplicitVolterraSeq f K x₀ h w)
    (hΔ₀ : volterraGlobalError w y x₀ h 0 = 0) :
    explicitLocalError f K y x₀ h 0 = volterraGlobalError w y x₀ h 1 :=
  (explicitGlobalError_one_of_zero hw hΔ₀).symm

/-- Second-step local-error reconstruction `ε₂ = Δ 2 - α₁ * Δ 1`. -/
theorem explicitLocalError_reconstruct_two {ε₂ x₀ h α₁ : ℝ}
    {K_y : ℝ → ℝ → ℝ → ℝ} {Δ η : ℕ → ℝ}
    (hrec : Δ 2 = explicitModifiedError ε₂ K_y x₀ h Δ η 1 + α₁ * Δ 1) :
    ε₂ = Δ 2 - α₁ * Δ 1 := by simpa using explicitLocalError_reconstruct_succ hrec

/-- Third-step local-error reconstruction `ε₃ = Δ 3 - α₂ * Δ 2 - h ^ 2 * Δ 1 * K_y x₂ (η 1) x₁`. -/
theorem explicitLocalError_reconstruct_three {ε₃ x₀ h α₂ : ℝ}
    {K_y : ℝ → ℝ → ℝ → ℝ} {Δ η : ℕ → ℝ}
    (hrec : Δ 3 = explicitModifiedError ε₃ K_y x₀ h Δ η 2 + α₂ * Δ 2) :
    ε₃ = Δ 3 - α₂ * Δ 2 -
      h ^ 2 * (Δ 1 * K_y (volterraNode x₀ h 2) (η 1) (volterraNode x₀ h 1)) := by
  have h := explicitLocalError_reconstruct_succ hrec
  rwa [Nat.Ico_succ_singleton, Finset.sum_singleton] at h

/-- Fourth-step local-error reconstruction of `ε₄` from `Δ 1, Δ 2, Δ 3, Δ 4`. -/
theorem explicitLocalError_reconstruct_four {ε₄ x₀ h α₃ : ℝ}
    {K_y : ℝ → ℝ → ℝ → ℝ} {Δ η : ℕ → ℝ}
    (hrec : Δ 4 = explicitModifiedError ε₄ K_y x₀ h Δ η 3 + α₃ * Δ 3) :
    ε₄ = Δ 4 - α₃ * Δ 3 -
      h ^ 2 * (Δ 1 * K_y (volterraNode x₀ h 3) (η 1) (volterraNode x₀ h 1)) -
      h ^ 2 * (Δ 2 * K_y (volterraNode x₀ h 3) (η 2) (volterraNode x₀ h 2)) := by
  have h := explicitLocalError_reconstruct_succ hrec
  rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)] at h; linarith

end CommentsAndReconstruction

/-! ### 5. Consistency and Roundoff Stability -/

section ConsistencyAndRoundoff

/-- **Local Consistency** of the explicit Volterra IDE method: under uniform $C^2$ regularity on
`[x₀, x_f]` (`x₀ < x_f`), `explicitLocalError f K y x₀ h i → 0` as `h → 0` within `Set.Ioi 0`. -/
theorem tendsto_explicitLocalError_zero
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y y' y'' : ℝ → ℝ} {g' g'' : ℝ → ℝ → ℝ}
    {x₀ x_f M_D M_Q : ℝ}
    (hy_sol : IsVolterraIDESolutionOn f K x₀ x_f y) (hx₀ : x₀ < x_f)
    (hy : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y (y' x) (Set.Icc x₀ x_f) x)
    (hy' : ∀ x ∈ Set.Icc x₀ x_f, HasDerivWithinAt y' (y'' x) (Set.Icc x₀ x_f) x)
    (hM_D : ∀ x ∈ Set.Icc x₀ x_f, |y'' x| ≤ M_D)
    (hg : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (fun s ↦ K x (y s) s) (g' x t) t)
    (hg' : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, HasDerivAt (g' x) (g'' x t) t)
    (hg'' : ∀ x ∈ Set.Icc x₀ x_f, IntervalIntegrable (g'' x) MeasureTheory.volume x₀ x)
    (hM_Q : ∀ x ∈ Set.Icc x₀ x_f, ∀ t ∈ Set.Icc x₀ x, |g'' x t| ≤ M_Q) (i : ℕ) :
    Tendsto (fun h ↦ explicitLocalError f K y x₀ h i) (𝓝[>] 0) (𝓝 0) := by
  let C : ℝ := M_D / 2 + M_Q * (x_f - x₀) ^ 2 / 12
  let δ : ℝ := (x_f - x₀) / ((i : ℝ) + 1)
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hquad_zero : Tendsto (fun h : ℝ ↦ C * h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun h : ℝ ↦ C * h ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquad_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioc_mem_nhdsGT (div_pos (sub_pos.mpr hx₀) hi1_pos)] with h hh_mem
  rw [Real.norm_eq_abs]
  have hxi1 : volterraNode x₀ h (i + 1) ≤ x_f := by
    rw [volterraNode_def, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_left hh_mem.2 hi1_pos.le
    have hδ_eq : ((i : ℝ) + 1) * δ = x_f - x₀ := mul_div_cancel₀ _ hi1_pos.ne'
    linarith
  have hxi_mem := volterraNode_mem_Icc hh_mem.1.le (Nat.le_succ i) hxi1
  exact abs_explicitLocalError_le_mul_sq hy_sol hh_mem.1.le hxi1 hy hy' hM_D
    (hg _ hxi_mem) (hg' _ hxi_mem) (hg'' _ hxi_mem) (hM_Q _ hxi_mem)

/-- Roundoff-perturbed global error bound for the explicit Volterra IDE method when `0 < h`,
`0 < L`, `|ε_tilde k| ≤ C_tilde * h ^ 2`, `|μ k| ≤ μ_max`, and `0 ≤ α k ≤ 1 + h * L`. -/
theorem abs_explicitRoundoffBound {Δ ε_tilde μ α : ℕ → ℝ} {h L C_tilde μ_max : ℝ}
    (x₀ : ℝ) {i : ℕ} (hh : 0 < h) (hL : 0 < L) (hΔ₁ : Δ 1 = ε_tilde 0 + μ 0)
    (hrec : ∀ k, 1 ≤ k → k < i + 1 → Δ (k + 1) = ε_tilde k + μ k + α k * Δ k)
    (hε : ∀ k ≤ i, |ε_tilde k| ≤ C_tilde * h ^ 2) (hμ : ∀ k ≤ i, |μ k| ≤ μ_max)
    (hα : ∀ k, 1 ≤ k → k ≤ i → 0 ≤ α k ∧ α k ≤ 1 + h * L) :
    |Δ (i + 1)| ≤ (C_tilde * h / L + μ_max / (h * L)) *
      (Real.exp ((volterraNode x₀ h (i + 1) - x₀) * L) - 1) := by
  have hC_nn :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hε 0 (Nat.zero_le i))) (sq_pos_of_pos hh)
  have hμ_nn := (abs_nonneg _).trans (hμ 0 (Nat.zero_le i))
  have htot : ∀ k ≤ i, |ε_tilde k + μ k| ≤ C_tilde * h ^ 2 + μ_max := fun k hk ↦
    (abs_add_le _ _).trans (add_le_add (hε k hk) (hμ k hk))
  have hα_abs : ∀ k, 1 ≤ k → k ≤ i → |α k| ≤ 1 + h * L := fun k hk1 hki ↦ by
    rw [abs_of_nonneg (hα k hk1 hki).1]; exact (hα k hk1 hki).2
  have hhL : 0 < h * L := mul_pos hh hL
  have hgeom := abs_explicitRecurrence_le_geom_sum (ε_tilde := fun k ↦ ε_tilde k + μ k)
    hΔ₁ hrec htot (by linarith) hα_abs
  have hsum : ∑ m ∈ Finset.range (i + 1), (1 + h * L) ^ m =
      ((1 + h * L) ^ (i + 1) - 1) / (h * L) := by
    rw [geom_sum_eq (by linarith : 1 + h * L ≠ 1)]; ring
  have h1 : |Δ (i + 1)| ≤
      (C_tilde * h / L + μ_max / (h * L)) * ((1 + h * L) ^ (i + 1) - 1) := by
    refine hgeom.trans_eq ?_; rw [hsum]; have hh_ne := hh.ne'; have hL_ne := hL.ne'; field_simp
  exact h1.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (explicit_one_add_mul_pow_le_exp (by linarith) i) 1)
    (add_nonneg (div_nonneg (mul_nonneg hC_nn hh.le) hL.le) (div_nonneg hμ_nn hhL.le)))

end ConsistencyAndRoundoff

/-! ### 6. Counterexample Witnesses for Statement Discrepancies -/

section Counterexamples

private lemma isVolterraIDESolutionOn_of_explicitAntideriv
    {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {y y' : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {x₀ x_f : ℝ}
    (hy : ∀ x, HasDerivAt y (y' x) x) (hK_cont : ∀ x, Continuous (fun t ↦ K x (y t) t))
    (hF : ∀ x t, HasDerivAt (F x) (K x (y t) t) t)
    (heq : ∀ x, y' x = f x (y x) + (F x x - F x x₀)) :
    IsVolterraIDESolutionOn f K x₀ x_f y := by
  refine IsVolterraIDESolutionOn.of_hasDerivAt
    (fun x _ ↦ (hy x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hK_cont x).intervalIntegrable x₀ x) fun x _ ↦ ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF x t)
    ((hK_cont x).intervalIntegrable x₀ x), ← heq x]
  exact hy x

/-- Smooth Volterra IDE counterexample (`K(x, u, t) = x * u`, `y(x) = 1 + x ^ 2`, `h = 1`, `Δ₀ = 0`)
showing that evaluating the interior kernel partial derivative at outer node `x₁` rather than `x₂`
at step `i = 2` (`x₃`) yields `-6` instead of the true global error `Δ₃ = -7`. -/
theorem explicit_errata_outer_node_counterexample :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ 2 * x - x ^ 2 - x ^ 4 / 3
    let K : ℝ → ℝ → ℝ → ℝ := fun x u _ ↦ x * u
    let f_y : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let K_y : ℝ → ℝ → ℝ → ℝ := fun x _ _ ↦ x
    let y : ℝ → ℝ := fun x ↦ 1 + x ^ 2; let w : ℕ → ℝ := explicitVolterraSeq f K 0 1 1
    IsVolterraIDESolutionOn f K 0 3 y ∧ (∀ x u, HasDerivAt (f x) (f_y x u) u) ∧
      (∀ x u t, HasDerivAt (fun s ↦ K x s t) (K_y x u t) u) ∧ volterraGlobalError w y 0 1 0 = 0 ∧
      ∀ ξ₂ η₁ η₂ : ℝ, explicitLocalError f K y 0 1 2 +
        volterraGlobalError w y 0 1 2 * explicitAlpha f_y K_y 0 1 2 ξ₂ η₂ +
        1 ^ 2 * volterraGlobalError w y 0 1 1 * K_y (volterraNode 0 1 1) η₁ (volterraNode 0 1 1) ≠
        volterraGlobalError w y 0 1 3 := by
  intro f K f_y K_y y w
  have hy_sol : IsVolterraIDESolutionOn f K 0 3 y := by
    refine isVolterraIDESolutionOn_of_explicitAntideriv
      (y' := fun x ↦ 2 * x) (F := fun x t ↦ x * (t + t ^ 3 / 3))
      (fun x ↦ ?_) (fun x ↦ by dsimp only [K, y]; fun_prop)
      (fun x t ↦ ?_) (fun x ↦ by dsimp only [f, y]; ring)
    · dsimp only [y]; convert (hasDerivAt_pow 2 x).const_add 1 using 1; ring
    · dsimp only [K, y]
      have ht3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
      exact ((hasDerivAt_id' t).add ht3).const_mul x
  have hK_d : ∀ x u t, HasDerivAt (fun s ↦ K x s t) (K_y x u t) u := fun x u _ ↦ by
    dsimp only [K, K_y]; convert (hasDerivAt_id' u).const_mul x using 1; ring
  have hw0 : w 0 = 1 := explicitVolterraSeq_zero f K 0 1 1
  have hw1 : w 1 = 1 := by
    dsimp only [w]; rw [explicitVolterraSeq_succ, explicitVolterraStep_zero,
      explicitVolterraSeq_zero]; dsimp only [f]; norm_num
  have hw2 : w 2 = 8 / 3 := by
    dsimp only [w] at hw0 hw1 ⊢
    rw [explicitVolterraSeq_succ f K 0 1 1 1, explicitVolterraStep_one, hw0, hw1, volterraNode_one]
    dsimp only [f, K]; norm_num
  have hw3 : w 3 = 3 := by
    dsimp only [w] at hw0 hw1 hw2 ⊢
    rw [explicitVolterraSeq_succ f K 0 1 1 2, explicitVolterraStep_two, hw0, hw1, hw2,
      volterraNode_def, volterraNode_def]; dsimp only [f, K]; norm_num
  have hΔ0 : volterraGlobalError w y 0 1 0 = 0 := by
    rw [volterraGlobalError_zero, hw0]; dsimp only [y]; norm_num
  refine ⟨hy_sol, fun _ _ ↦ hasDerivAt_const _ _, hK_d, hΔ0, fun ξ₂ η₁ η₂ ↦ ?_⟩
  rw [explicitLocalError_def, explicitVolterraStep_two, explicitAlpha_def]
  simp only [volterraGlobalError_def, volterraExactSeq_apply, volterraNode_def, hw1, hw2, hw3]
  dsimp only [f, K, f_y, K_y, y]; norm_num

/-- Smooth Volterra IDE counterexample (`f = 0`, `K(x, u, t) = u`, `y = cosh`, `h = 1`, `w₀ = 2`,
`Δ₀ = 1`) showing that subtracting `(Δ₀ / 2) * K_y` instead of `Δ₀ * K_y` inside `(h^2 / 2)` at
`x₂` (`i = 1`) differs from `Δ₂ - α₁ Δ₁` by `1 / 4 ≠ 0`. -/
theorem explicit_errata_delta0_coeff_counterexample :
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let K : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ u
    let f_y : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let K_y : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let y : ℝ → ℝ := Real.cosh; let w : ℕ → ℝ := explicitVolterraSeq f K 0 1 2
    IsVolterraIDESolutionOn f K 0 2 y ∧ (∀ x u, HasDerivAt (f x) (f_y x u) u) ∧
      (∀ x u t, HasDerivAt (fun s ↦ K x s t) (K_y x u t) u) ∧ volterraGlobalError w y 0 1 0 = 1 ∧
      ∀ ξ₁ η₀ η₁ : ℝ, (explicitLocalError f K y 0 1 1 +
          (1 ^ 2 / 2) * (2 * volterraGlobalError w y 0 1 0 * K_y 0 η₀ 0 -
            (volterraGlobalError w y 0 1 0 / 2) * K_y 0 η₀ 0)) -
        (volterraGlobalError w y 0 1 2 -
          explicitAlpha f_y K_y 0 1 1 ξ₁ η₁ * volterraGlobalError w y 0 1 1) = 1 / 4 := by
  intro f K f_y K_y y w
  have hy_sol : IsVolterraIDESolutionOn f K 0 2 y :=
    isVolterraIDESolutionOn_of_explicitAntideriv (y' := Real.sinh) (F := fun _ t ↦ Real.sinh t)
      Real.hasDerivAt_cosh (fun _ ↦ Real.continuous_cosh) (fun _ t ↦ Real.hasDerivAt_sinh t)
      (fun _ ↦ by simp [f])
  have hw0 : w 0 = 2 := explicitVolterraSeq_zero f K 0 1 2
  have hw1 : w 1 = 2 := by
    dsimp only [w]; rw [explicitVolterraSeq_succ, explicitVolterraStep_zero,
      explicitVolterraSeq_zero]; dsimp only [f]; norm_num
  have hw2 : w 2 = 4 := by
    dsimp only [w] at hw0 hw1 ⊢
    rw [explicitVolterraSeq_succ f K 0 1 2 1, explicitVolterraStep_one, hw0, hw1]
    dsimp only [f, K]; norm_num
  have hΔ0 : volterraGlobalError w y 0 1 0 = 1 := by
    rw [volterraGlobalError_zero, hw0]; dsimp only [y]; rw [Real.cosh_zero]; norm_num
  refine ⟨hy_sol, fun _ _ ↦ hasDerivAt_const _ _, fun _ u _ ↦ hasDerivAt_id' u, hΔ0,
    fun ξ₁ η₀ η₁ ↦ ?_⟩
  rw [explicitLocalError_def, explicitVolterraStep_one, explicitAlpha_def, hΔ0]
  simp only [volterraGlobalError_def, volterraExactSeq_apply, volterraNode_def, hw1, hw2]
  dsimp only [f, K, f_y, K_y, y]
  rw [show (0 : ℝ) + (0 : ℕ) * 1 = 0 by norm_num, Real.cosh_zero]; ring

/-- Smooth Volterra IDE counterexample (`f(x, u) = -(1 + 25 x^2)(u - x^2 / 2) + x`, `K = 0`,
`y(x) = x^2 / 2` on `[0, 2]`, `h = 1 / 200`, `Δ₀ = 0`, `L = -101`, `C_tilde = 1 / 2`) showing that
setting `L = -max_{[0, 2]} |f_y + (h / 2) K_y|` underestimates `|Δ_{40}|`. -/
theorem explicit_errata_neg_jacobian_counterexample :
    let f : ℝ → ℝ → ℝ := fun x u ↦ -(1 + 25 * x ^ 2) * (u - x ^ 2 / 2) + x
    let K : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0; let K_y : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let f_y : ℝ → ℝ → ℝ := fun x _ ↦ -(1 + 25 * x ^ 2); let y : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    let h : ℝ := 1 / 200; let w : ℕ → ℝ := explicitVolterraSeq f K 0 h 0
    let L : ℝ := -101; let C_tilde : ℝ := 1 / 2
    IsVolterraIDESolutionOn f K 0 2 y ∧ volterraGlobalError w y 0 h 0 = 0 ∧ 0 < 1 + h * L ∧
      (∀ x ∈ Set.Icc 0 2, ∀ u t,
        L ≤ f_y x u + (h / 2) * K_y x u t ∧ f_y x u + (h / 2) * K_y x u t < 0) ∧
      (∀ k η, |explicitModifiedError (explicitLocalError f K y 0 h k) K_y 0 h
        (volterraGlobalError w y 0 h) η k| = C_tilde * h ^ 2) ∧
      |(C_tilde * h / L) * (Real.exp ((volterraNode 0 h 40 - 0) * L) - 1)| <
        |volterraGlobalError w y 0 h 40| ∧
      |-(C_tilde / L)| * h < |volterraGlobalError w y 0 h 40| := by
  intro f K K_y f_y y h w L C_tilde
  have hy_sol : IsVolterraIDESolutionOn f K 0 2 y := by
    refine isVolterraIDESolutionOn_of_explicitAntideriv (y' := id) (F := fun _ _ ↦ 0)
      (fun x ↦ ?_) (fun _ ↦ continuous_const)
      (fun _ _ ↦ hasDerivAt_const _ 0) (fun x ↦ by dsimp only [f, y, id]; ring)
    dsimp only [y, id]; convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  have hΔ0 : volterraGlobalError w y 0 h 0 = 0 := by
    rw [volterraGlobalError_zero]; dsimp only [w, y]; rw [explicitVolterraSeq_zero]; norm_num
  have hjac : ∀ x ∈ Set.Icc 0 2, ∀ u t,
      L ≤ f_y x u + (h / 2) * K_y x u t ∧ f_y x u + (h / 2) * K_y x u t < 0 := fun x hx _ _ ↦ by
    dsimp only [L, f_y, K_y, h]; constructor <;> nlinarith [hx.1, hx.2, sq_nonneg x]
  have htrap_zero : ∀ u_seq k, volterraTrapeziumSum K 0 h (volterraNode 0 h k) u_seq k = 0 :=
    fun _ _ ↦ by rw [volterraTrapeziumSum_def]; dsimp only [K]; simp
  have hloc_eq : ∀ k, explicitLocalError f K y 0 h k = -(1 / 2) * h ^ 2 := fun k ↦ by
    rw [explicitLocalError_def, explicitVolterraStep_def, htrap_zero, volterraNode_succ,
      volterraExactSeq_apply]; dsimp only [f, y]; ring
  have hmod_eq : ∀ k η, |explicitModifiedError (explicitLocalError f K y 0 h k) K_y 0 h
      (volterraGlobalError w y 0 h) η k| = C_tilde * h ^ 2 := fun k _ ↦ by
    rw [explicitModifiedError_def, hloc_eq k]; dsimp only [K_y, C_tilde, h]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]; norm_num
  have hrec_Δ : ∀ k, volterraGlobalError w y 0 h (k + 1) =
      (1 - h * (1 + 25 * (volterraNode 0 h k) ^ 2)) * volterraGlobalError w y 0 h k -
        (1 / 2) * h ^ 2 := fun k ↦ by
    have hdiff := volterraGlobalError_succ_sub_explicitLocalError
      (isExplicitVolterraSeq_explicitVolterraSeq f K 0 h 0) y k
    change volterraGlobalError w y 0 h (k + 1) - explicitLocalError f K y 0 h k =
      explicitVolterraStep f K 0 h w k - explicitVolterraStep f K 0 h (volterraExactSeq y 0 h) k
      at hdiff
    rw [hloc_eq k, explicitVolterraStep_sub, htrap_zero, htrap_zero, volterraExactSeq_apply]
      at hdiff
    rw [volterraGlobalError_def w y 0 h k]; dsimp only [f, y] at hdiff ⊢; linear_combination hdiff
  have hcoeff_ge : ∀ k < 40, (99 / 100 : ℝ) ≤ 1 - h * (1 + 25 * (volterraNode 0 h k) ^ 2) :=
    fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ 40 := by exact_mod_cast hk.le
      have hnn : 0 ≤ volterraNode 0 h k := by rw [volterraNode_def]; dsimp only [h]; positivity
      have hle : volterraNode 0 h k ≤ 1 / 5 := by rw [volterraNode_def]; dsimp only [h]; linarith
      dsimp only [h]; nlinarith
  have hΔ_nonpos : ∀ k ≤ 40, volterraGlobalError w y 0 h k ≤ 0 := fun k ↦ by
    induction k with
    | zero => intro _; rw [hΔ0]
    | succ m ih =>
      intro hm1
      have hα_nn := (by norm_num : (0 : ℝ) ≤ 99 / 100).trans (hcoeff_ge m hm1)
      have hmul := mul_nonpos_of_nonneg_of_nonpos hα_nn (ih (Nat.le_of_lt hm1))
      rw [hrec_Δ m]; dsimp only [h] at hmul ⊢; linarith
  let q : ℝ := 99 / 100
  have hΔ_upper : ∀ k, 1 ≤ k → k ≤ 40 →
      volterraGlobalError w y 0 h k ≤ -(k : ℝ) * q ^ (k - 1) * ((1 / 2) * h ^ 2) := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ m ih =>
      intro _ hm1; rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · rw [hrec_Δ 0, hΔ0]; simp [q]
      · have hm_le := Nat.le_of_succ_le hm1
        have hq_nn : 0 ≤ q := by dsimp only [q]; norm_num
        have hchain := (mul_le_mul_of_nonpos_right (hcoeff_ge m hm1) (hΔ_nonpos m hm_le)).trans
          (mul_le_mul_of_nonneg_left (ih hm_pos hm_le) hq_nn)
        have hpow_eq : q * q ^ (m - 1) = q ^ m := by
          rcases m with _ | m'; · omega
          simp [pow_succ']
        rw [show q * (-(m : ℝ) * q ^ (m - 1) * (1 / 2 * h ^ 2)) =
          -(m : ℝ) * (q * q ^ (m - 1)) * (1 / 2 * h ^ 2) by ring, hpow_eq] at hchain
        have hqm_le_one : q ^ m ≤ 1 := pow_le_one₀ hq_nn (by dsimp only [q]; norm_num)
        have hh2_nn : 0 ≤ (1 / 2 : ℝ) * h ^ 2 := by dsimp only [h]; norm_num
        rw [hrec_Δ m]; push_cast
        nlinarith [mul_le_mul_of_nonneg_right hqm_le_one hh2_nn]
  have habs_Δ40 : (61 / 1000 : ℝ) * h ≤ |volterraGlobalError w y 0 h 40| := by
    have h40 := hΔ_upper 40 (by decide) le_rfl
    have hbern := one_add_mul_le_pow (a := (-1 / 100 : ℝ)) (by norm_num) 39
    rw [show 1 + (39 : ℕ) * (-1 / 100 : ℝ) = 61 / 100 by norm_num,
      show (1 + (-1 / 100 : ℝ)) ^ 39 = q ^ 39 by dsimp only [q]; congr 1; norm_num] at hbern
    have hΔ40_le : volterraGlobalError w y 0 h 40 ≤ -(61 / 1000) * h := by
      dsimp only [h] at h40 ⊢; nlinarith
    rw [abs_of_nonpos (hΔ_nonpos 40 le_rfl)]; linarith
  have hasymp_lt : |-(C_tilde / L)| * h < |volterraGlobalError w y 0 h 40| :=
    lt_of_lt_of_le (by dsimp only [C_tilde, L, h]; norm_num) habs_Δ40
  have hexp_le_asymp : |(C_tilde * h / L) * (Real.exp ((volterraNode 0 h 40 - 0) * L) - 1)| ≤
      |-(C_tilde / L)| * h := by
    have harg_neg : (volterraNode 0 h 40 - 0) * L ≤ 0 := by
      rw [volterraNode_sub_x₀]; dsimp only [h, L]; norm_num
    have hexp_pos := Real.exp_pos ((volterraNode 0 h 40 - 0) * L)
    have hexp_le1 := Real.exp_le_one_iff.mpr harg_neg
    have hfactor : |Real.exp ((volterraNode 0 h 40 - 0) * L) - 1| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]; linarith
    rw [abs_mul, show |C_tilde * h / L| = |-(C_tilde / L)| * h by
      dsimp only [C_tilde, L, h]; norm_num]
    exact mul_le_of_le_one_right (by dsimp only [C_tilde, L, h]; norm_num) hfactor
  exact ⟨hy_sol, hΔ0, by dsimp only [h, L]; norm_num, hjac, hmod_eq,
    hexp_le_asymp.trans_lt hasymp_lt, hasymp_lt⟩

/-- Smooth Volterra IDE counterexample (`f(x, u) = u / 2 + (2 x - x^2 / 2 - x^3 / 3)`,
`K(x, u, t) = u`, `y(x) = x^2`, `h = 1`, `Δ₀ = 0`) showing that omitting `α₃ * h^2 * ε₁ * K_y¹`
in the fourth-step global error formula strictly differs from `Δ₄`. -/
theorem explicit_errata_delta4_formula_counterexample :
    let f : ℝ → ℝ → ℝ := fun x u ↦ (1 / 2) * u + (2 * x - x ^ 2 / 2 - x ^ 3 / 3)
    let K : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ u
    let f_y : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2; let K_y : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let y : ℝ → ℝ := fun x ↦ x ^ 2; let w : ℕ → ℝ := explicitVolterraSeq f K 0 1 0
    IsVolterraIDESolutionOn f K 0 4 y ∧ (∀ x u, HasDerivAt (f x) (f_y x u) u) ∧
      (∀ x u t, HasDerivAt (fun s ↦ K x s t) (K_y x u t) u) ∧ volterraGlobalError w y 0 1 0 = 0 ∧
      ∀ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : ℝ,
        let α₁ := explicitAlpha f_y K_y 0 1 1 ξ₁ η₁; let α₂ := explicitAlpha f_y K_y 0 1 2 ξ₂ η₂
        let α₃ := explicitAlpha f_y K_y 0 1 3 ξ₃ η₃; let ε := explicitLocalError f K y 0 1
        ε 3 + α₃ * ε 2 + α₃ * α₂ * ε 1 + α₃ * α₂ * α₁ * ε 0 +
          1 ^ 2 * (ε 0 * K_y (volterraNode 0 1 1) η₁ (volterraNode 0 1 1) +
            (ε 1 + α₁ * ε 0) * K_y (volterraNode 0 1 2) η₂ (volterraNode 0 1 2)) ≠
          volterraGlobalError w y 0 1 4 := by
  intro f K f_y K_y y w
  have hy_sol : IsVolterraIDESolutionOn f K 0 4 y := by
    refine isVolterraIDESolutionOn_of_explicitAntideriv
      (y' := fun x ↦ 2 * x) (F := fun _ t ↦ t ^ 3 / 3)
      (fun x ↦ ?_) (fun _ ↦ by dsimp only [K, y]; fun_prop)
      (fun _ t ↦ ?_) (fun x ↦ by dsimp only [f, y]; ring)
    · dsimp only [y]; convert hasDerivAt_pow 2 x using 1; ring
    · dsimp only [K, y]; convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
  have hf_d : ∀ x u, HasDerivAt (f x) (f_y x u) u := fun x u ↦ by
    dsimp only [f, f_y]
    convert ((hasDerivAt_id' u).const_mul (1 / 2 : ℝ)).add_const
      (2 * x - x ^ 2 / 2 - x ^ 3 / 3) using 1; ring
  have hK_d : ∀ x u t, HasDerivAt (fun s ↦ K x s t) (K_y x u t) u := fun _ u _ ↦ hasDerivAt_id' u
  have hΔ0 : volterraGlobalError w y 0 1 0 = 0 := by
    rw [volterraGlobalError_zero]; dsimp only [w, y]; rw [explicitVolterraSeq_zero]; norm_num
  refine ⟨hy_sol, hf_d, hK_d, hΔ0, fun ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ ↦ ?_⟩
  have hw_seq : IsExplicitVolterraSeq f (fun _ u t ↦ u) 0 1 w :=
    isExplicitVolterraSeq_explicitVolterraSeq f K 0 1 0
  obtain ⟨ξ₁', _, ξ₂', _, ξ₃', _, η₁', _, η₂', _, η₃', _, htrue⟩ :=
    explicitGlobalError_four_of_xIndep (f_y := f_y) (κ_y := fun _ _ ↦ 1) hw_seq hΔ0
      (fun k _ u _ ↦ hf_d _ u) (fun _ _ u _ ↦ hK_d 0 u 0)
  have hα_const : ∀ k ξ η, explicitAlpha f_y (fun _ _ _ ↦ (1 : ℝ)) 0 1 k ξ η = 2 := fun k ξ η ↦ by
    rw [explicitAlpha_def]; dsimp only [f_y]; norm_num
  have hε0 : explicitLocalError f (fun _ u _ ↦ u) y 0 1 0 = -1 := by
    rw [explicitLocalError_zero, volterraNode_one]; dsimp only [f, y]; norm_num
  dsimp only [K, K_y] at htrue ⊢; simp only [hα_const] at htrue ⊢
  rw [htrue, hε0]; intro heq; linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]

/-- Smooth Volterra IDE counterexample (`f(x, u) = 1 - x`, `K = 1`, `y(x) = x`, `h = 1`, `i = 0`)
showing that `(h / 2) * volterraTrapeziumSum ... 1 = 1` strictly differs from
`(h / 2) * volterraTrapeziumSum ... 0 + (h / 2) * (K(x₀, y₀, x₀) - K(x₁, y₁, x₁)) = 0`. -/
theorem explicit_errata_appendix_trapezium_split_counterexample :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ 1 - x; let K : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let y : ℝ → ℝ := id
    IsVolterraIDESolutionOn f K 0 2 y ∧
      (1 / 2 : ℝ) * volterraTrapeziumSum K 0 1 (volterraNode 0 1 1) (volterraExactSeq y 0 1) 1 ≠
        (1 / 2 : ℝ) * volterraTrapeziumSum K 0 1 (volterraNode 0 1 0) (volterraExactSeq y 0 1) 0 +
          (1 / 2 : ℝ) * (K (volterraNode 0 1 0) (y (volterraNode 0 1 0)) (volterraNode 0 1 0) -
            K (volterraNode 0 1 1) (y (volterraNode 0 1 1)) (volterraNode 0 1 1)) := by
  intro f K y
  refine ⟨isVolterraIDESolutionOn_of_explicitAntideriv (y' := fun _ ↦ 1) (F := fun _ t ↦ t)
    hasDerivAt_id (fun _ ↦ continuous_const) (fun _ t ↦ hasDerivAt_id' t)
    (fun x ↦ by dsimp only [f, y]; ring), ?_⟩
  rw [volterraTrapeziumSum_one, volterraTrapeziumSum_zero]; dsimp only [K]; norm_num

end Counterexamples

end Papers.arxiv_2307_12196
