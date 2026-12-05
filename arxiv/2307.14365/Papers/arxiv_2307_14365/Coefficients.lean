module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of logarithmic coefficients of inverse functions in certain classes of
   univalent functions", arXiv:2307.14365, https://arxiv.org/abs/2307.14365. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Bounded Turning of Order $\alpha$, Inverse Logarithmic Coefficients, and Hankel Determinant

This module formalizes Section 1 of Mandal and Ahamed (`arXiv:2307.14365`):

1. Functions of bounded turning of order $\alpha$ (`IsBoundedTurningOfOrder`), basic properties,
   equivalence at $\alpha = 0$ with `Complex.IsNoshiroWarschawski`, and the Carathéodory bridge
   `IsBoundedTurningOfOrder.isNormalizedCaratheodory`.
2. Fourth- and fifth-order Taylor coefficients of the local holomorphic inverse at the origin
   (`iteratedDeriv_four_localInv_zero_div_24`, `iteratedDeriv_five_localInv_zero_div_120`) and
   third- and fourth-order inverse logarithmic coefficients (`invLogCoeff_three`,
   `invLogCoeff_four`).
3. Hankel determinants (`hankelDet`, `hankelDet_two`) and the second Hankel determinant of
   inverse logarithmic coefficients (`hankel21InvLogCoeff`,
   `hankel21InvLogCoeff_eq_taylorCoeffZero`).
4. Rotational transformations `rotMap u f`, invariance of `IsNormalizedAnalytic`,
   `IsStarlikeOfOrder`, `IsConvexOfOrder`, `IsBoundedTurningOfOrder`, and
   `‖hankel21InvLogCoeff f‖`, together with unit rotation to real nonnegative first Carathéodory
   derivative (`exists_unit_rot_caratheodory_im_zero_re_nonneg`).

## Main declarations

- `IsBoundedTurningOfOrder`, `IsBoundedTurningOfOrder.isNormalizedCaratheodory`,
  `isBoundedTurningOfOrder_zero_iff_isNoshiroWarschawski`.
- `iteratedDeriv_four_localInv_zero_div_24`, `iteratedDeriv_five_localInv_zero_div_120`,
  `invLogCoeff_three`, `invLogCoeff_four`.
- `hankelDet`, `hankelDet_two`, `hankel21InvLogCoeff`, `hankel21InvLogCoeff_eq`,
  `hankel21InvLogCoeff_eq_taylorCoeffZero`.
- `rotMap`, `IsNormalizedAnalytic.rot`, `taylorCoeffZero_rotMap`,
  `norm_hankel21InvLogCoeff_rotMap`, `IsStarlikeOfOrder.rotMap`, `IsConvexOfOrder.rotMap`,
  `IsBoundedTurningOfOrder.rotMap`, `exists_unit_rot_caratheodory_im_zero_re_nonneg`.

## Source correspondence

In `main.tex` (Section 1):

- `\label{eq-1.4}`: `iteratedDeriv_four_localInv_zero_div_24`,
  `iteratedDeriv_five_localInv_zero_div_120`.
- `\label{eq-1.6}`: `invLogCoeff_three`, `invLogCoeff_four`.
- `\label{eq-1.9}`: `IsBoundedTurningOfOrder`, `isBoundedTurningOfOrder_def`,
  `isBoundedTurningOfOrder_iff`, `IsBoundedTurningOfOrder.isNormalizedAnalytic`,
  `IsBoundedTurningOfOrder.re_deriv_gt`, `IsBoundedTurningOfOrder.lt_one`,
  `IsBoundedTurningOfOrder.congr`, `isBoundedTurningOfOrder_id`,
  `not_isBoundedTurningOfOrder_const`, `isBoundedTurningOfOrder_zero_iff_isNoshiroWarschawski`,
  `IsBoundedTurningOfOrder.isNormalizedCaratheodory`.
- `\label{eq-1.10}`: `hankelDet`, `hankelDet_def`, `hankelDet_two`, `hankel21InvLogCoeff`,
  `hankel21InvLogCoeff_def`, `hankel21InvLogCoeff_eq`, `hankel21InvLogCoeff_eq_taylorCoeffZero`.

## Formalization Notes

None.
-/

public section

open Complex Metric Set Filter Topology

namespace Papers.arxiv_2307_14365

/-! ### Bounded turning of order $\alpha$ -/

section BoundedTurning

/-- The class $\mathcal{R}(\alpha)$ of functions of bounded turning of order `α` on
`Metric.ball (0 : ℂ) 1`: functions in `Complex.IsNormalizedAnalytic` satisfying
`α < (deriv f z).re` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsBoundedTurningOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z).re

/-- Definitional characterization of `IsBoundedTurningOfOrder`. -/
theorem isBoundedTurningOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsBoundedTurningOfOrder α f ↔
      Complex.IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z).re :=
  Iff.rfl

/-- Definitional characterization of `IsBoundedTurningOfOrder`. -/
@[simp, grind =]
theorem isBoundedTurningOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsBoundedTurningOfOrder α f ↔
      Complex.IsNormalizedAnalytic f ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (deriv f z).re :=
  Iff.rfl

/-- Every function in `IsBoundedTurningOfOrder α` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsBoundedTurningOfOrder.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) : Complex.IsNormalizedAnalytic f :=
  hf.1

/-- Every function in `IsBoundedTurningOfOrder α` satisfies `α < (deriv f z).re` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedTurningOfOrder.re_deriv_gt {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    α < (deriv f z).re :=
  hf.2 z hz

/-- Every function in `IsBoundedTurningOfOrder α` forces `α < 1` via evaluation at `0`. -/
theorem IsBoundedTurningOfOrder.lt_one {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) : α < 1 := by
  simpa [hf.isNormalizedAnalytic.deriv_zero] using hf.re_deriv_gt (mem_ball_self one_pos)

/-- Membership in `IsBoundedTurningOfOrder α` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsBoundedTurningOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsBoundedTurningOfOrder α f₂ := by
  refine ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ ?_⟩
  have hd : deriv f₁ z = deriv f₂ z :=
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  rw [← hd]
  exact hf.re_deriv_gt hz

/-- For every `α < 1`, the identity map belongs to `IsBoundedTurningOfOrder α`. -/
theorem isBoundedTurningOfOrder_id {α : ℝ} (hα : α < 1) : IsBoundedTurningOfOrder α id :=
  ⟨isNormalizedAnalytic_id, fun _ _ ↦ by simpa [deriv_id] using hα⟩

/-- No constant function belongs to `IsBoundedTurningOfOrder α`. -/
theorem not_isBoundedTurningOfOrder_const (α : ℝ) (c : ℂ) :
    ¬ IsBoundedTurningOfOrder α (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Bounded turning of order `0` coincides with the Noshiro–Warschawski class
`Complex.IsNoshiroWarschawski`. -/
theorem isBoundedTurningOfOrder_zero_iff_isNoshiroWarschawski {f : ℂ → ℂ} :
    IsBoundedTurningOfOrder 0 f ↔ Complex.IsNoshiroWarschawski f := by
  rw [isBoundedTurningOfOrder_iff, isNoshiroWarschawski_iff_deriv_re_pos]

/-- Every function `f` of bounded turning of order `α` yields a normalized Carathéodory
function `z ↦ (deriv f z - α) / (1 - α)`. -/
theorem IsBoundedTurningOfOrder.isNormalizedCaratheodory {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) :
    Complex.IsNormalizedCaratheodory (fun z ↦ (deriv f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hf.lt_one
  have hdiff : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨(hdiff.sub (differentiableOn_const _)).div_const _, fun z hz ↦ ?_⟩, ?_⟩
  · rw [div_ofReal_re, sub_re, ofReal_re]
    exact div_nonneg (sub_nonneg.mpr (hf.re_deriv_gt hz).le) h1α.le
  · simp only [hf.isNormalizedAnalytic.deriv_zero, ofReal_sub, ofReal_one]
    exact div_self (by exact_mod_cast h1α.ne')

end BoundedTurning

/-! ### Higher-order local inverse and inverse logarithmic coefficients -/

section InverseCoefficients

private lemma differentiableOn_iteratedDeriv {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n F) U := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

private lemma hasDerivAt_iteratedDeriv {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (z : ℂ) (hz : z ∈ U) (n : ℕ) :
    HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F z) z := by
  rw [iteratedDeriv_succ]
  exact ((differentiableOn_iteratedDeriv hU hF n).differentiableAt (hU.mem_nhds hz)).hasDerivAt

private lemma analyticAt_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (hg : Complex.IsLocalInverseAtZero f g) :
    AnalyticAt ℂ g 0 := by
  have han := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  have hg₀_an : AnalyticAt ℂ (han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd) 0 := by
    have := han.analyticAt_localInverse hd
    rwa [hf.map_zero] at this
  have hg₀_inv : Complex.IsLocalInverseAtZero f
      (han.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd) := by
    rw [isLocalInverseAtZero_iff]
    refine ⟨hg₀_an.differentiableAt, ?_, ?_⟩
    · simpa [HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image (han.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
    · have := han.hasStrictDerivAt.eventually_right_inverse hd
      rwa [hf.map_zero] at this
  exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

private lemma localInv_taylorCoeffs_four_five {f g : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (hg : Complex.IsLocalInverseAtZero f g) :
    taylorCoeffZero g 4 =
      -taylorCoeffZero f 4 + 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        5 * taylorCoeffZero f 2 ^ 3 ∧
    taylorCoeffZero g 5 =
      -taylorCoeffZero f 5 + 6 * taylorCoeffZero f 4 * taylorCoeffZero f 2 -
        21 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2 +
        3 * taylorCoeffZero f 3 ^ 2 + 14 * taylorCoeffZero f 2 ^ 4 := by
  obtain ⟨hg_diff0, hg0, hfg_ev⟩ := isLocalInverseAtZero_iff.mp hg
  have hgan := analyticAt_of_isLocalInverseAtZero hf hg
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hgan.eventually_analyticAt
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r) :=
    fun _ hz ↦ (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  have h0f : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0g : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr0
  have hd_f := hasDerivAt_iteratedDeriv isOpen_ball hf.differentiableOn
  have hd_g := hasDerivAt_iteratedDeriv isOpen_ball hg_diff
  have hg_mem1 : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    hg_diff0.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hg0]; exact h0f))
  have hg_memr : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Metric.ball (0 : ℂ) r :=
    isOpen_ball.mem_nhds h0g
  have hd1_ev : (fun w ↦ iteratedDeriv 1 f (g w) * iteratedDeriv 1 g w) =ᶠ[𝓝 (0 : ℂ)]
      fun _ ↦ 1 := by
    filter_upwards [hg_mem1, hg_memr, hfg_ev.eventuallyEq_nhds] with w hw1 hwr hev
    have hcomp := (hd_f (g w) hw1 0).comp w (hd_g w hwr 0)
    have hd := (hcomp.congr_of_eventuallyEq hev.symm).deriv.symm.trans (deriv_id w)
    simpa only [zero_add, iteratedDeriv_zero, iteratedDeriv_one] using hd
  have hd2_ev :
      (fun w ↦ iteratedDeriv 2 f (g w) * (iteratedDeriv 1 g w) ^ 2 +
        iteratedDeriv 1 f (g w) * iteratedDeriv 2 g w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hg_mem1, hg_memr, hd1_ev.eventuallyEq_nhds] with w hw1 hwr hev
    have h1 : HasDerivAt (fun x ↦ iteratedDeriv 1 f (g x))
        (iteratedDeriv 2 f (g w) * iteratedDeriv 1 g w) w := by
      simpa only [Function.comp_def, zero_add, iteratedDeriv_one] using
        (hd_f (g w) hw1 1).comp w (hd_g w hwr 0)
    have hEq := (h1.fun_mul (hd_g w hwr 1)).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const w (1 : ℂ)))
    linear_combination hEq
  have hd3_ev :
      (fun w ↦ iteratedDeriv 3 f (g w) * (iteratedDeriv 1 g w) ^ 3 +
        3 * iteratedDeriv 2 f (g w) * iteratedDeriv 1 g w * iteratedDeriv 2 g w +
        iteratedDeriv 1 f (g w) * iteratedDeriv 3 g w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hg_mem1, hg_memr, hd2_ev.eventuallyEq_nhds] with w hw1 hwr hev
    have hcomp : ∀ k : ℕ, HasDerivAt (fun x ↦ iteratedDeriv k f (g x))
        (iteratedDeriv (k + 1) f (g w) * iteratedDeriv 1 g w) w := fun k ↦ by
      simpa only [Function.comp_def, zero_add, iteratedDeriv_one] using
        (hd_f (g w) hw1 k).comp w (hd_g w hwr 0)
    have ht1 := (hcomp 2).fun_mul ((hd_g w hwr 1).fun_pow 2)
    have ht2 := (hcomp 1).fun_mul (hd_g w hwr 2)
    have hEq := (ht1.fun_add ht2).deriv.symm.trans (hev.deriv_eq.trans (deriv_const w (0 : ℂ)))
    simp only [Nat.cast_ofNat] at hEq
    linear_combination hEq
  have hd4_ev :
      (fun w ↦ iteratedDeriv 4 f (g w) * (iteratedDeriv 1 g w) ^ 4 +
        6 * iteratedDeriv 3 f (g w) * (iteratedDeriv 1 g w) ^ 2 * iteratedDeriv 2 g w +
        3 * iteratedDeriv 2 f (g w) * (iteratedDeriv 2 g w) ^ 2 +
        4 * iteratedDeriv 2 f (g w) * iteratedDeriv 1 g w * iteratedDeriv 3 g w +
        iteratedDeriv 1 f (g w) * iteratedDeriv 4 g w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hg_mem1, hg_memr, hd3_ev.eventuallyEq_nhds] with w hw1 hwr hev
    have hcomp : ∀ k : ℕ, HasDerivAt (fun x ↦ iteratedDeriv k f (g x))
        (iteratedDeriv (k + 1) f (g w) * iteratedDeriv 1 g w) w := fun k ↦ by
      simpa only [Function.comp_def, zero_add, iteratedDeriv_one] using
        (hd_f (g w) hw1 k).comp w (hd_g w hwr 0)
    have ht1 := (hcomp 3).fun_mul ((hd_g w hwr 1).fun_pow 3)
    have ht2 := (((hcomp 2).const_mul 3).fun_mul (hd_g w hwr 1)).fun_mul (hd_g w hwr 2)
    have ht3 := (hcomp 1).fun_mul (hd_g w hwr 3)
    have hEq := ((ht1.fun_add ht2).fun_add ht3).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const w (0 : ℂ)))
    simp only [Nat.cast_ofNat] at hEq
    linear_combination hEq
  have hg1 : iteratedDeriv 1 g 0 = 1 := by
    rw [iteratedDeriv_one]; exact hf.deriv_localInv_zero hg
  have hg2 : iteratedDeriv 2 g 0 = -iteratedDeriv 2 f 0 := by
    have h := hf.iteratedDeriv_two_localInv_zero_div_two hg
    linear_combination 2 * h
  have hg3 : iteratedDeriv 3 g 0 = 3 * (iteratedDeriv 2 f 0) ^ 2 - iteratedDeriv 3 f 0 := by
    have h := hf.iteratedDeriv_three_localInv_zero_div_six hg
    linear_combination 6 * h
  have hf1 : iteratedDeriv 1 f 0 = 1 := by
    rw [iteratedDeriv_one]; exact hf.deriv_zero
  have hg4_raw : iteratedDeriv 4 g 0 =
      -(iteratedDeriv 4 f 0 + 6 * iteratedDeriv 3 f 0 * iteratedDeriv 2 g 0 +
        3 * iteratedDeriv 2 f 0 * (iteratedDeriv 2 g 0) ^ 2 +
        4 * iteratedDeriv 2 f 0 * iteratedDeriv 3 g 0) := by
    have h0 := hd4_ev.self_of_nhds
    dsimp only at h0
    rw [hg0, hf1, hg1] at h0
    linear_combination h0
  have h5_deriv :
      HasDerivAt (fun w ↦ iteratedDeriv 4 f (g w) * (iteratedDeriv 1 g w) ^ 4 +
        6 * iteratedDeriv 3 f (g w) * (iteratedDeriv 1 g w) ^ 2 * iteratedDeriv 2 g w +
        3 * iteratedDeriv 2 f (g w) * (iteratedDeriv 2 g w) ^ 2 +
        4 * iteratedDeriv 2 f (g w) * iteratedDeriv 1 g w * iteratedDeriv 3 g w +
        iteratedDeriv 1 f (g w) * iteratedDeriv 4 g w)
      (iteratedDeriv 5 f (g 0) * iteratedDeriv 1 g 0 * (iteratedDeriv 1 g 0) ^ 4 +
        iteratedDeriv 4 f (g 0) * ((4 : ℂ) * (iteratedDeriv 1 g 0) ^ 3 * iteratedDeriv 2 g 0) +
        ((6 * iteratedDeriv 4 f (g 0) * iteratedDeriv 1 g 0 * (iteratedDeriv 1 g 0) ^ 2 +
          6 * iteratedDeriv 3 f (g 0) * ((2 : ℂ) * iteratedDeriv 1 g 0 * iteratedDeriv 2 g 0)) *
          iteratedDeriv 2 g 0 +
          6 * iteratedDeriv 3 f (g 0) * (iteratedDeriv 1 g 0) ^ 2 * iteratedDeriv 3 g 0) +
        (3 * iteratedDeriv 3 f (g 0) * iteratedDeriv 1 g 0 * (iteratedDeriv 2 g 0) ^ 2 +
          3 * iteratedDeriv 2 f (g 0) * ((2 : ℂ) * iteratedDeriv 2 g 0 * iteratedDeriv 3 g 0)) +
        ((4 * iteratedDeriv 3 f (g 0) * iteratedDeriv 1 g 0 * iteratedDeriv 1 g 0 +
          4 * iteratedDeriv 2 f (g 0) * iteratedDeriv 2 g 0) * iteratedDeriv 3 g 0 +
          4 * iteratedDeriv 2 f (g 0) * iteratedDeriv 1 g 0 * iteratedDeriv 4 g 0) +
        (iteratedDeriv 2 f (g 0) * iteratedDeriv 1 g 0 * iteratedDeriv 4 g 0 +
          iteratedDeriv 1 f (g 0) * iteratedDeriv 5 g 0)) 0 := by
    have hcomp : ∀ k : ℕ, HasDerivAt (fun w ↦ iteratedDeriv k f (g w))
        (iteratedDeriv (k + 1) f (g 0) * iteratedDeriv 1 g 0) 0 := fun k ↦ by
      have h0' : g 0 ∈ Metric.ball (0 : ℂ) 1 := by rw [hg0]; exact h0f
      have hc := (hd_f (g 0) h0' k).comp 0 (hd_g 0 h0g 0)
      change HasDerivAt (fun w ↦ iteratedDeriv k f (g w))
        (iteratedDeriv (k + 1) f (g 0) * iteratedDeriv (0 + 1) g 0) 0 at hc
      simpa only [iteratedDeriv_one, zero_add] using hc
    have ht1 := (hcomp 4).fun_mul ((hd_g 0 h0g 1).fun_pow 4)
    have ht2 := (((hcomp 3).const_mul 6).fun_mul ((hd_g 0 h0g 1).fun_pow 2)).fun_mul (hd_g 0 h0g 2)
    have ht3 := ((hcomp 2).const_mul 3).fun_mul ((hd_g 0 h0g 2).fun_pow 2)
    have ht4 := (((hcomp 2).const_mul 4).fun_mul (hd_g 0 h0g 1)).fun_mul (hd_g 0 h0g 3)
    have ht5 := (hcomp 1).fun_mul (hd_g 0 h0g 4)
    have hsum := (((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5
    simpa only [Nat.cast_ofNat, pow_one, Nat.reduceSub, Nat.reduceAdd] using
      hsum.congr_deriv (by ring)
  have hg5_raw : iteratedDeriv 5 g 0 =
      -(iteratedDeriv 5 f 0 + 10 * iteratedDeriv 4 f 0 * iteratedDeriv 2 g 0 +
        15 * iteratedDeriv 3 f 0 * (iteratedDeriv 2 g 0) ^ 2 +
        10 * iteratedDeriv 3 f 0 * iteratedDeriv 3 g 0 +
        10 * iteratedDeriv 2 f 0 * iteratedDeriv 2 g 0 * iteratedDeriv 3 g 0 +
        5 * iteratedDeriv 2 f 0 * iteratedDeriv 4 g 0) := by
    have hEq := h5_deriv.deriv.symm.trans (hd4_ev.deriv_eq.trans (deriv_const (0 : ℂ) 0))
    rw [hg0, hf1, hg1] at hEq
    linear_combination hEq
  refine ⟨?_, ?_⟩
  · simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    rw [hg4_raw, hg2, hg3]
    ring
  · simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    rw [hg5_raw, hg4_raw, hg2, hg3]
    ring

/-- Fourth Taylor coefficient at `0` of any local holomorphic inverse `g` of `f`. -/
theorem iteratedDeriv_four_localInv_zero_div_24 {f g : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (hg : Complex.IsLocalInverseAtZero f g) :
    taylorCoeffZero g 4 =
      -taylorCoeffZero f 4 + 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        5 * taylorCoeffZero f 2 ^ 3 :=
  (localInv_taylorCoeffs_four_five hf hg).1

/-- Fifth Taylor coefficient at `0` of any local holomorphic inverse `g` of `f`. -/
theorem iteratedDeriv_five_localInv_zero_div_120 {f g : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) (hg : Complex.IsLocalInverseAtZero f g) :
    taylorCoeffZero g 5 =
      -taylorCoeffZero f 5 + 6 * taylorCoeffZero f 4 * taylorCoeffZero f 2 -
        21 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2 +
        3 * taylorCoeffZero f 3 ^ 2 + 14 * taylorCoeffZero f 2 ^ 4 :=
  (localInv_taylorCoeffs_four_five hf hg).2

private lemma logCoeff_three_four_of_analyticAt {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) (hg' : deriv g 0 = 1) :
    logCoeff g 3 =
      (1 / 2 : ℂ) *
        (taylorCoeffZero g 4 - taylorCoeffZero g 2 * taylorCoeffZero g 3 +
          (1 / 3 : ℂ) * taylorCoeffZero g 2 ^ 3) ∧
    logCoeff g 4 =
      (1 / 2 : ℂ) *
        (taylorCoeffZero g 5 - taylorCoeffZero g 4 * taylorCoeffZero g 2 +
          taylorCoeffZero g 3 * taylorCoeffZero g 2 ^ 2 -
          (1 / 2 : ℂ) * taylorCoeffZero g 3 ^ 2 -
          (1 / 4 : ℂ) * taylorCoeffZero g 2 ^ 4) := by
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  set q : ℂ → ℂ := dslope g 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr0
  have hq : DifferentiableOn ℂ q (Metric.ball 0 r) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr
      fun _ hz ↦ (hball (Metric.mem_ball.mp hz)).differentiableAt.differentiableWithinAt
  have hq0 : q 0 = 1 := by simp [q, dslope_same, hg']
  have hd_q := hasDerivAt_iteratedDeriv isOpen_ball hq
  have hq_at : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt q (iteratedDeriv 1 q z) z := fun z hz ↦ by
    simpa only [iteratedDeriv_zero] using hd_q z hz 0
  have hg_eq : g = fun z ↦ z * q z := funext fun z ↦ by
    have h1 := sub_smul_dslope g 0 z
    rw [sub_zero, smul_eq_mul, hg0, sub_zero] at h1
    exact h1.symm
  have hd1 : iteratedDeriv 1 g =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z + z * iteratedDeriv 1 q z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h := (hasDerivAt_id' z).fun_mul (hq_at z hz)
    have hd_eq : deriv g z = deriv (fun w ↦ w * q w) z := congrFun (congrArg deriv hg_eq) z
    rw [iteratedDeriv_one, hd_eq, h.deriv]
    ring
  have hd2 : iteratedDeriv 2 g =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 2 * iteratedDeriv 1 q z + z * iteratedDeriv 2 q z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1.eventuallyEq_nhds] with z hz hev
    have hR := (hq_at z hz).fun_add ((hasDerivAt_id' z).fun_mul (hd_q z hz 1))
    rw [iteratedDeriv_succ, hev.deriv_eq, hR.deriv]
    ring
  have hd3 : iteratedDeriv 3 g =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 3 * iteratedDeriv 2 q z + z * iteratedDeriv 3 q z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd2.eventuallyEq_nhds] with z hz hev
    have hR := ((hd_q z hz 1).const_mul 2).fun_add ((hasDerivAt_id' z).fun_mul (hd_q z hz 2))
    rw [iteratedDeriv_succ, hev.deriv_eq, hR.deriv]
    ring
  have hd4 : iteratedDeriv 4 g =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ 4 * iteratedDeriv 3 q z + z * iteratedDeriv 4 q z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd3.eventuallyEq_nhds] with z hz hev
    have hR := ((hd_q z hz 2).const_mul 3).fun_add ((hasDerivAt_id' z).fun_mul (hd_q z hz 3))
    rw [iteratedDeriv_succ, hev.deriv_eq, hR.deriv]
    ring
  have hq1_0 : iteratedDeriv 1 q 0 = taylorCoeffZero g 2 := by
    have h := hd2.self_of_nhds
    simp only [zero_mul, add_zero] at h
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    rw [h]
    ring
  have hq2_0 : iteratedDeriv 2 q 0 = 2 * taylorCoeffZero g 3 := by
    have h := hd3.self_of_nhds
    simp only [zero_mul, add_zero] at h
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    rw [h]
    ring
  have hq3_0 : iteratedDeriv 3 q 0 = 6 * taylorCoeffZero g 4 := by
    have h := hd4.self_of_nhds
    simp only [zero_mul, add_zero] at h
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    rw [h]
    ring
  have hq4_0 : iteratedDeriv 4 q 0 = 24 * taylorCoeffZero g 5 := by
    have hR0 := ((hd_q 0 h0 3).const_mul 4).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd_q 0 h0 4))
    have h4g : iteratedDeriv 5 g 0 = deriv (iteratedDeriv 4 g) 0 := by rw [iteratedDeriv_succ]
    have hEq := h4g.trans (hd4.deriv_eq.trans hR0.deriv)
    simp only [one_mul, zero_mul, add_zero] at hEq
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    rw [hEq]
    ring
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have hslit_ev : ∀ᶠ z in 𝓝 (0 : ℂ), q z ∈ Complex.slitPlane :=
    (hq_at 0 h0).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by rw [hq0]; exact Complex.one_mem_slitPlane))
  have hL_diff_ev : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ L z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hslit_ev] with z hz hslit
    exact (((Complex.hasDerivAt_log hslit).comp z (hq_at z hz)).const_mul
      (1 / 2 : ℂ)).differentiableAt
  obtain ⟨rL, hrL0, hLball⟩ := Metric.eventually_nhds_iff.mp hL_diff_ev
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 rL) :=
    fun _ hz ↦ (hLball (Metric.mem_ball.mp hz)).differentiableWithinAt
  have hd_L := hasDerivAt_iteratedDeriv isOpen_ball hL_diff
  have h0L : (0 : ℂ) ∈ Metric.ball (0 : ℂ) rL := mem_ball_self hrL0
  have hL_ode0 : (fun z ↦ 2 * iteratedDeriv 1 L z * q z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ iteratedDeriv 1 q z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hslit_ev] with z hz hslit
    have hq_ne : q z ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hLd := ((Complex.hasDerivAt_log hslit).comp z (hq_at z hz)).const_mul (1 / 2 : ℂ)
    have hLd' : deriv L z = (1 / 2 : ℂ) * ((q z)⁻¹ * iteratedDeriv 1 q z) := hLd.deriv
    rw [iteratedDeriv_one, hLd']
    field_simp [hq_ne]
  have hL_ode1 :
      (fun z ↦ 2 * iteratedDeriv 2 L z * q z + 2 * iteratedDeriv 1 L z * iteratedDeriv 1 q z)
        =ᶠ[𝓝 (0 : ℂ)] fun z ↦ iteratedDeriv 2 q z := by
    filter_upwards [isOpen_ball.mem_nhds h0, isOpen_ball.mem_nhds h0L,
      hL_ode0.eventuallyEq_nhds] with z hz hzL hev
    have hL := ((hd_L z hzL 1).const_mul 2).fun_mul (hq_at z hz)
    have hEq := hL.deriv.symm.trans (hev.deriv_eq.trans (hd_q z hz 1).deriv)
    linear_combination hEq
  have hL_ode2 :
      (fun z ↦ 2 * iteratedDeriv 3 L z * q z + 4 * iteratedDeriv 2 L z * iteratedDeriv 1 q z +
        2 * iteratedDeriv 1 L z * iteratedDeriv 2 q z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ iteratedDeriv 3 q z := by
    filter_upwards [isOpen_ball.mem_nhds h0, isOpen_ball.mem_nhds h0L,
      hL_ode1.eventuallyEq_nhds] with z hz hzL hev
    have ht1 := ((hd_L z hzL 2).const_mul 2).fun_mul (hq_at z hz)
    have ht2 := ((hd_L z hzL 1).const_mul 2).fun_mul (hd_q z hz 1)
    have hEq := (ht1.fun_add ht2).deriv.symm.trans (hev.deriv_eq.trans (hd_q z hz 2).deriv)
    linear_combination hEq
  have hL1_0 : iteratedDeriv 1 L 0 = (1 / 2 : ℂ) * taylorCoeffZero g 2 := by
    have h := hL_ode0.self_of_nhds
    dsimp only at h
    rw [hq0, hq1_0] at h
    linear_combination h / 2
  have hL2_0 : iteratedDeriv 2 L 0 =
      taylorCoeffZero g 3 - (1 / 2 : ℂ) * taylorCoeffZero g 2 ^ 2 := by
    have h := hL_ode1.self_of_nhds
    dsimp only at h
    rw [hq0, hq1_0, hq2_0, hL1_0] at h
    linear_combination h / 2
  have hL3_0 : iteratedDeriv 3 L 0 =
      3 * taylorCoeffZero g 4 - 3 * taylorCoeffZero g 2 * taylorCoeffZero g 3 +
        taylorCoeffZero g 2 ^ 3 := by
    have h := hL_ode2.self_of_nhds
    dsimp only at h
    rw [hq0, hq1_0, hq2_0, hq3_0, hL1_0, hL2_0] at h
    linear_combination h / 2
  have hL4_0 : iteratedDeriv 4 L 0 =
      12 * taylorCoeffZero g 5 - 12 * taylorCoeffZero g 4 * taylorCoeffZero g 2 +
        12 * taylorCoeffZero g 3 * taylorCoeffZero g 2 ^ 2 -
        6 * taylorCoeffZero g 3 ^ 2 - 3 * taylorCoeffZero g 2 ^ 4 := by
    have ht1 := ((hd_L 0 h0L 3).const_mul 2).fun_mul (hq_at 0 h0)
    have ht2 := ((hd_L 0 h0L 2).const_mul 4).fun_mul (hd_q 0 h0 1)
    have ht3 := ((hd_L 0 h0L 1).const_mul 2).fun_mul (hd_q 0 h0 2)
    have hEq := ((ht1.fun_add ht2).fun_add ht3).deriv.symm.trans
      (hL_ode2.deriv_eq.trans (hd_q 0 h0 3).deriv)
    rw [hq0, hq1_0, hq2_0, hq3_0, hq4_0, hL1_0, hL2_0, hL3_0] at hEq
    linear_combination hEq / 2
  refine ⟨?_, ?_⟩
  · rw [logCoeff_def]
    change iteratedDeriv 3 L 0 / (Nat.factorial 3 : ℂ) = _
    simp only [Nat.factorial]
    push_cast
    rw [hL3_0]
    ring
  · rw [logCoeff_def]
    change iteratedDeriv 4 L 0 / (Nat.factorial 4 : ℂ) = _
    simp only [Nat.factorial]
    push_cast
    rw [hL4_0]
    ring

/-- Third inverse logarithmic coefficient $\Gamma_3(f)$ for `Complex.IsNormalizedAnalytic f`. -/
theorem invLogCoeff_three {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.invLogCoeff f 3 =
      -(1 / 2 : ℂ) *
        (taylorCoeffZero f 4 - 4 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
          (10 / 3 : ℂ) * taylorCoeffZero f 2 ^ 3) := by
  have hs := hf.localInvZero_spec
  have hgs0 : localInvZero f 0 = 0 := (isLocalInverseAtZero_iff.mp hs).2.1
  have hg2 : taylorCoeffZero (localInvZero f) 2 = -taylorCoeffZero f 2 := by
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    exact hf.iteratedDeriv_two_localInv_zero_div_two hs
  have hg3 : taylorCoeffZero (localInvZero f) 3 =
      2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 := by
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    exact hf.iteratedDeriv_three_localInv_zero_div_six hs
  rw [invLogCoeff_def,
    (logCoeff_three_four_of_analyticAt (analyticAt_of_isLocalInverseAtZero hf hs)
      hgs0 (hf.deriv_localInv_zero hs)).1,
    hg2, hg3, iteratedDeriv_four_localInv_zero_div_24 hf hs]
  ring

/-- Fourth inverse logarithmic coefficient $\Gamma_4(f)$ for `Complex.IsNormalizedAnalytic f`. -/
theorem invLogCoeff_four {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.invLogCoeff f 4 =
      -(1 / 2 : ℂ) *
        (taylorCoeffZero f 5 - 5 * taylorCoeffZero f 4 * taylorCoeffZero f 2 +
          15 * taylorCoeffZero f 3 * taylorCoeffZero f 2 ^ 2 -
          (5 / 2 : ℂ) * taylorCoeffZero f 3 ^ 2 -
          (35 / 4 : ℂ) * taylorCoeffZero f 2 ^ 4) := by
  have hs := hf.localInvZero_spec
  have hgs0 : localInvZero f 0 = 0 := (isLocalInverseAtZero_iff.mp hs).2.1
  have hg2 : taylorCoeffZero (localInvZero f) 2 = -taylorCoeffZero f 2 := by
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    exact hf.iteratedDeriv_two_localInv_zero_div_two hs
  have hg3 : taylorCoeffZero (localInvZero f) 3 =
      2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 := by
    simp only [taylorCoeffZero_def, Nat.factorial]
    push_cast
    exact hf.iteratedDeriv_three_localInv_zero_div_six hs
  rw [invLogCoeff_def,
    (logCoeff_three_four_of_analyticAt (analyticAt_of_isLocalInverseAtZero hf hs)
      hgs0 (hf.deriv_localInv_zero hs)).2,
    hg2, hg3, iteratedDeriv_four_localInv_zero_div_24 hf hs,
    iteratedDeriv_five_localInv_zero_div_120 hf hs]
  ring

end InverseCoefficients

/-! ### Hankel determinants and $H_{2,1}(F_{f^{-1}}/2)$ -/

section HankelDeterminant

/-- The $q \times q$ Hankel determinant $H_{q,n}(a)$ formed from the sequence `a : ℕ → ℂ`
starting at index `n`. -/
noncomputable def hankelDet (a : ℕ → ℂ) (q n : ℕ) : ℂ :=
  (Matrix.of fun i j : Fin q ↦ a (n + i.1 + j.1)).det

/-- Definitional formula for `hankelDet`. -/
theorem hankelDet_def (a : ℕ → ℂ) (q n : ℕ) :
    hankelDet a q n = (Matrix.of fun i j : Fin q ↦ a (n + i.1 + j.1)).det := by
  rw [hankelDet]

/-- Closed-form evaluation of the $2 \times 2$ Hankel determinant `hankelDet a 2 n`. -/
theorem hankelDet_two (a : ℕ → ℂ) (n : ℕ) :
    hankelDet a 2 n = a n * a (n + 2) - a (n + 1) ^ 2 := by
  rw [hankelDet_def, Matrix.det_fin_two]
  simp [Nat.add_assoc]
  ring

/-- The second Hankel determinant $H_{2,1}(F_{f^{-1}}/2)$ of the inverse logarithmic
coefficients of `f`. -/
noncomputable def hankel21InvLogCoeff (f : ℂ → ℂ) : ℂ :=
  hankelDet (Complex.invLogCoeff f) 2 1

/-- Definitional formula for `hankel21InvLogCoeff`. -/
theorem hankel21InvLogCoeff_def (f : ℂ → ℂ) :
    hankel21InvLogCoeff f = hankelDet (Complex.invLogCoeff f) 2 1 := by
  rw [hankel21InvLogCoeff]

/-- Expansion of `hankel21InvLogCoeff f` as $\Gamma_1(f)\Gamma_3(f) - \Gamma_2(f)^2$. -/
theorem hankel21InvLogCoeff_eq (f : ℂ → ℂ) :
    hankel21InvLogCoeff f =
      Complex.invLogCoeff f 1 * Complex.invLogCoeff f 3 - (Complex.invLogCoeff f 2) ^ 2 := by
  rw [hankel21InvLogCoeff_def, hankelDet_two]

/-- Expression of `hankel21InvLogCoeff f` in terms of the Taylor coefficients `a₂, a₃, a₄` of
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem hankel21InvLogCoeff_eq_taylorCoeffZero {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    hankel21InvLogCoeff f =
      (1 / 48 : ℂ) *
        (13 * taylorCoeffZero f 2 ^ 4 - 12 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
          12 * taylorCoeffZero f 3 ^ 2 + 12 * taylorCoeffZero f 2 * taylorCoeffZero f 4) := by
  rw [hankel21InvLogCoeff_eq, hf.invLogCoeff_one, hf.invLogCoeff_two, invLogCoeff_three hf]
  simp only [taylorCoeffZero_def, Nat.factorial]
  push_cast
  ring

end HankelDeterminant

/-! ### Rotational invariance and real-first-coefficient normalization -/

section RotationalInvariance

/-- Rotational conjugation $f_u(z) = u^{-1} f(u z)$ for `u : ℂ`. -/
noncomputable def rotMap (u : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  u⁻¹ * f (u * z)

/-- Definitional formula for `rotMap u f`. -/
theorem rotMap_def (u : ℂ) (f : ℂ → ℂ) :
    rotMap u f = fun z ↦ u⁻¹ * f (u * z) :=
  funext fun _ ↦ by rw [rotMap]

/-- Pointwise evaluation formula for `rotMap`. -/
@[simp, grind =]
theorem rotMap_apply (u : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    rotMap u f z = u⁻¹ * f (u * z) := by
  rw [rotMap]

private lemma mapsTo_mul_ball_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    Set.MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma ne_zero_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hu
  exact zero_ne_one hu

private lemma deriv_comp_mul_const (u : ℂ) (g : ℂ → ℂ) (z : ℂ) :
    deriv (fun w ↦ g (u * w)) z = u * deriv g (u * z) := by
  by_cases hu0 : u = 0
  · subst hu0
    simp
  · by_cases hg : DifferentiableAt ℂ g (u * z)
    · have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
        simpa using (hasDerivAt_id z).const_mul u
      have hcomp : HasDerivAt (fun w ↦ g (u * w)) (deriv g (u * z) * u) z :=
        hg.hasDerivAt.comp z hlin
      rw [hcomp.deriv, mul_comm]
    · have hnot : ¬ DifferentiableAt ℂ (fun w ↦ g (u * w)) z := fun hcomp ↦ by
        have hcomp' : DifferentiableAt ℂ ((fun w ↦ g (u * w)) ∘ fun w ↦ u⁻¹ * w) (u * z) := by
          have hz' : u⁻¹ * (u * z) = z := inv_mul_cancel_left₀ hu0 z
          rw [← hz'] at hcomp
          exact hcomp.comp (u * z) (differentiableAt_id.const_mul u⁻¹)
        have hfun : ((fun w ↦ g (u * w)) ∘ fun w ↦ u⁻¹ * w) = g :=
          funext fun w ↦ by simp [mul_inv_cancel_left₀ hu0]
        rw [hfun] at hcomp'
        exact hg hcomp'
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hg, mul_zero]

private lemma iteratedDeriv_comp_mul_const (u : ℂ) (g : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w ↦ g (u * w)) z = u ^ n * iteratedDeriv n g (u * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun w ↦ g (u * w)) = fun w ↦ u ^ n * iteratedDeriv n g (u * w) :=
      funext ih
    rw [hfun, deriv_const_mul_field, deriv_comp_mul_const, pow_succ]
    ring

/-- The normalized analytic class `Complex.IsNormalizedAnalytic` is invariant under unit
rotations `rotMap u` (`‖u‖ = 1`). -/
theorem IsNormalizedAnalytic.rot {u : ℂ} (hu : ‖u‖ = 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) : Complex.IsNormalizedAnalytic (rotMap u f) := by
  have hu0 := ne_zero_of_norm_eq_one hu
  rw [isNormalizedAnalytic_iff]
  refine ⟨(differentiableOn_const u⁻¹).mul
      (hf.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id)
        (mapsTo_mul_ball_of_norm_eq_one hu)),
    by simp [hf.map_zero], ?_⟩
  rw [rotMap_def, deriv_const_mul_field, deriv_comp_mul_const, mul_zero, hf.deriv_zero]
  field_simp [hu0]

/-- Action of `rotMap u` (`u ≠ 0`) on the `n`-th Taylor coefficient at `0` for `1 ≤ n`. -/
theorem taylorCoeffZero_rotMap {u : ℂ} (hu : u ≠ 0) (f : ℂ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (rotMap u f) n = u ^ (n - 1) * taylorCoeffZero f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  simp only [taylorCoeffZero_def, rotMap_def, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_mul_const, mul_zero, Nat.add_sub_cancel, pow_succ]
  field_simp [hu]

/-- Rotational invariance of the modulus `‖hankel21InvLogCoeff f‖` under `rotMap u`
(`‖u‖ = 1`). -/
theorem norm_hankel21InvLogCoeff_rotMap {u : ℂ} (hu : ‖u‖ = 1) {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    ‖hankel21InvLogCoeff (rotMap u f)‖ = ‖hankel21InvLogCoeff f‖ := by
  have hu0 := ne_zero_of_norm_eq_one hu
  have hrot := IsNormalizedAnalytic.rot hu hf
  have ha2 : taylorCoeffZero (rotMap u f) 2 = u * taylorCoeffZero f 2 := by
    simpa using taylorCoeffZero_rotMap hu0 f (n := 2) (by decide)
  have ha3 : taylorCoeffZero (rotMap u f) 3 = u ^ 2 * taylorCoeffZero f 3 := by
    simpa using taylorCoeffZero_rotMap hu0 f (n := 3) (by decide)
  have ha4 : taylorCoeffZero (rotMap u f) 4 = u ^ 3 * taylorCoeffZero f 4 := by
    simpa using taylorCoeffZero_rotMap hu0 f (n := 4) (by decide)
  have heq : hankel21InvLogCoeff (rotMap u f) = u ^ 4 * hankel21InvLogCoeff f := by
    rw [hankel21InvLogCoeff_eq_taylorCoeffZero hrot, hankel21InvLogCoeff_eq_taylorCoeffZero hf,
      ha2, ha3, ha4]
    ring
  rw [heq, norm_mul, norm_pow, hu, one_pow, one_mul]

/-- The class `Complex.IsStarlikeOfOrder α` is invariant under unit rotations `rotMap u`
(`‖u‖ = 1`). -/
theorem IsStarlikeOfOrder.rotMap {α : ℝ} {f : ℂ → ℂ} (hf : Complex.IsStarlikeOfOrder α f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.IsStarlikeOfOrder α (Papers.arxiv_2307_14365.rotMap u f) := by
  have hu0 := ne_zero_of_norm_eq_one hu
  have hmaps := mapsTo_mul_ball_of_norm_eq_one hu
  have hnorm : Complex.IsNormalizedAnalytic (Papers.arxiv_2307_14365.rotMap u f) :=
    IsNormalizedAnalytic.rot hu (isNormalizedHolomorphicOn_ball_iff.mp hf.1)
  have hdslope : dslope (Papers.arxiv_2307_14365.rotMap u f) 0 = fun z ↦ dslope f 0 (u * z) := by
    ext z
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hnorm.deriv_zero, mul_zero, dslope_same, hf.1.2.2]
    · have huz : u * z ≠ 0 := mul_ne_zero hu0 hz0
      rw [dslope_of_ne _ hz0, dslope_of_ne _ huz, slope_def_field, slope_def_field,
        hnorm.map_zero, hf.1.2.1, sub_zero, sub_zero, sub_zero, sub_zero, rotMap_def]
      field_simp [hu0, hz0]
  rw [isStarlikeOfOrder_iff]
  refine ⟨isNormalizedHolomorphicOn_ball_iff.mpr hnorm,
    fun z hz ↦ by rw [hdslope]; exact hf.2.1 (u * z) (hmaps hz), fun z hz ↦ ?_⟩
  have hlog : logDerivNormalized (Papers.arxiv_2307_14365.rotMap u f) z =
      logDerivNormalized f (u * z) := by
    rw [logDerivNormalized_def, logDerivNormalized_def, hdslope, deriv_comp_mul_const]
    dsimp only
    ring
  rw [hlog]
  exact hf.2.2 (u * z) (hmaps hz)

/-- The class `Complex.IsConvexOfOrder α` is invariant under unit rotations `rotMap u`
(`‖u‖ = 1`). -/
theorem IsConvexOfOrder.rotMap {α : ℝ} {f : ℂ → ℂ} (hf : Complex.IsConvexOfOrder α f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.IsConvexOfOrder α (Papers.arxiv_2307_14365.rotMap u f) := by
  have hu0 := ne_zero_of_norm_eq_one hu
  have hmaps := mapsTo_mul_ball_of_norm_eq_one hu
  have hd1 : deriv (Papers.arxiv_2307_14365.rotMap u f) = fun z ↦ deriv f (u * z) := by
    ext z
    rw [rotMap_def, deriv_const_mul_field, deriv_comp_mul_const]
    field_simp [hu0]
  have hd2 : deriv (deriv (Papers.arxiv_2307_14365.rotMap u f)) =
      fun z ↦ u * deriv (deriv f) (u * z) := by
    ext z
    rw [hd1, deriv_comp_mul_const]
  rw [isConvexOfOrder_iff]
  refine ⟨IsNormalizedAnalytic.rot hu hf.isNormalizedAnalytic,
    fun z hz ↦ by rw [hd1]; exact hf.deriv_ne_zero (hmaps hz), fun z hz ↦ ?_⟩
  have hre : 1 + z * deriv (deriv (Papers.arxiv_2307_14365.rotMap u f)) z /
      deriv (Papers.arxiv_2307_14365.rotMap u f) z =
      1 + (u * z) * deriv (deriv f) (u * z) / deriv f (u * z) := by
    rw [hd2, hd1]
    dsimp only
    ring
  rw [hre]
  exact hf.re_one_add_mul_deriv_div_gt (hmaps hz)

/-- The class `IsBoundedTurningOfOrder α` is invariant under unit rotations `rotMap u`
(`‖u‖ = 1`). -/
theorem IsBoundedTurningOfOrder.rotMap {α : ℝ} {f : ℂ → ℂ}
    (hf : IsBoundedTurningOfOrder α f) {u : ℂ} (hu : ‖u‖ = 1) :
    IsBoundedTurningOfOrder α (Papers.arxiv_2307_14365.rotMap u f) := by
  have hu0 := ne_zero_of_norm_eq_one hu
  have hmaps := mapsTo_mul_ball_of_norm_eq_one hu
  refine ⟨IsNormalizedAnalytic.rot hu hf.isNormalizedAnalytic, fun z hz ↦ ?_⟩
  have hd : deriv (Papers.arxiv_2307_14365.rotMap u f) z = deriv f (u * z) := by
    rw [rotMap_def, deriv_const_mul_field, deriv_comp_mul_const]
    field_simp [hu0]
  rw [hd]
  exact hf.re_deriv_gt (hmaps hz)

/-- Every normalized Carathéodory function `p` can be rotated by a unimodular scalar `u`
(`‖u‖ = 1`) so that `deriv (fun z ↦ p (u * z)) 0` is real and nonnegative. -/
theorem exists_unit_rot_caratheodory_im_zero_re_nonneg {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      (deriv (fun z ↦ p (u * z)) 0).im = 0 ∧
      0 ≤ (deriv (fun z ↦ p (u * z)) 0).re := by
  by_cases hc : deriv p 0 = 0
  · refine ⟨1, norm_one, ?_, ?_⟩
    · simp [hc]
    · simp [hc]
  · have hnorm_ne : ‖deriv p 0‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    let u : ℂ := starRingEnd ℂ (deriv p 0) / (‖deriv p 0‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self hnorm_ne]
    have hmul : u * deriv p 0 = (‖deriv p 0‖ : ℂ) := by
      dsimp only [u]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hnorm_ne)]
    refine ⟨u, hu_norm, ?_, ?_⟩
    · rw [hp.deriv_comp_mul_zero, hmul, Complex.ofReal_im]
    · rw [hp.deriv_comp_mul_zero, hmul, Complex.ofReal_re]
      exact norm_nonneg _

end RotationalInvariance

end Papers.arxiv_2307_14365
