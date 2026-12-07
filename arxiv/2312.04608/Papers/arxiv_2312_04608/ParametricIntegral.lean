module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. L. Freitas,
   "Solution of the Basel problem using the Feynman integral trick", arXiv:2312.04608 (v2),
   https://arxiv.org/abs/2312.04608. Original paper copyright (c) 2023 F. L. Freitas,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Parametric Feynman Integral for the Basel Problem

This file formalizes the parametric integral core of F. L. Freitas,
*"Solution of the Basel problem using the Feynman integral trick"* (`arXiv:2312.04608v2`,
Section 2, lines 41–136). Introducing the parameter $\alpha \in [-2, 2]$ into
$$I(\alpha) = \int_0^\infty \ln(1 + \alpha e^{-x} + e^{-2x}) \, \mathrm{d}x,$$
we establish integrability across $[-2, 2]$ and continuity on $[-2, 2]$, differentiate under the
integral sign on $(-2, 2)$, change variables $u = e^{-x}$ to reduce $I'(\alpha)$ to the rational
integral $\int_0^1 (1 + \alpha x + x^2)^{-1} \, \mathrm{d}x$, evaluate that integral via
completing the square, the principal-branch $\arctan$ difference identity, and the half-angle
tangent identity to obtain $I(\alpha) = -\tfrac{1}{2} \arccos(\alpha / 2)^2 + c$ on $[-2, 2]$,
and determine $c = \pi^2 / 6$ from the functional symmetry $I(2) = 4 I(0)$. Specializing to
$\alpha = -2$ yields $\int_0^\infty \ln(1 - e^{-x}) \, \mathrm{d}x = -\pi^2 / 6$ from scratch,
without importing any zeta-value or polylogarithm evaluations.

## Main declarations

* `Real.feynmanBaselIntegral`: the parametric integral
  $I(\alpha) = \int_0^\infty \ln(1 + \alpha e^{-x} + e^{-2x}) \, \mathrm{d}x$.
* `Real.feynmanBaselIntegral_def`: unfolding equation for `Real.feynmanBaselIntegral`.
* `Real.one_add_mul_exp_neg_add_exp_neg_two_mul_pos`: positivity of
  $1 + \alpha e^{-x} + e^{-2x}$ for $\alpha \ge -2$ and $x > 0$.
* `Real.one_sub_sq_div_four_pos` and `Real.one_sub_sq_div_four_le_one_add_mul_add_sq`: uniform
  completing-the-square lower bound $0 < 1 - \alpha^2 / 4 \le 1 + \alpha u + u^2$ for
  $\alpha \in (-2, 2)$ and $u \in \mathbb{R}$.
* `Real.one_add_mul_exp_neg_add_exp_neg_two_mul_pos_of_mem_Ioo`: uniform integrand positivity on
  $\mathbb{R}$ when $\alpha \in (-2, 2)$.
* `Real.integrableOn_log_one_sub_exp_neg`, `Real.integrableOn_log_one_add_exp_neg`, and
  `Real.integrableOn_log_one_add_mul_exp_neg_add_exp_neg_two_mul`: integrability of
  $\ln(1 \mp e^{-x})$ and $\ln(1 + \alpha e^{-x} + e^{-2x})$ on $(0, \infty)$ for all
  $\alpha \in [-2, 2]$.
* `Real.continuousOn_feynmanBaselIntegral`: continuity of $I(\alpha)$ on $[-2, 2]$.
* `Real.hasDerivAt_feynmanBaselIntegral`: differentiation under the integral sign on $(-2, 2)$.
* `Real.integrableOn_Ioi_exp_neg_div`,
  `Real.intervalIntegrable_one_div_one_add_mul_add_sq`,
  `Real.integral_Ioi_exp_neg_div_eq_intervalIntegral`, and
  `Real.hasDerivAt_feynmanBaselIntegral_intervalIntegral`: integrability for $\alpha > -2$ and
  change of variables $u = e^{-x}$ to $\int_0^1 (1 + \alpha u + u^2)^{-1} \, \mathrm{d}u$.
* `Real.hasDerivAt_two_div_sqrt_mul_arctan` and `Real.intervalIntegral_one_div_quad`: evaluation
  of $\int_0^1 (1 + \alpha x + x^2)^{-1} \, \mathrm{d}x$ via completing the square.
* `Real.arctan_sub_arctan`, `Real.arctan_two_sub_arctan_neg_two_ne`,
  `Real.two_div_sqrt_mul_arctan_sub_eq`, and `Real.hasDerivAt_feynmanBaselIntegral_arctan_sqrt`:
  principal-branch $\arctan$ difference formula (with branch sharpness witness) and simplification
  to $\tfrac{2}{\sqrt{4 - \alpha^2}} \arctan\sqrt{(2 - \alpha) / (2 + \alpha)}$.
* `Real.sqrt_one_sub_cos_div_one_add_cos_eq_sqrt_sin_cos_half`,
  `Real.sqrt_one_sub_cos_div_one_add_cos_eq_abs_tan`,
  `Real.sqrt_one_sub_cos_div_one_add_cos`,
  `Real.sqrt_one_sub_cos_div_one_add_cos_neg_pi_div_two_ne`,
  `Real.arctan_sqrt_two_sub_div_two_add`, and `Real.hasDerivAt_neg_half_arccos_div_two_sq`:
  half-angle reduction (with sign-condition counterexample) and antiderivative
  $-\tfrac{1}{2} \arccos(\alpha / 2)^2$.
* `Real.feynmanBaselIntegral_sub_neg_half_arccos_sq_eq_of_mem_Icc` and
  `Real.exists_const_feynmanBaselIntegral`: constancy of
  $I(\alpha) + \tfrac{1}{2} \arccos(\alpha / 2)^2$ across $[-2, 2]$.
* `Real.feynmanBaselIntegral_zero_eq`, `Real.feynmanBaselIntegral_two_eq_two_mul`,
  `Real.two_mul_integral_Ioi_log_one_add_exp_neg`,
  `Real.feynmanBaselIntegral_two_eq_four_mul_zero`,
  `Real.feynmanBaselIntegral_zero_eq_neg_pi_sq_div_eight_add_two`, and
  `Real.feynmanBaselIntegral_const_eq_pi_sq_div_six`: the functional relation $I(2) = 4 I(0)$ and
  determination of the constant $c = \pi^2 / 6$.
* `Real.feynmanBaselIntegral_two`, `Real.feynmanBaselIntegral_eq`,
  `Real.feynmanBaselIntegral_zero`, `Real.integral_Ioi_log_one_add_exp_neg_two_mul`,
  `Real.integral_Ioi_log_one_add_exp_neg`, `Real.feynmanBaselIntegral_neg_two_eq_two_mul`,
  `Real.feynmanBaselIntegral_neg_two`, and `Real.integral_Ioi_log_one_sub_exp_neg`: exact closed
  form $I(\alpha) = -\tfrac{1}{2} \arccos(\alpha / 2)^2 + \pi^2 / 6$ on $[-2, 2]$ and the Basel
  integral $\int_0^\infty \ln(1 - e^{-x}) \, \mathrm{d}x = -\pi^2 / 6$.

## Source correspondence

* Line 44 (target integral at $\alpha = 0$): `Real.feynmanBaselIntegral_zero_eq`,
  `Real.integral_Ioi_log_one_add_exp_neg_two_mul`.
* `\label{eq:integ}` (line 50): `Real.feynmanBaselIntegral`, `Real.feynmanBaselIntegral_def`.
* Line 56 (differentiation under the integral sign): `Real.hasDerivAt_feynmanBaselIntegral`.
* Line 62 (substitution $u = e^{-x}$): `Real.integrableOn_Ioi_exp_neg_div`,
  `Real.intervalIntegrable_one_div_one_add_mul_add_sq`,
  `Real.integral_Ioi_exp_neg_div_eq_intervalIntegral`,
  `Real.hasDerivAt_feynmanBaselIntegral_intervalIntegral`.
* Lines 68 and 74 (completing the square): `Real.hasDerivAt_two_div_sqrt_mul_arctan`,
  `Real.intervalIntegral_one_div_quad`.
* Lines 80 and 86 ($\arctan$ difference simplification): `Real.arctan_sub_arctan`,
  `Real.two_div_sqrt_mul_arctan_sub_eq`, `Real.hasDerivAt_feynmanBaselIntegral_arctan_sqrt`.
* Line 92 (half-angle identity): `Real.sqrt_one_sub_cos_div_one_add_cos_eq_sqrt_sin_cos_half`,
  `Real.sqrt_one_sub_cos_div_one_add_cos_eq_abs_tan`, `Real.sqrt_one_sub_cos_div_one_add_cos`,
  `Real.arctan_sqrt_two_sub_div_two_add`.
* `\label{eq:intalpha}` (line 98): `Real.exists_const_feynmanBaselIntegral`,
  `Real.feynmanBaselIntegral_eq`.
* Lines 104, 110, 116, and 122 ($I(2) = 4 I(0)$ and $c = \pi^2 / 6$):
  `Real.feynmanBaselIntegral_two_eq_two_mul`, `Real.two_mul_integral_Ioi_log_one_add_exp_neg`,
  `Real.feynmanBaselIntegral_two_eq_four_mul_zero`,
  `Real.feynmanBaselIntegral_zero_eq_neg_pi_sq_div_eight_add_two`,
  `Real.feynmanBaselIntegral_const_eq_pi_sq_div_six`, `Real.feynmanBaselIntegral_two`.
* Line 128 and `\label{eq:baselint}` (line 134): `Real.feynmanBaselIntegral_neg_two_eq_two_mul`,
  `Real.feynmanBaselIntegral_neg_two`, `Real.integral_Ioi_log_one_sub_exp_neg`.

-/

public section

open scoped Real Topology

namespace Papers.arxiv_2312_04608

open Real

/-! ### 1. Definition, positivity, integrability, and continuity on `[-2, 2]` -/

/-- The parametric Feynman integral
`I(α) = ∫ x in (0, ∞), log (1 + α * exp (-x) + exp (-2 * x))` used to evaluate the Basel
integral via differentiation under the integral sign. -/
@[pp_nodot]
noncomputable def feynmanBaselIntegral (α : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x))

/-- Unfolding identity for `Real.feynmanBaselIntegral`. -/
theorem feynmanBaselIntegral_def (α : ℝ) :
    feynmanBaselIntegral α =
      ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x)) := by
  rfl

private lemma exp_neg_two_mul_eq_sq (x : ℝ) :
    Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
  rw [show -2 * x = -x + -x by ring, Real.exp_add, sq]

/-- For `α ≥ -2` and `x > 0`, the quadratic exponential argument `1 + α e^{-x} + e^{-2x}` is
strictly positive since `1 + α e^{-x} + e^{-2x} ≥ (1 - e^{-x})^2 > 0`. -/
theorem one_add_mul_exp_neg_add_exp_neg_two_mul_pos {α x : ℝ} (hα : -2 ≤ α) (hx : 0 < x) :
    0 < 1 + α * Real.exp (-x) + Real.exp (-2 * x) := by
  rw [exp_neg_two_mul_eq_sq]
  have hu_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hu_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hsq_pos : 0 < (1 - Real.exp (-x)) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu_lt)
  have hle : (1 - Real.exp (-x)) ^ 2 ≤ 1 + α * Real.exp (-x) + Real.exp (-x) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ α + 2) hu_pos.le]
  exact hsq_pos.trans_le hle

/-- For `α ∈ (-2, 2)`, the completed-square minimum `1 - α^2 / 4` is strictly positive. -/
theorem one_sub_sq_div_four_pos {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    0 < 1 - α ^ 2 / 4 := by
  rcases hα with ⟨h1, h2⟩
  nlinarith

/-- Completing the square gives `1 - α^2 / 4 ≤ 1 + α u + u^2` for all `α, u : ℝ`. -/
theorem one_sub_sq_div_four_le_one_add_mul_add_sq (α u : ℝ) :
    1 - α ^ 2 / 4 ≤ 1 + α * u + u ^ 2 := by
  nlinarith [sq_nonneg (u + α / 2)]

/-- For `α ∈ (-2, 2)` and every `x : ℝ`, `1 + α e^{-x} + e^{-2x}` is strictly positive. -/
theorem one_add_mul_exp_neg_add_exp_neg_two_mul_pos_of_mem_Ioo {α : ℝ}
    (hα : α ∈ Set.Ioo (-2 : ℝ) 2) (x : ℝ) :
    0 < 1 + α * Real.exp (-x) + Real.exp (-2 * x) := by
  rw [exp_neg_two_mul_eq_sq]
  exact (one_sub_sq_div_four_pos hα).trans_le
    (one_sub_sq_div_four_le_one_add_mul_add_sq α (Real.exp (-x)))

/-- The function `x ↦ log (1 - exp (-x))` is integrable on `(0, ∞)`. -/
theorem integrableOn_log_one_sub_exp_neg :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) (Set.Ioi 0) := by
  have hmeas : Measurable fun x : ℝ ↦ Real.log (1 - Real.exp (-x)) := by fun_prop
  have hIoc : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) (Set.Ioc 0 1) := by
    have hmaj : MeasureTheory.IntegrableOn (fun x : ℝ ↦ 1 - Real.log x) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')
    refine MeasureTheory.Integrable.mono hmaj hmeas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx0)
    have hsub_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hexp_lt
    have hlog_nonpos : Real.log (1 - Real.exp (-x)) ≤ 0 :=
      Real.log_nonpos hsub_pos.le (by linarith [Real.exp_pos (-x)])
    have hlow : x * Real.exp (-1) ≤ 1 - Real.exp (-x) := by
      have h1 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
      have h2 : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      have h3 : x * Real.exp (-1) ≤ (Real.exp x - 1) * Real.exp (-x) :=
        mul_le_mul h1 h2 (Real.exp_pos (-1)).le (by linarith)
      have h4 : (Real.exp x - 1) * Real.exp (-x) = 1 - Real.exp (-x) := by
        calc
          (Real.exp x - 1) * Real.exp (-x) = Real.exp x * Real.exp (-x) - Real.exp (-x) := by ring
          _ = Real.exp (x + -x) - Real.exp (-x) := by rw [← Real.exp_add]
          _ = 1 - Real.exp (-x) := by simp
      linarith
    have hlog_ge : Real.log x - 1 ≤ Real.log (1 - Real.exp (-x)) := by
      have hmul_pos : 0 < x * Real.exp (-1) := mul_pos hx0 (Real.exp_pos (-1))
      calc
        Real.log x - 1 = Real.log (x * Real.exp (-1)) := by
          rw [Real.log_mul hx0.ne' (Real.exp_pos (-1)).ne', Real.log_exp]
          ring
        _ ≤ Real.log (1 - Real.exp (-x)) := Real.log_le_log hmul_pos hlow
    have hmaj_nonneg : 0 ≤ 1 - Real.log x := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hlog_nonpos, abs_of_nonneg hmaj_nonneg]
    linarith
  have hIoi : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) (Set.Ioi 1) := by
    refine MeasureTheory.Integrable.mono ((integrableOn_exp_neg_Ioi 1).const_mul 2)
      hmeas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : 1 < x := hx
    have hexp_ge : 2 ≤ Real.exp x := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact h1.trans (Real.exp_le_exp.mpr hx_gt.le)
    have hu_le : Real.exp (-x) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_anti₀ two_pos hexp_ge |>.trans_eq (one_div 2).symm
    have hu_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have h1u_pos : 0 < 1 - Real.exp (-x) := by linarith
    have hlog_nonpos : Real.log (1 - Real.exp (-x)) ≤ 0 :=
      Real.log_nonpos h1u_pos.le (by linarith)
    have hinv : -Real.log (1 - Real.exp (-x)) ≤ 2 * Real.exp (-x) := by
      have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
      rw [Real.log_inv, inv_eq_one_div, div_sub_one h1u_pos.ne'] at hbound
      refine hbound.trans ?_
      rw [div_le_iff₀ h1u_pos]
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hlog_nonpos,
      abs_of_nonneg (by positivity)]
    exact hinv
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

/-- The function `x ↦ log (1 + exp (-x))` is integrable on `(0, ∞)`. -/
theorem integrableOn_log_one_add_exp_neg :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.log (1 + Real.exp (-x))) (Set.Ioi 0) := by
  have hmeas : Measurable fun x : ℝ ↦ Real.log (1 + Real.exp (-x)) := by fun_prop
  refine MeasureTheory.Integrable.mono (integrableOn_exp_neg_Ioi 0) hmeas.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hu_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hlog_nonneg : 0 ≤ Real.log (1 + Real.exp (-x)) :=
    Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + Real.exp (-x)) ≤ Real.exp (-x) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.exp (-x))]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg, abs_of_nonneg hu_pos.le]
  exact hlog_le

private lemma norm_log_quad_exp_le {α x : ℝ} (hα : α ∈ Set.Icc (-2 : ℝ) 2) (hx : 0 < x) :
    ‖Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x))‖ ≤
      -2 * Real.log (1 - Real.exp (-x)) + 2 * Real.exp (-x) := by
  rcases hα with ⟨hα_lo, hα_hi⟩
  have hu_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hu_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have h1u_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr hu_lt
  have hquad_pos : 0 < 1 + α * Real.exp (-x) + Real.exp (-2 * x) :=
    one_add_mul_exp_neg_add_exp_neg_two_mul_pos hα_lo hx
  have hlog_sub_nonpos : Real.log (1 - Real.exp (-x)) ≤ 0 :=
    Real.log_nonpos h1u_pos.le (by linarith)
  have hlo : 2 * Real.log (1 - Real.exp (-x)) ≤
      Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x)) := by
    have hsq_le : (1 - Real.exp (-x)) ^ 2 ≤ 1 + α * Real.exp (-x) + Real.exp (-2 * x) := by
      rw [exp_neg_two_mul_eq_sq]
      nlinarith [mul_nonneg (by linarith : 0 ≤ α + 2) hu_pos.le]
    calc
      2 * Real.log (1 - Real.exp (-x)) = Real.log ((1 - Real.exp (-x)) ^ 2) := by
        rw [Real.log_pow]; norm_num
      _ ≤ Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x)) :=
        Real.log_le_log (sq_pos_of_pos h1u_pos) hsq_le
  have hhi : Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x)) ≤ 2 * Real.exp (-x) := by
    have hsq_ge : 1 + α * Real.exp (-x) + Real.exp (-2 * x) ≤ (1 + Real.exp (-x)) ^ 2 := by
      rw [exp_neg_two_mul_eq_sq]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - α) hu_pos.le]
    have hlog_add : Real.log (1 + Real.exp (-x)) ≤ Real.exp (-x) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.exp (-x))]
    calc
      Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x)) ≤
          Real.log ((1 + Real.exp (-x)) ^ 2) := Real.log_le_log hquad_pos hsq_ge
      _ = 2 * Real.log (1 + Real.exp (-x)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.exp (-x) := by linarith
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma integrableOn_feynman_majorant :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ -2 * Real.log (1 - Real.exp (-x)) + 2 * Real.exp (-x)) (Set.Ioi 0) :=
  (integrableOn_log_one_sub_exp_neg.const_mul (-2)).add
    ((integrableOn_exp_neg_Ioi 0).const_mul 2)

/-- For every `α ∈ [-2, 2]`, the parametric integrand
`x ↦ log (1 + α * exp (-x) + exp (-2 * x))` is integrable on `(0, ∞)`. -/
theorem integrableOn_log_one_add_mul_exp_neg_add_exp_neg_two_mul {α : ℝ}
    (hα : α ∈ Set.Icc (-2 : ℝ) 2) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x))) (Set.Ioi 0) := by
  have hmeas : Measurable fun x : ℝ ↦ Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x)) := by
    fun_prop
  refine MeasureTheory.Integrable.mono integrableOn_feynman_majorant hmeas.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hmaj_nonneg : 0 ≤ -2 * Real.log (1 - Real.exp (-x)) + 2 * Real.exp (-x) :=
    (norm_nonneg _).trans (norm_log_quad_exp_le hα hx)
  rw [Real.norm_of_nonneg hmaj_nonneg]
  exact norm_log_quad_exp_le hα hx

/-- The parametric Feynman integral `I(α)` is continuous on the closed interval `[-2, 2]`. -/
theorem continuousOn_feynmanBaselIntegral :
    ContinuousOn feynmanBaselIntegral (Set.Icc (-2 : ℝ) 2) := by
  refine MeasureTheory.continuousOn_of_dominated
    (F := fun α x : ℝ ↦ Real.log (1 + α * Real.exp (-x) + Real.exp (-2 * x)))
    (bound := fun x : ℝ ↦ -2 * Real.log (1 - Real.exp (-x)) + 2 * Real.exp (-x))
    (fun α hα ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun α hα ↦ ?_) integrableOn_feynman_majorant ?_
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_log_quad_exp_le hα hx
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    refine ContinuousOn.log (by fun_prop) fun α hα ↦ ?_
    exact (one_add_mul_exp_neg_add_exp_neg_two_mul_pos hα.1 hx).ne'

/-! ### 2. Differentiation under the integral sign on `(-2, 2)` -/

/-- For `α ∈ (-2, 2)`, differentiating `feynmanBaselIntegral` under the integral sign yields
`∫ x in (0, ∞), exp (-x) / (1 + α * exp (-x) + exp (-2 * x))`. -/
theorem hasDerivAt_feynmanBaselIntegral {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt feynmanBaselIntegral
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) / (1 + α * Real.exp (-x) + Real.exp (-2 * x))) α := by
  have habs : |α| < 2 := abs_lt.mpr ⟨hα.1, hα.2⟩
  let m : ℝ := (|α| + 2) / 2
  have hm_gt : |α| < m := by dsimp [m]; linarith
  have hm_lt : m < 2 := by dsimp [m]; linarith
  have hm_nonneg : 0 ≤ m := (abs_nonneg α).trans hm_gt.le
  have hdenom_m : 0 < 1 - m ^ 2 / 4 := one_sub_sq_div_four_pos ⟨by linarith, hm_lt⟩
  have hs_nhds : Set.Ioo (-m) m ∈ 𝓝 α :=
    isOpen_Ioo.mem_nhds ⟨by linarith [neg_abs_le α], by linarith [le_abs_self α]⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun β x : ℝ ↦ Real.log (1 + β * Real.exp (-x) + Real.exp (-2 * x)))
    (F' := fun β x : ℝ ↦ Real.exp (-x) / (1 + β * Real.exp (-x) + Real.exp (-2 * x)))
    (bound := fun x : ℝ ↦ (1 - m ^ 2 / 4)⁻¹ * Real.exp (-x))
    hs_nhds
    (Filter.Eventually.of_forall fun β ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    (integrableOn_log_one_add_mul_exp_neg_add_exp_neg_two_mul (Set.Ioo_subset_Icc_self hα))
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
    ((integrableOn_exp_neg_Ioi 0).const_mul (1 - m ^ 2 / 4)⁻¹) ?_).2
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx β hβ
    have hβ_Ioo : β ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    have hβ_sq : β ^ 2 ≤ m ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hm_nonneg]; exact (abs_lt.mpr hβ).le)
    have hquad_ge : 1 - m ^ 2 / 4 ≤ 1 + β * Real.exp (-x) + Real.exp (-2 * x) := by
      rw [exp_neg_two_mul_eq_sq]
      linarith [one_sub_sq_div_four_le_one_add_mul_add_sq β (Real.exp (-x))]
    have hquad_pos : 0 < 1 + β * Real.exp (-x) + Real.exp (-2 * x) := hdenom_m.trans_le hquad_ge
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos (-x)).le hquad_pos.le),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_left (Real.exp_pos (-x)).le hdenom_m hquad_ge
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx β hβ
    have hβ_Ioo : β ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    have hquad_pos : 0 < 1 + β * Real.exp (-x) + Real.exp (-2 * x) :=
      one_add_mul_exp_neg_add_exp_neg_two_mul_pos_of_mem_Ioo hβ_Ioo x
    have hinner : HasDerivAt (fun γ : ℝ ↦ 1 + γ * Real.exp (-x) + Real.exp (-2 * x))
        (Real.exp (-x)) β := by
      simpa using (((hasDerivAt_id β).mul_const (Real.exp (-x))).const_add 1).add_const
        (Real.exp (-2 * x))
    exact hinner.log hquad_pos.ne'

/-! ### 3. Change of variables `u = exp (-x)` to `0..1` -/

private lemma one_add_mul_add_sq_lower_bound_pos {α : ℝ} (hα : -2 < α) :
    0 < if 0 ≤ α then (1 : ℝ) else 1 - α ^ 2 / 4 := by
  split_ifs with h0
  · exact one_pos
  · exact one_sub_sq_div_four_pos ⟨hα, lt_of_lt_of_le (lt_of_not_ge h0) two_pos.le⟩

private lemma lower_bound_le_one_add_mul_add_sq {α u : ℝ} (hu : 0 ≤ u) :
    (if 0 ≤ α then (1 : ℝ) else 1 - α ^ 2 / 4) ≤ 1 + α * u + u ^ 2 := by
  split_ifs with h0
  · nlinarith [mul_nonneg h0 hu, sq_nonneg u]
  · exact one_sub_sq_div_four_le_one_add_mul_add_sq α u

/-- For `α > -2`, the substituted integrand `x ↦ exp (-x) / (1 + α * exp (-x) + exp (-2 * x))` is
integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_exp_neg_div {α : ℝ} (hα : -2 < α) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ Real.exp (-x) / (1 + α * Real.exp (-x) + Real.exp (-2 * x)))
      (Set.Ioi 0) := by
  let c : ℝ := if 0 ≤ α then (1 : ℝ) else 1 - α ^ 2 / 4
  have hc_pos : 0 < c := one_add_mul_add_sq_lower_bound_pos hα
  have hmeas : Measurable
      (fun x : ℝ ↦ Real.exp (-x) / (1 + α * Real.exp (-x) + Real.exp (-2 * x))) := by
    fun_prop
  refine MeasureTheory.Integrable.mono ((integrableOn_exp_neg_Ioi 0).const_mul c⁻¹)
    hmeas.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hu_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hlow : c ≤ 1 + α * Real.exp (-x) + Real.exp (-2 * x) := by
    rw [exp_neg_two_mul_eq_sq]
    exact lower_bound_le_one_add_mul_add_sq hu_pos.le
  have hpos : 0 < 1 + α * Real.exp (-x) + Real.exp (-2 * x) := hc_pos.trans_le hlow
  rw [Real.norm_of_nonneg (div_nonneg hu_pos.le hpos.le),
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc_pos.le) hu_pos.le), inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hu_pos.le hc_pos hlow

/-- For `α > -2`, the rational integrand `u ↦ 1 / (1 + α * u + u ^ 2)` is continuous on `[0, 1]`
and hence interval integrable on `0..1`. -/
theorem intervalIntegrable_one_div_one_add_mul_add_sq {α : ℝ} (hα : -2 < α) :
    IntervalIntegrable (fun u : ℝ ↦ 1 / (1 + α * u + u ^ 2)) MeasureTheory.volume 0 1 := by
  let c : ℝ := if 0 ≤ α then (1 : ℝ) else 1 - α ^ 2 / 4
  have hc_pos : 0 < c := one_add_mul_add_sq_lower_bound_pos hα
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  refine continuousOn_const.div (by fun_prop) fun u hu ↦ ?_
  exact (hc_pos.trans_le (lower_bound_le_one_add_mul_add_sq hu.1)).ne'

/-- Substituting `u = exp (-x)` transforms the half-line integral
`∫ x in (0, ∞), exp (-x) / (1 + α * exp (-x) + exp (-2 * x))` into the finite interval integral
`∫ u in 0..1, 1 / (1 + α * u + u ^ 2)` for every `α : ℝ`. -/
theorem integral_Ioi_exp_neg_div_eq_intervalIntegral (α : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) / (1 + α * Real.exp (-x) + Real.exp (-2 * x))) =
      ∫ u in (0 : ℝ)..1, 1 / (1 + α * u + u ^ 2) := by
  have himg : (fun x : ℝ ↦ Real.exp (-x)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.exp_pos (-x), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
      rw [neg_neg, Real.exp_log hu0]
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (0 : ℝ)) (f := fun x : ℝ ↦ Real.exp (-x))
    (f' := fun x : ℝ ↦ -Real.exp (-x)) measurableSet_Ioi
    (fun x hx ↦ (by simpa using (hasDerivAt_id x).neg.exp :
      HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x).hasDerivWithinAt)
    (fun x hx y hy hxy ↦ neg_injective (Real.exp_injective hxy))
    (fun u : ℝ ↦ 1 / (1 + α * u + u ^ 2))
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← himg, hjac]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  simp only [abs_neg, abs_of_pos (Real.exp_pos (-x)), smul_eq_mul, exp_neg_two_mul_eq_sq]
  ring

/-- For `α ∈ (-2, 2)`, the derivative of `feynmanBaselIntegral` at `α` equals the rational
interval integral `∫ x in 0..1, 1 / (1 + α * x + x ^ 2)`. -/
theorem hasDerivAt_feynmanBaselIntegral_intervalIntegral {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt feynmanBaselIntegral (∫ x in (0 : ℝ)..1, 1 / (1 + α * x + x ^ 2)) α :=
  integral_Ioi_exp_neg_div_eq_intervalIntegral α ▸ hasDerivAt_feynmanBaselIntegral hα

/-! ### 4. Completing the square and antiderivative evaluation -/

private lemma four_sub_sq_pos {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    0 < 4 - α ^ 2 := by
  rcases hα with ⟨h1, h2⟩
  nlinarith

/-- For `α ∈ (-2, 2)`, the function `t ↦ 2 / √(4 - α^2) * arctan ((α + 2 * t) / √(4 - α^2))` is
an antiderivative of `x ↦ 1 / (1 + α * x + x^2)` on all of `ℝ`. -/
theorem hasDerivAt_two_div_sqrt_mul_arctan {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 / √(4 - α ^ 2) * Real.arctan ((α + 2 * t) / √(4 - α ^ 2)))
      (1 / (1 + α * x + x ^ 2)) x := by
  have h4 : 0 < 4 - α ^ 2 := four_sub_sq_pos hα
  have hs_pos : 0 < √(4 - α ^ 2) := Real.sqrt_pos.mpr h4
  have hs_ne : √(4 - α ^ 2) ≠ 0 := hs_pos.ne'
  have hquad_pos : 0 < 1 + α * x + x ^ 2 :=
    (one_sub_sq_div_four_pos hα).trans_le (one_sub_sq_div_four_le_one_add_mul_add_sq α x)
  have hlin : HasDerivAt (fun t : ℝ ↦ (α + 2 * t) / √(4 - α ^ 2)) (2 / √(4 - α ^ 2)) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).const_add α).div_const √(4 - α ^ 2)
  have hcomp := (hlin.arctan).const_mul (2 / √(4 - α ^ 2))
  refine hcomp.congr_deriv ?_
  have hsq : √(4 - α ^ 2) ^ 2 = 4 - α ^ 2 := Real.sq_sqrt h4.le
  have hden_ne : √(4 - α ^ 2) ^ 2 + (α + 2 * x) ^ 2 ≠ 0 := by
    rw [hsq]
    linarith
  field_simp [hs_ne, hquad_pos.ne', hden_ne]
  nlinarith [hsq]

/-- Evaluating `∫ x in 0..1, 1 / (1 + α * x + x^2)` for `α ∈ (-2, 2)` by the fundamental theorem
of calculus gives the difference of two arctangents. -/
theorem intervalIntegral_one_div_quad {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    (∫ x in (0 : ℝ)..1, 1 / (1 + α * x + x ^ 2)) =
      2 / √(4 - α ^ 2) *
        (Real.arctan ((α + 2) / √(4 - α ^ 2)) - Real.arctan (α / √(4 - α ^ 2))) := by
  have hcont : Continuous fun x : ℝ ↦ 1 / (1 + α * x + x ^ 2) :=
    continuous_const.div (by fun_prop) fun x ↦
      ((one_sub_sq_div_four_pos hα).trans_le (one_sub_sq_div_four_le_one_add_mul_add_sq α x)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_two_div_sqrt_mul_arctan hα x) (hcont.intervalIntegrable 0 1)]
  ring_nf

/-! ### 5. Principal-branch `arctan` difference identity and algebraic simplification -/

/-- Principal-branch `arctan` difference identity: when `-1 < x * y`, the difference
`arctan x - arctan y` lies in `(-π / 2, π / 2)` and equals `arctan ((x - y) / (1 + x * y))`. -/
theorem arctan_sub_arctan {x y : ℝ} (hxy : -1 < x * y) :
    Real.arctan x - Real.arctan y = Real.arctan ((x - y) / (1 + x * y)) := by
  have hmul : x * (-y) < 1 := by linarith
  have hadd := Real.arctan_add hmul
  rw [Real.arctan_neg, ← sub_eq_add_neg] at hadd
  rw [hadd]
  congr 1
  ring

/-- Sharpness witness for `Real.arctan_sub_arctan`: at `x = 2`, `y = -2`, the denominator
`1 + x * y = -3` is nonzero, yet `arctan 2 - arctan (-2) ≠ arctan ((2 - (-2)) / (1 + 2 * (-2)))`
because the left-hand side is positive while the right-hand side is negative. -/
theorem arctan_two_sub_arctan_neg_two_ne :
    1 + (2 : ℝ) * (-2) ≠ 0 ∧
      Real.arctan 2 - Real.arctan (-2) ≠ Real.arctan ((2 - (-2)) / (1 + 2 * (-2))) := by
  have hlhs : 0 < Real.arctan 2 - Real.arctan (-2) := by
    rw [Real.arctan_neg, sub_neg_eq_add]
    linarith [Real.arctan_pos.mpr (two_pos : (0 : ℝ) < 2)]
  have hrhs : Real.arctan ((2 - (-2)) / (1 + 2 * (-2))) < 0 :=
    Real.arctan_lt_zero.mpr (by norm_num)
  exact ⟨by norm_num, (hrhs.trans hlhs).ne'⟩

/-- For `α ∈ (-2, 2)`, the `arctan` difference from completing the square simplifies to
`2 / √(4 - α^2) * arctan √((2 - α) / (2 + α))`. -/
theorem two_div_sqrt_mul_arctan_sub_eq {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    2 / √(4 - α ^ 2) *
        (Real.arctan ((α + 2) / √(4 - α ^ 2)) - Real.arctan (α / √(4 - α ^ 2))) =
      2 / √(4 - α ^ 2) * Real.arctan √((2 - α) / (2 + α)) := by
  rcases hα with ⟨hα_lo, hα_hi⟩
  have hsub_pos : 0 < 2 - α := by linarith
  have hadd_pos : 0 < 2 + α := by linarith
  have h4 : 0 < 4 - α ^ 2 := by nlinarith
  have hs_pos : 0 < √(4 - α ^ 2) := Real.sqrt_pos.mpr h4
  have hs_sq : √(4 - α ^ 2) ^ 2 = 4 - α ^ 2 := Real.sq_sqrt h4.le
  have hprod : -1 < ((α + 2) / √(4 - α ^ 2)) * (α / √(4 - α ^ 2)) := by
    have h1 : 1 + ((α + 2) / √(4 - α ^ 2)) * (α / √(4 - α ^ 2)) = 2 / (2 - α) := by
      field_simp [hs_pos.ne', hsub_pos.ne']
      nlinarith [hs_sq]
    have hpos : 0 < 2 / (2 - α) := div_pos two_pos hsub_pos
    linarith
  rw [arctan_sub_arctan hprod]
  congr 2
  have hquot : (((α + 2) / √(4 - α ^ 2) - α / √(4 - α ^ 2)) /
      (1 + ((α + 2) / √(4 - α ^ 2)) * (α / √(4 - α ^ 2)))) = (2 - α) / √(4 - α ^ 2) := by
    have h1 : 1 + ((α + 2) / √(4 - α ^ 2)) * (α / √(4 - α ^ 2)) = 2 / (2 - α) := by
      field_simp [hs_pos.ne', hsub_pos.ne']
      nlinarith [hs_sq]
    rw [h1]
    field_simp [hs_pos.ne', hsub_pos.ne']
    ring
  rw [hquot]
  refine (sq_eq_sq₀ (div_nonneg hsub_pos.le hs_pos.le) (Real.sqrt_nonneg _)).mp ?_
  rw [div_pow, hs_sq, Real.sq_sqrt (div_nonneg hsub_pos.le hadd_pos.le)]
  field_simp [h4.ne', hadd_pos.ne']
  ring

/-- Combining differentiation under the integral sign, the substitution `u = exp (-x)`, completing
the square, and the `arctan` identity yields the closed derivative formula on `(-2, 2)`. -/
theorem hasDerivAt_feynmanBaselIntegral_arctan_sqrt {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt feynmanBaselIntegral
      (2 / √(4 - α ^ 2) * Real.arctan √((2 - α) / (2 + α))) α := by
  have h := hasDerivAt_feynmanBaselIntegral_intervalIntegral hα
  rwa [intervalIntegral_one_div_quad hα, two_div_sqrt_mul_arctan_sub_eq hα] at h

/-! ### 6. Half-angle trigonometric reduction and ODE integration on `[-2, 2]` -/

/-- Half-angle rewriting of `√((1 - cos u) / (1 + cos u))` in terms of `sin (u / 2)` and
`cos (u / 2)` for every real `u`. -/
theorem sqrt_one_sub_cos_div_one_add_cos_eq_sqrt_sin_cos_half (u : ℝ) :
    √((1 - Real.cos u) / (1 + Real.cos u)) =
      √((2 * Real.sin (u / 2) ^ 2) / (2 * Real.cos (u / 2) ^ 2)) := by
  have h2u : 2 * (u / 2) = u := by ring
  have hcos : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
    simpa [h2u] using Real.cos_two_mul (u / 2)
  have hnum : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    linarith [hcos, Real.sin_sq_add_cos_sq (u / 2)]
  have hden : 1 + Real.cos u = 2 * Real.cos (u / 2) ^ 2 := by
    linarith [hcos]
  rw [hnum, hden]

/-- Away from `cos (u / 2) = 0`, `√((1 - cos u) / (1 + cos u)) = |tan (u / 2)|`. -/
theorem sqrt_one_sub_cos_div_one_add_cos_eq_abs_tan {u : ℝ} (hcos : Real.cos (u / 2) ≠ 0) :
    √((1 - Real.cos u) / (1 + Real.cos u)) = |Real.tan (u / 2)| := by
  rw [sqrt_one_sub_cos_div_one_add_cos_eq_sqrt_sin_cos_half]
  have hquot : (2 * Real.sin (u / 2) ^ 2) / (2 * Real.cos (u / 2) ^ 2) = Real.tan (u / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
  rw [hquot, Real.sqrt_sq_eq_abs]

/-- For `u ∈ [0, π)`, `√((1 - cos u) / (1 + cos u)) = tan (u / 2)`. -/
theorem sqrt_one_sub_cos_div_one_add_cos {u : ℝ} (hu0 : 0 ≤ u) (huπ : u < π) :
    √((1 - Real.cos u) / (1 + Real.cos u)) = Real.tan (u / 2) := by
  have hsin : 0 ≤ Real.sin (u / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : 0 < Real.cos (u / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have htan : 0 ≤ Real.tan (u / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin hcos.le
  rw [sqrt_one_sub_cos_div_one_add_cos_eq_abs_tan hcos.ne', abs_of_nonneg htan]

/-- Counterexample showing the sign condition in `Real.sqrt_one_sub_cos_div_one_add_cos` is
necessary even when `α = 2 * cos u ∈ (-2, 2)` and both denominators are nonzero: at
`u = -(π / 2)`, `2 * cos u = 0 ∈ (-2, 2)`, `1 + cos u ≠ 0`, `cos (u / 2) ≠ 0`, and
`√((1 - cos u) / (1 + cos u)) ≠ tan (u / 2)`. -/
theorem sqrt_one_sub_cos_div_one_add_cos_neg_pi_div_two_ne :
    2 * Real.cos (-(π / 2)) ∈ Set.Ioo (-2 : ℝ) 2 ∧
      1 + Real.cos (-(π / 2)) ≠ 0 ∧
      Real.cos (-(π / 2) / 2) ≠ 0 ∧
      √((1 - Real.cos (-(π / 2))) / (1 + Real.cos (-(π / 2)))) ≠ Real.tan (-(π / 2) / 2) := by
  have hcos : Real.cos (-(π / 2)) = 0 := by rw [Real.cos_neg, Real.cos_pi_div_two]
  have hpi4 : (-(π / 2) / 2 : ℝ) = -(π / 4) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcos, mul_zero]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hcos, add_zero]
    exact one_ne_zero
  · rw [hpi4, Real.cos_neg, Real.cos_pi_div_four]
    positivity
  · rw [hcos, hpi4, Real.tan_neg, Real.tan_pi_div_four, sub_zero, add_zero, div_one,
      Real.sqrt_one]
    norm_num

/-- Substituting `α = 2 cos u` with `u = arccos (α / 2) ∈ (0, π)` simplifies
`arctan √((2 - α) / (2 + α))` to `arccos (α / 2) / 2` for every `α ∈ (-2, 2)`. -/
theorem arctan_sqrt_two_sub_div_two_add {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    Real.arctan √((2 - α) / (2 + α)) = Real.arccos (α / 2) / 2 := by
  rcases hα with ⟨hα_lo, hα_hi⟩
  let u : ℝ := Real.arccos (α / 2)
  have hu0 : 0 ≤ u := Real.arccos_nonneg (α / 2)
  have huπ : u < π := Real.arccos_lt_pi.mpr (by linarith)
  have hcos : Real.cos u = α / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hα_eq : α = 2 * Real.cos u := by linarith
  have hfrac : (2 - α) / (2 + α) = (1 - Real.cos u) / (1 + Real.cos u) := by
    rw [hα_eq, show 2 - 2 * Real.cos u = 2 * (1 - Real.cos u) by ring,
      show 2 + 2 * Real.cos u = 2 * (1 + Real.cos u) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [hfrac, sqrt_one_sub_cos_div_one_add_cos hu0 huπ]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith)

/-- On `(-2, 2)`, the elementary function `β ↦ -(1 / 2) * arccos (β / 2) ^ 2` has derivative
`2 / √(4 - α ^ 2) * arctan √((2 - α) / (2 + α))`. -/
theorem hasDerivAt_neg_half_arccos_div_two_sq {α : ℝ} (hα : α ∈ Set.Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun β : ℝ ↦ -(1 / 2) * Real.arccos (β / 2) ^ 2)
      (2 / √(4 - α ^ 2) * Real.arctan √((2 - α) / (2 + α))) α := by
  rcases hα with ⟨hα_lo, hα_hi⟩
  have h4 : 0 < 4 - α ^ 2 := by nlinarith
  have hs_pos : 0 < √(4 - α ^ 2) := Real.sqrt_pos.mpr h4
  have hdiv : HasDerivAt (fun β : ℝ ↦ β / 2) (1 / 2) α := by
    simpa using (hasDerivAt_id α).div_const 2
  have harccos : HasDerivAt (fun β : ℝ ↦ Real.arccos (β / 2))
      (-(1 / √(1 - (α / 2) ^ 2)) * (1 / 2)) α :=
    (Real.hasDerivAt_arccos (by linarith) (by linarith)).comp α hdiv
  have hsq_deriv := (harccos.pow 2).const_mul (-(1 / 2 : ℝ))
  refine hsq_deriv.congr_deriv ?_
  rw [arctan_sqrt_two_sub_div_two_add ⟨hα_lo, hα_hi⟩]
  have hsqrt_half : √(1 - (α / 2) ^ 2) = √(4 - α ^ 2) / 2 := by
    rw [show 1 - (α / 2) ^ 2 = (4 - α ^ 2) / 2 ^ 2 by ring, Real.sqrt_div h4.le,
      Real.sqrt_sq two_pos.le]
  rw [hsqrt_half]
  field_simp [hs_pos.ne']
  ring

/-- Because `feynmanBaselIntegral` and `β ↦ -(1 / 2) * arccos (β / 2) ^ 2` are both continuous on
`[-2, 2]` and share the same derivative at every point of `(-2, 2)`, their difference is constant
across the entire closed interval `[-2, 2]`. -/
theorem feynmanBaselIntegral_sub_neg_half_arccos_sq_eq_of_mem_Icc {α β : ℝ}
    (hα : α ∈ Set.Icc (-2 : ℝ) 2) (hβ : β ∈ Set.Icc (-2 : ℝ) 2) :
    feynmanBaselIntegral α - (-(1 / 2) * Real.arccos (α / 2) ^ 2) =
      feynmanBaselIntegral β - (-(1 / 2) * Real.arccos (β / 2) ^ 2) := by
  let g : ℝ → ℝ := fun γ ↦ feynmanBaselIntegral γ - (-(1 / 2) * Real.arccos (γ / 2) ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc (-2 : ℝ) 2) :=
    continuousOn_feynmanBaselIntegral.sub (by fun_prop)
  have hg_deriv : ∀ γ ∈ Set.Ioo (-2 : ℝ) 2, HasDerivAt g 0 γ := fun γ hγ ↦ by
    have hsub := (hasDerivAt_feynmanBaselIntegral_arctan_sqrt hγ).sub
      (hasDerivAt_neg_half_arccos_div_two_sq hγ)
    rw [sub_self] at hsub
    exact hsub
  have hlt : ∀ {a b : ℝ}, a ∈ Set.Icc (-2 : ℝ) 2 → b ∈ Set.Icc (-2 : ℝ) 2 → a < b → g a = g b := by
    intro a b ha hb hab
    have hsub_Icc : Set.Icc a b ⊆ Set.Icc (-2 : ℝ) 2 :=
      fun γ hγ ↦ ⟨ha.1.trans hγ.1, hγ.2.trans hb.2⟩
    have hsub_Ioo : Set.Ioo a b ⊆ Set.Ioo (-2 : ℝ) 2 :=
      fun γ hγ ↦ ⟨ha.1.trans_lt hγ.1, hγ.2.trans_le hb.2⟩
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope g (fun γ : ℝ ↦ (0 : ℝ)) hab
      (hg_cont.mono hsub_Icc) (fun γ hγ ↦ hg_deriv γ (hsub_Ioo hγ))
    have hzero : g b - g a = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')
    linarith
  rcases lt_trichotomy α β with hab | rfl | hba
  · exact hlt hα hβ hab
  · rfl
  · exact (hlt hβ hα hba).symm

/-- There exists an integration constant `c : ℝ` such that
`feynmanBaselIntegral α = -(1 / 2) * arccos (α / 2) ^ 2 + c` for all `α ∈ [-2, 2]`. -/
theorem exists_const_feynmanBaselIntegral :
    ∃ c : ℝ, ∀ α ∈ Set.Icc (-2 : ℝ) 2,
      feynmanBaselIntegral α = -(1 / 2) * Real.arccos (α / 2) ^ 2 + c := by
  refine ⟨feynmanBaselIntegral 2 - (-(1 / 2) * Real.arccos (2 / 2) ^ 2), fun α hα ↦ ?_⟩
  have h := feynmanBaselIntegral_sub_neg_half_arccos_sq_eq_of_mem_Icc hα ⟨by norm_num, le_rfl⟩
  linarith

/-! ### 7. Functional relation `I(2) = 4 I(0)` and closed-form special values -/

/-- At `α = 0`, `feynmanBaselIntegral 0` reduces to `∫ x in (0, ∞), log (1 + exp (-2 * x))`. -/
theorem feynmanBaselIntegral_zero_eq :
    feynmanBaselIntegral 0 = ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-2 * x)) := by
  simp [feynmanBaselIntegral_def]

/-- At `α = 2`, the integrand factors as `(1 + exp (-x))^2`, giving
`I(2) = 2 * ∫ x in (0, ∞), log (1 + exp (-x))`. -/
theorem feynmanBaselIntegral_two_eq_two_mul :
    feynmanBaselIntegral 2 = 2 * ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x)) := by
  rw [feynmanBaselIntegral_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [exp_neg_two_mul_eq_sq,
    show 1 + 2 * Real.exp (-x) + Real.exp (-x) ^ 2 = (1 + Real.exp (-x)) ^ 2 by ring,
    Real.log_pow]
  norm_num

/-- Rescaling `x ↦ 2 * x` relates `∫_{x > 0} log (1 + exp (-x))` and
`∫_{x > 0} log (1 + exp (-2 * x))`. -/
theorem two_mul_integral_Ioi_log_one_add_exp_neg :
    2 * (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x))) =
      4 * ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-2 * x)) := by
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun y : ℝ ↦ Real.log (1 + Real.exp (-y))) 0 two_pos
  simp only [mul_zero, smul_eq_mul] at hscale
  have hcongr : (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-(2 * x)))) =
      ∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-2 * x)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [neg_mul]
  linarith

/-- The parametric Feynman integral satisfies the symmetry `I(2) = 4 * I(0)`. -/
theorem feynmanBaselIntegral_two_eq_four_mul_zero :
    feynmanBaselIntegral 2 = 4 * feynmanBaselIntegral 0 := by
  rw [feynmanBaselIntegral_two_eq_two_mul, two_mul_integral_Ioi_log_one_add_exp_neg,
    feynmanBaselIntegral_zero_eq]

/-- Relating `α = 0` and `α = 2` via the antiderivative identity yields
`I(0) = -(π ^ 2 / 8) + I(2)`. -/
theorem feynmanBaselIntegral_zero_eq_neg_pi_sq_div_eight_add_two :
    feynmanBaselIntegral 0 = -(π ^ 2 / 8) + feynmanBaselIntegral 2 := by
  have h02 := feynmanBaselIntegral_sub_neg_half_arccos_sq_eq_of_mem_Icc
    (α := 0) (β := 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [zero_div, Real.arccos_zero, div_self two_ne_zero, Real.arccos_one] at h02
  linarith

/-- Any integration constant `c` satisfying
`I(α) = -(1 / 2) * arccos (α / 2) ^ 2 + c` for all `α ∈ [-2, 2]` equals `π ^ 2 / 6`, since
`I(2) = c`, `I(0) = -(π ^ 2 / 8) + c`, and `I(2) = 4 * I(0)`. -/
theorem feynmanBaselIntegral_const_eq_pi_sq_div_six {c : ℝ}
    (hc : ∀ α ∈ Set.Icc (-2 : ℝ) 2,
      feynmanBaselIntegral α = -(1 / 2) * Real.arccos (α / 2) ^ 2 + c) :
    c = π ^ 2 / 6 := by
  have h2 := hc 2 ⟨by norm_num, le_rfl⟩
  have h0 := hc 0 ⟨by norm_num, by norm_num⟩
  rw [div_self two_ne_zero, Real.arccos_one] at h2
  rw [zero_div, Real.arccos_zero] at h0
  have hsym := feynmanBaselIntegral_two_eq_four_mul_zero
  linarith

/-- Exact value of the parametric Feynman integral at `α = 2`: `I(2) = π^2 / 6`. -/
@[simp, grind =]
theorem feynmanBaselIntegral_two : feynmanBaselIntegral 2 = π ^ 2 / 6 := by
  obtain ⟨c, hc⟩ := exists_const_feynmanBaselIntegral
  have hc_eq := feynmanBaselIntegral_const_eq_pi_sq_div_six hc
  have h2 := hc 2 ⟨by norm_num, le_rfl⟩
  rw [div_self two_ne_zero, Real.arccos_one, hc_eq] at h2
  linarith

/-- Closed-form evaluation of `feynmanBaselIntegral α` across the entire closed interval
`[-2, 2]`: `I(α) = -(1 / 2) * arccos (α / 2) ^ 2 + π ^ 2 / 6`. -/
theorem feynmanBaselIntegral_eq {α : ℝ} (hα : α ∈ Set.Icc (-2 : ℝ) 2) :
    feynmanBaselIntegral α = -(1 / 2) * Real.arccos (α / 2) ^ 2 + π ^ 2 / 6 := by
  have h := feynmanBaselIntegral_sub_neg_half_arccos_sq_eq_of_mem_Icc hα ⟨by norm_num, le_rfl⟩
  rw [div_self two_ne_zero, Real.arccos_one, feynmanBaselIntegral_two] at h
  linarith

/-- Exact value of the parametric Feynman integral at `α = 0`: `I(0) = π^2 / 24`. -/
@[simp, grind =]
theorem feynmanBaselIntegral_zero : feynmanBaselIntegral 0 = π ^ 2 / 24 := by
  rw [feynmanBaselIntegral_eq ⟨by norm_num, by norm_num⟩, zero_div, Real.arccos_zero]
  ring

/-- Evaluation of the motivating integral `∫ x in (0, ∞), log (1 + exp (-2 * x)) = π^2 / 24`. -/
theorem integral_Ioi_log_one_add_exp_neg_two_mul :
    (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-2 * x))) = π ^ 2 / 24 := by
  rw [← feynmanBaselIntegral_zero_eq, feynmanBaselIntegral_zero]

/-- Evaluation of `∫ x in (0, ∞), log (1 + exp (-x)) = π^2 / 12`. -/
theorem integral_Ioi_log_one_add_exp_neg :
    (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + Real.exp (-x))) = π ^ 2 / 12 := by
  have h := feynmanBaselIntegral_two_eq_two_mul
  rw [feynmanBaselIntegral_two] at h
  linarith

/-- At `α = -2`, the integrand factors as `(1 - exp (-x))^2`, giving
`I(-2) = 2 * ∫ x in (0, ∞), log (1 - exp (-x))`. -/
theorem feynmanBaselIntegral_neg_two_eq_two_mul :
    feynmanBaselIntegral (-2) = 2 * ∫ x in Set.Ioi (0 : ℝ), Real.log (1 - Real.exp (-x)) := by
  rw [feynmanBaselIntegral_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [exp_neg_two_mul_eq_sq,
    show 1 + (-2 : ℝ) * Real.exp (-x) + Real.exp (-x) ^ 2 = (1 - Real.exp (-x)) ^ 2 by ring,
    Real.log_pow]
  norm_num

/-- Exact value of the parametric Feynman integral at `α = -2`: `I(-2) = -(π^2 / 3)`. -/
@[simp, grind =]
theorem feynmanBaselIntegral_neg_two : feynmanBaselIntegral (-2) = -(π ^ 2 / 3) := by
  rw [feynmanBaselIntegral_eq ⟨le_rfl, by norm_num⟩,
    show (-2 : ℝ) / 2 = -1 by norm_num, Real.arccos_neg_one]
  ring

/-- Evaluation of the Basel logarithmic integral:
`∫ x in (0, ∞), log (1 - exp (-x)) = -(π^2 / 6)`. -/
theorem integral_Ioi_log_one_sub_exp_neg :
    (∫ x in Set.Ioi (0 : ℝ), Real.log (1 - Real.exp (-x))) = -(π ^ 2 / 6) := by
  have h := feynmanBaselIntegral_neg_two_eq_two_mul
  rw [feynmanBaselIntegral_neg_two] at h
  linarith

end Papers.arxiv_2312_04608
