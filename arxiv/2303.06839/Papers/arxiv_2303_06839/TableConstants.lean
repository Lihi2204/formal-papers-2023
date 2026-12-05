module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Narayanaswamy Balakrishnan,
   Raul Matsushita, "A closed-form expression for the variance of truncated distribution and its
   uses", arXiv:2303.06839 (v1), https://arxiv.org/abs/2303.06839. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06839.SymmetricCase
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Laplace.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic
public import TauCeti.Probability.Distributions.StudentT.Cdf
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Closed-Form Skewing Constants $C(\ell)$ for Table 1 Distributions

This module formalizes the explicit evaluations of the skewing constant
$C(\ell) = \frac{2}{\ell^2} \int_0^\ell y G(y) \, \mathrm{d}y$ for all five benchmark symmetric
distributions in Table 1 (Normal, Student-$t$ with $\nu = 2$, Cauchy, Laplace, and Logistic),
stated directly on their canonical `Mathlib`/`TauCeti` probability measures and
`TauCeti.Polylog.polylog 2`, together with the Erratum 1 counterexample for Row 2, from Section
2.2 of Roberto Vila, Narayanaswamy Balakrishnan, and Raul Matsushita, *"A closed-form expression
for the variance of truncated distribution and its uses"* (`arXiv:2303.06839v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06839.skewingConstC_gaussianReal_zero_one`:
  closed-form formula for $C(\ell)$ for the standard normal distribution $\Phi$.
* `Papers.arxiv_2303_06839.cdf_studentTMeasure_two_eq`,
  `Papers.arxiv_2303_06839.cdf_studentTMeasure_two_eq_of_nonneg`,
  `Papers.arxiv_2303_06839.instIsSkewingFunctionCdfStudentTMeasureTwo`,
  `Papers.arxiv_2303_06839.skewingConstC_studentTMeasure_two`:
  closed-form cumulative distribution function, skewing-function symmetry, and Table 1 constant
  $C(\ell)$ for `TauCeti.Probability.studentTMeasure 2`.
* `Papers.arxiv_2303_06839.printedStudentT2G`,
  `Papers.arxiv_2303_06839.not_isSkewingFunction_printedStudentT2G`,
  `Papers.arxiv_2303_06839.skewingConstC_printedStudentT2G`,
  `Papers.arxiv_2303_06839.skewingConstC_printedStudentT2G_ne_table1`:
  counterexample showing that the literal expression $\frac{1}{2}(1 + \sqrt{x^2/(x^2+1)})$ printed
  in Column 2 of Row 2 is even rather than a skewing function and integrates to a different value
  than Column 3.
* `Papers.arxiv_2303_06839.instIsSkewingFunctionCdfCauchyMeasureZeroOne`,
  `Papers.arxiv_2303_06839.skewingConstC_cauchyMeasure_zero_one`:
  closed-form formula for $C(\ell)$ for the standard Cauchy distribution.
* `Papers.arxiv_2303_06839.instIsSkewingFunctionCdfLaplaceMeasureZeroOne`,
  `Papers.arxiv_2303_06839.skewingConstC_laplaceMeasure_zero_one`:
  closed-form formula for $C(\ell)$ for the standard Laplace distribution.
* `Papers.arxiv_2303_06839.polylog_two_ofReal_eq_neg_integral`,
  `Papers.arxiv_2303_06839.polylog_two_ofReal_re`,
  `Papers.arxiv_2303_06839.instIsSkewingFunctionCdfLogisticMeasureZeroOne`,
  `Papers.arxiv_2303_06839.skewingConstC_logisticMeasure_zero_one`:
  agreement of `TauCeti.Polylog.polylog 2` on $(-\infty, 0]$ with the paper's integral
  $-\int_0^z \frac{\log(1-x)}{x}\,\mathrm{d}x$ and the closed-form formula for $C(\ell)$ for the
  standard logistic distribution.

## Source correspondence

* Table 1, Row 1 (Normal) ↔ `skewingConstC_gaussianReal_zero_one`
* Table 1, Row 2 (Student-$t$, $\nu = 2$) ↔ `cdf_studentTMeasure_two_eq`,
  `cdf_studentTMeasure_two_eq_of_nonneg`, `instIsSkewingFunctionCdfStudentTMeasureTwo`,
  `skewingConstC_studentTMeasure_two`
* Table 1, Row 3 (Cauchy) ↔ `instIsSkewingFunctionCdfCauchyMeasureZeroOne`,
  `skewingConstC_cauchyMeasure_zero_one`
* Table 1, Row 4 (Laplace) ↔ `instIsSkewingFunctionCdfLaplaceMeasureZeroOne`,
  `skewingConstC_laplaceMeasure_zero_one`
* Table 1, Row 5 (Logistic) & line 720 ($\mathrm{Li}_2$) ↔
  `polylog_two_ofReal_eq_neg_integral`, `polylog_two_ofReal_re`,
  `instIsSkewingFunctionCdfLogisticMeasureZeroOne`, `skewingConstC_logisticMeasure_zero_one`

## Formalization Notes

* **Table 1, Row 2 (Student-$t$, $\nu = 2$, `arXiv:2303.06839v1`, lines 672–685)**: Column 2
  prints $G(x) = \frac{1}{2}\left(1 + \sqrt{\frac{x^2}{x^2+1}}\right)$, whereas Column 3 prints
  $C(\ell) = \frac{1}{2\ell^2}\left\{\ell^2 + \frac{1}{\ell}\sqrt{\frac{\ell^2}{2+\ell^2}}
  \left[2\ell + \ell^3 - 2\sqrt{2+\ell^2}\,
  \mathrm{arcsinh}\left(\frac{\ell}{\sqrt{2}}\right)\right]\right\}$.
  The printed Column 2 expression is even in $x$ and has $x^2 + 1$ in the denominator rather than
  $2 + x^2$; it violates the skewing-function symmetry $G(-x) = 1 - G(x)$
  (`not_isSkewingFunction_printedStudentT2G`) and its integral on $[0, \ell]$ differs from Column
  3 (`skewingConstC_printedStudentT2G`, `skewingConstC_printedStudentT2G_ne_table1`). The genuine
  Student-$t$ ($\nu = 2$) cumulative distribution function
  `ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2)` equals
  $\frac{1}{2}\left(1 + \frac{x}{\sqrt{2+x^2}}\right)$, satisfies `IsSkewingFunction`, and
  produces the exact Column 3 formula (`skewingConstC_studentTMeasure_two`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_06839

/-! ### Table 1, Row 1: Standard Normal distribution -/

private noncomputable def normalMomentPrimitive (y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (y * (y + Real.exp (-y ^ 2 / 2) * √(2 / Real.pi)) +
    (y ^ 2 - 1) * TauCeti.Real.erf (y / √2))

private theorem hasDerivAt_normalMomentPrimitive (y : ℝ) :
    HasDerivAt normalMomentPrimitive
      (y * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y) y := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
      ((-y) * Real.exp (-y ^ 2 / 2)) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-y) y := by
      convert (((hasDerivAt_pow 2 y).neg).div_const (2 : ℝ)) using 1
      ring
    simpa only [mul_comm (Real.exp _)] using h1.exp
  have h_term1 : HasDerivAt (fun t : ℝ ↦ t * (t + Real.exp (-t ^ 2 / 2) * √(2 / Real.pi)))
      (2 * y + (1 - y ^ 2) * Real.exp (-y ^ 2 / 2) * √(2 / Real.pi)) y := by
    have h_inner : HasDerivAt (fun t : ℝ ↦ t + Real.exp (-t ^ 2 / 2) * √(2 / Real.pi))
        (1 + ((-y) * Real.exp (-y ^ 2 / 2)) * √(2 / Real.pi)) y :=
      (hasDerivAt_id' y).add (h_exp.mul_const _)
    convert (hasDerivAt_id' y).mul h_inner using 1
    ring
  have h_erf_comp : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf (t / √2))
      (√(2 / Real.pi) * Real.exp (-y ^ 2 / 2)) y := by
    have h1 := (TauCeti.Real.hasDerivAt_erf (y / √2)).comp y
      ((hasDerivAt_id' y).div_const √2)
    refine h1.congr_deriv ?_
    have hsq : -(y / √2) ^ 2 = -y ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two, neg_div]
    have hconst : (2 / √Real.pi) * (1 / √2) = √(2 / Real.pi) := by
      rw [Real.sqrt_div zero_le_two]
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp [hsqrt2.ne', (Real.sqrt_pos.mpr hpi).ne']
      exact h2.symm
    rw [hsq]
    linear_combination Real.exp (-y ^ 2 / 2) * hconst
  have h_term2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) * TauCeti.Real.erf (t / √2))
      (2 * y * TauCeti.Real.erf (y / √2) +
        (y ^ 2 - 1) * (√(2 / Real.pi) * Real.exp (-y ^ 2 / 2))) y := by
    have h_poly : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).sub_const 1
    exact h_poly.mul h_erf_comp
  have h_all : HasDerivAt normalMomentPrimitive
      ((1 / 4 : ℝ) * ((2 * y + (1 - y ^ 2) * Real.exp (-y ^ 2 / 2) * √(2 / Real.pi)) +
        (2 * y * TauCeti.Real.erf (y / √2) +
          (y ^ 2 - 1) * (√(2 / Real.pi) * Real.exp (-y ^ 2 / 2))))) y := by
    unfold normalMomentPrimitive
    exact (h_term1.add h_term2).const_mul (1 / 4 : ℝ)
  refine h_all.congr_deriv ?_
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
  ring

/-- Closed-form expression for the skewing constant $C(\ell)$ of the standard normal distribution
$\Phi$ (Table 1, Row 1):
$$C(\ell) = \frac{1}{2\ell^2}\left\{\ell\left[\ell + \exp\left(-\frac{\ell^2}{2}\right)
\sqrt{\frac{2}{\pi}}\right] +
(\ell^2 - 1)\,\mathrm{erf}\left(\frac{\ell}{\sqrt{2}}\right)\right\}.$$ -/
theorem skewingConstC_gaussianReal_zero_one {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    skewingConstC (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) ℓ =
      (1 / (2 * ℓ ^ 2)) *
        (ℓ * (ℓ + Real.exp (-ℓ ^ 2 / 2) * √(2 / Real.pi)) +
          (ℓ ^ 2 - 1) * TauCeti.Real.erf (ℓ / √2)) := by
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ y * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y)
      volume 0 ℓ := by
    have hcont : Continuous
        (fun y : ℝ ↦ y * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) y) := by
      have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) =
          fun y : ℝ ↦ (1 + TauCeti.Real.erf (y / √2)) / 2 :=
        funext TauCeti.Probability.cdf_gaussianReal_zero_one
      rw [hcdf]
      fun_prop
    exact hcont.intervalIntegrable 0 ℓ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_normalMomentPrimitive y) hint
  have h0 : normalMomentPrimitive 0 = 0 := by
    simp [normalMomentPrimitive]
  rw [skewingConstC_apply, hftc, h0, sub_zero, normalMomentPrimitive]
  have hℓ2 : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ
  field_simp [hℓ2]
  ring

/-! ### Table 1, Row 2: Student-$t$ ($\nu = 2$) distribution and Erratum 1 counterexample -/

/-- The cumulative distribution function of `TauCeti.Probability.studentTMeasure 2` equals
$\frac{1}{2}\left(1 + \frac{x}{\sqrt{2 + x^2}}\right)$ on the entire real line. -/
theorem cdf_studentTMeasure_two_eq (x : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2) x =
      (1 + x / √(2 + x ^ 2)) / 2 := by
  rw [TauCeti.Probability.cdf_studentTMeasure_eq (by norm_num : (0 : ℝ) < 2) x]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  have hz0 : 0 ≤ 2 / (2 + x ^ 2) := by positivity
  have hz1 : 2 / (2 + x ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
  have hsub : 1 - 2 / (2 + x ^ 2) = x ^ 2 / (2 + x ^ 2) := by
    field_simp [show (2 : ℝ) + x ^ 2 ≠ 0 by positivity]
    ring
  rw [h1, TauCeti.regularizedIncompleteBeta_one_left one_half_pos hz0 hz1, hsub,
    ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs]
  split_ifs with hx
  · rw [abs_of_neg hx]
    ring
  · rw [abs_of_nonneg (not_lt.mp hx)]
    ring

/-- On the nonnegative half-line `0 ≤ x`, the cumulative distribution function of
`TauCeti.Probability.studentTMeasure 2` takes the radical form
$\frac{1}{2}\left(1 + \sqrt{\frac{x^2}{2 + x^2}}\right)$. -/
theorem cdf_studentTMeasure_two_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2) x =
      (1 + √(x ^ 2 / (2 + x ^ 2))) / 2 := by
  rw [cdf_studentTMeasure_two_eq, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx]

/-- The cumulative distribution function of the Student-$t$ ($\nu = 2$) distribution
`TauCeti.Probability.studentTMeasure 2` is a skewing function. -/
instance instIsSkewingFunctionCdfStudentTMeasureTwo :
    IsSkewingFunction (ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2)) where
  nonneg := ProbabilityTheory.cdf_nonneg (TauCeti.Probability.studentTMeasure 2)
  neg_eq x := by
    rw [cdf_studentTMeasure_two_eq (-x), cdf_studentTMeasure_two_eq x, neg_sq]
    ring

private theorem continuous_cdf_studentTMeasure_two :
    Continuous (ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2)) := by
  have hfun : (ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2) : ℝ → ℝ) =
      fun x ↦ (1 + x / √(2 + x ^ 2)) / 2 :=
    funext cdf_studentTMeasure_two_eq
  rw [hfun]
  refine (continuous_const.add (continuous_id.div ?_ ?_)).div_const 2
  · fun_prop
  · intro x
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

private noncomputable def studentT2MomentPrimitive (y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (y ^ 2 + y * √(2 + y ^ 2) - 2 * Real.arsinh (y / √2))

private theorem hasDerivAt_studentT2MomentPrimitive (y : ℝ) :
    HasDerivAt studentT2MomentPrimitive
      (y * ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2) y) y := by
  have hpos : 0 < 2 + y ^ 2 := by positivity
  have hsqrt_pos : 0 < √(2 + y ^ 2) := Real.sqrt_pos.mpr hpos
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have h_quad : HasDerivAt (fun t : ℝ ↦ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add 2
  have h_sqrt : HasDerivAt (fun t : ℝ ↦ √(2 + t ^ 2)) (y / √(2 + y ^ 2)) y := by
    convert h_quad.sqrt hpos.ne' using 1
    ring
  have h_mul_sqrt : HasDerivAt (fun t : ℝ ↦ t * √(2 + t ^ 2))
      (√(2 + y ^ 2) + y ^ 2 / √(2 + y ^ 2)) y := by
    convert (hasDerivAt_id' y).mul h_sqrt using 1
    ring
  have h_arsinh : HasDerivAt (fun t : ℝ ↦ 2 * Real.arsinh (t / √2))
      (2 / √(2 + y ^ 2)) y := by
    have h1 := (((hasDerivAt_id' y).div_const √2).arsinh).const_mul 2
    refine h1.congr_deriv ?_
    have hsq : 1 + (y / √2) ^ 2 = (2 + y ^ 2) / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
      ring
    dsimp only [smul_eq_mul]
    rw [hsq, Real.sqrt_div hpos.le]
    field_simp [hsqrt_pos.ne', hsqrt2_pos.ne']
  have h_all : HasDerivAt studentT2MomentPrimitive
      ((1 / 4 : ℝ) * (2 * y + (√(2 + y ^ 2) + y ^ 2 / √(2 + y ^ 2)) - 2 / √(2 + y ^ 2))) y := by
    unfold studentT2MomentPrimitive
    have h_y2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact ((h_y2.add h_mul_sqrt).sub h_arsinh).const_mul (1 / 4 : ℝ)
  refine h_all.congr_deriv ?_
  rw [cdf_studentTMeasure_two_eq]
  field_simp [hsqrt_pos.ne']
  rw [Real.sq_sqrt hpos.le]
  ring

/-- Closed-form expression for the skewing constant $C(\ell)$ of the Student-$t$ ($\nu = 2$)
distribution `TauCeti.Probability.studentTMeasure 2` for `0 < ℓ`, matching Column 3 of Row 2 in
Table 1:
$$C(\ell) = \frac{1}{2\ell^2}\left\{\ell^2 + \frac{1}{\ell}\sqrt{\frac{\ell^2}{2 + \ell^2}}
\left[2\ell + \ell^3 - 2\sqrt{2 + \ell^2}\,
\mathrm{arcsinh}\left(\frac{\ell}{\sqrt{2}}\right)\right]\right\}.$$ -/
theorem skewingConstC_studentTMeasure_two {ℓ : ℝ} (hℓ : 0 < ℓ) :
    skewingConstC (ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2)) ℓ =
      (1 / (2 * ℓ ^ 2)) *
        (ℓ ^ 2 + (1 / ℓ) * √(ℓ ^ 2 / (2 + ℓ ^ 2)) *
          (2 * ℓ + ℓ ^ 3 - 2 * √(2 + ℓ ^ 2) * Real.arsinh (ℓ / √2))) := by
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ y * ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2) y)
      volume 0 ℓ :=
    (continuous_id.mul continuous_cdf_studentTMeasure_two).intervalIntegrable 0 ℓ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_studentT2MomentPrimitive y) hint
  have h0 : studentT2MomentPrimitive 0 = 0 := by
    simp [studentT2MomentPrimitive]
  rw [skewingConstC_apply, hftc, h0, sub_zero, studentT2MomentPrimitive]
  have hpos : 0 < 2 + ℓ ^ 2 := by positivity
  have hsqrt_pos : 0 < √(2 + ℓ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [Real.sqrt_div (sq_nonneg ℓ), Real.sqrt_sq hℓ.le]
  have hsq : √(2 + ℓ ^ 2) * √(2 + ℓ ^ 2) = 2 + ℓ ^ 2 := Real.mul_self_sqrt hpos.le
  field_simp [hℓ.ne', hsqrt_pos.ne']
  linear_combination 4 * ℓ * hsq

/-- The literal function
$G_{\mathrm{printed}}(x) = \frac{1}{2}\left(1 + \sqrt{\frac{x^2}{x^2+1}}\right)$
printed in Column 2 of Row 2 of Table 1. -/
noncomputable def printedStudentT2G (x : ℝ) : ℝ :=
  (1 + √(x ^ 2 / (x ^ 2 + 1))) / 2

/-- Definitional unfolding of `printedStudentT2G`. -/
theorem printedStudentT2G_def (x : ℝ) :
    printedStudentT2G x = (1 + √(x ^ 2 / (x ^ 2 + 1))) / 2 :=
  rfl

/-- Evaluation formula for `printedStudentT2G`. -/
@[simp, grind =]
theorem printedStudentT2G_apply (x : ℝ) :
    printedStudentT2G x = (1 + √(x ^ 2 / (x ^ 2 + 1))) / 2 :=
  rfl

private theorem continuous_printedStudentT2G : Continuous printedStudentT2G := by
  unfold printedStudentT2G
  refine (continuous_const.add (Real.continuous_sqrt.comp ?_)).div_const 2
  refine (continuous_pow 2).div ((continuous_pow 2).add continuous_const) fun x ↦ ?_
  positivity

/-- The literal expression `printedStudentT2G` printed in Column 2 of Row 2 of Table 1 is even in
`x` and therefore is not a skewing function (`G (-1) ≠ 1 - G 1`). -/
theorem not_isSkewingFunction_printedStudentT2G :
    ¬ IsSkewingFunction printedStudentT2G := by
  intro h
  have hsym := h.neg_eq 1
  simp only [printedStudentT2G_apply, neg_sq, one_pow] at hsym
  have hpos : (0 : ℝ) < √(1 / (1 + 1)) := Real.sqrt_pos.mpr (by norm_num)
  linarith

private noncomputable def printedStudentT2MomentPrimitive (y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (y ^ 2 + y * √(1 + y ^ 2) - Real.arsinh y)

private theorem hasDerivAt_printedStudentT2MomentPrimitive {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt printedStudentT2MomentPrimitive (y * printedStudentT2G y) y := by
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + y ^ 2) := Real.sqrt_pos.mpr hpos
  have h_quad : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add 1
  have h_sqrt : HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (y / √(1 + y ^ 2)) y := by
    convert h_quad.sqrt hpos.ne' using 1
    ring
  have h_mul_sqrt : HasDerivAt (fun t : ℝ ↦ t * √(1 + t ^ 2))
      (√(1 + y ^ 2) + y ^ 2 / √(1 + y ^ 2)) y := by
    convert (hasDerivAt_id' y).mul h_sqrt using 1
    ring
  have h_arsinh : HasDerivAt Real.arsinh (1 / √(1 + y ^ 2)) y := by
    simpa [one_div] using Real.hasDerivAt_arsinh y
  have h_all : HasDerivAt printedStudentT2MomentPrimitive
      ((1 / 4 : ℝ) * (2 * y + (√(1 + y ^ 2) + y ^ 2 / √(1 + y ^ 2)) - 1 / √(1 + y ^ 2))) y := by
    unfold printedStudentT2MomentPrimitive
    have h_y2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact ((h_y2.add h_mul_sqrt).sub h_arsinh).const_mul (1 / 4 : ℝ)
  refine h_all.congr_deriv ?_
  rw [printedStudentT2G_apply, add_comm (y ^ 2) 1, Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy]
  field_simp [hsqrt_pos.ne']
  rw [Real.sq_sqrt hpos.le]
  ring

/-- For `0 < ℓ`, the constant $C(\ell)$ computed from the literal Column 2 expression
`printedStudentT2G` is
$\frac{1}{2\ell^2}(\ell^2 + \ell\sqrt{1 + \ell^2} - \mathrm{arcsinh}(\ell))$. -/
theorem skewingConstC_printedStudentT2G {ℓ : ℝ} (hℓ : 0 < ℓ) :
    skewingConstC printedStudentT2G ℓ =
      (1 / (2 * ℓ ^ 2)) * (ℓ ^ 2 + ℓ * √(1 + ℓ ^ 2) - Real.arsinh ℓ) := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ y * printedStudentT2G y) volume 0 ℓ :=
    (continuous_id.mul continuous_printedStudentT2G).intervalIntegrable 0 ℓ
  have hderiv : ∀ y ∈ Set.uIcc 0 ℓ,
      HasDerivAt printedStudentT2MomentPrimitive (y * printedStudentT2G y) y := by
    intro y hy
    rw [Set.uIcc_of_le hℓ.le] at hy
    exact hasDerivAt_printedStudentT2MomentPrimitive hy.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have h0 : printedStudentT2MomentPrimitive 0 = 0 := by
    simp [printedStudentT2MomentPrimitive]
  rw [skewingConstC_apply, hftc, h0, sub_zero, printedStudentT2MomentPrimitive]
  field_simp [hℓ.ne']
  ring

/-- Counterexample for Table 1, Row 2: for every $\ell > 0$, the skewing constant $C(\ell)$ of the
literal Column 2 expression `printedStudentT2G` strictly exceeds (and thus does not equal) the
Column 3 formula. -/
theorem skewingConstC_printedStudentT2G_ne_table1 {ℓ : ℝ} (hℓ : 0 < ℓ) :
    skewingConstC printedStudentT2G ℓ ≠
      (1 / (2 * ℓ ^ 2)) *
        (ℓ ^ 2 + (1 / ℓ) * √(ℓ ^ 2 / (2 + ℓ ^ 2)) *
          (2 * ℓ + ℓ ^ 3 - 2 * √(2 + ℓ ^ 2) * Real.arsinh (ℓ / √2))) := by
  rw [← skewingConstC_studentTMeasure_two hℓ]
  let F : ℝ → ℝ := ProbabilityTheory.cdf (TauCeti.Probability.studentTMeasure 2)
  have hint_t2 : IntervalIntegrable (fun y : ℝ ↦ y * F y) volume 0 ℓ :=
    (continuous_id.mul continuous_cdf_studentTMeasure_two).intervalIntegrable 0 ℓ
  have hint_pr : IntervalIntegrable (fun y : ℝ ↦ y * printedStudentT2G y) volume 0 ℓ :=
    (continuous_id.mul continuous_printedStudentT2G).intervalIntegrable 0 ℓ
  have hint_sub : IntervalIntegrable
      (fun y : ℝ ↦ y * printedStudentT2G y - y * F y) volume 0 ℓ :=
    hint_pr.sub hint_t2
  have hint_half : IntervalIntegrable
      (fun y : ℝ ↦ y * printedStudentT2G y - y * F y) volume (ℓ / 2) ℓ :=
    hint_sub.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hℓ.le]
      exact Set.Icc_subset_Icc (by linarith) le_rfl)
  have hint_left : IntervalIntegrable
      (fun y : ℝ ↦ y * printedStudentT2G y - y * F y) volume 0 (ℓ / 2) :=
    hint_sub.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hℓ.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hnonneg : ∀ y ∈ Set.Icc (0 : ℝ) ℓ,
      0 ≤ y * printedStudentT2G y - y * F y := by
    intro y hy
    dsimp only [F]
    rw [printedStudentT2G_apply, cdf_studentTMeasure_two_eq_of_nonneg hy.1]
    have hle : y ^ 2 / (2 + y ^ 2) ≤ y ^ 2 / (y ^ 2 + 1) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
    have hsqrt : √(y ^ 2 / (2 + y ^ 2)) ≤ √(y ^ 2 / (y ^ 2 + 1)) := Real.sqrt_le_sqrt hle
    nlinarith [hy.1]
  let D : ℝ := √(ℓ ^ 2 + 1) * √(2 + ℓ ^ 2) * (√(ℓ ^ 2 + 1) + √(2 + ℓ ^ 2))
  have hD_pos : 0 < D := by
    dsimp only [D]
    positivity
  let c : ℝ := (ℓ ^ 2 / 8) / D
  have hc_pos : 0 < c := by
    dsimp only [c]
    positivity
  have hlower_half : ∀ y ∈ Set.Icc (ℓ / 2) ℓ,
      c ≤ y * printedStudentT2G y - y * F y := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    dsimp only [F]
    rw [printedStudentT2G_apply, cdf_studentTMeasure_two_eq,
      Real.sqrt_div (sq_nonneg y), Real.sqrt_sq hy0]
    have hpos1 : 0 < y ^ 2 + 1 := by positivity
    have hpos2 : 0 < 2 + y ^ 2 := by positivity
    have ha_pos : 0 < √(y ^ 2 + 1) := Real.sqrt_pos.mpr hpos1
    have hb_pos : 0 < √(2 + y ^ 2) := Real.sqrt_pos.mpr hpos2
    have hdenom_pos : 0 < √(y ^ 2 + 1) * √(2 + y ^ 2) * (√(y ^ 2 + 1) + √(2 + y ^ 2)) := by
      positivity
    have h_alg : y * ((1 + y / √(y ^ 2 + 1)) / 2) - y * ((1 + y / √(2 + y ^ 2)) / 2) =
        (y ^ 2 / 2) / (√(y ^ 2 + 1) * √(2 + y ^ 2) * (√(y ^ 2 + 1) + √(2 + y ^ 2))) := by
      have hsq1 : √(y ^ 2 + 1) ^ 2 = y ^ 2 + 1 := Real.sq_sqrt hpos1.le
      have hsq2 : √(2 + y ^ 2) ^ 2 = 2 + y ^ 2 := Real.sq_sqrt hpos2.le
      field_simp [ha_pos.ne', hb_pos.ne', (add_pos ha_pos hb_pos).ne']
      nlinarith [hsq1, hsq2]
    rw [h_alg]
    have hy2_le : y ^ 2 ≤ ℓ ^ 2 := by nlinarith [hy.1, hy.2]
    have hy2_ge : ℓ ^ 2 / 8 ≤ y ^ 2 / 2 := by nlinarith [hy.1]
    have hsqrt1 : √(y ^ 2 + 1) ≤ √(ℓ ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    have hsqrt2 : √(2 + y ^ 2) ≤ √(2 + ℓ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hD_le : √(y ^ 2 + 1) * √(2 + y ^ 2) * (√(y ^ 2 + 1) + √(2 + y ^ 2)) ≤ D := by
      dsimp only [D]
      exact mul_le_mul (mul_le_mul hsqrt1 hsqrt2 hb_pos.le (Real.sqrt_nonneg _))
        (add_le_add hsqrt1 hsqrt2) (by positivity) (by positivity)
    exact (div_le_div_of_nonneg_right hy2_ge hD_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hdenom_pos hD_le)
  have h_int_left : 0 ≤ ∫ y in (0 : ℝ)..(ℓ / 2), (y * printedStudentT2G y - y * F y) :=
    intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
      hnonneg y ⟨hy.1, hy.2.trans (by linarith)⟩
  have h_int_right :
      (ℓ - ℓ / 2) • c ≤
        ∫ y in (ℓ / 2)..ℓ, (y * printedStudentT2G y - y * F y) := by
    simpa only [intervalIntegral.integral_const] using
      intervalIntegral.integral_mono_on (by linarith : ℓ / 2 ≤ ℓ)
        intervalIntegrable_const hint_half hlower_half
  rw [smul_eq_mul] at h_int_right
  have h_split := (intervalIntegral.integral_add_adjacent_intervals hint_left hint_half).symm
  rw [intervalIntegral.integral_sub hint_pr hint_t2] at h_split
  have h_prod_pos : 0 < (ℓ - ℓ / 2) * c := mul_pos (by linarith) hc_pos
  have h_lt : (∫ y in (0 : ℝ)..ℓ, y * F y) <
      ∫ y in (0 : ℝ)..ℓ, y * printedStudentT2G y := by
    linarith
  rw [skewingConstC_apply, skewingConstC_apply]
  have h_scale_pos : 0 < 2 / ℓ ^ 2 := by positivity
  exact (mul_lt_mul_of_pos_left h_lt h_scale_pos).ne'

/-! ### Table 1, Row 3: Standard Cauchy distribution -/

/-- The cumulative distribution function of the standard Cauchy distribution
`ProbabilityTheory.cauchyMeasure 0 1` is a skewing function. -/
instance instIsSkewingFunctionCdfCauchyMeasureZeroOne :
    IsSkewingFunction (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) where
  nonneg := ProbabilityTheory.cdf_nonneg (ProbabilityTheory.cauchyMeasure 0 1)
  neg_eq x := by
    rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (-x),
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero x]
    simp only [sub_zero, NNReal.coe_one, div_one, Real.arctan_neg]
    ring

private noncomputable def cauchyMomentPrimitive (y : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) * (y * (y * Real.pi - 2) + 2 * (1 + y ^ 2) * Real.arctan y)

private theorem hasDerivAt_cauchyMomentPrimitive (y : ℝ) :
    HasDerivAt cauchyMomentPrimitive
      (y * ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (t * Real.pi - 2)) (2 * y * Real.pi - 2) y := by
    have h_inner : HasDerivAt (fun t : ℝ ↦ t * Real.pi - 2) Real.pi y := by
      simpa using ((hasDerivAt_id' y).mul_const Real.pi).sub_const 2
    convert (hasDerivAt_id' y).mul h_inner using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2) * Real.arctan t)
      (4 * y * Real.arctan y + 2) y := by
    have h_poly : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t ^ 2)) (4 * y) y := by
      convert ((hasDerivAt_pow 2 y).const_add 1).const_mul 2 using 1
      ring
    have h_prod := h_poly.mul (Real.hasDerivAt_arctan y)
    refine h_prod.congr_deriv ?_
    have hpos : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    field_simp [hpos]
  have h_all : HasDerivAt cauchyMomentPrimitive
      ((1 / (4 * Real.pi)) * ((2 * y * Real.pi - 2) + (4 * y * Real.arctan y + 2))) y := by
    unfold cauchyMomentPrimitive
    exact (h1.add h2).const_mul (1 / (4 * Real.pi))
  refine h_all.congr_deriv ?_
  rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero y]
  simp only [sub_zero, NNReal.coe_one, div_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- Closed-form expression for the skewing constant $C(\ell)$ of the standard Cauchy distribution
(Table 1, Row 3):
$$C(\ell) = \frac{1}{2\pi\ell^2}\left[\ell(\ell\pi - 2) + 2(1 + \ell^2)\arctan(\ell)\right].$$ -/
theorem skewingConstC_cauchyMeasure_zero_one {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    skewingConstC (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) ℓ =
      (1 / (2 * Real.pi * ℓ ^ 2)) *
        (ℓ * (ℓ * Real.pi - 2) + 2 * (1 + ℓ ^ 2) * Real.arctan ℓ) := by
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ y * ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) y)
      volume 0 ℓ := by
    have hcont : Continuous
        (fun y : ℝ ↦ y * ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) y) := by
      have hcdf : ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) =
          fun y : ℝ ↦ 1 / 2 + Real.arctan y / Real.pi := by
        ext y
        simp
      rw [hcdf]
      fun_prop
    exact hcont.intervalIntegrable 0 ℓ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_cauchyMomentPrimitive y) hint
  have h0 : cauchyMomentPrimitive 0 = 0 := by
    simp [cauchyMomentPrimitive]
  rw [skewingConstC_apply, hftc, h0, sub_zero, cauchyMomentPrimitive]
  have hℓ2 : ℓ ^ 2 ≠ 0 := pow_ne_zero 2 hℓ
  field_simp [hℓ2, Real.pi_ne_zero]
  ring

/-! ### Table 1, Row 4: Standard Laplace distribution -/

/-- The cumulative distribution function of the standard Laplace distribution
`TauCeti.Probability.laplaceMeasure 0 1` is a skewing function. -/
instance instIsSkewingFunctionCdfLaplaceMeasureZeroOne :
    IsSkewingFunction (ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1)) where
  nonneg := ProbabilityTheory.cdf_nonneg (TauCeti.Probability.laplaceMeasure 0 1)
  neg_eq x := by
    rw [TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 (-x),
      TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 x]
    simp only [sub_zero, div_one, neg_neg]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnx : ¬ (-x < 0) := by linarith
      rw [ite_eq_left hx, ite_eq_right hnx]
    · norm_num
    · have hnx : -x < 0 := by linarith
      have hx' : ¬ (x < 0) := by linarith
      rw [ite_eq_left hnx, ite_eq_right hx']
      ring

private noncomputable def laplaceMomentPrimitive (y : ℝ) : ℝ :=
  y ^ 2 / 2 + (1 / 2 : ℝ) * (1 + y) * Real.exp (-y)

private theorem hasDerivAt_laplaceMomentPrimitive (y : ℝ) :
    HasDerivAt laplaceMomentPrimitive (y * (1 - Real.exp (-y) / 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y y := by
    convert (hasDerivAt_pow 2 y).div_const 2 using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 + t) * Real.exp (-t))
      (-(1 / 2 : ℝ) * y * Real.exp (-y)) y := by
    have h_lin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 + t)) (1 / 2 : ℝ) y := by
      convert ((hasDerivAt_id' y).const_add 1).const_mul (1 / 2 : ℝ) using 1
      ring
    have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-y)) y := by
      simpa using (hasDerivAt_neg y).exp
    convert h_lin.mul h_exp using 1
    ring
  unfold laplaceMomentPrimitive
  convert h1.add h2 using 1
  ring

/-- Closed-form expression for the skewing constant $C(\ell)$ of the standard Laplace distribution
for `0 < ℓ` (Table 1, Row 4):
$$C(\ell) = \frac{1}{\ell^2}\exp(-\ell)\left[1 + \ell + \exp(\ell)(\ell^2 - 1)\right].$$ -/
theorem skewingConstC_laplaceMeasure_zero_one {ℓ : ℝ} (hℓ : 0 < ℓ) :
    skewingConstC (ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1)) ℓ =
      (1 / ℓ ^ 2) * Real.exp (-ℓ) * (1 + ℓ + Real.exp ℓ * (ℓ ^ 2 - 1)) := by
  have hcongr : ∫ y in (0 : ℝ)..ℓ,
      y * ProbabilityTheory.cdf (TauCeti.Probability.laplaceMeasure 0 1) y =
        ∫ y in (0 : ℝ)..ℓ, y * (1 - Real.exp (-y) / 2) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hℓ.le] at hy
    rw [TauCeti.Probability.cdf_laplaceMeasure_eq one_pos 0 y, ite_eq_right (not_lt.mpr hy.1)]
    simp
  have hint : IntervalIntegrable (fun y : ℝ ↦ y * (1 - Real.exp (-y) / 2)) volume 0 ℓ :=
    (by fun_prop : Continuous fun y : ℝ ↦ y * (1 - Real.exp (-y) / 2)).intervalIntegrable 0 ℓ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_laplaceMomentPrimitive y) hint
  rw [skewingConstC_apply, hcongr, hftc, laplaceMomentPrimitive, laplaceMomentPrimitive]
  have hexp : Real.exp (-ℓ) * Real.exp ℓ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    mul_one, neg_zero, Real.exp_zero]
  field_simp [hℓ.ne']
  linear_combination (1 - ℓ ^ 2) * hexp

/-! ### Table 1, Row 5: Standard Logistic distribution and canonical dilogarithm -/

/-- The cumulative distribution function of the standard logistic distribution
`TauCeti.Probability.logisticMeasure 0 1` is a skewing function. -/
instance instIsSkewingFunctionCdfLogisticMeasureZeroOne :
    IsSkewingFunction (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) where
  nonneg := ProbabilityTheory.cdf_nonneg (TauCeti.Probability.logisticMeasure 0 1)
  neg_eq x := by
    rw [TauCeti.Probability.cdf_logisticMeasure_eq one_pos 0 (-x),
      TauCeti.Probability.cdf_logisticMeasure_eq one_pos 0 x]
    simp [Real.sigmoid_neg]

private theorem intervalIntegrable_log_one_sub_div_of_nonpos {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x) / x) volume a b := by
  rw [intervalIntegrable_iff]
  have hmeas : Measurable (fun x : ℝ ↦ Real.log (1 - x) / x) := by fun_prop
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hxIcc : x ∈ Set.Icc (min a b) (max a b) := Set.uIoc_subset_uIcc hx
  have hx_nonpos : x ≤ 0 := hxIcc.2.trans (max_le ha hb)
  rcases eq_or_lt_of_le hx_nonpos with rfl | hx_neg
  · simp
  · have h1x : 1 < 1 - x := by linarith
    have hlog_pos : 0 ≤ Real.log (1 - x) := Real.log_nonneg h1x.le
    have hlog_le : Real.log (1 - x) ≤ -x := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)
      linarith
    have hdiv_nonpos : Real.log (1 - x) / x ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hlog_pos hx_neg.le
    rw [Real.norm_eq_abs, abs_of_nonpos hdiv_nonpos, ← div_neg]
    exact div_le_one_of_le₀ hlog_le (by linarith)

/-- On the nonpositive half-line `z ≤ 0`, the canonical dilogarithm `TauCeti.Polylog.polylog 2`
is real-valued and equals the paper's integral definition
$\mathrm{Li}_2(z) = -\int_0^z \frac{\log(1 - x)}{x}\,\mathrm{d}x$. -/
theorem polylog_two_ofReal_eq_neg_integral {z : ℝ} (hz : z ≤ 0) :
    TauCeti.Polylog.polylog 2 (z : ℂ) =
      ((-∫ x in (0 : ℝ)..z, Real.log (1 - x) / x : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hz with rfl | hz_neg
  · simp
  · rw [TauCeti.Polylog.polylog_two_eq_integral]
    have hcongr_c : (∫ t : ℝ in (0 : ℝ)..1, (-Complex.log (1 - (t : ℂ) * (z : ℂ))) / (t : ℂ)) =
        ∫ t : ℝ in (0 : ℝ)..1, ((-Real.log (1 - t * z) / t : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hpos : 0 ≤ 1 - t * z := by nlinarith [ht.1]
      have harg : (1 : ℂ) - (t : ℂ) * (z : ℂ) = ((1 - t * z : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_log hpos]
      push_cast
      rfl
    rw [hcongr_c, intervalIntegral.integral_ofReal]
    congr 1
    have hcomp := intervalIntegral.integral_comp_mul_right
      (fun x : ℝ ↦ Real.log (1 - x) / x) hz_neg.ne (a := (0 : ℝ)) (b := 1)
    rw [zero_mul, one_mul, smul_eq_mul] at hcomp
    have hmul : ∫ t : ℝ in (0 : ℝ)..1, (-Real.log (1 - t * z) / t) =
        -(z * ∫ t : ℝ in (0 : ℝ)..1, Real.log (1 - t * z) / (t * z)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      field_simp [ht.1.ne', hz_neg.ne]
    rw [hmul, hcomp, mul_inv_cancel_left₀ hz_neg.ne]

/-- Real part of `TauCeti.Polylog.polylog 2 (z : ℂ)` on the nonpositive half-line `z ≤ 0`:
$\mathrm{Re}\,\mathrm{Li}_2(z) = -\int_0^z \frac{\log(1 - x)}{x}\,\mathrm{d}x$. -/
theorem polylog_two_ofReal_re {z : ℝ} (hz : z ≤ 0) :
    (TauCeti.Polylog.polylog 2 (z : ℂ)).re = -∫ x in (0 : ℝ)..z, Real.log (1 - x) / x := by
  rw [polylog_two_ofReal_eq_neg_integral hz, Complex.ofReal_re]

private theorem polylog_two_neg_exp_re_sub_neg_one (ℓ : ℝ) :
    (TauCeti.Polylog.polylog 2 (-Real.exp ℓ : ℂ)).re -
        (TauCeti.Polylog.polylog 2 (-1 : ℂ)).re =
      -∫ t in (0 : ℝ)..ℓ, Real.log (1 + Real.exp t) := by
  have h1 : (TauCeti.Polylog.polylog 2 (-Real.exp ℓ : ℂ)).re =
      -∫ x in (0 : ℝ)..(-Real.exp ℓ), Real.log (1 - x) / x := by
    simpa only [Complex.ofReal_neg] using
      polylog_two_ofReal_re (neg_nonpos.mpr (Real.exp_pos ℓ).le)
  have h2 : (TauCeti.Polylog.polylog 2 (-1 : ℂ)).re =
      -∫ x in (0 : ℝ)..(-1 : ℝ), Real.log (1 - x) / x := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
      polylog_two_ofReal_re (by norm_num : (-1 : ℝ) ≤ 0)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x) / x) volume 0 (-1) :=
    intervalIntegrable_log_one_sub_div_of_nonpos le_rfl (by norm_num)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x) / x)
      volume (-1) (-Real.exp ℓ) :=
    intervalIntegrable_log_one_sub_div_of_nonpos (by norm_num)
      (neg_nonpos.mpr (Real.exp_pos ℓ).le)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hsub : (TauCeti.Polylog.polylog 2 (-Real.exp ℓ : ℂ)).re -
      (TauCeti.Polylog.polylog 2 (-1 : ℂ)).re =
      -∫ x in (-1 : ℝ)..(-Real.exp ℓ), Real.log (1 - x) / x := by
    rw [h1, h2, ← hadd]
    ring
  rw [hsub]
  congr 1
  have hphi_deriv : ∀ t ∈ Set.uIcc 0 ℓ,
      HasDerivAt (fun u : ℝ ↦ -Real.exp u) (-Real.exp t) t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).neg
  have hphi_cont : ContinuousOn (fun t : ℝ ↦ -Real.exp t) (Set.uIcc 0 ℓ) := by
    fun_prop
  have hf_cont : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x) / x)
      ((fun u : ℝ ↦ -Real.exp u) '' Set.uIcc 0 ℓ) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_
      rintro _ ⟨t, _, rfl⟩
      have : 0 < 1 - (-Real.exp t) := by linarith [Real.exp_pos t]
      exact this.ne'
    · rintro _ ⟨t, _, rfl⟩
      exact neg_ne_zero.mpr (Real.exp_pos t).ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hphi_deriv hphi_cont hf_cont
  simp only [Real.exp_zero] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp_ne : -Real.exp t ≠ 0 := neg_ne_zero.mpr (Real.exp_pos t).ne'
  dsimp only [Function.comp_apply]
  rw [sub_neg_eq_add, div_mul_cancel₀ _ hexp_ne]

/-- Closed-form expression for the skewing constant $C(\ell)$ of the standard logistic
distribution in terms of the canonical dilogarithm `TauCeti.Polylog.polylog 2`, matching Row 5 of
Table 1:
$$C(\ell) = \frac{2}{\ell^2}\left\{\frac{\pi^2}{12} + \ell\log(1 + \exp(\ell)) +
\mathrm{Li}_2(-\exp(\ell))\right\}.$$ -/
theorem skewingConstC_logisticMeasure_zero_one (ℓ : ℝ) :
    skewingConstC (ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1)) ℓ =
      (2 / ℓ ^ 2) *
        (Real.pi ^ 2 / 12 + ℓ * Real.log (1 + Real.exp ℓ) +
          (TauCeti.Polylog.polylog 2 (-Real.exp ℓ : ℂ)).re) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u * Real.log (1 + Real.exp u))
      (Real.log (1 + Real.exp t) + t * Real.sigmoid t) t := by
    intro t
    convert (hasDerivAt_id' t).mul (Real.hasDerivAt_log_one_add_exp t) using 1
    ring
  have hint_log : IntervalIntegrable (fun t : ℝ ↦ Real.log (1 + Real.exp t)) volume 0 ℓ := by
    have hcont : Continuous (fun t : ℝ ↦ Real.log (1 + Real.exp t)) :=
      (continuous_const.add Real.continuous_exp).log fun x ↦ by
        change 1 + Real.exp x ≠ 0
        positivity
    exact hcont.intervalIntegrable 0 ℓ
  have hint_sig : IntervalIntegrable (fun t : ℝ ↦ t * Real.sigmoid t) volume 0 ℓ :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * Real.sigmoid t).intervalIntegrable 0 ℓ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (hint_log.add hint_sig)
  rw [intervalIntegral.integral_add hint_log hint_sig, zero_mul, sub_zero] at hftc
  have hcongr : ∫ y in (0 : ℝ)..ℓ,
      y * ProbabilityTheory.cdf (TauCeti.Probability.logisticMeasure 0 1) y =
        ∫ y in (0 : ℝ)..ℓ, y * Real.sigmoid y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [TauCeti.Probability.cdf_logisticMeasure_eq one_pos 0 y]
    simp
  have hneg1 : (TauCeti.Polylog.polylog 2 (-1 : ℂ)).re = -(Real.pi ^ 2 / 12) := by
    rw [TauCeti.Polylog.polylog_two_neg_one]
    have hcast : -(Real.pi ^ 2 / 12 : ℂ) = ((-(Real.pi ^ 2 / 12) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rw [skewingConstC_apply, hcongr]
  have hdilog := polylog_two_neg_exp_re_sub_neg_one ℓ
  congr 1
  linarith

end Papers.arxiv_2303_06839
