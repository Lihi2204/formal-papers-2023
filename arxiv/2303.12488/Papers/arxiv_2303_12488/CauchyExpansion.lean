/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the distribution function of a strictly stable law at large X", arXiv:2303.12488,
   https://arxiv.org/abs/2303.12488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2303_12488.FormC

import PaperLib.Analysis.SpecialFunctions.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Cauchy Expansion for `α = 1` Strictly Stable Laws

Exact `α = 1` (generalized Cauchy) analytic theory for strictly stable laws in parameterization
``C'': closed-form PDF/CDF for `|θ| < 1`, convergent Mercator and geometric series for `1 < |x|`
(including the Dirac boundary `|θ| = 1`), Remark 1 Taylor expansion in `y = x⁻¹` around `y = 0`,
explicit `α = 1` remainder bounds under `1 + N⁻¹ ≤ x`, and counterexamples at `x = 1`.

## Main declarations

* `Papers.arxiv_2303_12488.stableFormCPDF_one_eq`,
  `Papers.arxiv_2303_12488.stableFormCCDF_one_eq_arctan`,
  `Papers.arxiv_2303_12488.stableFormCCDF_one_eq_arctan_reduced`: closed-form generalized Cauchy
  PDF and CDF.
* `Papers.arxiv_2303_12488.hasSum_one_sub_stableFormCCDF_one`,
  `Papers.arxiv_2303_12488.hasSum_stableFormCCDF_one_eq_series`: exact `α = 1` CDF series for
  `1 < |x|` and all `|θ| ≤ 1`.
* `Papers.arxiv_2303_12488.hasSum_stableFormCPDF_one`,
  `Papers.arxiv_2303_12488.hasSum_stableFormCPDF_one_of_one_lt_abs`: exact `α = 1` PDF series for
  `1 < |x|` and `|θ| < 1`.
* `Papers.arxiv_2303_12488.cauchyInvCDF`, `Papers.arxiv_2303_12488.cauchyInvCDFBranch`,
  `Papers.arxiv_2303_12488.contDiffOn_cauchyInvCDF`,
  `Papers.arxiv_2303_12488.iteratedDerivWithin_cauchyInvCDF_zero`,
  `Papers.arxiv_2303_12488.hasSum_taylor_stableFormCCDF_one`: Remark 1 inverted-coordinate CDF,
  smooth branch, origin derivatives, and Taylor series convergence.
* `Papers.arxiv_2303_12488.abs_one_sub_stableFormCCDF_one_sub_sum_le`,
  `Papers.arxiv_2303_12488.abs_stableFormCCDF_one_sub_series_le`,
  `Papers.arxiv_2303_12488.abs_stableFormCPDF_one_sub_sum_le`,
  `Papers.arxiv_2303_12488.abs_stableFormCPDF_one_sub_sum_le_of_le_abs`: explicit `α = 1`
  remainder bounds for `1 ≤ N` and `1 + N⁻¹ ≤ x` (or `1 + N⁻¹ ≤ |x|`).
* `Papers.arxiv_2303_12488.not_cdfRemainderBound_one_near_one`,
  `Papers.arxiv_2303_12488.not_pdfRemainderBound_one_near_one`: counterexamples at `x = 1`.

## Source correspondence

* `cdf_x2inf_eng.tex` (`arXiv:2303.12488v1`):
  * `\label{theor:pdfExpansion}`, `\label{eq:g_NInf}` at `α = 1`:
    `Papers.arxiv_2303_12488.hasSum_stableFormCPDF_one`,
    `Papers.arxiv_2303_12488.abs_stableFormCPDF_one_sub_sum_le`.
  * `\label{theor:cdfExpansion}`, `\label{eq:RG_NInf}` at
    `α = 1`: `Papers.arxiv_2303_12488.abs_one_sub_stableFormCCDF_one_sub_sum_le`,
    `Papers.arxiv_2303_12488.abs_stableFormCCDF_one_sub_series_le`.
  * `\label{corol:cdfConverg}` Item 2:
    `Papers.arxiv_2303_12488.hasSum_one_sub_stableFormCCDF_one`,
    `Papers.arxiv_2303_12488.hasSum_stableFormCCDF_one_eq_series`.
  * `\label{corol:SSL_cdf}` Item 2:
    `Papers.arxiv_2303_12488.stableFormCCDF_one_eq_arctan`.
  * Remark 1: `Papers.arxiv_2303_12488.stableFormCCDF_one_eq_arctan_reduced`,
    `Papers.arxiv_2303_12488.cauchyInvCDF`, `Papers.arxiv_2303_12488.cauchyInvCDFBranch`,
    `Papers.arxiv_2303_12488.contDiffOn_cauchyInvCDF`,
    `Papers.arxiv_2303_12488.iteratedDerivWithin_cauchyInvCDF_zero`,
    `Papers.arxiv_2303_12488.hasSum_taylor_stableFormCCDF_one`.

## Formalization Notes

* `\label{theor:pdfExpansion}` and `\label{theor:cdfExpansion}` (`\label{eq:RG_NInf}`,
  `arXiv:2303.12488v1`, lines 56–83) state the remainder bounds for all `x > 0`, whereas the
  proof uses the asymptotic limit `\tau / x \to 0`. At `α = 1`, the bounds hold for `1 ≤ N` and
  `1 + N⁻¹ ≤ x`, and fail near `x = 1`: `not_cdfRemainderBound_one_near_one` (`θ = 99 / 100`,
  `N = 2`, `x = 1`) and `not_pdfRemainderBound_one_near_one` (`θ = 9 / 10`, `N = 1`, `x = 1`).
* `\label{corol:SSL_cdf}` Item 2 (`\label{eq:G(x)_a=1}`, line 521) states the arctangent formula
  for `-1 ≤ θ ≤ 1`, whereas `cos (π * θ / 2) = 0` at `θ = ±1` (Dirac point masses). The series
  `\label{eq:G_a=1}` still holds for all `|θ| ≤ 1` and `1 < |x|` since all sine terms vanish.
* Remark 1 (`\label{eq:G(y)+_a=1}`, line 295) restricts `G^{(+)}(y, 1, θ)` to `y ≥ 0`; across
  `y = 0` it jumps by `1` (`not_continuousAt_cauchyInvCDF_zero`), so smoothness and Taylor
  expansion around `0` apply on `Ico 0 1` or on the smooth branch `cauchyInvCDFBranch` on
  `Ioo (-1) 1`.
* Remark 1 (`\label{eq:G(+)_nder_y=0}`, line 336) omits the leading minus sign from line 334,
  printing `(n - 1)! * (-1) ^ (n - 1) / π * sin (...)` rather than
  `-(n - 1)! * (-1) ^ (n - 1) / π * sin (...)`. Line 343 omits `π⁻¹` in `1 / 2 + arctan (∞) = 1`,
  and lines 345, 351, and 355 omit `n` inside `sin (π / 2 * n * (1 + θ))`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff Nat NNReal Topology

namespace Papers.arxiv_2303_12488

/-! ### Trigonometric helpers -/

private lemma cos_pi_mul_div_two_pos {θ : ℝ} (hθ : |θ| < 1) : 0 < Real.cos (π * θ / 2) := by
  have hθ' : |θ| ≤ min 1 (2 / (1 : ℝ) - 1) := by
    rw [div_one, show (2 : ℝ) - 1 = 1 by norm_num, min_self]; exact hθ.le
  simpa using cos_pi_mul_alpha_mul_theta_div_two_pos (α := 1) ⟨one_pos, one_le_two⟩ hθ' (Or.inr hθ)

private lemma sin_pi_div_two_mul_one_add {θ : ℝ} :
    Real.sin (π / 2 * (1 + θ)) = Real.cos (π * θ / 2) := by
  rw [show π / 2 * (1 + θ) = π * θ / 2 + π / 2 by ring, Real.sin_add_pi_div_two]

private lemma cos_pi_div_two_mul_one_add {θ : ℝ} :
    Real.cos (π / 2 * (1 + θ)) = -Real.sin (π * θ / 2) := by
  rw [show π / 2 * (1 + θ) = π * θ / 2 + π / 2 by ring, Real.cos_add_pi_div_two]

private lemma sin_pi_div_two_mul_one_add_pos {θ : ℝ} (hθ : |θ| < 1) :
    0 < Real.sin (π / 2 * (1 + θ)) := by
  rw [sin_pi_div_two_mul_one_add]; exact cos_pi_mul_div_two_pos hθ

private lemma arctan_cos_div_sin_of_abs_lt {θ : ℝ} (hθ : |θ| < 1) :
    Real.arctan (Real.cos (π / 2 * (1 + θ)) / Real.sin (π / 2 * (1 + θ))) =
      π / 2 - π / 2 * (1 + θ) := by
  set β : ℝ := π / 2 * (1 + θ)
  have hθ_lt : -1 < θ ∧ θ < 1 := abs_lt.mp hθ
  have hmem : π / 2 - β ∈ Ioo (-(π / 2)) (π / 2) :=
    ⟨by dsimp [β]; nlinarith [Real.pi_pos], by dsimp [β]; nlinarith [Real.pi_pos]⟩
  have htan : Real.tan (π / 2 - β) = Real.cos β / Real.sin β := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [← htan, Real.arctan_tan hmem.1 hmem.2]

private lemma one_add_mul_cos_pos {y : ℝ} (hy : |y| < 1) (β : ℝ) : 0 < 1 + y * Real.cos β := by
  have hle : |y * Real.cos β| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg y) (Real.abs_cos_le_one β)).trans_lt hy
  linarith [(abs_lt.mp hle).1]

/-! ### Closed-form generalized Cauchy PDF and CDF for `α = 1`, `|θ| < 1` -/

/-- Closed-form probability density function for the `α = 1` generalized Cauchy law with
`|θ| < 1` and scale `1`. -/
theorem stableFormCPDF_one_eq {θ : ℝ} (hθ : |θ| < 1) (x : ℝ) :
    stableFormCPDF 1 θ 1 x =
      Real.cos (π * θ / 2) / (π * (x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1)) := by
  have hcos : 0 < Real.cos (π * θ / 2) := cos_pi_mul_div_two_pos hθ
  let x₀ : ℝ := Real.sin (π * θ / 2)
  let γ : ℝ≥0 := (Real.cos (π * θ / 2)).toNNReal
  have hγ_coe : (γ : ℝ) = Real.cos (π * θ / 2) := Real.coe_toNNReal _ hcos.le
  have hγ_pos : 0 < (γ : ℝ) := by rw [hγ_coe]; exact hcos
  rw [stableFormCPDF_def, stableFormCMeasure_one_eq_cauchyMeasure hθ.le one_pos,
    one_mul, one_mul, Measure.charFunDensity_def]
  have hint :
      ∫ t : ℝ, Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) *
          charFun (cauchyMeasure x₀ γ) t =
        ∫ t : ℝ, Complex.exp ((((-(x - x₀) : ℝ) : ℂ) * (t : ℂ) * Complex.I)) *
          (Real.exp (-((γ : ℝ) * |t|)) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [charFun_cauchyMeasure, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hint, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs hγ_pos (-(x - x₀)),
    Complex.ofReal_re, hγ_coe]
  have hden : (Real.cos (π * θ / 2)) ^ 2 + (-(x - x₀)) ^ 2 =
      x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1 := by
    dsimp [x₀]; linarith [Real.sin_sq_add_cos_sq (π * θ / 2)]
  rw [hden]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Closed-form cumulative distribution function for the `α = 1` generalized Cauchy law with
`|θ| < 1` and scale `1`. -/
theorem stableFormCCDF_one_eq_arctan {θ : ℝ} (hθ : |θ| < 1) (x : ℝ) :
    stableFormCCDF 1 θ 1 x =
      1 / 2 + Real.arctan ((x - Real.sin (π * θ / 2)) / Real.cos (π * θ / 2)) / π := by
  have hcos : 0 < Real.cos (π * θ / 2) := cos_pi_mul_div_two_pos hθ
  let γ : ℝ≥0 := (Real.cos (π * θ / 2)).toNNReal
  have hγ_coe : (γ : ℝ) = Real.cos (π * θ / 2) := Real.coe_toNNReal _ hcos.le
  have hγ_ne : γ ≠ 0 := NNReal.coe_ne_zero.mp (by rw [hγ_coe]; exact hcos.ne')
  rw [stableFormCCDF_def, stableFormCMeasure_one_eq_cauchyMeasure hθ.le one_pos,
    one_mul, one_mul, cdf_cauchyMeasure_of_scale_ne_zero _ hγ_ne, hγ_coe]

/-- Reduced-angle closed-form CDF for `α = 1`, `|θ| < 1`. -/
theorem stableFormCCDF_one_eq_arctan_reduced {θ : ℝ} (hθ : |θ| < 1) (x : ℝ) :
    stableFormCCDF 1 θ 1 x =
      1 / 2 + Real.arctan ((x + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ))) / π := by
  rw [cos_pi_div_two_mul_one_add, sin_pi_div_two_mul_one_add, ← sub_eq_add_neg,
    stableFormCCDF_one_eq_arctan hθ]

/-! ### Complex logarithm and geometric series for `α = 1`, `1 < |x|` -/

private lemma arg_eq_arctan_div {w : ℂ} (hw : 0 < w.re) :
    w.arg = Real.arctan (w.im / w.re) := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  rw [← Complex.tan_arg, Real.arctan_tan hlt.1 hlt.2]

private def mercatorArg (θ y : ℝ) : ℂ :=
  (y : ℂ) * Complex.exp (((π / 2 * (1 + θ) : ℝ) : ℂ) * Complex.I)

private lemma norm_mercatorArg (θ y : ℝ) : ‖mercatorArg θ y‖ = |y| := by
  rw [mercatorArg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma one_add_mercatorArg_re (θ y : ℝ) :
    (1 + mercatorArg θ y).re = 1 + y * Real.cos (π / 2 * (1 + θ)) := by
  rw [mercatorArg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]

private lemma one_add_mercatorArg_im (θ y : ℝ) :
    (1 + mercatorArg θ y).im = y * Real.sin (π / 2 * (1 + θ)) := by
  rw [mercatorArg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, zero_mul]

private lemma im_log_one_add_mercatorArg (θ : ℝ) {y : ℝ} (hy : |y| < 1) :
    (Complex.log (1 + mercatorArg θ y)).im =
      Real.arctan (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ)))) := by
  have hre : 0 < (1 + mercatorArg θ y).re := by
    rw [one_add_mercatorArg_re]; exact one_add_mul_cos_pos hy _
  rw [Complex.log_im, arg_eq_arctan_div hre, one_add_mercatorArg_im, one_add_mercatorArg_re]

private lemma im_taylorLog_term (θ y : ℝ) (n : ℕ) :
    ((-1 : ℂ) ^ (n + 2) * (mercatorArg θ y) ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).im =
      (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) *
        Real.sin (π / 2 * (n + 1 : ℕ) * (1 + θ)) * y ^ (n + 1) := by
  have hpow : (mercatorArg θ y) ^ (n + 1) = ((y ^ (n + 1) : ℝ) : ℂ) *
      Complex.exp (((((n + 1 : ℕ) : ℝ) * (π / 2 * (1 + θ)) : ℝ) : ℂ) * Complex.I) := by
    rw [mercatorArg, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hsign : (-1 : ℂ) ^ (n + 2) = ((-1 : ℝ) ^ n : ℂ) := by
    rw [pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]; push_cast; rfl
  rw [hpow, hsign, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcast :
      ((-1 : ℝ) ^ n : ℂ) * (((y ^ (n + 1) : ℝ) : ℂ) *
          ((Real.cos (((n + 1 : ℕ) : ℝ) * (π / 2 * (1 + θ))) : ℂ) +
            (Real.sin (((n + 1 : ℕ) : ℝ) * (π / 2 * (1 + θ))) : ℂ) * Complex.I)) /
          ((n + 1 : ℕ) : ℂ) =
        (((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) * y ^ (n + 1) *
            Real.cos (((n + 1 : ℕ) : ℝ) * (π / 2 * (1 + θ))) : ℝ) : ℂ) +
          (((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) * y ^ (n + 1) *
              Real.sin (((n + 1 : ℕ) : ℝ) * (π / 2 * (1 + θ))) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hcast]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  rw [show ((n + 1 : ℕ) : ℝ) * (π / 2 * (1 + θ)) = π / 2 * (n + 1 : ℕ) * (1 + θ) by ring]; ring

private lemma hasSum_arctan_mercator (θ : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) *
        Real.sin (π / 2 * (n + 1 : ℕ) * (1 + θ)) * y ^ (n + 1))
      (Real.arctan (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ))))) := by
  have hz : ‖mercatorArg θ y‖ < 1 := by rw [norm_mercatorArg]; exact hy
  let f : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ (m + 1) * (mercatorArg θ y) ^ m / (m : ℂ)
  have hshift : HasSum (fun n : ℕ ↦ f (n + 1)) (Complex.log (1 + mercatorArg θ y)) := by
    rw [hasSum_nat_add_iff 1]; simpa [f] using Complex.hasSum_taylorSeries_log hz
  have him := Complex.imCLM.hasSum hshift
  simp only [Complex.imCLM_apply, im_log_one_add_mercatorArg θ hy, f] at him
  simpa only [show ∀ n : ℕ, n + 1 + 1 = n + 2 from fun _ ↦ rfl, im_taylorLog_term] using him

private lemma one_sub_stableFormCCDF_one_eq_arctan {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < x) :
    1 - stableFormCCDF 1 θ 1 x =
      π⁻¹ * Real.arctan
        (x⁻¹ * Real.sin (π / 2 * (1 + θ)) / (1 + x⁻¹ * Real.cos (π / 2 * (1 + θ)))) := by
  have hsin : 0 < Real.sin (π / 2 * (1 + θ)) := sin_pi_div_two_mul_one_add_pos hθ
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hpos : 0 < (x + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ)) :=
    div_pos (by linarith [Real.neg_one_le_cos (π / 2 * (1 + θ))]) hsin
  have harg : ((x + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ)))⁻¹ =
      x⁻¹ * Real.sin (π / 2 * (1 + θ)) / (1 + x⁻¹ * Real.cos (π / 2 * (1 + θ))) := by
    field_simp [hx0.ne', hsin.ne']
  have h_atan :
      Real.arctan ((x + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ))) =
        π / 2 - Real.arctan
          (x⁻¹ * Real.sin (π / 2 * (1 + θ)) / (1 + x⁻¹ * Real.cos (π / 2 * (1 + θ)))) := by
    have hinv := Real.arctan_inv_of_pos hpos; rw [harg] at hinv; linarith
  rw [stableFormCCDF_one_eq_arctan_reduced hθ x, h_atan]
  field_simp [Real.pi_ne_zero]; ring

/-- Convergent Mercator series for the upper tail `1 - G(x, 1, θ)` (`|θ| < 1`, `1 < x`). -/
theorem hasSum_one_sub_stableFormCCDF_one {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < x) :
    HasSum
      (fun n : ℕ ↦ π⁻¹ * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) *
        Real.sin (π / 2 * (n + 1 : ℕ) * (1 + θ)) * x ^ (-((n + 1 : ℕ) : ℝ))))
      (1 - stableFormCCDF 1 θ 1 x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy : |x⁻¹| < 1 := by rw [abs_of_pos (inv_pos.mpr hx0)]; exact inv_lt_one_of_one_lt₀ hx
  have hsum := (hasSum_arctan_mercator θ hy).mul_left π⁻¹
  rw [← one_sub_stableFormCCDF_one_eq_arctan hθ hx] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [Real.rpow_neg hx0.le, Real.rpow_natCast, inv_pow]

/-- **Corollary 1, Item 2**: for all admissible `|θ| ≤ 1` (including the
Dirac boundary `θ = ±1`) and `1 < |x|`, the `α = 1` series converges to
`G(x, 1, θ) - (1 + sign x) / 2`. -/
theorem hasSum_stableFormCCDF_one_eq_series {θ x : ℝ} (hθ : |θ| ≤ 1) (hx : 1 < |x|) :
    HasSum
      (fun n : ℕ ↦ -(Real.sign x / π) * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) *
        Real.sin (π / 2 * (n + 1 : ℕ) * (1 + θ * Real.sign x)) *
        |x| ^ (-((n + 1 : ℕ) : ℝ))))
      (stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x)) := by
  have hα : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
  have hθ_adm : |θ| ≤ min 1 (2 / (1 : ℝ) - 1) := by
    rw [div_one, show (2 : ℝ) - 1 = 1 by norm_num, min_self]; exact hθ
  rcases hθ.lt_or_eq with hθ_lt | hθ_eq
  · rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx)) with hx_neg | hx_pos
    · have hsign : Real.sign x = -1 := Real.sign_of_neg hx_neg
      have habs : |x| = -x := abs_of_neg hx_neg
      have hc := hasSum_one_sub_stableFormCCDF_one (θ := -θ)
        (by simpa [abs_neg] using hθ_lt) (by linarith [habs] : 1 < -x)
      have h_inv : stableFormCCDF 1 θ 1 x = 1 - stableFormCCDF 1 (-θ) 1 (-x) := by
        have h := stableFormCCDF_neg_eq hα hθ_adm one_pos (Or.inr hθ_lt) (-x); rwa [neg_neg] at h
      rw [hsign, show (1 : ℝ) + -1 = 0 by ring, mul_zero, sub_zero, h_inv]
      refine hc.congr_fun fun n ↦ ?_
      rw [habs, mul_neg_one, ← sub_eq_add_neg]; ring
    · have hsign : Real.sign x = 1 := Real.sign_of_pos hx_pos
      have habs : |x| = x := abs_of_pos hx_pos
      have hc := (hasSum_one_sub_stableFormCCDF_one hθ_lt (by linarith [habs] : 1 < x)).neg
      rw [show stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x) =
          -(1 - stableFormCCDF 1 θ 1 x) by rw [hsign]; ring]
      refine hc.congr_fun fun n ↦ ?_
      rw [hsign, habs, mul_one]; ring
  · have hzero : ∀ n : ℕ,
        -(Real.sign x / π) * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) *
          Real.sin (π / 2 * (n + 1 : ℕ) * (1 + θ * Real.sign x)) *
          |x| ^ (-((n + 1 : ℕ) : ℝ))) = 0 := by
      intro n
      have hsin0 : Real.sin (π / 2 * (n + 1 : ℕ) * (1 + θ * Real.sign x)) = 0 := by
        rcases abs_eq zero_le_one |>.mp hθ_eq with rfl | rfl <;>
          rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx)) with hx_neg | hx_pos
        · simp [Real.sign_of_neg hx_neg]
        · rw [Real.sign_of_pos hx_pos, mul_one,
            show π / 2 * (n + 1 : ℕ) * (1 + 1) = ((n + 1 : ℕ) : ℝ) * π by ring,
            Real.sin_nat_mul_pi]
        · rw [Real.sign_of_neg hx_neg, mul_neg_one, neg_neg,
            show π / 2 * (n + 1 : ℕ) * (1 + 1) = ((n + 1 : ℕ) : ℝ) * π by ring,
            Real.sin_nat_mul_pi]
        · simp [Real.sign_of_pos hx_pos]
      rw [hsin0, mul_zero, zero_mul, mul_zero]
    have hrhs0 : stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x) = 0 := by
      rcases abs_eq zero_le_one |>.mp hθ_eq with rfl | rfl <;>
        rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx)) with hx_neg | hx_pos
      · rw [stableFormCCDF_def, stableFormCMeasure_one_one one_pos, cdf_dirac,
          ite_eq_right (by linarith [abs_of_neg hx_neg] : ¬1 ≤ x), Real.sign_of_neg hx_neg]
        norm_num
      · rw [stableFormCCDF_def, stableFormCMeasure_one_one one_pos, cdf_dirac,
          ite_eq_left (abs_of_pos hx_pos ▸ hx).le, Real.sign_of_pos hx_pos]; norm_num
      · rw [stableFormCCDF_def, stableFormCMeasure_one_neg_one one_pos, cdf_dirac,
          ite_eq_right (by linarith [abs_of_neg hx_neg] : ¬-1 ≤ x), Real.sign_of_neg hx_neg]
        norm_num
      · rw [stableFormCCDF_def, stableFormCMeasure_one_neg_one one_pos, cdf_dirac,
          ite_eq_left (by linarith [abs_of_pos hx_pos] : -1 ≤ x), Real.sign_of_pos hx_pos]
        norm_num
    rw [hrhs0]; exact (hasSum_zero (α := ℝ)).congr_fun hzero

private lemma im_geomPDF_term (θ x : ℝ) (hx : 0 < x) (n : ℕ) :
    (-(x : ℂ)⁻¹ * (-mercatorArg θ x⁻¹) ^ n).im =
      (-1 : ℝ) ^ (n + 1) * Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-((n : ℝ) + 1)) := by
  have hpow : (-mercatorArg θ x⁻¹) ^ n = ((-1 : ℝ) ^ n : ℂ) * ((x⁻¹ ^ n : ℝ) : ℂ) *
      Complex.exp (((((n : ℝ) * (π / 2 * (1 + θ)) : ℝ) : ℂ)) * Complex.I) := by
    rw [neg_eq_neg_one_mul, mul_pow, mercatorArg, mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring_nf
  rw [hpow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcast :
      -(x : ℂ)⁻¹ * (((-1 : ℝ) ^ n : ℂ) * ((x⁻¹ ^ n : ℝ) : ℂ) *
          ((Real.cos ((n : ℝ) * (π / 2 * (1 + θ))) : ℂ) +
            (Real.sin ((n : ℝ) * (π / 2 * (1 + θ))) : ℂ) * Complex.I)) =
        (((-1 : ℝ) ^ (n + 1) * (x⁻¹ * x⁻¹ ^ n) *
            Real.cos ((n : ℝ) * (π / 2 * (1 + θ))) : ℝ) : ℂ) +
          (((-1 : ℝ) ^ (n + 1) * (x⁻¹ * x⁻¹ ^ n) *
              Real.sin ((n : ℝ) * (π / 2 * (1 + θ))) : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ']; push_cast; ring
  rw [hcast]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  have hrpow : x⁻¹ * x⁻¹ ^ n = x ^ (-((n : ℝ) + 1)) := by
    rw [← pow_succ', inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx.le]; push_cast; rfl
  rw [hrpow, show (n : ℝ) * (π / 2 * (1 + θ)) = π / 2 * (n : ℝ) * (1 + θ) by ring]; ring

private lemma im_neg_inv_one_add_mercatorArg {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < x) :
    (-(x : ℂ)⁻¹ * (1 + mercatorArg θ x⁻¹)⁻¹).im =
      Real.cos (π * θ / 2) / (x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1) := by
  set β : ℝ := π / 2 * (1 + θ)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsin : 0 < Real.sin β := sin_pi_div_two_mul_one_add_pos hθ
  have hmul : (x : ℂ) * (1 + mercatorArg θ x⁻¹) =
      ((x + Real.cos β : ℝ) : ℂ) + ((Real.sin β : ℝ) : ℂ) * Complex.I := by
    rw [mercatorArg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    calc
      (x : ℂ) * (1 + (x⁻¹ : ℝ) * ((Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I))
        = (x : ℂ) + ((x : ℂ) * (x : ℂ)⁻¹) *
            ((Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I) := by push_cast; ring
      _ = ((x + Real.cos β : ℝ) : ℂ) + ((Real.sin β : ℝ) : ℂ) * Complex.I := by
            rw [mul_inv_cancel₀ hxc, one_mul]; push_cast; ring
  have hnorm_pos : 0 < (x + Real.cos β) ^ 2 + (Real.sin β) ^ 2 := by positivity
  have hinv_eq : -(x : ℂ)⁻¹ * (1 + mercatorArg θ x⁻¹)⁻¹ =
      (((-(x + Real.cos β) / ((x + Real.cos β) ^ 2 + (Real.sin β) ^ 2) : ℝ) : ℂ) +
        ((Real.sin β / ((x + Real.cos β) ^ 2 + (Real.sin β) ^ 2) : ℝ) : ℂ) * Complex.I) := by
    rw [neg_mul, ← mul_inv_rev, mul_comm (1 + mercatorArg θ x⁻¹), hmul, neg_inv]
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] <;>
      field_simp [hnorm_pos.ne'] <;>
      ring
  rw [hinv_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
  dsimp [β]; rw [sin_pi_div_two_mul_one_add, cos_pi_div_two_mul_one_add]
  congr 1; linarith [Real.sin_sq_add_cos_sq (π * θ / 2)]

/-- Convergent geometric series for the `α = 1` generalized Cauchy PDF (`|θ| < 1`, `1 < x`). -/
theorem hasSum_stableFormCPDF_one {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < x) :
    HasSum
      (fun n : ℕ ↦ π⁻¹ * ((-1 : ℝ) ^ (n + 1) *
        Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-((n : ℝ) + 1))))
      (stableFormCPDF 1 θ 1 x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hz : ‖-mercatorArg θ x⁻¹‖ < 1 := by
    rw [norm_neg, norm_mercatorArg, abs_of_pos (inv_pos.mpr hx0)]; exact inv_lt_one_of_one_lt₀ hx
  have hgeom := (hasSum_geometric_of_norm_lt_one hz).mul_left (-(x : ℂ)⁻¹)
  rw [sub_neg_eq_add] at hgeom
  have him := (Complex.imCLM.hasSum hgeom).mul_left π⁻¹
  simp only [Complex.imCLM_apply, im_geomPDF_term θ x hx0,
    im_neg_inv_one_add_mercatorArg hθ hx] at him
  rw [stableFormCPDF_one_eq hθ x]; convert him using 1; field_simp [Real.pi_ne_zero]

/-- Two-sided convergent series for the `α = 1` generalized Cauchy PDF (`|θ| < 1`, `1 < |x|`). -/
theorem hasSum_stableFormCPDF_one_of_one_lt_abs {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < |x|) :
    HasSum
      (fun n : ℕ ↦ π⁻¹ * ((-1 : ℝ) ^ (n + 1) *
        Real.sin (π / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-((n : ℝ) + 1))))
      (stableFormCPDF 1 θ 1 x) := by
  rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx)) with hx_neg | hx_pos
  · have hsum := hasSum_stableFormCPDF_one (θ := -θ) (by simpa [abs_neg] using hθ)
      (by linarith [abs_of_neg hx_neg] : 1 < -x)
    rw [← neg_neg x, stableFormCPDF_neg]
    refine hsum.congr_fun fun n ↦ ?_
    simp [Real.sign_of_neg hx_neg, abs_of_neg hx_neg, ← sub_eq_add_neg]
  · refine (hasSum_stableFormCPDF_one hθ (by linarith [abs_of_pos hx_pos] : 1 < x)).congr_fun
      fun n ↦ ?_
    simp [Real.sign_of_pos hx_pos, abs_of_pos hx_pos]

/-! ### Remark 1: Taylor expansion in `y = x⁻¹` around `y = 0` -/

/-- Right-hand inverted-coordinate generalized Cauchy CDF `G^{(+)}(y, 1, θ)` in the variable `y
= x⁻¹`. -/
def cauchyInvCDF (θ y : ℝ) : ℝ :=
  if y = 0 then 1
  else 1 / 2 + Real.arctan ((y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ))) / π

theorem cauchyInvCDF_def (θ y : ℝ) :
    cauchyInvCDF θ y =
      if y = 0 then 1
      else 1 / 2 +
        Real.arctan ((y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ))) / π := by
  rw [cauchyInvCDF]

@[simp]
theorem cauchyInvCDF_zero (θ : ℝ) : cauchyInvCDF θ 0 = 1 := by simp [cauchyInvCDF_def]

/-- For `|θ| < 1` and `0 < x`, `cauchyInvCDF θ x⁻¹` equals `stableFormCCDF 1 θ 1 x`. -/
theorem cauchyInvCDF_inv_eq {θ x : ℝ} (hθ : |θ| < 1) (hx : 0 < x) :
    cauchyInvCDF θ x⁻¹ = stableFormCCDF 1 θ 1 x := by
  rw [cauchyInvCDF_def, ite_eq_right (inv_ne_zero hx.ne'), inv_inv,
    stableFormCCDF_one_eq_arctan_reduced hθ x]

/-- Smooth analytic continuation of the `y ≥ 0` branch of `cauchyInvCDF θ` across `|y| < 1`. -/
def cauchyInvCDFBranch (θ y : ℝ) : ℝ :=
  1 - π⁻¹ * Real.arctan (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ))))

theorem cauchyInvCDFBranch_def (θ y : ℝ) :
    cauchyInvCDFBranch θ y =
      1 - π⁻¹ * Real.arctan
        (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ)))) := by
  rw [cauchyInvCDFBranch]

@[simp]
theorem cauchyInvCDFBranch_zero (θ : ℝ) : cauchyInvCDFBranch θ 0 = 1 := by
  simp [cauchyInvCDFBranch_def]

/-- On `y ∈ [0, 1)`, `cauchyInvCDF θ y` agrees with `1 - π⁻¹ * arctan (...)`. -/
theorem cauchyInvCDF_eq_of_mem_Ico {θ y : ℝ} (hθ : |θ| < 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    cauchyInvCDF θ y =
      1 - π⁻¹ * Real.arctan
        (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ)))) := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · simp [cauchyInvCDF_zero]
  · have hsin : 0 < Real.sin (π / 2 * (1 + θ)) := sin_pi_div_two_mul_one_add_pos hθ
    have hy1 : 1 < y⁻¹ := one_lt_inv₀ hy_pos |>.mpr hy.2
    have hpos : 0 < (y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ)) :=
      div_pos (by linarith [Real.neg_one_le_cos (π / 2 * (1 + θ))]) hsin
    have harg : ((y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ)))⁻¹ =
        y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ))) := by
      field_simp [hy_pos.ne', hsin.ne']
    have h_atan :
        Real.arctan ((y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ))) =
          π / 2 - Real.arctan
            (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ)))) := by
      have hinv := Real.arctan_inv_of_pos hpos; rw [harg] at hinv; linarith
    rw [cauchyInvCDF_def, ite_eq_right hy_pos.ne', h_atan]
    field_simp [Real.pi_ne_zero]; ring

/-- On `y ∈ [0, 1)`, `cauchyInvCDF θ` coincides with its smooth branch `cauchyInvCDFBranch θ`. -/
theorem cauchyInvCDF_eq_cauchyInvCDFBranch {θ y : ℝ} (hθ : |θ| < 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    cauchyInvCDF θ y = cauchyInvCDFBranch θ y := by
  rw [cauchyInvCDFBranch_def]; exact cauchyInvCDF_eq_of_mem_Ico hθ hy

/-- On `y ∈ (-1, 0)`, `cauchyInvCDF θ y` equals
`-π⁻¹ * arctan (...) = cauchyInvCDFBranch θ y - 1`. -/
theorem cauchyInvCDF_eq_of_mem_Ioo_neg {θ y : ℝ} (hθ : |θ| < 1) (hy : y ∈ Ioo (-1 : ℝ) 0) :
    cauchyInvCDF θ y =
      -π⁻¹ * Real.arctan
        (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ)))) := by
  have hsin : 0 < Real.sin (π / 2 * (1 + θ)) := sin_pi_div_two_mul_one_add_pos hθ
  have hy_lt : y⁻¹ < -1 := by
    have h1 : 1 < (-y)⁻¹ := one_lt_inv₀ (neg_pos.mpr hy.2) |>.mpr (by linarith [hy.1])
    linarith [inv_neg (a := y)]
  have hneg : (y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ)) < 0 :=
    div_neg_of_neg_of_pos (by linarith [Real.cos_le_one (π / 2 * (1 + θ))]) hsin
  have harg : ((y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ)))⁻¹ =
      y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ))) := by
    field_simp [hy.2.ne, hsin.ne']
  have h_atan :
      Real.arctan ((y⁻¹ + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ))) =
        -(π / 2) - Real.arctan
          (y * Real.sin (π / 2 * (1 + θ)) / (1 + y * Real.cos (π / 2 * (1 + θ)))) := by
    have hinv := Real.arctan_inv_of_neg hneg; rw [harg] at hinv; linarith
  rw [cauchyInvCDF_def, ite_eq_right hy.2.ne, h_atan]
  field_simp [Real.pi_ne_zero]; ring

/-- `cauchyInvCDF θ` has a unit jump discontinuity at `y = 0` between `y < 0` and `y ≥ 0`,
explaining why Remark 1 restricts `G^{(+)}(y, 1, θ)` to `y ≥ 0`. -/
theorem not_continuousAt_cauchyInvCDF_zero {θ : ℝ} (hθ : |θ| < 1) :
    ¬ ContinuousAt (cauchyInvCDF θ) 0 := by
  intro hcont
  set β : ℝ := π / 2 * (1 + θ)
  have hlim_neg :
      Tendsto (fun y : ℝ ↦ -π⁻¹ * Real.arctan (y * Real.sin β / (1 + y * Real.cos β)))
        (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ ↦
        -π⁻¹ * Real.arctan (y * Real.sin β / (1 + y * Real.cos β))) 0 := by fun_prop (disch := simp)
    simpa using hc.tendsto
  have hleft : Tendsto (cauchyInvCDF θ) (𝓝[Ioo (-1 : ℝ) 0] 0) (𝓝 0) :=
    (hlim_neg.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (cauchyInvCDF_eq_of_mem_Ioo_neg hθ hy).symm)
  have hright : Tendsto (cauchyInvCDF θ) (𝓝[Ioo (-1 : ℝ) 0] 0) (𝓝 1) := by
    simpa [cauchyInvCDF_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Ioo (-1 : ℝ) 0] (0 : ℝ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.mp ?_; rw [closure_Ioo (by norm_num)]; norm_num
  exact one_ne_zero (tendsto_nhds_unique hright hleft)

/-- Shifted-arctangent representation of `cauchyInvCDFBranch θ y` for `|θ| < 1` and `|y| < 1`. -/
theorem cauchyInvCDFBranch_eq_sub_arctan {θ y : ℝ} (hθ : |θ| < 1) (hy : |y| < 1) :
    cauchyInvCDFBranch θ y =
      3 / 2 - (1 + θ) / 2 -
        π⁻¹ * Real.arctan ((y + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ))) := by
  set β : ℝ := π / 2 * (1 + θ)
  have hsin : 0 < Real.sin β := sin_pi_div_two_mul_one_add_pos hθ
  let h : ℝ → ℝ := fun t ↦
    Real.arctan (t * Real.sin β / (1 + t * Real.cos β)) -
      Real.arctan ((t + Real.cos β) / Real.sin β)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt h 0 t := by
    intro t ht
    have hden1 : 0 < 1 + t * Real.cos β := one_add_mul_cos_pos (abs_lt.mpr ht) β
    have hden2 : 0 < t ^ 2 + 2 * t * Real.cos β + 1 := by
      rw [show t ^ 2 + 2 * t * Real.cos β + 1 = (t + Real.cos β) ^ 2 + (Real.sin β) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq β]]; positivity
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.sin β / (1 + s * Real.cos β))
        (Real.sin β / (1 + t * Real.cos β) ^ 2) t := by
      convert ((hasDerivAt_id' t).mul_const (Real.sin β)).div
        (((hasDerivAt_id' t).mul_const (Real.cos β)).const_add 1) hden1.ne' using 1; ring
    have ha1 : HasDerivAt (fun s : ℝ ↦ Real.arctan (s * Real.sin β / (1 + s * Real.cos β)))
        (Real.sin β / (t ^ 2 + 2 * t * Real.cos β + 1)) t := by
      change HasDerivAt (Real.arctan ∘ fun s : ℝ ↦ s * Real.sin β / (1 + s * Real.cos β)) _ t
      refine ((Real.hasDerivAt_arctan _).comp t h1).congr_deriv ?_
      have hsq : (1 + t * Real.cos β) ^ 2 + (t * Real.sin β) ^ 2 =
          t ^ 2 + 2 * t * Real.cos β + 1 := by nlinarith [Real.sin_sq_add_cos_sq β]
      rw [div_pow, one_add_div (pow_ne_zero 2 hden1.ne'), one_div_div, hsq]
      field_simp [hden1.ne', hden2.ne']
    have h2 : HasDerivAt (fun s : ℝ ↦ (s + Real.cos β) / Real.sin β) (Real.sin β)⁻¹ t := by
      simpa [one_div] using ((hasDerivAt_id' t).add_const (Real.cos β)).div_const (Real.sin β)
    have ha2 : HasDerivAt (fun s : ℝ ↦ Real.arctan ((s + Real.cos β) / Real.sin β))
        (Real.sin β / (t ^ 2 + 2 * t * Real.cos β + 1)) t := by
      change HasDerivAt (Real.arctan ∘ fun s : ℝ ↦ (s + Real.cos β) / Real.sin β) _ t
      refine ((Real.hasDerivAt_arctan _).comp t h2).congr_deriv ?_
      have hsq : (Real.sin β) ^ 2 + (t + Real.cos β) ^ 2 = t ^ 2 + 2 * t * Real.cos β + 1 := by
        linarith [Real.sin_sq_add_cos_sq β]
      rw [div_pow, one_add_div (pow_ne_zero 2 hsin.ne'), one_div_div, hsq]
      field_simp [hsin.ne', hden2.ne']
    convert (ha1.sub ha2).congr_deriv (sub_self _) using 1
  have hy_mem : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hy
  have hconst : h y = h 0 := by
    rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
    · have hc : ContinuousOn h (Icc y 0) := fun t ht ↦ (hderiv t
        ⟨by linarith [hy_mem.1, ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
      have hd : ∀ t ∈ Ioo y 0, HasDerivAt h 0 t := fun t ht ↦
        hderiv t ⟨by linarith [hy_mem.1, ht.1], by linarith [ht.2]⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hy_neg hc hd
      have hsub : h 0 - h y = 0 := by
        simpa using (div_eq_iff (sub_ne_zero.mpr hy_neg.ne')).mp hc.symm
      linarith
    · rfl
    · have hc : ContinuousOn h (Icc 0 y) := fun t ht ↦ (hderiv t
        ⟨by linarith [ht.1], by linarith [ht.2, hy_mem.2]⟩).continuousAt.continuousWithinAt
      have hd : ∀ t ∈ Ioo 0 y, HasDerivAt h 0 t := fun t ht ↦
        hderiv t ⟨by linarith [ht.1], by linarith [ht.2, hy_mem.2]⟩
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) hy_pos hc hd
      have hsub : h y - h 0 = 0 := by
        simpa using (div_eq_iff (sub_ne_zero.mpr hy_pos.ne')).mp hc.symm
      linarith
  have h0 : h 0 = -(π / 2 - β) := by
    dsimp [h]
    rw [zero_mul, zero_div, zero_add, Real.arctan_zero, zero_sub, arctan_cos_div_sin_of_abs_lt hθ]
  have hatan : Real.arctan (y * Real.sin β / (1 + y * Real.cos β)) =
      Real.arctan ((y + Real.cos β) / Real.sin β) - (π / 2 - β) := by
    have : h y = -(π / 2 - β) := hconst.trans h0; dsimp [h] at this; linarith
  rw [cauchyInvCDFBranch_def, hatan]; dsimp [β]; field_simp [Real.pi_ne_zero]; ring

/-- The analytic branch `cauchyInvCDFBranch θ` is smooth on `(-1, 1)` when `|θ| < 1`. -/
theorem contDiffOn_cauchyInvCDFBranch {θ : ℝ} (hθ : |θ| < 1) :
    ContDiffOn ℝ ∞ (cauchyInvCDFBranch θ) (Ioo (-1) 1) := by
  have hsmooth : ContDiff ℝ ∞ (fun y : ℝ ↦
      3 / 2 - (1 + θ) / 2 -
        π⁻¹ * Real.arctan ((y + Real.cos (π / 2 * (1 + θ))) / Real.sin (π / 2 * (1 + θ)))) :=
    contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_arctan.comp ((contDiff_id.add contDiff_const).div_const _)))
  exact hsmooth.contDiffOn.congr fun y hy ↦ cauchyInvCDFBranch_eq_sub_arctan hθ (abs_lt.mpr hy)

/-- `cauchyInvCDF θ` is smooth on `[0, 1)` when `|θ| < 1`. -/
theorem contDiffOn_cauchyInvCDF {θ : ℝ} (hθ : |θ| < 1) :
    ContDiffOn ℝ ∞ (cauchyInvCDF θ) (Ico 0 1) := by
  have hsub : Ico (0 : ℝ) 1 ⊆ Ioo (-1) 1 := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  exact ((contDiffOn_cauchyInvCDFBranch hθ).mono hsub).congr
    fun y hy ↦ cauchyInvCDF_eq_cauchyInvCDFBranch hθ hy

/-- Exact `n`-th derivative of `cauchyInvCDFBranch θ` at `y = 0` for `1 ≤ n` (`|θ| < 1`). -/
theorem iteratedDeriv_cauchyInvCDFBranch_zero {θ : ℝ} (hθ : |θ| < 1) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n (cauchyInvCDFBranch θ) 0 =
      -((n - 1)! : ℝ) * (-1 : ℝ) ^ (n - 1) / π * Real.sin (π / 2 * (n : ℝ) * (1 + θ)) := by
  set β : ℝ := π / 2 * (1 + θ)
  let f : ℝ → ℝ := fun y ↦ 3 / 2 - (1 + θ) / 2 -
    π⁻¹ * Real.arctan ((Real.sin β)⁻¹ * (y + Real.cos β))
  have hev : cauchyInvCDFBranch θ =ᶠ[𝓝 0] f := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)] with y hy
    rw [cauchyInvCDFBranch_eq_sub_arctan hθ (abs_lt.mpr hy)]; dsimp [f, β]; ring_nf
  have hsin_pos : 0 < Real.sin β := sin_pi_div_two_mul_one_add_pos hθ
  rw [hev.iteratedDeriv_eq n]; dsimp [f]
  rw [iteratedDeriv_const_sub hn, iteratedDeriv_neg, iteratedDeriv_const_mul_field,
    congr_fun (iteratedDeriv_comp_add_const n (fun u : ℝ ↦ Real.arctan ((Real.sin β)⁻¹ * u))
      (Real.cos β)) 0, zero_add,
    congr_fun (iteratedDeriv_comp_const_mul (n := n) Real.contDiff_arctan (Real.sin β)⁻¹)
      (Real.cos β),
    show (Real.sin β)⁻¹ * Real.cos β = Real.cos β / Real.sin β by ring,
    Real.iteratedDeriv_arctan_eq_sin_mul_pi_div_two_sub_arctan hn,
    arctan_cos_div_sin_of_abs_lt hθ, sub_sub_cancel]
  have hsq : 1 + (Real.cos β / Real.sin β) ^ 2 = (Real.sin β) ^ (-2 : ℝ) := by
    have h1 : 1 + (Real.cos β / Real.sin β) ^ 2 = ((Real.sin β) ^ 2)⁻¹ := by
      field_simp [hsin_pos.ne']; rw [Real.sin_sq_add_cos_sq]
    rw [h1, ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hsin_pos.le]; norm_num
  have hrpow : ((Real.sin β) ^ (-2 : ℝ)) ^ ((n : ℝ) / 2) = ((Real.sin β) ^ n)⁻¹ := by
    rw [← Real.rpow_mul hsin_pos.le, show (-2 : ℝ) * ((n : ℝ) / 2) = -(n : ℝ) by ring,
      Real.rpow_neg hsin_pos.le, Real.rpow_natCast]
  rw [hsq, hrpow, inv_pow, div_inv_eq_mul,
    show (n : ℝ) * β = π / 2 * (n : ℝ) * (1 + θ) by dsimp [β]; ring]
  field_simp [pow_ne_zero n hsin_pos.ne', Real.pi_ne_zero]

/-- Right-sided `n`-th derivative of `cauchyInvCDF θ` at `y = 0` for `1 ≤ n`
(`\label{eq:G(+)_nder_y=0}` corrected with the leading minus sign). -/
theorem iteratedDerivWithin_cauchyInvCDF_zero {θ : ℝ} (hθ : |θ| < 1) {n : ℕ} (hn : 1 ≤ n) :
    iteratedDerivWithin n (cauchyInvCDF θ) (Ico 0 1) 0 =
      -((n - 1)! : ℝ) * (-1 : ℝ) ^ (n - 1) / π * Real.sin (π / 2 * (n : ℝ) * (1 + θ)) := by
  have hcongr : EqOn (cauchyInvCDF θ) (cauchyInvCDFBranch θ) (Ico 0 1) :=
    fun y hy ↦ cauchyInvCDF_eq_cauchyInvCDFBranch hθ hy
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hca : ContDiffAt ℝ n (cauchyInvCDFBranch θ) 0 :=
    ((contDiffOn_cauchyInvCDFBranch hθ).contDiffAt
      (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1))).of_le (by simp)
  rw [iteratedDerivWithin_congr hcongr h0,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico 0 1) hca h0,
    iteratedDeriv_cauchyInvCDFBranch_zero hθ hn]

/-- The Taylor series of `cauchyInvCDFBranch θ` at `0` converges to `cauchyInvCDFBranch θ y`
for all `|y| < 1`. -/
theorem hasSum_taylor_cauchyInvCDFBranch {θ y : ℝ} (hθ : |θ| < 1) (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * iteratedDeriv n (cauchyInvCDFBranch θ) 0 * y ^ n)
      (cauchyInvCDFBranch θ y) := by
  let g : ℕ → ℝ := fun n ↦ (n ! : ℝ)⁻¹ * iteratedDeriv n (cauchyInvCDFBranch θ) 0 * y ^ n
  change HasSum g (cauchyInvCDFBranch θ y)
  have hshift :
      HasSum g (cauchyInvCDFBranch θ y) ↔
      HasSum (fun n : ℕ ↦ g (n + 1)) (cauchyInvCDFBranch θ y - 1) := by
    rw [hasSum_nat_add_iff 1]; simp [g]
  rw [hshift]
  have hsub :
      HasSum (fun n : ℕ ↦ -π⁻¹ * ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) *
        Real.sin (π / 2 * (n + 1 : ℕ) * (1 + θ)) * y ^ (n + 1)))
        (cauchyInvCDFBranch θ y - 1) := by
    convert (hasSum_arctan_mercator θ hy).mul_left (-π⁻¹) using 1
    rw [cauchyInvCDFBranch_def]; ring
  refine hsub.congr_fun fun n ↦ ?_
  dsimp [g]
  rw [iteratedDeriv_cauchyInvCDFBranch_zero hθ (Nat.succ_pos n), Nat.factorial_succ]
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show π / 2 * ((n + 1 : ℕ) : ℝ) * (1 + θ) = π / 2 * ((n : ℝ) + 1) * (1 + θ) by
    push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), Real.pi_ne_zero]

/-- The Taylor series of `cauchyInvCDF θ` at `0` converges to `cauchyInvCDF θ y`
for `y ∈ [0, 1)`. -/
theorem hasSum_taylor_cauchyInvCDF {θ y : ℝ} (hθ : |θ| < 1) (hy : y ∈ Ico (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * iteratedDerivWithin n (cauchyInvCDF θ) (Ico 0 1) 0 * y ^ n)
      (cauchyInvCDF θ y) := by
  have hsum := hasSum_taylor_cauchyInvCDFBranch hθ (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩)
  rw [← cauchyInvCDF_eq_cauchyInvCDFBranch hθ hy] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rcases n with _ | n
  · simp
  · rw [iteratedDerivWithin_cauchyInvCDF_zero hθ (Nat.succ_pos n),
      iteratedDeriv_cauchyInvCDFBranch_zero hθ (Nat.succ_pos n)]

/-- On `1 < x` and `1 ≤ N`, the `(N - 1)`-st Taylor polynomial of `cauchyInvCDF θ` at `0`
evaluated at `x⁻¹` equals `1 - G_N^∞(x, 1, θ)`. -/
theorem taylorWithinEval_cauchyInvCDF_eq {θ : ℝ} (hθ : |θ| < 1) {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : 1 < x) :
    taylorWithinEval (cauchyInvCDF θ) (N - 1) (Ico 0 1) 0 x⁻¹ =
      1 - π⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
        Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-(n : ℝ)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  rw [taylor_within_apply, show N - 1 + 1 = N by omega, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hN]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
    iteratedDerivWithin_zero, cauchyInvCDF_zero, smul_eq_mul, zero_add]
  rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  rw [iteratedDerivWithin_cauchyInvCDF_zero hθ hk1, Real.rpow_neg hx0.le, Real.rpow_natCast,
    inv_pow, show (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm,
    show (-1 : ℝ) ^ (k + 1) = (-1 : ℝ) ^ (k - 1) by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1)),
    Nat.cast_ne_zero.mpr (by omega : k ≠ 0), Real.pi_ne_zero]

/-- For `|θ| < 1` and `1 < x`, the Taylor series of `cauchyInvCDF θ` around `0` evaluated at
`y = x⁻¹` converges to `stableFormCCDF 1 θ 1 x`. -/
theorem hasSum_taylor_stableFormCCDF_one_of_one_lt {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < x) :
    HasSum
      (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * iteratedDerivWithin n (cauchyInvCDF θ) (Ico 0 1) 0 *
        x ^ (-(n : ℝ)))
      (stableFormCCDF 1 θ 1 x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsum := hasSum_taylor_cauchyInvCDF hθ ⟨(inv_pos.mpr hx0).le, inv_lt_one_of_one_lt₀ hx⟩
  rw [cauchyInvCDF_inv_eq hθ hx0] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [Real.rpow_neg hx0.le, Real.rpow_natCast, inv_pow]

/-- **Remark 1**: For `|θ| < 1` and `1 < |x|`, the Taylor series of `cauchyInvCDF` in `y = |x|⁻¹`
around `y = 0` coincides with the `α = 1` expansion and converges to
`stableFormCCDF 1 θ 1 x`. -/
theorem hasSum_taylor_stableFormCCDF_one {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < |x|) :
    HasSum
      (fun n : ℕ ↦ Real.sign x * (((n + 1 : ℕ)! : ℝ)⁻¹ *
        iteratedDerivWithin (n + 1) (cauchyInvCDF (θ * Real.sign x)) (Ico 0 1) 0 *
        |x| ^ (-((n + 1 : ℕ) : ℝ))))
      (stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x)) := by
  have hsign_abs : |Real.sign x| = 1 := by
    rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx)) with h | h
    · rw [Real.sign_of_neg h, abs_neg, abs_one]
    · rw [Real.sign_of_pos h, abs_one]
  have hθ_sign : |θ * Real.sign x| < 1 := by rwa [abs_mul, hsign_abs, mul_one]
  refine (hasSum_stableFormCCDF_one_eq_series hθ.le hx).congr_fun fun n ↦ ?_
  rw [iteratedDerivWithin_cauchyInvCDF_zero hθ_sign (Nat.succ_pos n), Nat.factorial_succ]
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show π / 2 * ((n + 1 : ℕ) : ℝ) * (1 + θ * Real.sign x) =
      π / 2 * ((n : ℝ) + 1) * (1 + θ * Real.sign x) by push_cast; ring]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), Real.pi_ne_zero]

/-! ### Explicit `α = 1` remainder bounds (Theorems 1 & 2) and counterexamples -/

private lemma norm_log_sub_logTaylor_le_split {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : 1 + (N : ℝ)⁻¹ ≤ x) (z : ℂ) (hz : ‖z‖ = x⁻¹) :
    ‖Complex.log (1 + z) - Complex.logTaylor N z‖ ≤ x ^ (-(N : ℝ)) * ((N : ℝ)⁻¹ + x⁻¹) := by
  have hx1 : 1 < x := by linarith [inv_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hz_lt : ‖z‖ < 1 := by rw [hz]; exact inv_lt_one_of_one_lt₀ hx1
  let f : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ (m + 1) * z ^ m / (m : ℂ)
  let g : ℕ → ℂ := fun k ↦ f (k + N)
  have htail : HasSum g (Complex.log (1 + z) - Complex.logTaylor N z) := by
    rw [hasSum_nat_add_iff N]
    simpa [g, f, Complex.logTaylor, sub_add_cancel] using Complex.hasSum_taylorSeries_log hz_lt
  have htail2 : HasSum (fun j : ℕ ↦ g (j + 1))
      (Complex.log (1 + z) - Complex.logTaylor N z - g 0) := by
    rw [hasSum_nat_add_iff 1]; simpa [sub_add_cancel] using htail
  have hgeom :
      HasSum (fun j : ℕ ↦ (x⁻¹ ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * x⁻¹ ^ j)
        ((x⁻¹ ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - x⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (inv_pos.mpr hx0).le (inv_lt_one_of_one_lt₀ hx1)).mul_left _
  have hbound_j : ∀ j : ℕ, ‖g (j + 1)‖ ≤ (x⁻¹ ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * x⁻¹ ^ j := by
    intro j; dsimp [g, f]
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hz,
      Complex.norm_natCast, show j + 1 + N = (N + 1) + j by omega, pow_add,
      div_eq_mul_inv, div_eq_mul_inv]
    have hinv_le : (((N + 1 + j : ℕ) : ℝ))⁻¹ ≤ (((N + 1 : ℕ) : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_add_right (N + 1) j)
    rw [mul_assoc, mul_comm (x⁻¹ ^ j), ← mul_assoc]; gcongr
  have htail_norm :
      ‖Complex.log (1 + z) - Complex.logTaylor N z - g 0‖ ≤
        (x⁻¹ ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - x⁻¹)⁻¹ := by
    have hsum_norm : Summable (fun j : ℕ ↦ ‖g (j + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_j hgeom.summable
    rw [← htail2.tsum_eq, ← hgeom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      (Summable.tsum_le_tsum hbound_j hsum_norm hgeom.summable)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hinv_x : x⁻¹ ≤ (N : ℝ) / ((N : ℝ) + 1) := by
    have hx_ge : ((N : ℝ) + 1) / (N : ℝ) ≤ x := by
      rwa [add_div, div_self (Nat.cast_pos.mpr hN).ne', one_div]
    calc
      x⁻¹ ≤ (((N : ℝ) + 1) / (N : ℝ))⁻¹ := inv_anti₀ (by positivity) hx_ge
      _ = (N : ℝ) / ((N : ℝ) + 1) := inv_div _ _
  have hprod_ge : 1 ≤ ((N + 1 : ℕ) : ℝ) * (1 - x⁻¹) := by
    rw [Nat.cast_add, Nat.cast_one]
    have h1_sub : 1 - (N : ℝ) / ((N : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ := by
      rw [one_sub_div hN1_pos.ne']; ring
    have h1 : ((N : ℝ) + 1)⁻¹ ≤ 1 - x⁻¹ := by linarith [hinv_x, h1_sub]
    calc
      1 = ((N : ℝ) + 1) * ((N : ℝ) + 1)⁻¹ := (mul_inv_cancel₀ hN1_pos.ne').symm
      _ ≤ ((N : ℝ) + 1) * (1 - x⁻¹) := by gcongr
  have htail_le : (x⁻¹ ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - x⁻¹)⁻¹ ≤ x ^ (-(N : ℝ)) * x⁻¹ := by
    have hinv_prod : (((N + 1 : ℕ) : ℝ) * (1 - x⁻¹))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod_ge
    calc
      (x⁻¹ ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) * (1 - x⁻¹)⁻¹
        = x⁻¹ ^ (N + 1) * (((N + 1 : ℕ) : ℝ) * (1 - x⁻¹))⁻¹ := by
            rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ x⁻¹ ^ (N + 1) * 1 := by gcongr
      _ = x ^ (-(N : ℝ)) * x⁻¹ := by
          rw [mul_one, pow_succ, Real.rpow_neg hx0.le, Real.rpow_natCast, inv_pow]
  have hhead : ‖g 0‖ = x ^ (-(N : ℝ)) * (N : ℝ)⁻¹ := by
    dsimp [g, f]
    rw [zero_add, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hz,
      Complex.norm_natCast, Real.rpow_neg hx0.le, Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  calc
    ‖Complex.log (1 + z) - Complex.logTaylor N z‖
      = ‖g 0 + (Complex.log (1 + z) - Complex.logTaylor N z - g 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖g 0‖ + ‖Complex.log (1 + z) - Complex.logTaylor N z - g 0‖ := norm_add_le _ _
    _ ≤ x ^ (-(N : ℝ)) * (N : ℝ)⁻¹ + x ^ (-(N : ℝ)) * x⁻¹ :=
        add_le_add hhead.le (htail_norm.trans htail_le)
    _ = x ^ (-(N : ℝ)) * ((N : ℝ)⁻¹ + x⁻¹) := by ring

/-- **Theorem 2 specialization (`α = 1`, `x > 0`)**: for `|θ| < 1`, `1 ≤ N`,
and `1 + N⁻¹ ≤ x`, the `N`-term truncation error of the CDF expansion satisfies the explicit
Gamma remainder bound. -/
theorem abs_one_sub_stableFormCCDF_one_sub_sum_le {θ x : ℝ} (hθ : |θ| < 1) {N : ℕ} (hN : 1 ≤ N)
    (hx : 1 + (N : ℝ)⁻¹ ≤ x) :
    |1 - stableFormCCDF 1 θ 1 x - (π⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
        Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-(n : ℝ)))| ≤
      x ^ (-(N : ℝ)) / (π * (N.factorial : ℝ)) * (Real.Gamma N + x⁻¹ * Real.Gamma (N + 1)) := by
  have hx1 : 1 < x := by linarith [inv_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  have hx0 : 0 < x := zero_lt_one.trans hx1
  set z : ℂ := mercatorArg θ x⁻¹
  have hz : ‖z‖ = x⁻¹ := by rw [norm_mercatorArg, abs_of_pos (inv_pos.mpr hx0)]
  have him_sum :
      (Complex.logTaylor N z).im =
        ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
          Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-(n : ℝ)) := by
    rw [Complex.logTaylor, Complex.im_sum, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot hN]
    simp only [Nat.cast_zero, div_zero, Complex.zero_im, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hj).1
    have him := im_taylorLog_term θ x⁻¹ m
    rw [inv_pow] at him
    rw [show m + 1 + 1 = m + 2 by omega,
      show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add]; norm_num,
      Real.rpow_neg hx0.le, Real.rpow_natCast]
    simpa [z, show π / 2 * ((m + 1 : ℕ) : ℝ) * (1 + θ) = π / 2 * (m + 1 : ℕ) * (1 + θ) by rfl]
      using him
  have hy : |x⁻¹| < 1 := by rw [abs_of_pos (inv_pos.mpr hx0)]; exact inv_lt_one_of_one_lt₀ hx1
  have him_log : (Complex.log (1 + z)).im = π * (1 - stableFormCCDF 1 θ 1 x) := by
    rw [im_log_one_add_mercatorArg θ hy, one_sub_stableFormCCDF_one_eq_arctan hθ hx1]
    field_simp [Real.pi_ne_zero]
  have hdiff :
      1 - stableFormCCDF 1 θ 1 x - (π⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
          Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-(n : ℝ))) =
        π⁻¹ * (Complex.log (1 + z) - Complex.logTaylor N z).im := by
    rw [Complex.sub_im, him_log, him_sum, mul_sub, inv_mul_cancel_left₀ Real.pi_ne_zero]
  have hle_im : |π⁻¹ * (Complex.log (1 + z) - Complex.logTaylor N z).im| ≤
      π⁻¹ * ‖Complex.log (1 + z) - Complex.logTaylor N z‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (inv_pos.mpr Real.pi_pos).le
  rw [hdiff]
  refine hle_im.trans ((mul_le_mul_of_nonneg_left (norm_log_sub_logTaylor_le_split hN hx z hz)
    (inv_pos.mpr Real.pi_pos).le).trans_eq ?_)
  have hG1 : Real.Gamma (N : ℝ) = ((N - 1)! : ℝ) := by
    rw [show (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hN, Nat.cast_one]; ring,
      Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
  have hfac_eq : (N.factorial : ℝ) = (N : ℝ) * ((N - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : N ≠ 0)).symm
  rw [hG1, hG2, hfac_eq]
  field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (by omega : N ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - 1))]

/-- Two-sided `α = 1` CDF remainder bound (`\label{eq:G(x)}` + `\label{eq:RG_NInf}`): for
`|θ| < 1`, `1 ≤ N`, and `1 + N⁻¹ ≤ |x|`. -/
theorem abs_stableFormCCDF_one_sub_series_le {θ x : ℝ} (hθ : |θ| < 1) {N : ℕ} (hN : 1 ≤ N)
    (hx : 1 + (N : ℝ)⁻¹ ≤ |x|) :
    |stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x) +
        Real.sign x * (π⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
          Real.sin (π / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-(n : ℝ)))| ≤
      |x| ^ (-(N : ℝ)) / (π * (N.factorial : ℝ)) * (Real.Gamma N + |x|⁻¹ * Real.Gamma (N + 1)) := by
  have hx1 : 1 < |x| := by linarith [inv_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  have hα : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
  have hθ_adm : |θ| ≤ min 1 (2 / (1 : ℝ) - 1) := by
    rw [div_one, show (2 : ℝ) - 1 = 1 by norm_num, min_self]; exact hθ.le
  rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx1)) with hx_neg | hx_pos
  · have hsign : Real.sign x = -1 := Real.sign_of_neg hx_neg
    have habs : |x| = -x := abs_of_neg hx_neg
    have hx' : 1 + (N : ℝ)⁻¹ ≤ -x := by rwa [← habs]
    have hbd := abs_one_sub_stableFormCCDF_one_sub_sum_le (θ := -θ)
      (by simpa [abs_neg] using hθ) hN hx'
    have h_inv : stableFormCCDF 1 θ 1 x = 1 - stableFormCCDF 1 (-θ) 1 (-x) := by
      have h := stableFormCCDF_neg_eq hα hθ_adm one_pos (Or.inr hθ) (-x); rwa [neg_neg] at h
    have heq :
        stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x) +
            Real.sign x * (π⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
              Real.sin (π / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-(n : ℝ))) =
          1 - stableFormCCDF 1 (-θ) 1 (-x) - (π⁻¹ * ∑ n ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (n + 1) / (n : ℝ) * Real.sin (π / 2 * (n : ℝ) * (1 + (-θ))) *
              (-x) ^ (-(n : ℝ))) := by
      rw [hsign, habs, show (1 : ℝ) + -1 = 0 by ring, mul_zero, sub_zero, h_inv,
        neg_one_mul, ← sub_eq_add_neg]
      congr 2; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [mul_neg_one]
    rw [heq, habs]; exact hbd
  · have hsign : Real.sign x = 1 := Real.sign_of_pos hx_pos
    have habs : |x| = x := abs_of_pos hx_pos
    have hx' : 1 + (N : ℝ)⁻¹ ≤ x := by rwa [← habs]
    have hbd := abs_one_sub_stableFormCCDF_one_sub_sum_le hθ hN hx'
    have heq :
        |stableFormCCDF 1 θ 1 x - 1 / 2 * (1 + Real.sign x) +
            Real.sign x * (π⁻¹ * ∑ n ∈ Finset.Ico 1 N, (-1 : ℝ) ^ (n + 1) / (n : ℝ) *
              Real.sin (π / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-(n : ℝ)))| =
          |1 - stableFormCCDF 1 θ 1 x - (π⁻¹ * ∑ n ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (n + 1) / (n : ℝ) * Real.sin (π / 2 * (n : ℝ) * (1 + θ)) *
              x ^ (-(n : ℝ)))| := by
      rw [hsign, habs, ← abs_neg]; congr 1; simp only [mul_one, one_mul]; ring
    rw [heq, habs]; exact hbd

/-- **Theorem 1 specialization (`α = 1`, `x > 0`)**: for `|θ| < 1`, `1 ≤ N`, and `1 + N⁻¹ ≤ x`,
the `N`-term truncation error of the PDF expansion satisfies the explicit Gamma remainder bound. -/
theorem abs_stableFormCPDF_one_sub_sum_le {θ x : ℝ} (hθ : |θ| < 1) {N : ℕ} (hN : 1 ≤ N)
    (hx : 1 + (N : ℝ)⁻¹ ≤ x) :
    |stableFormCPDF 1 θ 1 x - (π⁻¹ * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
        Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-((n : ℝ) + 1)))| ≤
      x ^ (-((N : ℝ) + 1)) / (π * (N.factorial : ℝ)) *
        (Real.Gamma (N + 1) + x⁻¹ * Real.Gamma (N + 2)) := by
  have hx1 : 1 < x := by linarith [inv_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  have hx0 : 0 < x := zero_lt_one.trans hx1
  set z : ℂ := mercatorArg θ x⁻¹
  have hz : ‖z‖ = x⁻¹ := by rw [norm_mercatorArg, abs_of_pos (inv_pos.mpr hx0)]
  have h1z_ne : 1 + z ≠ 0 := by
    intro h0
    have hre : (1 + z).re = 0 := by rw [h0, Complex.zero_re]
    have hy : |x⁻¹| < 1 := by rw [abs_of_pos (inv_pos.mpr hx0)]; exact inv_lt_one_of_one_lt₀ hx1
    rw [one_add_mercatorArg_re] at hre
    linarith [one_add_mul_cos_pos (β := π / 2 * (1 + θ)) hy]
  have hgeom_rem :
      -(x : ℂ)⁻¹ * (1 + z)⁻¹ - ∑ n ∈ Finset.range N, -(x : ℂ)⁻¹ * (-z) ^ n =
        -(x : ℂ)⁻¹ * (-z) ^ N * (1 + z)⁻¹ := by
    rw [← Finset.mul_sum]
    have hsum : (1 + z) * ∑ n ∈ Finset.range N, (-z) ^ n = 1 - (-z) ^ N := by
      have h := geom_sum_mul (-z) N; rw [show -z - 1 = -(1 + z) by ring] at h
      linear_combination -h
    calc
      -(x : ℂ)⁻¹ * (1 + z)⁻¹ - -(x : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (-z) ^ n
        = -(x : ℂ)⁻¹ * ((1 + z)⁻¹ - ∑ n ∈ Finset.range N, (-z) ^ n) := by ring
      _ = -(x : ℂ)⁻¹ * ((1 - (1 + z) * ∑ n ∈ Finset.range N, (-z) ^ n) * (1 + z)⁻¹) := by
          field_simp [h1z_ne]
      _ = -(x : ℂ)⁻¹ * (-z) ^ N * (1 + z)⁻¹ := by rw [hsum]; ring
  have him_sum :
      (∑ n ∈ Finset.range N, -(x : ℂ)⁻¹ * (-z) ^ n).im =
        ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
          Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-((n : ℝ) + 1)) := by
    rw [Complex.im_sum]; exact Finset.sum_congr rfl fun n _ ↦ im_geomPDF_term θ x hx0 n
  have hpdf_im : stableFormCPDF 1 θ 1 x = π⁻¹ * (-(x : ℂ)⁻¹ * (1 + z)⁻¹).im := by
    rw [stableFormCPDF_one_eq hθ x, im_neg_inv_one_add_mercatorArg hθ hx1]
    field_simp [Real.pi_ne_zero]
  have hdiff :
      stableFormCPDF 1 θ 1 x - (π⁻¹ * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
          Real.sin (π / 2 * (n : ℝ) * (1 + θ)) * x ^ (-((n : ℝ) + 1))) =
        π⁻¹ * (-(x : ℂ)⁻¹ * (-z) ^ N * (1 + z)⁻¹).im := by
    rw [hpdf_im, ← him_sum, ← mul_sub, ← Complex.sub_im, hgeom_rem]
  have hnorm_1z : 1 - x⁻¹ ≤ ‖1 + z‖ := by
    calc
      1 - x⁻¹ = ‖(1 : ℂ)‖ - ‖-z‖ := by rw [norm_one, norm_neg, hz]
      _ ≤ ‖(1 : ℂ) - (-z)‖ := norm_sub_norm_le _ _
      _ = ‖1 + z‖ := by rw [sub_neg_eq_add]
  have hsub_pos : 0 < 1 - x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx1)
  have hnorm_rem :
      ‖-(x : ℂ)⁻¹ * (-z) ^ N * (1 + z)⁻¹‖ ≤ x ^ (-((N : ℝ) + 1)) * (1 - x⁻¹)⁻¹ := by
    rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0, norm_pow, norm_neg, hz, norm_inv,
      show x⁻¹ * x⁻¹ ^ N = x ^ (-((N : ℝ) + 1)) by
        rw [← pow_succ', inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx0.le]; push_cast; rfl]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hsub_pos hnorm_1z) (Real.rpow_nonneg hx0.le _)
  have hinv_le : (1 - x⁻¹)⁻¹ ≤ 1 + ((N : ℝ) + 1) * x⁻¹ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hx_ge : ((N : ℝ) + 1) / (N : ℝ) ≤ x := by rwa [add_div, div_self hN_pos.ne', one_div]
    have hrx : x⁻¹ ≤ (N : ℝ) / ((N : ℝ) + 1) := by
      calc
        x⁻¹ ≤ (((N : ℝ) + 1) / (N : ℝ))⁻¹ := inv_anti₀ (by positivity) hx_ge
        _ = (N : ℝ) / ((N : ℝ) + 1) := inv_div _ _
    have hprod : 1 ≤ (1 - x⁻¹) * (1 + ((N : ℝ) + 1) * x⁻¹) := by
      have h1 : ((N : ℝ) + 1) * x⁻¹ ≤ ((N : ℝ) + 1) * ((N : ℝ) / ((N : ℝ) + 1)) := by gcongr
      have h2 : ((N : ℝ) + 1) * ((N : ℝ) / ((N : ℝ) + 1)) = (N : ℝ) :=
        mul_div_cancel₀ _ (by positivity)
      have hxinv_nn : 0 ≤ x⁻¹ := (inv_pos.mpr hx0).le
      nlinarith
    exact (inv_le_iff_one_le_mul₀' hsub_pos).mpr hprod
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  refine ((mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans hnorm_rem)
    (inv_pos.mpr Real.pi_pos).le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hx0.le _))
      (inv_pos.mpr Real.pi_pos).le)).trans_eq ?_
  have hG1 : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
  have hG2 : Real.Gamma ((N : ℝ) + 2) = ((N + 1 : ℕ).factorial : ℝ) := by
    rw [show (N : ℝ) + 2 = ((N + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [hG1, hG2, Nat.factorial_succ]; push_cast
  field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)]

/-- Two-sided `α = 1` PDF remainder bound for `|θ| < 1`, `1 ≤ N`, and `1 + N⁻¹ ≤ |x|`. -/
theorem abs_stableFormCPDF_one_sub_sum_le_of_le_abs {θ x : ℝ} (hθ : |θ| < 1) {N : ℕ}
    (hN : 1 ≤ N) (hx : 1 + (N : ℝ)⁻¹ ≤ |x|) :
    |stableFormCPDF 1 θ 1 x - (π⁻¹ * ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
        Real.sin (π / 2 * (n : ℝ) * (1 + θ * Real.sign x)) * |x| ^ (-((n : ℝ) + 1)))| ≤
      |x| ^ (-((N : ℝ) + 1)) / (π * (N.factorial : ℝ)) *
        (Real.Gamma (N + 1) + |x|⁻¹ * Real.Gamma (N + 2)) := by
  have hx1 : 1 < |x| := by linarith [inv_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)]
  rcases lt_or_gt_of_ne (abs_pos.mp (zero_lt_one.trans hx1)) with hx_neg | hx_pos
  · have habs : |x| = -x := abs_of_neg hx_neg
    have hx' : 1 + (N : ℝ)⁻¹ ≤ -x := by rwa [← habs]
    have hbd := abs_stableFormCPDF_one_sub_sum_le (θ := -θ)
      (by simpa [abs_neg] using hθ) hN hx'
    rw [← neg_neg x, stableFormCPDF_neg]
    simpa [Real.sign_of_neg hx_neg, habs, mul_neg_one, ← sub_eq_add_neg] using hbd
  · have habs : |x| = x := abs_of_pos hx_pos
    have hx' : 1 + (N : ℝ)⁻¹ ≤ x := by rwa [← habs]
    simpa [Real.sign_of_pos hx_pos, habs] using abs_stableFormCPDF_one_sub_sum_le hθ hN hx'

/-- Counterexample refuting the unguarded `x > 0` CDF remainder bound near
`x = 1`: at `α = 1`, `θ = 99 / 100`, `N = 2`, `x = 1`, the remainder exceeds the claimed bound. -/
theorem not_cdfRemainderBound_one_near_one :
    |1 - stableFormCCDF 1 (99 / 100) 1 1 -
        π⁻¹ * ((-1 : ℝ) ^ 2 / 1 * Real.sin (π / 2 * 1 * (1 + 99 / 100)) * 1 ^ (-1 : ℝ))| >
      1 ^ (-2 : ℝ) / (π * (Nat.factorial 2 : ℝ)) * (Real.Gamma 2 + 1⁻¹ * Real.Gamma 3) := by
  have hθ : |(99 / 100 : ℝ)| < 1 := by norm_num
  have htan : (1 - Real.sin (π * (99 / 100) / 2)) / Real.cos (π * (99 / 100) / 2) =
      Real.tan (π / 400) := by
    have hsin_eq : Real.sin (π * (99 / 100) / 2) = Real.cos (π / 200) := by
      rw [show π * (99 / 100) / 2 = π / 2 - π / 200 by ring, Real.sin_pi_div_two_sub]
    have hcos_eq : Real.cos (π * (99 / 100) / 2) = Real.sin (π / 200) := by
      rw [show π * (99 / 100) / 2 = π / 2 - π / 200 by ring, Real.cos_pi_div_two_sub]
    rw [hsin_eq, hcos_eq, show π / 200 = 2 * (π / 400) by ring, Real.cos_two_mul',
      Real.sin_two_mul, Real.tan_eq_sin_div_cos]
    have hsin_ne : Real.sin (π / 400) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
    have hcos_ne : Real.cos (π / 400) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    field_simp [hsin_ne, hcos_ne]; linarith [Real.sin_sq_add_cos_sq (π / 400)]
  have harctan : Real.arctan (Real.tan (π / 400)) = π / 400 :=
    Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hccdf : 1 - stableFormCCDF 1 (99 / 100) 1 1 = 199 / 400 := by
    rw [stableFormCCDF_one_eq_arctan hθ, htan, harctan]; field_simp [Real.pi_ne_zero]; ring
  have hsin_term : Real.sin (π / 2 * 1 * (1 + 99 / 100)) = Real.sin (π / 200) := by
    rw [show π / 2 * 1 * (1 + 99 / 100) = π - π / 200 by ring, Real.sin_pi_sub]
  have hterm_lt : π⁻¹ * ((-1 : ℝ) ^ 2 / 1 * Real.sin (π / 2 * 1 * (1 + 99 / 100)) *
      1 ^ (-1 : ℝ)) < 1 / 200 := by
    rw [hsin_term]; norm_num
    have hlt := mul_lt_mul_of_pos_left (Real.sin_lt (by positivity : (0 : ℝ) < π / 200))
      (inv_pos.mpr Real.pi_pos)
    rwa [show π⁻¹ * (π / 200) = 1 / 200 by field_simp [Real.pi_ne_zero]] at hlt
  have hlhs : 197 / 400 < |1 - stableFormCCDF 1 (99 / 100) 1 1 -
      π⁻¹ * ((-1 : ℝ) ^ 2 / 1 * Real.sin (π / 2 * 1 * (1 + 99 / 100)) * 1 ^ (-1 : ℝ))| := by
    rw [hccdf]
    exact (by linarith : 197 / 400 < 199 / 400 -
      π⁻¹ * ((-1 : ℝ) ^ 2 / 1 * Real.sin (π / 2 * 1 * (1 + 99 / 100)) * 1 ^ (-1 : ℝ))).trans_le
      (le_abs_self _)
  have hrhs : 1 ^ (-2 : ℝ) / (π * (Nat.factorial 2 : ℝ)) * (Real.Gamma 2 + 1⁻¹ * Real.Gamma 3) =
      3 / (2 * π) := by
    have hG2 : Real.Gamma 2 = 1 := by simp
    have hG3 : Real.Gamma 3 = 2 := by simp
    rw [hG2, hG3]; norm_num; ring
  have hpi : 3 / (2 * π) < 197 / 400 := by
    have h := Real.pi_gt_d2; rw [div_lt_iff₀ (by positivity)]; linarith
  exact lt_trans (by rw [hrhs]; exact hpi) hlhs

/-- Counterexample refuting the unguarded `x > 0` PDF remainder bound near `x = 1`: at
`α = 1`, `θ = 9 / 10`, `N = 1`, `x = 1`, the remainder exceeds the claimed bound. -/
theorem not_pdfRemainderBound_one_near_one :
    |stableFormCPDF 1 (9 / 10) 1 1 - 0| >
      1 ^ (-2 : ℝ) / (π * (Nat.factorial 1 : ℝ)) * (Real.Gamma 2 + 1⁻¹ * Real.Gamma 3) := by
  have hθ : |(9 / 10 : ℝ)| < 1 := by norm_num
  have hpdf : stableFormCPDF 1 (9 / 10) 1 1 =
      Real.sin (π / 20) / (2 * π * (1 - Real.cos (π / 20))) := by
    rw [stableFormCPDF_one_eq hθ, show π * (9 / 10) / 2 = π / 2 - π / 20 by ring,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]; ring
  have hnum : Real.sin (π / 20) = 2 * Real.sin (π / 40) * Real.cos (π / 40) := by
    rw [show π / 20 = 2 * (π / 40) by ring, Real.sin_two_mul]
  have hden : 1 - Real.cos (π / 20) = 2 * (Real.sin (π / 40)) ^ 2 := by
    rw [show π / 20 = 2 * (π / 40) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (π / 40)]
  have hsin_pos : 0 < Real.sin (π / 40) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin (π / 40) < 1 / 10 :=
    (Real.sin_lt (by positivity)).trans (by linarith [Real.pi_lt_four])
  have hcos_gt : 9 / 10 < Real.cos (π / 40) := by
    have h1 : 1 - (π / 40) ^ 2 / 2 ≤ Real.cos (π / 40) := Real.one_sub_sq_div_two_le_cos
    have hpi4 : π / 40 < 1 / 10 := by linarith [Real.pi_lt_four]
    have h2 : (π / 40) ^ 2 / 2 < 1 / 10 := by nlinarith [Real.pi_pos]
    linarith
  have hpdf_eq : stableFormCPDF 1 (9 / 10) 1 1 =
      Real.cos (π / 40) / (2 * π * Real.sin (π / 40)) := by
    rw [hpdf, hnum, hden]; field_simp [Real.pi_ne_zero, hsin_pos.ne']
  have hlhs : 3 / π < |stableFormCPDF 1 (9 / 10) 1 1 - 0| := by
    rw [sub_zero, hpdf_eq]
    have hpos : 0 < Real.cos (π / 40) / (2 * π * Real.sin (π / 40)) := by positivity
    rw [abs_of_pos hpos, div_lt_div_iff₀ Real.pi_pos (by positivity)]
    nlinarith [Real.pi_pos]
  have hrhs : 1 ^ (-2 : ℝ) / (π * (Nat.factorial 1 : ℝ)) * (Real.Gamma 2 + 1⁻¹ * Real.Gamma 3) =
      3 / π := by
    have hG2 : Real.Gamma 2 = 1 := by simp
    have hG3 : Real.Gamma 3 = 2 := by simp
    rw [hG2, hG3]; norm_num; ring
  rw [hrhs]; exact hlhs

end Papers.arxiv_2303_12488
