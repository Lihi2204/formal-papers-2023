module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Ryota Hara, Shun'ichi
   Goto, "Error analyses of Sinc-collocation methods for exponential decay initial value
   problems", arXiv:2306.15175, https://arxiv.org/abs/2306.15175, DOI:
   https://doi.org/10.1587/nolta.15.630. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15175.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double-Exponential Strip and Boundary-Treatment Bounds

This module establishes the complex strip and boundary-treatment estimates for the
Double-Exponential (DE) transformation used in the error analysis of Okayama, Hara, and Goto
(`arXiv:2306.15175`, DOI `10.1587/nolta.15.630`), together with shared complex exponential and
Hölder boundary-subtraction estimates reused in `SEStripBounds`, all under standard Lean axioms:

* Shared complex exponential and Hölder boundary-subtraction bounds:
  `norm_sq_one_add_real_mul_exp_mul_I`, `one_sub_inv_one_add_exp`,
  `norm_one_sub_exp_neg_div_le`, `rpow_mul_rpow_one_sub`, and `boundarySub_bound_general`.
* Double-Exponential strip kernel bounds (`norm_inv_one_add_exp_pi_sinh_le`,
  `norm_inv_one_add_exp_neg_pi_sinh_le`, `\label{lem:Lemma422}`, Okayama et al. 2013,
  Lemma 4.22) and their transformed forms on `deDomain d` (`norm_exp_neg_le_of_mem_deDomain`,
  `norm_one_sub_exp_neg_le_of_mem_deDomain`, `\label{lem:rewrite-Lemma422}`).
* Logarithmic DE transform bound (`abs_log_one_add_exp_pi_sinh_le`, `\label{lem:log-bound}`,
  Okayama 2018, Lemma 4.15).
* DE boundary-weight bounds (`norm_inv_log_mul_inv_one_add_exp_neg_pi_sinh_le`, `\label{lem:Maki}`,
  and `norm_one_sub_exp_neg_le_of_mem_deDomain_maki`, `\label{lem:rewrite-Maki}`), and the DE
  Hölder decay bound (`boundarySub_bound_of_mem_deDomain`, `\label{lem:hoelder-DE}`).
-/

public section

open Complex Real Set Filter Topology MeasureTheory intervalIntegral

namespace Papers.arxiv_2306_15175

/-! ### 1. Elementary Trigonometric, Hyperbolic, and Complex Identities -/

private theorem sinh_add_mul_I (x y : ℝ) :
    Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private theorem cosh_add_mul_I (x y : ℝ) :
    Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cosh x * Real.cos y : ℝ) : ℂ) +
        ((Real.sinh x * Real.sin y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

private theorem norm_cosh_add_mul_I_le (x y : ℝ) :
    ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.cosh x := by
  have hsq : ‖Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ Real.cosh x ^ 2 := by
    rw [cosh_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith only [Real.cos_sq_add_sin_sq y, Real.cosh_sq_sub_sinh_sq x, sq_nonneg (Real.sin y)]
  nlinarith only [hsq, norm_nonneg (Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)), Real.cosh_pos x]

/-- Squared modulus identity `‖1 + A * exp(θ * I)‖² = (1 + A)² - 4 * A * sin(θ / 2)²`. -/
theorem norm_sq_one_add_real_mul_exp_mul_I (A θ : ℝ) :
    ‖(1 : ℂ) + (A : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (1 + A) ^ 2 - 4 * A * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, cos_ofReal_re, ofReal_im, cos_ofReal_im, mul_zero,
    sin_ofReal_re, I_re, sin_ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, one_im, mul_im,
    zero_add]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hhalf : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  linear_combination (2 * A) * hhalf + A ^ 2 * hcs

private theorem four_mul_exp_mul_cosh_half_sq (a : ℝ) :
    4 * Real.exp a * Real.cosh (a / 2) ^ 2 = (1 + Real.exp a) ^ 2 := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hsq : Real.exp (a / 2) ^ 2 = Real.exp a := by rw [sq, ← Real.exp_add, add_halves]
  field_simp [Real.exp_ne_zero (a / 2)]; rw [hsq]; ring

/-- Algebraic identity `1 - (1 + exp w)⁻¹ = (1 + exp (-w))⁻¹` when `1 + exp w ≠ 0`. -/
theorem one_sub_inv_one_add_exp (w : ℂ) (hw : 1 + Complex.exp w ≠ 0) :
    1 - (1 + Complex.exp w)⁻¹ = (1 + Complex.exp (-w))⁻¹ := by
  rw [Complex.exp_neg]
  have hexp0 : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
  have h2 : (1 : ℂ) + (Complex.exp w)⁻¹ = (1 + Complex.exp w) / Complex.exp w := by
    field_simp [hexp0]; ring
  rw [h2, inv_div]; field_simp [hw]; ring

private theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  wlog hx : 0 ≤ x with H
  · simpa [Real.cosh_neg] using H (-x) (by linarith)
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
    fun t ↦ (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have hsinh : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ Real.sinh t - t := by
    intro t ht
    have hm := monotoneOn_of_deriv_nonneg (f := fun s ↦ Real.sinh s - s) (convex_Ici 0)
      (by fun_prop) (fun s _ ↦ (hd1 s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by rw [(hd1 s).deriv]; linarith [Real.one_le_cosh s])
    simpa using hm (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cosh s - (1 + s ^ 2 / 2)) (Real.sinh t - t) t :=
    fun t ↦ (Real.hasDerivAt_cosh t).sub
      ((((hasDerivAt_pow 2 t).div_const 2).const_add 1).congr_deriv (by ring))
  have hm2 := monotoneOn_of_deriv_nonneg (f := fun s ↦ Real.cosh s - (1 + s ^ 2 / 2))
    (convex_Ici 0) (by fun_prop) (fun s _ ↦ (hd2 s).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hd2 s).deriv]; exact hsinh s (interior_subset hs))
  have hcosh := hm2 (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp at hcosh; linarith

private theorem abs_sin_lt_one_of_abs_lt_pi_div_two {y : ℝ} (hy : |y| < Real.pi / 2) :
    |Real.sin y| < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith))]
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := y) (by linarith [Real.pi_pos]) le_rfl hy
  · rw [abs_of_nonpos hy0] at hy
    rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hy0 (by linarith)), ← Real.sin_neg]
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := -y) (by linarith [Real.pi_pos]) le_rfl hy

private theorem abs_sin_pi_half_cosh_mul_sin_le_nonneg {x y : ℝ}
    (hx : 0 ≤ x) (hy0 : 0 ≤ y) (hy : y < Real.pi / 2) :
    |Real.sin ((Real.pi / 2) * Real.cosh x * Real.sin y)| ≤
      Real.cosh ((Real.pi / 2) * Real.sinh x * Real.cos y) *
        |Real.sin ((Real.pi / 2) * Real.sin y)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith)
  have hs1 : Real.sin y < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := y) (by linarith [Real.pi_pos]) le_rfl hy
  have hcosy_pos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy⟩
  have hφ0 : 0 ≤ (Real.pi / 2) * Real.sin y := by positivity
  have hφ_lt : (Real.pi / 2) * Real.sin y < Real.pi / 2 := by nlinarith only [hpi, hs1]
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith))]
  have hc1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have hsinhy0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx
  have hcs_y : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
  have hch_sh : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  by_cases hcs_ge : 1 ≤ Real.cosh x * Real.sin y
  · refine (Real.abs_sin_le_one _).trans ?_
    have hprod_ge : 1 - Real.sin y ^ 2 ≤ Real.sinh x * Real.cos y * Real.sin y := by
      have hc_sq : 1 ≤ Real.cosh x ^ 2 * Real.sin y ^ 2 := by nlinarith only [hcs_ge]
      have hsh_sq : 1 - Real.sin y ^ 2 ≤ Real.sinh x ^ 2 * Real.sin y ^ 2 := by
        nlinarith only [hc_sq, hch_sh, sq_nonneg (Real.sin y)]
      have hcy_sq : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith
      have hsq : (1 - Real.sin y ^ 2) ^ 2 ≤ (Real.sinh x * Real.cos y * Real.sin y) ^ 2 := by
        calc (1 - Real.sin y ^ 2) ^ 2 = (1 - Real.sin y ^ 2) * (1 - Real.sin y ^ 2) := by ring
          _ ≤ (Real.sinh x ^ 2 * Real.sin y ^ 2) * Real.cos y ^ 2 := by
              rw [hcy_sq]; nlinarith only [hsh_sq, hcy_sq, sq_nonneg (Real.cos y)]
          _ = (Real.sinh x * Real.cos y * Real.sin y) ^ 2 := by ring
      nlinarith only [hsq, show 0 ≤ Real.sinh x * Real.cos y * Real.sin y by positivity,
        show 0 < 1 - Real.sin y ^ 2 by nlinarith only [hs0, hs1]]
    by_cases hs_quarter : 1 / 4 ≤ Real.sin y
    · have h2t : 2 * (1 - Real.sin y) ≤ Real.sinh x * Real.cos y := by
        nlinarith only [hprod_ge, hs_quarter, sq_nonneg (1 - Real.sin y)]
      have hcosh_ge : 1 + (Real.pi * (1 - Real.sin y)) ^ 2 / 2 ≤
          Real.cosh ((Real.pi / 2) * Real.sinh x * Real.cos y) := by
        refine (one_add_sq_div_two_le_cosh _).trans (Real.cosh_le_cosh.mpr ?_)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        nlinarith only [hpi, h2t]
      have hsinφ_ge : 1 - ((Real.pi / 2) * (1 - Real.sin y)) ^ 2 / 2 ≤
          Real.sin ((Real.pi / 2) * Real.sin y) := by
        rw [show (Real.pi / 2) * Real.sin y =
          Real.pi / 2 - (Real.pi / 2) * (1 - Real.sin y) by ring, Real.sin_pi_div_two_sub]
        exact Real.one_sub_sq_div_two_le_cos
      have hpi_t0 : 0 ≤ Real.pi * (1 - Real.sin y) := by positivity
      have hpi_t : Real.pi * (1 - Real.sin y) ≤ 3.15 * (3 / 4) := by
        nlinarith only [hpi, hs_quarter, hs1, Real.pi_lt_d2]
      have hsq_le : (Real.pi * (1 - Real.sin y)) ^ 2 ≤ 6 := by
        nlinarith only [hpi_t, hpi_t0]
      have hprod_ge1 : 1 ≤ (1 + (Real.pi * (1 - Real.sin y)) ^ 2 / 2) *
          (1 - ((Real.pi / 2) * (1 - Real.sin y)) ^ 2 / 2) := by
        rw [show ((Real.pi / 2) * (1 - Real.sin y)) ^ 2 =
          (Real.pi * (1 - Real.sin y)) ^ 2 / 4 by ring]
        nlinarith only [hsq_le, sq_nonneg (Real.pi * (1 - Real.sin y))]
      nlinarith only [hcosh_ge, hsinφ_ge, (by linarith :
        0 < 1 - ((Real.pi / 2) * (1 - Real.sin y)) ^ 2 / 2), hprod_ge1]
    · push Not at hs_quarter
      have hsinφ_ge : Real.sin y ≤ Real.sin ((Real.pi / 2) * Real.sin y) := by
        have h := Real.mul_le_sin hφ0 hφ_lt.le
        rwa [show (2 / Real.pi) * ((Real.pi / 2) * Real.sin y) = Real.sin y by
          field_simp [Real.pi_ne_zero]] at h
      have harg_ge : (Real.pi / 2) * (15 / 16) ≤
          ((Real.pi / 2) * Real.sinh x * Real.cos y) * Real.sin y := by
        nlinarith only [hpi, hprod_ge,
          (by nlinarith only [hs0, hs_quarter] : 15 / 16 ≤ 1 - Real.sin y ^ 2)]
      have hw0 : 0 ≤ (Real.pi / 2) * Real.sinh x * Real.cos y := by positivity
      have hw_gt5 : 5 ≤ (Real.pi / 2) * Real.sinh x * Real.cos y := by
        nlinarith only [harg_ge, hs_quarter, hw0, Real.pi_gt_three]
      have hws : 1 ≤ ((Real.pi / 2) * Real.sinh x * Real.cos y) * Real.sin y := by
        nlinarith only [harg_ge, Real.pi_gt_three]
      nlinarith only [one_add_sq_div_two_le_cosh ((Real.pi / 2) * Real.sinh x * Real.cos y),
        hw_gt5, hws, hsinφ_ge, hs0]
  · push Not at hcs_ge
    have harg0 : 0 ≤ (Real.pi / 2) * Real.cosh x * Real.sin y := by positivity
    have harg_lt : (Real.pi / 2) * Real.cosh x * Real.sin y < Real.pi / 2 := by
      nlinarith only [hpi, hcs_ge]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith))]
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · simp [← hs_zero]
    · by_cases hs_half : Real.sin y ≤ 1 / 2
      · have hα0 : 0 < (Real.pi / 2) * Real.sin y := by positivity
        have hα_le : (Real.pi / 2) * Real.sin y ≤ Real.pi / 4 := by nlinarith only [hpi, hs_half]
        have hsin_cα : Real.sin ((Real.pi / 2) * Real.cosh x * Real.sin y) ≤
            (1 + (Real.pi / 2) * (Real.cosh x - 1)) * Real.sin ((Real.pi / 2) * Real.sin y) := by
          rw [show (Real.pi / 2) * Real.cosh x * Real.sin y =
              (Real.pi / 2) * Real.sin y + (Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y) by ring,
            Real.sin_add]
          have hα_sin : (Real.pi / 2) * Real.sin y ≤
              (Real.pi / 2) * Real.sin ((Real.pi / 2) * Real.sin y) := by
            have h := Real.mul_le_sin hα0.le (by linarith)
            rw [show (2 / Real.pi) * ((Real.pi / 2) * Real.sin y) = Real.sin y by
              field_simp [Real.pi_ne_zero]] at h
            nlinarith only [hpi, h]
          have hφ_mem : (Real.pi / 2) * Real.sin y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
            ⟨by nlinarith only [hpi, hs0], by nlinarith only [hpi, hs1]⟩
          have ht1 : Real.sin ((Real.pi / 2) * Real.sin y) *
              Real.cos ((Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y)) ≤
              Real.sin ((Real.pi / 2) * Real.sin y) :=
            mul_le_of_le_one_right
              (Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by nlinarith only [hpi, hs1]))
              (Real.cos_le_one _)
          have h1_cs : (Real.cosh x - 1) * Real.sin y ≤ 1 := by nlinarith only [hcs_ge, hs0]
          have ht2 : Real.cos ((Real.pi / 2) * Real.sin y) *
              Real.sin ((Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y)) ≤
              (Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y) := by
            have hle_pi : (Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y) ≤ Real.pi := by
              have hassoc : (Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y) =
                  ((Real.cosh x - 1) * Real.sin y) * (Real.pi / 2) := by ring
              nlinarith only [hassoc, hpi, h1_cs]
            exact (mul_le_mul (Real.cos_le_one _)
              (Real.sin_le (x := (Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y)) (by positivity))
              (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi)
              (by positivity)).trans_eq (one_mul _)
          have ht3 : (Real.cosh x - 1) * ((Real.pi / 2) * Real.sin y) ≤
              (Real.pi / 2) * (Real.cosh x - 1) * Real.sin ((Real.pi / 2) * Real.sin y) := by
            nlinarith only [hc1, hα_sin]
          linarith
        have hcosh_ge : 1 + (Real.pi / 2) * (Real.cosh x - 1) ≤
            Real.cosh ((Real.pi / 2) * Real.sinh x * Real.cos y) := by
          have h1 := one_add_sq_div_two_le_cosh ((Real.pi / 2) * Real.sinh x * Real.cos y)
          have hsh : 2 * (Real.cosh x - 1) ≤ Real.sinh x ^ 2 := by nlinarith only [hc1, hch_sh]
          have hcy : 3 / 4 ≤ Real.cos y ^ 2 := by nlinarith only [hs0, hs_half, hcs_y]
          have h1' : (2 * (Real.cosh x - 1)) * (3 / 4) ≤ Real.sinh x ^ 2 * Real.cos y ^ 2 :=
            mul_le_mul hsh hcy (by norm_num) (sq_nonneg _)
          have hsq : ((Real.pi / 2) * Real.sinh x * Real.cos y) ^ 2 =
              (Real.pi ^ 2 / 4) * (Real.sinh x ^ 2 * Real.cos y ^ 2) := by ring
          have hsq_ge : (3 / 16) * Real.pi ^ 2 * (Real.cosh x - 1) ≤
              ((Real.pi / 2) * Real.sinh x * Real.cos y) ^ 2 / 2 := by
            rw [hsq]; nlinarith only [h1', sq_nonneg Real.pi]
          have hpi_cmp : Real.pi / 2 ≤ (3 / 16) * Real.pi ^ 2 := by
            nlinarith only [hpi, Real.pi_gt_three]
          have hpi3 : (Real.pi / 2) * (Real.cosh x - 1) ≤
              (3 / 16) * Real.pi ^ 2 * (Real.cosh x - 1) :=
            mul_le_mul_of_nonneg_right hpi_cmp (by linarith)
          linarith
        nlinarith only [hsin_cα, hcosh_ge, Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith)]
      · push Not at hs_half
        rw [show (Real.pi / 2) * Real.cosh x * Real.sin y =
            Real.pi / 2 - (Real.pi / 2) * (1 - Real.cosh x * Real.sin y) by ring,
          show (Real.pi / 2) * Real.sin y = Real.pi / 2 - (Real.pi / 2) * (1 - Real.sin y) by ring,
          Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub]
        have hcos_diff : Real.cos ((Real.pi / 2) * (1 - Real.cosh x * Real.sin y)) -
            Real.cos ((Real.pi / 2) * (1 - Real.sin y)) ≤
            (Real.pi / 2) ^ 2 * (Real.cosh x - 1) * (1 - Real.sin y) := by
          have hsub := Real.cos_sub_cos ((Real.pi / 2) * (1 - Real.cosh x * Real.sin y))
            ((Real.pi / 2) * (1 - Real.sin y))
          have hneg_sin : Real.sin (((Real.pi / 2) * (1 - Real.cosh x * Real.sin y) -
              (Real.pi / 2) * (1 - Real.sin y)) / 2) =
              -Real.sin (((Real.pi / 2) * (1 - Real.sin y) -
                (Real.pi / 2) * (1 - Real.cosh x * Real.sin y)) / 2) := by
            rw [← Real.sin_neg]; congr 1; ring
          have hdiff0 : 0 ≤ ((Real.pi / 2) * (1 - Real.sin y) -
              (Real.pi / 2) * (1 - Real.cosh x * Real.sin y)) / 2 := by
            have : 0 ≤ (Real.cosh x - 1) * Real.sin y := mul_nonneg (by linarith) hs0
            nlinarith only [hpi, this]
          have hmul_sin : (Real.cosh x - 1) * Real.sin y ≤ Real.cosh x - 1 := by
            nlinarith only [hc1, hs1]
          have h1m_le : 1 - Real.cosh x * Real.sin y ≤ 1 - Real.sin y := by
            nlinarith only [hc1, hs0]
          have hsum0 : 0 ≤ ((Real.pi / 2) * (1 - Real.cosh x * Real.sin y) +
              (Real.pi / 2) * (1 - Real.sin y)) / 2 := by nlinarith only [hpi, hcs_ge, hs1]
          have hsinA : Real.sin (((Real.pi / 2) * (1 - Real.cosh x * Real.sin y) +
              (Real.pi / 2) * (1 - Real.sin y)) / 2) ≤ (Real.pi / 2) * (1 - Real.sin y) :=
            (Real.sin_le hsum0).trans (by nlinarith only [hpi, h1m_le])
          have hsinB : Real.sin (((Real.pi / 2) * (1 - Real.sin y) -
              (Real.pi / 2) * (1 - Real.cosh x * Real.sin y)) / 2) ≤
              (Real.pi / 2) * (Real.cosh x - 1) / 2 :=
            (Real.sin_le hdiff0).trans (by nlinarith only [hpi, hmul_sin])
          have hsinA0 : 0 ≤ Real.sin (((Real.pi / 2) * (1 - Real.cosh x * Real.sin y) +
              (Real.pi / 2) * (1 - Real.sin y)) / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi hsum0 (by nlinarith only [hpi, h1m_le, hs0])
          have hprod_le :
              Real.sin (((Real.pi / 2) * (1 - Real.cosh x * Real.sin y) +
                (Real.pi / 2) * (1 - Real.sin y)) / 2) *
              Real.sin (((Real.pi / 2) * (1 - Real.sin y) -
                (Real.pi / 2) * (1 - Real.cosh x * Real.sin y)) / 2) ≤
              ((Real.pi / 2) * (1 - Real.sin y)) * ((Real.pi / 2) * (Real.cosh x - 1) / 2) :=
            mul_le_mul hsinA hsinB (Real.sin_nonneg_of_nonneg_of_le_pi hdiff0
              (by nlinarith only [hpi, hc1, hs0, hcs_ge])) (by positivity)
          rw [hsub, hneg_sin]
          linarith
        have hcosu_ge : 2 / 3 ≤ Real.cos ((Real.pi / 2) * (1 - Real.sin y)) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := (Real.pi / 2) * (1 - Real.sin y))
          have hu_bd : (Real.pi / 2) * (1 - Real.sin y) ≤ 0.8 := by
            nlinarith only [hpi, hs_half, hs1, Real.pi_lt_d2]
          have hu_nn : 0 ≤ (Real.pi / 2) * (1 - Real.sin y) := by nlinarith only [hpi, hs1]
          nlinarith only [h1, hu_bd, hu_nn]
        have hsh : 2 * (Real.cosh x - 1) ≤ Real.sinh x ^ 2 := by nlinarith only [hc1, hch_sh]
        have hcy : (3 / 2) * (1 - Real.sin y) ≤ Real.cos y ^ 2 := by
          nlinarith only [hs_half, hs1, hcs_y, sq_nonneg (Real.sin y - 1 / 2)]
        have h1' : (2 * (Real.cosh x - 1)) * ((3 / 2) * (1 - Real.sin y)) ≤
            Real.sinh x ^ 2 * Real.cos y ^ 2 :=
          mul_le_mul hsh hcy (by nlinarith only [hs1]) (sq_nonneg _)
        have hsq : ((Real.pi / 2) * Real.sinh x * Real.cos y) ^ 2 =
            (Real.pi / 2) ^ 2 * (Real.sinh x ^ 2 * Real.cos y ^ 2) := by ring
        have hcosh_ge : 1 + (3 / 2) * ((Real.pi / 2) ^ 2 * (Real.cosh x - 1) * (1 - Real.sin y)) ≤
            Real.cosh ((Real.pi / 2) * Real.sinh x * Real.cos y) := by
          have h1 := one_add_sq_div_two_le_cosh ((Real.pi / 2) * Real.sinh x * Real.cos y)
          rw [hsq] at h1; nlinarith only [h1, h1', sq_nonneg (Real.pi / 2)]
        generalize hD_def : (Real.pi / 2) ^ 2 * (Real.cosh x - 1) * (1 - Real.sin y) = D
        have hD0 : 0 ≤ D := by rw [← hD_def]; positivity
        rw [hD_def] at hcos_diff hcosh_ge
        nlinarith only [hcos_diff, hcosu_ge, hcosh_ge, hD0]

private theorem abs_sin_pi_half_cosh_mul_sin_le {x y : ℝ} (hy : |y| < Real.pi / 2) :
    |Real.sin ((Real.pi / 2) * Real.cosh x * Real.sin y)| ≤
      Real.cosh ((Real.pi / 2) * Real.sinh x * Real.cos y) *
        |Real.sin ((Real.pi / 2) * Real.sin y)| := by
  have h := abs_sin_pi_half_cosh_mul_sin_le_nonneg (abs_nonneg x) (abs_nonneg y) hy
  rw [Real.cosh_abs, Real.cos_abs] at h
  have hsh : Real.cosh ((Real.pi / 2) * Real.sinh |x| * Real.cos y) =
      Real.cosh ((Real.pi / 2) * Real.sinh x * Real.cos y) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Real.sinh_neg,
        show (Real.pi / 2) * -Real.sinh x * Real.cos y =
          -((Real.pi / 2) * Real.sinh x * Real.cos y) by ring, Real.cosh_neg]
  rw [hsh] at h
  rcases le_total 0 y with hy0 | hy0
  · rwa [abs_of_nonneg hy0] at h
  · rw [abs_of_nonpos hy0, Real.sin_neg,
      show (Real.pi / 2) * Real.cosh x * -Real.sin y =
        -((Real.pi / 2) * Real.cosh x * Real.sin y) by ring,
      show (Real.pi / 2) * -Real.sin y = -((Real.pi / 2) * Real.sin y) by ring,
      Real.sin_neg, Real.sin_neg, abs_neg, abs_neg] at h
    exact h

/-! ### 2. Double-Exponential Strip Kernel Bounds (`\label{lem:Lemma422}`) -/

private lemma cos_pi_half_sin_pos_of_abs_lt {y : ℝ} (hy : |y| < Real.pi / 2) :
    0 < Real.cos ((Real.pi / 2) * Real.sin y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsy_lt := abs_sin_lt_one_of_abs_lt_pi_div_two hy
  have hφ_abs : |(Real.pi / 2) * Real.sin y| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
    nlinarith only [hpi, hsy_lt]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hφ_abs], by linarith [abs_lt.mp hφ_abs]⟩

/-- First strip-kernel bound for the Double-Exponential transformation
(`\label{lem:Lemma422}`, Okayama et al. 2013, Lemma 4.22). -/
theorem norm_inv_one_add_exp_pi_sinh_le {x y : ℝ} (hy : |y| < Real.pi / 2) :
    ‖(1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)))⁻¹‖ ≤
      1 / ((1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) *
        Real.cos ((Real.pi / 2) * Real.sin y)) := by
  have hcosφ : 0 < Real.cos ((Real.pi / 2) * Real.sin y) := cos_pi_half_sin_pos_of_abs_lt hy
  have hA : 0 < Real.exp (Real.pi * Real.sinh x * Real.cos y) := Real.exp_pos _
  have hdenom_pos : 0 < (1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) *
      Real.cos ((Real.pi / 2) * Real.sin y) := by positivity
  have hdecomp :
      (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (1 : ℂ) + (Real.exp (Real.pi * Real.sinh x * Real.cos y) : ℂ) *
        Complex.exp (((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I) := by
    rw [sinh_add_mul_I]
    have harg : (Real.pi : ℂ) * (((Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I) =
        ((Real.pi * Real.sinh x * Real.cos y : ℝ) : ℂ) +
          ((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.ofReal_exp]
  rw [hdecomp, norm_inv, one_div]
  refine inv_anti₀ hdenom_pos ?_
  have hsq : ((1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) *
      Real.cos ((Real.pi / 2) * Real.sin y)) ^ 2 ≤
      ‖(1 : ℂ) + (Real.exp (Real.pi * Real.sinh x * Real.cos y) : ℂ) *
        Complex.exp (((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sq_one_add_real_mul_exp_mul_I]
    have hcos_sin : Real.cos ((Real.pi / 2) * Real.sin y) ^ 2 =
        1 - Real.sin ((Real.pi / 2) * Real.sin y) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ((Real.pi / 2) * Real.sin y)]
    have hsin_le : Real.sin ((Real.pi * Real.cosh x * Real.sin y) / 2) ^ 2 ≤
        Real.cosh ((Real.pi * Real.sinh x * Real.cos y) / 2) ^ 2 *
          Real.sin ((Real.pi / 2) * Real.sin y) ^ 2 := by
      have habs := abs_sin_pi_half_cosh_mul_sin_le (x := x) (y := y) hy
      rw [show (Real.pi * Real.cosh x * Real.sin y) / 2 =
          (Real.pi / 2) * Real.cosh x * Real.sin y by ring,
        show (Real.pi * Real.sinh x * Real.cos y) / 2 =
          (Real.pi / 2) * Real.sinh x * Real.cos y by ring]
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h4A : 4 * Real.exp (Real.pi * Real.sinh x * Real.cos y) *
        Real.sin ((Real.pi * Real.cosh x * Real.sin y) / 2) ^ 2 ≤
        (1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) ^ 2 *
          Real.sin ((Real.pi / 2) * Real.sin y) ^ 2 := by
      calc 4 * Real.exp (Real.pi * Real.sinh x * Real.cos y) *
            Real.sin ((Real.pi * Real.cosh x * Real.sin y) / 2) ^ 2
          ≤ 4 * Real.exp (Real.pi * Real.sinh x * Real.cos y) *
              (Real.cosh ((Real.pi * Real.sinh x * Real.cos y) / 2) ^ 2 *
                Real.sin ((Real.pi / 2) * Real.sin y) ^ 2) := by nlinarith only [hA, hsin_le]
        _ = (4 * Real.exp (Real.pi * Real.sinh x * Real.cos y) *
              Real.cosh ((Real.pi * Real.sinh x * Real.cos y) / 2) ^ 2) *
              Real.sin ((Real.pi / 2) * Real.sin y) ^ 2 := by ring
        _ = (1 + Real.exp (Real.pi * Real.sinh x * Real.cos y)) ^ 2 *
              Real.sin ((Real.pi / 2) * Real.sin y) ^ 2 := by
            rw [four_mul_exp_mul_cosh_half_sq]
    nlinarith only [hcos_sin, h4A]
  nlinarith only [hsq, hdenom_pos, norm_nonneg ((1 : ℂ) +
    (Real.exp (Real.pi * Real.sinh x * Real.cos y) : ℂ) *
    Complex.exp (((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I))]

/-- Second strip-kernel bound for the Double-Exponential transformation
(`\label{lem:Lemma422}`, Okayama et al. 2013, Lemma 4.22). -/
theorem norm_inv_one_add_exp_neg_pi_sinh_le {x y : ℝ} (hy : |y| < Real.pi / 2) :
    ‖(1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))))⁻¹‖ ≤
      1 / ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) *
        Real.cos ((Real.pi / 2) * Real.sin y)) := by
  have h := norm_inv_one_add_exp_pi_sinh_le (x := -x) (y := -y) (by simpa [abs_neg] using hy)
  have harg : (Real.pi : ℂ) * Complex.sinh (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
      -((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [show ((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I =
      -((x : ℂ) + (y : ℂ) * Complex.I) by push_cast; ring, Complex.sinh_neg, mul_neg]
  have hreal : Real.pi * Real.sinh (-x) * Real.cos (-y) = -Real.pi * Real.sinh x * Real.cos y := by
    rw [Real.sinh_neg, Real.cos_neg]; ring
  have hcos : Real.cos ((Real.pi / 2) * Real.sin (-y)) = Real.cos ((Real.pi / 2) * Real.sin y) := by
    rw [Real.sin_neg, mul_neg, Real.cos_neg]
  rwa [harg, hreal, hcos] at h

private theorem cos_pi_half_sin_pos_and_le {d y : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hy : |y| ≤ d) :
    0 < Real.cos ((Real.pi / 2) * Real.sin d) ∧
      Real.cos ((Real.pi / 2) * Real.sin d) ≤ Real.cos ((Real.pi / 2) * Real.sin y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsd0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith)
  have hsd1 : Real.sin d < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
  have hcos_d_pos : 0 < Real.cos ((Real.pi / 2) * Real.sin d) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith only [hpi, hsd0], by nlinarith only [hpi, hsd1]⟩
  have hsy_le : |Real.sin y| ≤ Real.sin d := by
    have h1 : Real.sin |y| ≤ Real.sin d :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (x := |y|) (y := d)
        (by linarith [abs_nonneg y, Real.pi_pos]) hd.le hy
    rcases le_total 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at h1 hy
      rwa [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [hy, hd, hpi]))]
    · rw [abs_of_nonpos hy0, Real.sin_neg] at h1
      rwa [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hy0
        (by linarith [abs_of_nonpos hy0, hy, hd, hpi]))]
  refine ⟨hcos_d_pos, ?_⟩
  rw [← Real.cos_abs ((Real.pi / 2) * Real.sin y)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith only [hpi, hsd1]) ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  nlinarith only [hpi, hsy_le]

private theorem one_add_exp_pi_sinh_ne_zero {x y : ℝ} (hy : |y| < Real.pi / 2) :
    (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
  intro hzero
  have hexp_eq : Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)) = -1 :=
    eq_neg_of_add_eq_zero_right hzero
  rw [sinh_add_mul_I] at hexp_eq
  have harg : (Real.pi : ℂ) * (((Real.sinh x * Real.cos y : ℝ) : ℂ) +
      ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I) =
      ((Real.pi * Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add] at hexp_eq
  have hnorm : Real.exp (Real.pi * Real.sinh x * Real.cos y) = 1 := by
    have hn := congrArg norm hexp_eq
    rw [norm_mul, norm_neg, norm_one, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one] at hn
    exact hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [abs_lt.mp hy], by linarith [abs_lt.mp hy]⟩
  have ha0 : Real.pi * Real.sinh x * Real.cos y = 0 :=
    Real.exp_injective (by simpa [Real.exp_zero] using hnorm)
  have hsh0 : Real.sinh x = 0 := by
    rcases mul_eq_zero.mp ha0 with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left hpi.ne'
    · exact False.elim (hcosy.ne' h2)
  have hx0 : x = 0 := Real.sinh_eq_zero.mp hsh0
  rw [Complex.exp_mul_I] at hexp_eq
  have hre := congrArg Complex.re hexp_eq
  rw [hx0] at hre
  simp only [Real.sinh_zero, mul_zero, zero_mul, ← Complex.ofReal_exp, Real.exp_zero,
    Complex.ofReal_one, Real.cosh_zero, cos_ofReal_re, sin_ofReal_re, sin_ofReal_im, I_re, I_im,
    mul_re, add_re, neg_re, one_re, one_im, sub_self, add_zero, mul_one, zero_mul, sub_zero] at hre
  have hsy_lt := abs_sin_lt_one_of_abs_lt_pi_div_two hy
  have hb_abs : |(Real.pi * Real.sin y) / 2| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [hpi, hsy_lt]
  have hcosb : 0 < Real.cos ((Real.pi * Real.sin y) / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [abs_lt.mp hb_abs], by linarith [abs_lt.mp hb_abs]⟩
  have h2 := Real.cos_two_mul ((Real.pi * Real.sin y) / 2)
  rw [show 2 * ((Real.pi * Real.sin y) / 2) = Real.pi * Real.sin y by ring] at h2
  nlinarith only [hre, h2, sq_pos_of_pos hcosb]

private theorem deTransformC_ne_zero {d : ℝ} (hd : d < Real.pi / 2) {ζ : ℂ}
    (hζ : ζ ∈ stripDomain d) : deTransformC ζ ≠ 0 := by
  rw [mem_stripDomain_iff] at hζ
  have hw_ne : (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) ≠ 0 := by
    rw [← Complex.re_add_im ζ]; exact one_add_exp_pi_sinh_ne_zero (hζ.trans hd)
  intro h0
  have hexp := Complex.exp_log hw_ne
  change Complex.exp (deTransformC ζ) = _ at hexp
  rw [h0, Complex.exp_zero] at hexp
  exact Complex.exp_ne_zero _ (by linear_combination -hexp)

/-- Uniform bound on `|exp(-z)|` for `z ∈ deDomain d` (`\label{lem:rewrite-Lemma422}`). -/
theorem norm_exp_neg_le_of_mem_deDomain {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    {z : ℂ} (hz : z ∈ deDomain d) :
    ‖Complex.exp (-z)‖ ≤ 1 / Real.cos ((Real.pi / 2) * Real.sin d) := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  rw [mem_stripDomain_iff] at hζ
  have hζ_eq : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have hy : |ζ.im| < Real.pi / 2 := hζ.trans hd
  have hw_ne : (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) ≠ 0 := by
    rw [hζ_eq]; exact one_add_exp_pi_sinh_ne_zero hy
  rw [Complex.exp_neg, deTransformC_def, Complex.exp_log hw_ne, hζ_eq]
  obtain ⟨hcos_pos, hcos_le⟩ := cos_pi_half_sin_pos_and_le hd0 hd hζ.le
  have hexp_pos : 0 < Real.exp (Real.pi * Real.sinh ζ.re * Real.cos ζ.im) := Real.exp_pos _
  exact (norm_inv_one_add_exp_pi_sinh_le hy).trans (one_div_le_one_div_of_le hcos_pos
    (by nlinarith only [hcos_pos, hcos_le, hexp_pos]))

/-- Uniform bound on `|1 - exp(-z)|` for `z ∈ deDomain d` (`\label{lem:rewrite-Lemma422}`). -/
theorem norm_one_sub_exp_neg_le_of_mem_deDomain {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    {z : ℂ} (hz : z ∈ deDomain d) :
    ‖1 - Complex.exp (-z)‖ ≤ 1 / Real.cos ((Real.pi / 2) * Real.sin d) := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  rw [mem_stripDomain_iff] at hζ
  have hζ_eq : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
  have hy : |ζ.im| < Real.pi / 2 := hζ.trans hd
  have hw_ne : (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) ≠ 0 := by
    rw [hζ_eq]; exact one_add_exp_pi_sinh_ne_zero hy
  rw [Complex.exp_neg, deTransformC_def, Complex.exp_log hw_ne, one_sub_inv_one_add_exp _ hw_ne,
    hζ_eq]
  obtain ⟨hcos_pos, hcos_le⟩ := cos_pi_half_sin_pos_and_le hd0 hd hζ.le
  have hexp_pos : 0 < Real.exp (-Real.pi * Real.sinh ζ.re * Real.cos ζ.im) := Real.exp_pos _
  exact (norm_inv_one_add_exp_neg_pi_sinh_le hy).trans (one_div_le_one_div_of_le hcos_pos
    (by nlinarith only [hcos_pos, hcos_le, hexp_pos]))

/-! ### 3. Logarithmic Double-Exponential Bound (`\label{lem:log-bound}`) -/

private theorem tendsto_sinh_atBot : Tendsto Real.sinh atBot atBot := by
  rw [show Real.sinh = fun x ↦ (Real.exp x - Real.exp (-x)) / 2 from funext Real.sinh_eq]
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp x - Real.exp (-x)) atBot atBot := by
    simpa [sub_eq_add_neg] using Real.tendsto_exp_atBot.add_atBot
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
  exact h1.atBot_div_const (by norm_num : (0 : ℝ) < 2)

private theorem one_add_exp_pi_sinh_mem_slitPlane_of_nonpos {t y : ℝ}
    (ht : t ≤ 0) (hy : |y| < Real.pi / 2) :
    (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((t : ℂ) + (y : ℂ) * Complex.I)) ∈
      Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left; rw [sinh_add_mul_I]
  have harg : (Real.pi : ℂ) * (((Real.sinh t * Real.cos y : ℝ) : ℂ) +
      ((Real.cosh t * Real.sin y : ℝ) : ℂ) * Complex.I) =
      ((Real.pi * Real.sinh t * Real.cos y : ℝ) : ℂ) +
        ((Real.pi * Real.cosh t * Real.sin y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_mul_I]
  simp only [add_re, one_re, mul_re, exp_ofReal_re, cos_ofReal_re, exp_ofReal_im, mul_zero,
    sin_ofReal_re, I_re, sin_ofReal_im, I_im, mul_one, sub_self, add_zero]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [abs_lt.mp hy], by linarith [abs_lt.mp hy]⟩
  rcases lt_or_eq_of_le ht with ht_lt | rfl
  · have hneg : Real.pi * Real.sinh t * Real.cos y < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpi (Real.sinh_neg_iff.mpr ht_lt)) hcosy
    have hexp_lt : Real.exp (Real.pi * Real.sinh t * Real.cos y) < 1 :=
      Real.exp_lt_one_iff.mpr hneg
    nlinarith only [hexp_lt, Real.neg_one_le_cos (Real.pi * Real.cosh t * Real.sin y),
      Real.exp_pos (Real.pi * Real.sinh t * Real.cos y)]
  · simp only [Real.sinh_zero, mul_zero, zero_mul, Real.exp_zero, one_mul, Real.cosh_zero, mul_one]
    have hsy_lt := abs_sin_lt_one_of_abs_lt_pi_div_two hy
    have hθ_abs : |Real.pi * Real.sin y| < Real.pi := by
      rw [abs_mul, abs_of_pos hpi]; nlinarith only [hpi, hsy_lt]
    have h := Real.cos_pos_of_mem_Ioo (x := Real.pi * Real.sin y / 2)
      ⟨by linarith [abs_lt.mp hθ_abs], by linarith [abs_lt.mp hθ_abs]⟩
    have h2 := Real.cos_two_mul (Real.pi * Real.sin y / 2)
    rw [show 2 * (Real.pi * Real.sin y / 2) = Real.pi * Real.sin y by ring] at h2
    nlinarith only [h, h2, sq_pos_of_pos h]

private theorem abs_log_one_add_exp_pi_sinh_le_of_nonpos {x y : ℝ}
    (hx : x ≤ 0) (hy : |y| < Real.pi / 2) :
    ‖Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [abs_lt.mp hy], by linarith [abs_lt.mp hy]⟩
  have hcosφ : 0 < Real.cos ((Real.pi / 2) * Real.sin y) := cos_pi_half_sin_pos_of_abs_lt hy
  let Cy := 1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)
  have hCy : 0 < Cy := by dsimp [Cy]; positivity
  let f : ℝ → ℂ := fun t ↦
    (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((t : ℂ) + (y : ℂ) * Complex.I))
  let g : ℝ → ℂ := fun t ↦ Complex.log (f t)
  let g' : ℝ → ℂ := fun t ↦
    ((Real.pi : ℂ) * Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp ((Real.pi : ℂ) * Complex.sinh ((t : ℂ) + (y : ℂ) * Complex.I))) / f t
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp (Real.pi * Real.sinh t * Real.cos y))
  let h' : ℝ → ℝ := fun t ↦
    (Real.pi * Real.cosh t * Real.cos y * Real.exp (Real.pi * Real.sinh t * Real.cos y)) /
      (1 + Real.exp (Real.pi * Real.sinh t * Real.cos y))
  have hg_deriv : ∀ t ≤ 0, HasDerivAt g (g' t) t := by
    intro t ht
    have h4 : HasDerivAt f
        (Complex.exp ((Real.pi : ℂ) * Complex.sinh ((t : ℂ) + (y : ℂ) * Complex.I)) *
          ((Real.pi : ℂ) * (Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) * 1))) t :=
      (((Complex.hasDerivAt_exp _).comp t (((Complex.hasDerivAt_sinh _).comp t
        ((Complex.ofRealCLM.hasDerivAt).add_const _)).const_mul (Real.pi : ℂ)))).const_add 1
    have hg_eq : g = Complex.log ∘ f := rfl
    rw [hg_eq]
    convert (Complex.hasDerivAt_log
      (one_add_exp_pi_sinh_mem_slitPlane_of_nonpos ht hy)).comp t h4 using 1
    dsimp [g']; ring
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have h2 : HasDerivAt
        (fun s : ℝ ↦ 1 + Real.exp (Real.pi * Real.sinh s * Real.cos y))
        (Real.exp (Real.pi * Real.sinh t * Real.cos y) * (Real.pi * Real.cosh t * Real.cos y)) t :=
      ((Real.hasDerivAt_exp _).comp t
        (((Real.hasDerivAt_sinh t).const_mul Real.pi).mul_const (Real.cos y))).const_add 1
    convert h2.log (by linarith [Real.exp_pos (Real.pi * Real.sinh t * Real.cos y)]) using 1; ring
  have hnorm_le : ∀ t ≤ 0, ‖g' t‖ ≤ Cy * h' t := by
    intro t _
    have hf_ne : f t ≠ 0 := one_add_exp_pi_sinh_ne_zero hy
    have hg'_eq : g' t = (Real.pi : ℂ) * Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) *
        (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ((t : ℂ) + (y : ℂ) * Complex.I))))⁻¹ := by
      have hsub : Complex.exp ((Real.pi : ℂ) * Complex.sinh ((t : ℂ) + (y : ℂ) * Complex.I)) / f t =
          (1 + Complex.exp
            (-((Real.pi : ℂ) * Complex.sinh ((t : ℂ) + (y : ℂ) * Complex.I))))⁻¹ := by
        rw [← one_sub_inv_one_add_exp _ hf_ne]; dsimp [f] at hf_ne ⊢; field_simp [hf_ne]; ring
      dsimp [g']; rw [mul_div_assoc, hsub]
    rw [hg'_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have hh'_eq : Cy * h' t = Real.pi * Real.cosh t *
        (1 / ((1 + Real.exp (-Real.pi * Real.sinh t * Real.cos y)) *
          Real.cos ((Real.pi / 2) * Real.sin y))) := by
      dsimp [Cy, h']
      have hexp_pos : 0 < Real.exp (Real.pi * Real.sinh t * Real.cos y) := Real.exp_pos _
      rw [show Real.exp (-Real.pi * Real.sinh t * Real.cos y) =
          (Real.exp (Real.pi * Real.sinh t * Real.cos y))⁻¹ by rw [← Real.exp_neg]; congr 1; ring]
      field_simp [hcosφ.ne', hcosy.ne', hexp_pos.ne']; ring
    rw [hh'_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_cosh_add_mul_I_le t y) hpi.le)
      (norm_inv_one_add_exp_neg_pi_sinh_le (x := t) (y := y) hy) (norm_nonneg _) (by positivity)
  have hbound_R : ∀ R ≤ x, ‖g x - g R‖ ≤ Cy * h x := by
    intro R hRx
    have hg'_cont : ContinuousOn g' (Set.uIcc R x) := by
      have hc1 : Continuous (fun s : ℝ ↦ (Real.pi : ℂ) *
          Complex.cosh ((s : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp ((Real.pi : ℂ) * Complex.sinh ((s : ℂ) + (y : ℂ) * Complex.I))) := by fun_prop
      exact (hc1.div (by fun_prop) (fun _ ↦ one_add_exp_pi_sinh_ne_zero hy)).continuousOn
    have hh'_cont : ContinuousOn h' (Set.uIcc R x) :=
      (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
        by linarith [Real.exp_pos (Real.pi * Real.sinh t * Real.cos y)]).continuousOn
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hg_deriv t ((Set.uIcc_of_le hRx ▸ ht).2.trans hx)) hg'_cont.intervalIntegrable]
    calc ‖∫ t in R..x, g' t‖ ≤ ∫ t in R..x, Cy * h' t :=
          intervalIntegral.norm_integral_le_of_norm_le hRx
            (ae_of_all _ fun t ht ↦ hnorm_le t (ht.2.trans hx))
            (hh'_cont.const_mul Cy).intervalIntegrable
      _ = Cy * (h x - h R) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ hh_deriv t) hh'_cont.intervalIntegrable]
      _ ≤ Cy * h x := by
          have hhR : 0 ≤ h R := Real.log_nonneg
            (by linarith [Real.exp_pos (Real.pi * Real.sinh R * Real.cos y)])
          nlinarith only [hCy, hhR]
  have htend_f : Tendsto f atBot (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_f : ∀ t : ℝ, ‖f t - 1‖ = Real.exp (Real.pi * Real.sinh t * Real.cos y) := by
      intro t; dsimp [f]; rw [add_sub_cancel_left, sinh_add_mul_I]
      have harg : (Real.pi : ℂ) * (((Real.sinh t * Real.cos y : ℝ) : ℂ) +
          ((Real.cosh t * Real.sin y : ℝ) : ℂ) * Complex.I) =
          ((Real.pi * Real.sinh t * Real.cos y : ℝ) : ℂ) +
            ((Real.pi * Real.cosh t * Real.sin y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
    simp_rw [hnorm_f]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_sinh_atBot.const_mul_atBot hpi).atBot_mul_const hcosy)
  have htend_g : Tendsto g atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_log Complex.one_mem_slitPlane).continuousAt.tendsto.comp htend_f
  have hgx_le : ‖g x‖ ≤ Cy * h x :=
    le_of_tendsto (by simpa using (tendsto_const_nhds.sub htend_g).norm)
      ((eventually_le_atBot x).mono fun R hRx ↦ hbound_R R hRx)
  have hexp_le_one : Real.exp (Real.pi * Real.sinh x * Real.cos y) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hpi.le (Real.sinh_nonpos_iff.mpr hx)) hcosy.le)
  have hhx_le : h x ≤ Real.exp (Real.pi * Real.sinh x * Real.cos y) := by
    dsimp [h]; linarith [Real.log_le_sub_one_of_pos
      (by linarith [Real.exp_pos (Real.pi * Real.sinh x * Real.cos y)] :
        0 < 1 + Real.exp (Real.pi * Real.sinh x * Real.cos y))]
  have hexp_rewrite : Real.exp (Real.pi * Real.sinh x * Real.cos y) ≤
      Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) := by
    have hexp_pos : 0 < Real.exp (Real.pi * Real.sinh x * Real.cos y) := Real.exp_pos _
    have hexp_neg_pos : 0 < 1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y) := by
      linarith [Real.exp_pos (-Real.pi * Real.sinh x * Real.cos y)]
    have hprod : Real.exp (Real.pi * Real.sinh x * Real.cos y) *
        Real.exp (-Real.pi * Real.sinh x * Real.cos y) = 1 := by
      rw [← Real.exp_add, show Real.pi * Real.sinh x * Real.cos y +
        -Real.pi * Real.sinh x * Real.cos y = 0 by ring, Real.exp_zero]
    rw [le_div_iff₀ hexp_neg_pos]
    nlinarith only [hexp_le_one, hexp_pos, hprod,
      (by nlinarith only [Real.pi_gt_three, Real.one_le_cosh x] : 2 ≤ Real.pi * Real.cosh x)]
  exact hgx_le.trans (mul_le_mul_of_nonneg_left (hhx_le.trans hexp_rewrite) hCy.le)

private theorem abs_arg_one_add_real_mul_exp_mul_I_le {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    |Complex.arg ((1 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤ |θ| := by
  by_cases hθ_pi : Real.pi ≤ |θ|
  · exact (Complex.abs_arg_le_pi _).trans hθ_pi
  · push Not at hθ_pi
    let w : ℂ := (1 : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_re : w.re = 1 + r * Real.cos θ := by
      dsimp [w]; rw [Complex.exp_mul_I]
      simp [add_re, mul_re, cos_ofReal_re, sin_ofReal_re, sin_ofReal_im]
    have hw_im : w.im = r * Real.sin θ := by
      dsimp [w]; rw [Complex.exp_mul_I]
      simp [add_im, mul_im, cos_ofReal_re, cos_ofReal_im, sin_ofReal_re]
    have hw_ne : w ≠ 0 := by
      intro h0
      have hre0 : 1 + r * Real.cos θ = 0 := by rw [← hw_re, h0]; simp
      have him0 : r * Real.sin θ = 0 := by rw [← hw_im, h0]; simp
      have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp him0).resolve_left hr.ne'
      have hθ0 : θ = 0 := by
        rcases lt_trichotomy θ 0 with hn | rfl | hp
        · exact False.elim ((Real.sin_neg_of_neg_of_neg_pi_lt hn
            (by linarith [abs_lt.mp hθ_pi])).ne hsin0)
        · rfl
        · exact False.elim ((Real.sin_pos_of_pos_of_lt_pi hp
            (by linarith [abs_lt.mp hθ_pi])).ne' hsin0)
      rw [hθ0, Real.cos_zero, mul_one] at hre0; linarith
    rcases lt_trichotomy θ 0 with hθ_neg | rfl | hθ_pos
    · have hsin_neg : Real.sin θ < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hθ_neg (by linarith [abs_lt.mp hθ_pi])
      have hw_im_neg : w.im < 0 := by rw [hw_im]; nlinarith only [hr, hsin_neg]
      have harg_neg : Complex.arg w < 0 := Complex.arg_neg_iff.mpr hw_im_neg
      have harg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
      rw [abs_of_neg harg_neg, abs_of_neg hθ_neg]
      have hsin_diff : 0 < Real.sin (Complex.arg w - θ) := by
        rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hw_ne, hw_re, hw_im]
        have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        rw [show (r * Real.sin θ / ‖w‖) * Real.cos θ - ((1 + r * Real.cos θ) / ‖w‖) * Real.sin θ =
            (-Real.sin θ) / ‖w‖ by field_simp [hnorm_pos.ne']; ring]
        exact div_pos (by linarith) hnorm_pos
      by_contra hle; push Not at hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : Complex.arg w - θ ≤ 0)
        (by linarith [abs_lt.mp hθ_pi] : -Real.pi ≤ Complex.arg w - θ)]
    · have hw_eq : w = ((1 + r : ℝ) : ℂ) := by dsimp [w]; push_cast; simp
      change |Complex.arg w| ≤ |(0 : ℝ)|
      rw [hw_eq, Complex.arg_ofReal_of_nonneg (by linarith)]
    · have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [abs_lt.mp hθ_pi])
      have hw_im_pos : 0 < w.im := by rw [hw_im]; nlinarith only [hr, hsin_pos]
      have harg_pos : 0 < Complex.arg w := lt_of_le_of_ne
        (Complex.arg_nonneg_iff.mpr hw_im_pos.le)
        (fun h0 ↦ hw_im_pos.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
      have harg_lt : Complex.arg w < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw_im_pos.ne')
      rw [abs_of_pos harg_pos, abs_of_pos hθ_pos]
      have hsin_diff : 0 < Real.sin (θ - Complex.arg w) := by
        rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hw_ne, hw_re, hw_im]
        have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        rw [show Real.sin θ * ((1 + r * Real.cos θ) / ‖w‖) - Real.cos θ * (r * Real.sin θ / ‖w‖) =
            Real.sin θ / ‖w‖ by field_simp [hnorm_pos.ne']; ring]
        exact div_pos hsin_pos hnorm_pos
      by_contra hle; push Not at hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : θ - Complex.arg w ≤ 0)
        (by linarith : -Real.pi ≤ θ - Complex.arg w)]

private theorem log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith

private theorem cos_pi_half_sin_le_one_sub_nine_tenths_sq (y : ℝ) :
    Real.cos ((Real.pi / 2) * Real.sin y) ≤ 1 - (9 / 10) * Real.sin y ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let t := ((Real.pi / 2) * Real.sin y) / 2
  have hhalf := Real.cos_two_mul t
  rw [show 2 * t = (Real.pi / 2) * Real.sin y by dsimp [t]; ring] at hhalf
  have hsin_sq : Real.sin t ^ 2 = (1 - Real.cos ((Real.pi / 2) * Real.sin y)) / 2 := by
    linarith [Real.sin_sq_add_cos_sq t]
  have habs_le : |t| ≤ 4 / 5 := by
    dsimp [t]; rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [hpi, Real.abs_sin_le_one y, Real.pi_lt_d2]
  have habs_le1 : |t| ≤ 1 := by linarith
  have hsb := (abs_sub_le_iff.mp (Real.sin_bound (x := |t|) (by rw [abs_abs]; exact habs_le1))).2
  rw [abs_abs] at hsb
  have hsin_abs : |Real.sin t| = Real.sin |t| := by
    have ht_bds := abs_le.mp habs_le
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [ht_bds.2, Real.pi_gt_three]))]
    · rw [abs_of_nonpos h, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h
          (by linarith [ht_bds.1, Real.pi_gt_three]))]
  have hlow : (88 / 100) * |t| ≤ |Real.sin t| := by
    rw [hsin_abs]
    have ht0 : 0 ≤ |t| := abs_nonneg _
    have ht2 : |t| ^ 2 ≤ 16 / 25 := by nlinarith only [ht0, habs_le]
    have ht4 : |t| ^ 4 ≤ 256 / 625 := by nlinarith only [ht2]
    nlinarith only [hsb, ht0, ht2, ht4]
  have hsq' := pow_le_pow_left₀ (by positivity) hlow 2
  rw [sq_abs, hsin_sq] at hsq'
  have hrew : ((88 / 100) * |t|) ^ 2 = (88 / 100) ^ 2 * (Real.pi ^ 2 / 16) * Real.sin y ^ 2 := by
    dsimp [t]; rw [mul_pow, sq_abs]; ring
  rw [hrew] at hsq'
  have hc : (9 / 20 : ℝ) ≤ (88 / 100) ^ 2 * (Real.pi ^ 2 / 16) := by
    nlinarith only [hpi, (by linarith [Real.pi_gt_d2] : (3.14 : ℝ) < Real.pi)]
  nlinarith only [hsq', hc, sq_nonneg (Real.sin y)]

private theorem pos_case_step {a E L b1 b2 b3 : ℝ} (ha : 0 < a)
    (hL0 : 0 ≤ L) (h1 : a ^ 2 * (2 * E + E ^ 2) ≤ b1) (h2 : (1 + E) ^ 2 ≤ b2)
    (h3 : 2 * a * L + L ^ 2 ≤ b3) (hb : b1 + (4 / 25) * Real.pi ^ 2 * b2 + b3 * b2 ≤ Real.pi ^ 2) :
    a ^ 2 * (2 * E + E ^ 2) + (4 / 25) * Real.pi ^ 2 * (1 + E) ^ 2 +
      (2 * a * L + L ^ 2) * (1 + E) ^ 2 ≤ Real.pi ^ 2 := by
  have hb3_nn : 0 ≤ b3 := by nlinarith only [h3, ha, hL0, sq_nonneg a, sq_nonneg L]
  have hmul : (2 * a * L + L ^ 2) * (1 + E) ^ 2 ≤ b3 * b2 :=
    mul_le_mul h3 h2 (sq_nonneg _) hb3_nn
  nlinarith only [h1, h2, hmul, hb, sq_nonneg Real.pi]

private theorem pos_case_poly_bound {a E L : ℝ} (ha : 0 < a) (hE0 : 0 < E) (hE1 : E < 1)
    (hL0 : 0 ≤ L) (hLE : L ≤ E) (hLL : L ≤ 1 / 5 + E / 2)
    (hEt : E * (1 + a + a ^ 2 / 2 + a ^ 3 / 6) ≤ 1) :
    a ^ 2 * (2 * E + E ^ 2) + (4 / 25) * Real.pi ^ 2 * (1 + E) ^ 2 +
      (2 * a * L + L ^ 2) * (1 + E) ^ 2 ≤ Real.pi ^ 2 := by
  have hpi_sq : (9.85 : ℝ) ≤ Real.pi ^ 2 := by
    have hpi3 : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    nlinarith only [hpi3]
  by_cases ha1 : a ≤ 1 / 10
  · have ha_sq : a ^ 2 ≤ 1 / 100 := by nlinarith only [ha, ha1]
    have hEp : 2 * E + E ^ 2 ≤ 3 := by nlinarith only [hE0, hE1]
    exact pos_case_step (b1 := 3 / 100) (b2 := 4) (b3 := 63 / 100) ha hL0
      (by nlinarith only [ha_sq, hEp, sq_nonneg a, hE0]) (by nlinarith only [hE0, hE1])
      (by nlinarith only [ha, ha1, hL0, hLL, hE1]) (by nlinarith only [hpi_sq])
  · push Not at ha1
    by_cases ha2 : a ≤ 1 / 4
    · have ha_sq : a ^ 2 ≤ 1 / 16 := by nlinarith only [ha, ha2]
      have hE : E ≤ 10 / 11 := by
        have ht : 11 / 10 ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by nlinarith only [ha1, sq_nonneg a]
        nlinarith only [hEt, ht, hE0]
      have hEp : 2 * E + E ^ 2 ≤ 320 / 121 := by nlinarith only [hE0, hE]
      exact pos_case_step (b1 := 17 / 100) (b2 := 441 / 121) (b3 := 76 / 100) ha hL0
        (by nlinarith only [ha_sq, hEp, sq_nonneg a, hE0]) (by nlinarith only [hE0, hE])
        (by nlinarith only [ha1, ha2, hL0, hLL, hE]) (by nlinarith only [hpi_sq])
    · push Not at ha2
      by_cases ha3 : a ≤ 1 / 2
      · have ha_sq : a ^ 2 ≤ 1 / 4 := by nlinarith only [ha, ha3]
        have hE : E ≤ 4 / 5 := by
          have ht : 5 / 4 ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by nlinarith only [ha2, sq_nonneg a]
          nlinarith only [hEt, ht, hE0]
        have hEp : 2 * E + E ^ 2 ≤ 56 / 25 := by nlinarith only [hE0, hE]
        exact pos_case_step (b1 := 14 / 25) (b2 := 81 / 25) (b3 := 24 / 25) ha hL0
          (by nlinarith only [ha_sq, hEp, sq_nonneg a, hE0]) (by nlinarith only [hE0, hE])
          (by nlinarith only [ha2, ha3, hL0, hLL, hE]) (by nlinarith only [hpi_sq])
      · push Not at ha3
        by_cases ha4 : a ≤ 3 / 4
        · have ha_sq : a ^ 2 ≤ 9 / 16 := by nlinarith only [ha, ha4]
          have hE : E ≤ 8 / 13 := by
            have ht : 13 / 8 ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by nlinarith only [ha3, sq_nonneg a]
            nlinarith only [hEt, ht, hE0]
          have hEp : 2 * E + E ^ 2 ≤ 272 / 169 := by nlinarith only [hE0, hE]
          exact pos_case_step (b1 := 91 / 100) (b2 := 441 / 169) (b3 := 21 / 20) ha hL0
            (by nlinarith only [ha_sq, hEp, sq_nonneg a, hE0]) (by nlinarith only [hE0, hE])
            (by nlinarith only [ha3, ha4, hL0, hLL, hE]) (by nlinarith only [hpi_sq])
        · push Not at ha4
          by_cases ha5 : a ≤ 1
          · have ha_sq : a ^ 2 ≤ 1 := by nlinarith only [ha, ha5]
            have hE : E ≤ 1 / 2 := by
              have ht : 2 ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by nlinarith only [ha4, sq_nonneg a]
              nlinarith only [hEt, ht, hE0]
            have hEp : 2 * E + E ^ 2 ≤ 5 / 4 := by nlinarith only [hE0, hE]
            exact pos_case_step (b1 := 5 / 4) (b2 := 9 / 4) (b3 := 23 / 20) ha hL0
              (by nlinarith only [ha_sq, hEp, sq_nonneg a, hE0]) (by nlinarith only [hE0, hE])
              (by nlinarith only [ha4, ha5, hL0, hLL, hE]) (by nlinarith only [hpi_sq])
          · push Not at ha5
            have hE : E ≤ 2 / 5 := by
              have ht1 : 5 / 2 ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by
                nlinarith only [ha5, sq_nonneg a]
              nlinarith only [hEt, ht1, hE0]
            have haE : a * E ≤ 1 / 2 := by nlinarith only [hEt, ha, hE0, sq_nonneg (a - 1)]
            have ht2 : a ^ 2 ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by
              nlinarith only [ha, sq_nonneg (a - 3 / 2), sq_nonneg a]
            have ha2E : a ^ 2 * E ≤ 1 := by nlinarith only [hEt, ht2, hE0]
            have haL : a * L ≤ 1 / 2 := by nlinarith only [ha, hLE, haE]
            have hL2 : L ^ 2 ≤ 4 / 25 := by nlinarith only [hL0, hLE, hE]
            exact pos_case_step (b1 := 12 / 5) (b2 := 49 / 25) (b3 := 29 / 25) ha hL0
              (by nlinarith only [ha2E, hE0, hE]) (by nlinarith only [hE0, hE])
              (by nlinarith only [haL, hL2]) (by nlinarith only [hpi_sq])

private theorem abs_log_one_add_exp_pi_sinh_le_of_pos {x y : ℝ}
    (hx : 0 < x) (hy : |y| < Real.pi / 2) :
    ‖Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcosy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [abs_lt.mp hy], by linarith [abs_lt.mp hy]⟩
  have hcosφ : 0 < Real.cos ((Real.pi / 2) * Real.sin y) := cos_pi_half_sin_pos_of_abs_lt hy
  have hs0 : 0 < Real.pi * Real.sinh x := mul_pos hpi (Real.sinh_pos_iff.mpr hx)
  have hc_pi : Real.pi < Real.pi * Real.cosh x := by
    nlinarith only [hpi, Real.one_lt_cosh.mpr hx.ne']
  have hc_sq : (Real.pi * Real.cosh x) ^ 2 = (Real.pi * Real.sinh x) ^ 2 + Real.pi ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq x; nlinarith only [h, sq_nonneg Real.pi]
  have ha0 : 0 < Real.pi * Real.sinh x * Real.cos y := mul_pos hs0 hcosy
  have hE0 : 0 < Real.exp (-Real.pi * Real.sinh x * Real.cos y) := Real.exp_pos _
  have hE1 : Real.exp (-Real.pi * Real.sinh x * Real.cos y) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hu0 : 0 ≤ Real.sin y ^ 2 := sq_nonneg _
  have hu_cs : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  have hu1 : Real.sin y ^ 2 < 1 := by nlinarith only [hu_cs, sq_pos_of_pos hcosy]
  have hcosφ_le1 : Real.cos ((Real.pi / 2) * Real.sin y) ≤ 1 := Real.cos_le_one _
  let w : ℂ :=
    (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I))
  have hw_decomp : w = (1 : ℂ) + (Real.exp (Real.pi * Real.sinh x * Real.cos y) : ℂ) *
      Complex.exp (((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I) := by
    dsimp [w]; rw [sinh_add_mul_I]
    have harg : (Real.pi : ℂ) * (((Real.sinh x * Real.cos y : ℝ) : ℂ) +
        ((Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I) =
        ((Real.pi * Real.sinh x * Real.cos y : ℝ) : ℂ) +
          ((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.ofReal_exp]
  have hw_ne : w ≠ 0 := one_add_exp_pi_sinh_ne_zero hy
  have hR0_pos : 0 < (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
      (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
    positivity
  suffices hsq : (Complex.log w).re ^ 2 + (Complex.log w).im ^ 2 ≤
      ((1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)))) ^ 2 by
    have hnorm_sq : ‖Complex.log w‖ ^ 2 ≤
        ((1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
          (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)))) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith only [hsq]
    have hlog_nn : 0 ≤ ‖Complex.log w‖ := norm_nonneg _
    nlinarith only [hnorm_sq, hR0_pos, hlog_nn]
  have him_sq : (Complex.log w).im ^ 2 ≤ (Real.pi * Real.cosh x) ^ 2 * Real.sin y ^ 2 := by
    rw [Complex.log_im, hw_decomp]
    have habs := abs_arg_one_add_real_mul_exp_mul_I_le
      (Real.exp_pos (Real.pi * Real.sinh x * Real.cos y)) (Real.pi * Real.cosh x * Real.sin y)
    have hsq' := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, sq_abs, mul_pow] at hsq'
  have hE_taylor3 : Real.exp (-Real.pi * Real.sinh x * Real.cos y) *
      (1 + Real.pi * Real.sinh x * Real.cos y + (Real.pi * Real.sinh x * Real.cos y) ^ 2 / 2 +
        (Real.pi * Real.sinh x * Real.cos y) ^ 3 / 6) ≤ 1 := by
    have hsum := Real.sum_le_exp_of_nonneg ha0.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    have hexp : Real.exp (-Real.pi * Real.sinh x * Real.cos y) *
        Real.exp (Real.pi * Real.sinh x * Real.cos y) = 1 := by
      rw [← Real.exp_add, show -Real.pi * Real.sinh x * Real.cos y +
        Real.pi * Real.sinh x * Real.cos y = 0 by ring, Real.exp_zero]
    nlinarith only [hsum, hexp, hE0]
  have hR0_sq : ((1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
      (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)))) ^ 2 =
      (Real.pi * Real.cosh x) ^ 2 /
        ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ 2 *
          Real.cos ((Real.pi / 2) * Real.sin y) ^ 2 * (1 - Real.sin y ^ 2)) := by
    rw [← hu_cs]
    have h1 : 0 < 1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y) := by positivity
    field_simp [hcosφ.ne', hcosy.ne', h1.ne']
  have hnorm_le : ‖w‖ ≤ Real.exp (Real.pi * Real.sinh x * Real.cos y) *
      (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) := by
    rw [hw_decomp]
    calc ‖(1 : ℂ) + (Real.exp (Real.pi * Real.sinh x * Real.cos y) : ℂ) *
          Complex.exp (((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I)‖
        ≤ 1 + Real.exp (Real.pi * Real.sinh x * Real.cos y) := by
          have htri := norm_add_le (1 : ℂ) ((Real.exp (Real.pi * Real.sinh x * Real.cos y) : ℂ) *
            Complex.exp (((Real.pi * Real.cosh x * Real.sin y : ℝ) : ℂ) * Complex.I))
          simp only [norm_one, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
          exact htri
      _ = Real.exp (Real.pi * Real.sinh x * Real.cos y) *
            (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) := by
          have hexp : Real.exp (Real.pi * Real.sinh x * Real.cos y) *
              Real.exp (-Real.pi * Real.sinh x * Real.cos y) = 1 := by
            rw [← Real.exp_add, show Real.pi * Real.sinh x * Real.cos y +
              -Real.pi * Real.sinh x * Real.cos y = 0 by ring, Real.exp_zero]
          nlinarith only [hexp]
  have hnorm_gt_cos : Real.cos ((Real.pi / 2) * Real.sin y) ≤ ‖w‖ := by
    have h1 := norm_inv_one_add_exp_pi_sinh_le (x := x) (y := y) hy
    rw [norm_inv, one_div] at h1
    have hge := (inv_le_inv₀ (norm_pos_iff.mpr hw_ne) (by positivity)).mp h1
    nlinarith only [hge, hcosφ, Real.exp_pos (Real.pi * Real.sinh x * Real.cos y)]
  by_cases hu_ge : 3 / 4 ≤ Real.sin y ^ 2
  · have hre_sq : (Complex.log w).re ^ 2 ≤ (Real.pi * Real.cosh x) ^ 2 /
        ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ 2 *
          Real.cos ((Real.pi / 2) * Real.sin y) ^ 2) := by
      rw [Complex.log_re]
      rcases le_or_gt (Real.log ‖w‖) 0 with hlog_le | hlog_gt
      · have habs_le : -Real.log ‖w‖ ≤ 1 / Real.cos ((Real.pi / 2) * Real.sin y) - 1 := by
          rw [← Real.log_inv, ← one_div]
          exact (Real.log_le_log (one_div_pos.mpr (norm_pos_iff.mpr hw_ne))
            (one_div_le_one_div_of_le hcosφ hnorm_gt_cos)).trans
            (Real.log_le_sub_one_of_pos (one_div_pos.mpr hcosφ))
        have h1_le : 1 / Real.cos ((Real.pi / 2) * Real.sin y) - 1 ≤
            (Real.pi * Real.cosh x) / ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) *
              Real.cos ((Real.pi / 2) * Real.sin y)) := by
          rw [div_sub_one hcosφ.ne', div_mul_eq_div_div, div_le_div_iff_of_pos_right hcosφ,
            le_div_iff₀ (by positivity)]
          have h1m0 : 0 ≤ 1 - Real.cos ((Real.pi / 2) * Real.sin y) := by linarith [hcosφ_le1]
          have h1m : 1 - Real.cos ((Real.pi / 2) * Real.sin y) ≤ 1 := by linarith
          have h1E0 : 0 ≤ 1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y) := by positivity
          have h1E : 1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y) ≤ 2 := by linarith
          nlinarith only [hc_pi, h1m0, h1m, h1E0, h1E, Real.pi_gt_three]
        have hsq' := pow_le_pow_left₀ (by linarith) (habs_le.trans h1_le) 2
        rw [div_pow] at hsq'
        rw [mul_pow (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))
          (Real.cos ((Real.pi / 2) * Real.sin y)) 2] at hsq'
        simpa [neg_sq] using hsq'
      · have hlog_le : Real.log ‖w‖ ≤ Real.pi * Real.sinh x * Real.cos y +
            Real.exp (-Real.pi * Real.sinh x * Real.cos y) := by
          have h1 := Real.log_le_log (norm_pos_iff.mpr hw_ne) hnorm_le
          rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
          linarith [Real.log_le_sub_one_of_pos
            (by positivity : 0 < 1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))]
        have ha_E_le : (Real.pi * Real.sinh x * Real.cos y +
            Real.exp (-Real.pi * Real.sinh x * Real.cos y)) *
            (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ≤ Real.pi * Real.cosh x := by
          have ha_le_s : Real.pi * Real.sinh x * Real.cos y ≤ Real.pi * Real.sinh x := by
            nlinarith only [hs0, Real.cos_le_one y]
          generalize hE_def : Real.exp (-Real.pi * Real.sinh x * Real.cos y) = E
          generalize ha_def : Real.pi * Real.sinh x * Real.cos y = a
          rw [hE_def] at hE0 hE1 hE_taylor3
          rw [ha_def] at ha0 hE_taylor3 ha_le_s
          have hsq' : ((a + E) * (1 + E)) ^ 2 ≤ (Real.pi * Real.cosh x) ^ 2 := by
            rw [hc_sq]
            have hE2 : E ^ 2 ≤ 1 := by nlinarith only [hE0, hE1]
            have hE3 : E ^ 3 ≤ 1 := by nlinarith only [hE0, hE1, hE2]
            have hE4 : E ^ 4 ≤ 1 := by nlinarith only [hE2]
            have hE_a : E * a ≤ 1 / 2 := by nlinarith only [hE_taylor3, ha0, hE0, sq_nonneg (a - 1)]
            have hE2_a : E ^ 2 * a ≤ 1 / 2 := by nlinarith only [hE_a, hE0, hE1, ha0]
            have hE3_a : E ^ 3 * a ≤ 1 / 2 := by nlinarith only [hE_a, hE0, hE2, ha0]
            have hE_a2 : E * a ^ 2 ≤ 1 := by
              nlinarith only [hE_taylor3, ha0, hE0, sq_nonneg (a - 3 / 2)]
            have hE_a2' : E ^ 2 * a ^ 2 ≤ 1 := by nlinarith only [hE_a2, hE0, hE1, sq_nonneg a]
            have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
            have ha_sq : a ^ 2 ≤ (Real.pi * Real.sinh x) ^ 2 := by nlinarith only [ha0, ha_le_s]
            nlinarith only [hE0, hE1, hE2, hE3, hE4, ha0, hE_a, hE2_a, hE3_a,
              hE_a2, hE_a2', hpi2, ha_sq]
          have hprod0 : 0 ≤ (a + E) * (1 + E) := by positivity
          have hpc0 : 0 ≤ Real.pi * Real.cosh x := by positivity
          nlinarith only [hsq', hprod0, hpc0]
        have hlog_le' : Real.log ‖w‖ ≤ (Real.pi * Real.cosh x) /
            ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) *
              Real.cos ((Real.pi / 2) * Real.sin y)) := by
          have h1 := (le_div_iff₀ (by positivity)).mpr ha_E_le
          have hden_pos : 0 < (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) *
              Real.cos ((Real.pi / 2) * Real.sin y) := by positivity
          have h2 : (Real.pi * Real.cosh x) / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ≤
              (Real.pi * Real.cosh x) / ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) *
                Real.cos ((Real.pi / 2) * Real.sin y)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos
              (by nlinarith only [hE0, hcosφ_le1])
          linarith
        have hsq' := pow_le_pow_left₀ hlog_gt.le hlog_le' 2
        rw [div_pow] at hsq'
        rw [mul_pow (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))
          (Real.cos ((Real.pi / 2) * Real.sin y)) 2] at hsq'
        exact hsq'
    have him_sq' : (Complex.log w).im ^ 2 ≤
        ((Real.pi * Real.cosh x) ^ 2 / ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ 2 *
          Real.cos ((Real.pi / 2) * Real.sin y) ^ 2)) * (4 * Real.sin y ^ 2) := by
      have hE_sq : (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ 2 ≤ 4 := by
        nlinarith only [hE0, hE1, sq_nonneg (Real.exp (-Real.pi * Real.sinh x * Real.cos y))]
      have hc_sq' : Real.cos ((Real.pi / 2) * Real.sin y) ^ 2 ≤ 1 := by
        nlinarith only [hcosφ, hcosφ_le1, sq_nonneg (Real.cos ((Real.pi / 2) * Real.sin y))]
      have hden : (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ 2 *
          Real.cos ((Real.pi / 2) * Real.sin y) ^ 2 ≤ 4 :=
        (mul_le_mul hE_sq hc_sq' (sq_nonneg _) (by norm_num)).trans_eq (mul_one 4)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith only [him_sq, hden, hu0, sq_nonneg (Real.pi * Real.cosh x)]
    have hu_fac : 1 + 4 * Real.sin y ^ 2 ≤ 1 / (1 - Real.sin y ^ 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith only [hu_ge, hu1]
    rw [hR0_sq, ← div_div, ← mul_one_div]
    have hbase0 : 0 ≤ (Real.pi * Real.cosh x) ^ 2 /
        ((1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ^ 2 *
          Real.cos ((Real.pi / 2) * Real.sin y) ^ 2) := by positivity
    nlinarith only [hre_sq, him_sq', hu_fac, hbase0]
  · push Not at hu_ge
    have hcosφ_upper := cos_pi_half_sin_le_one_sub_nine_tenths_sq y
    have hcosφ_sq_upper : Real.cos ((Real.pi / 2) * Real.sin y) ^ 2 ≤
        1 - (9 / 10) * Real.sin y ^ 2 := by nlinarith only [hcosφ, hcosφ_upper, hu0, hu_ge]
    have hu_poly : Real.sin y ^ 2 * (1 - Real.sin y ^ 2) *
        (1 - (9 / 10) * Real.sin y ^ 2) ≤ 4 / 25 := by
      generalize hu_def : Real.sin y ^ 2 = u
      rw [hu_def] at hu_ge
      let v := u - 1 / 3
      have hv_lt : v < 5 / 12 := by dsimp [v]; linarith
      have hid : 4 / 25 - u * (1 - u) * (1 - (9 / 10) * u) =
          (1 / 2) * (v - 1 / 30) ^ 2 + 7 / 1800 + v ^ 2 * (1 / 2 - (9 / 10) * v) := by
        dsimp [v]; ring
      nlinarith only [hid, hv_lt, sq_nonneg (v - 1 / 30), sq_nonneg v]
    rw [Complex.log_re]
    rcases le_or_gt (Real.log ‖w‖) 0 with hlog_le | hlog_gt
    · have habs_le : -Real.log ‖w‖ ≤
          (1 - Real.cos ((Real.pi / 2) * Real.sin y)) / Real.cos ((Real.pi / 2) * Real.sin y) := by
        rw [← Real.log_inv, ← one_div]
        have h2 := (Real.log_le_log (one_div_pos.mpr (norm_pos_iff.mpr hw_ne))
          (one_div_le_one_div_of_le hcosφ hnorm_gt_cos)).trans
          (Real.log_le_sub_one_of_pos (one_div_pos.mpr hcosφ))
        rwa [div_sub_one hcosφ.ne'] at h2
      have h1mcos : 1 - Real.cos ((Real.pi / 2) * Real.sin y) ≤ (5 / 4) * Real.sin y ^ 2 := by
        have hhalf := Real.cos_two_mul (((Real.pi / 2) * Real.sin y) / 2)
        rw [show 2 * (((Real.pi / 2) * Real.sin y) / 2) =
          (Real.pi / 2) * Real.sin y by ring] at hhalf
        have hsin_sq := Real.sin_sq_add_cos_sq (((Real.pi / 2) * Real.sin y) / 2)
        have hsq' : Real.sin (((Real.pi / 2) * Real.sin y) / 2) ^ 2 ≤
            (((Real.pi / 2) * Real.sin y) / 2) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (Real.abs_sin_le_abs (x := ((Real.pi / 2) * Real.sin y) / 2)) 2
        have hpi_lt := Real.pi_lt_d2
        have hpi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith only [hpi, hpi_lt]
        nlinarith only [hhalf, hsin_sq, hsq', hpi_sq, sq_nonneg (Real.sin y)]
      have hre_sq : Real.log ‖w‖ ^ 2 * Real.cos ((Real.pi / 2) * Real.sin y) ^ 2 ≤
          (25 / 16) * (Real.sin y ^ 2) ^ 2 := by
        have hdiv : -Real.log ‖w‖ ≤
            ((5 / 4) * Real.sin y ^ 2) / Real.cos ((Real.pi / 2) * Real.sin y) :=
          habs_le.trans (div_le_div_of_nonneg_right h1mcos hcosφ.le)
        have hsq' := pow_le_pow_left₀ (mul_nonneg (by linarith) hcosφ.le)
          ((le_div_iff₀ hcosφ).mp hdiv) 2
        rw [mul_pow, neg_sq, mul_pow] at hsq'
        norm_num at hsq'
        exact hsq'
      rw [hR0_sq, le_div_iff₀ (by positivity)]
      generalize hu_def : Real.sin y ^ 2 = u
      generalize hE_def : Real.exp (-Real.pi * Real.sinh x * Real.cos y) = E
      generalize hc_def : Real.pi * Real.cosh x = c
      generalize hcf_def : Real.cos ((Real.pi / 2) * Real.sin y) = cf
      rw [hu_def] at hu0 hu_ge hu_poly hre_sq hcosφ_sq_upper him_sq
      rw [hE_def] at hE0 hE1
      rw [hc_def] at hc_pi him_sq
      rw [hcf_def] at hcosφ hcosφ_le1 hcosφ_sq_upper hre_sq
      have hE_sq : (1 + E) ^ 2 ≤ 4 := by nlinarith only [hE0, hE1]
      have h1mu0 : 0 ≤ 1 - u := by linarith [hu_ge]
      have ht1 : Real.log ‖w‖ ^ 2 * ((1 + E) ^ 2 * cf ^ 2 * (1 - u)) ≤ 3 := by
        have hrew : Real.log ‖w‖ ^ 2 * ((1 + E) ^ 2 * cf ^ 2 * (1 - u)) =
            (Real.log ‖w‖ ^ 2 * cf ^ 2) * ((1 + E) ^ 2 * (1 - u)) := by ring
        rw [hrew]
        by_cases hu_half : u ≤ 1 / 2
        · have hmul1 : (Real.log ‖w‖ ^ 2 * cf ^ 2) * ((1 + E) ^ 2 * (1 - u)) ≤
              ((25 / 16) * u ^ 2) * 4 :=
            mul_le_mul hre_sq (by nlinarith only [hE_sq, hu0, hu_half])
              (mul_nonneg (sq_nonneg _) h1mu0) (by positivity)
          have hu_sq_le : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu_half]
          nlinarith only [hmul1, hu_sq_le]
        · push Not at hu_half
          have hmul1 : (Real.log ‖w‖ ^ 2 * cf ^ 2) * ((1 + E) ^ 2 * (1 - u)) ≤
              ((25 / 16) * u ^ 2) * 2 :=
            mul_le_mul hre_sq (by nlinarith only [hE_sq, hu_half, hu_ge])
              (mul_nonneg (sq_nonneg _) h1mu0) (by positivity)
          have hu_sq_le : u ^ 2 ≤ 9 / 16 := by nlinarith only [hu0, hu_ge]
          nlinarith only [hmul1, hu_sq_le]
      have ht2 : (Complex.log w).im ^ 2 * ((1 + E) ^ 2 * cf ^ 2 * (1 - u)) ≤
          (16 / 25) * c ^ 2 := by
        have h1 : u * (1 - u) * cf ^ 2 ≤ 4 / 25 := by
          have hu1mu : 0 ≤ u * (1 - u) := by nlinarith only [hu0, hu_ge]
          nlinarith only [hu_poly, hu1mu, hcosφ_sq_upper]
        have hcf_u : 0 ≤ cf ^ 2 * (1 - u) := mul_nonneg (sq_nonneg cf) h1mu0
        have h2 : (Complex.log w).im ^ 2 * ((1 + E) ^ 2 * (cf ^ 2 * (1 - u))) ≤
            (c ^ 2 * u) * (4 * (cf ^ 2 * (1 - u))) :=
          mul_le_mul him_sq (mul_le_mul_of_nonneg_right hE_sq hcf_u) (by positivity) (by positivity)
        have hrew : (Complex.log w).im ^ 2 * ((1 + E) ^ 2 * cf ^ 2 * (1 - u)) =
            (Complex.log w).im ^ 2 * ((1 + E) ^ 2 * (cf ^ 2 * (1 - u))) := by ring
        rw [hrew]; nlinarith only [h1, h2, sq_nonneg c]
      nlinarith only [ht1, ht2, hc_pi, Real.pi_gt_three]
    · have hlog_E : Real.log (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ≤
          Real.exp (-Real.pi * Real.sinh x * Real.cos y) := by
        linarith [Real.log_le_sub_one_of_pos
          (by positivity : 0 < 1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))]
      have hlog_L : Real.log (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) ≤
          1 / 5 + Real.exp (-Real.pi * Real.sinh x * Real.cos y) / 2 := by
        have h1 := Real.log_le_sub_one_of_pos
          (by positivity : 0 < (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) / 2)
        rw [Real.log_div (by positivity) (by norm_num)] at h1
        linarith [log_two_le_seven_tenths]
      have hL0 : 0 ≤ Real.log (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) :=
        Real.log_nonneg (by linarith)
      have hre_le : Real.log ‖w‖ ≤ Real.pi * Real.sinh x * Real.cos y +
          Real.log (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) := by
        have h1 := Real.log_le_log (norm_pos_iff.mpr hw_ne) hnorm_le
        rwa [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
      rw [hR0_sq, le_div_iff₀ (by positivity)]
      generalize hL_def : Real.log (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y)) = L
      generalize hE_def : Real.exp (-Real.pi * Real.sinh x * Real.cos y) = E
      generalize ha_def : Real.pi * Real.sinh x * Real.cos y = a
      generalize hs_def : Real.pi * Real.sinh x = s
      generalize hc_def : Real.pi * Real.cosh x = c
      generalize hu_def : Real.sin y ^ 2 = u
      generalize hcf_def : Real.cos ((Real.pi / 2) * Real.sin y) = cf
      have ha_eq : a = s * Real.cos y := by rw [← ha_def, ← hs_def]
      rw [hL_def] at hL0 hlog_E hlog_L hre_le
      rw [hE_def] at hE0 hE1 hE_taylor3 hlog_E hlog_L
      rw [ha_def] at ha0 hre_le hE_taylor3
      rw [hs_def] at hs0 hc_sq
      rw [hc_def] at hc_pi hc_sq him_sq
      rw [hu_def] at hu0 hu_cs hu_ge hu_poly him_sq hcosφ_sq_upper
      rw [hcf_def] at hcosφ hcosφ_le1 hcosφ_sq_upper
      have ha_sq : a ^ 2 = s ^ 2 * (1 - u) := by rw [ha_eq, mul_pow, hu_cs]
      have hsum_sq : Real.log ‖w‖ ^ 2 + (Complex.log w).im ^ 2 ≤
          s ^ 2 + Real.pi ^ 2 * u + 2 * a * L + L ^ 2 := by
        have hre_sq := pow_le_pow_left₀ hlog_gt.le hre_le 2
        have hrew : (a + L) ^ 2 + c ^ 2 * u = s ^ 2 + Real.pi ^ 2 * u + 2 * a * L + L ^ 2 := by
          linear_combination u * hc_sq + ha_sq
        linarith only [hre_sq, him_sq, hrew]
      have h1mu_nn : 0 ≤ 1 - u := by linarith
      have hfac_pos : 0 ≤ (1 + E) ^ 2 * cf ^ 2 * (1 - u) := by positivity
      have hfac_le : (1 + E) ^ 2 * cf ^ 2 * (1 - u) ≤
          (1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcosφ_sq_upper (sq_nonneg (1 + E))) h1mu_nn
      have hp1 : s ^ 2 * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) ≤
          s ^ 2 + a ^ 2 * (2 * E + E ^ 2) := by
        have hsub : (1 - (9 / 10) * u) * (1 - u) ≤ 1 - u :=
          mul_le_of_le_one_left h1mu_nn (by linarith)
        have h1 : s ^ 2 * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) ≤
            s ^ 2 * (1 - u) * (1 + E) ^ 2 := by
          have : ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) ≤ (1 - u) * (1 + E) ^ 2 := by
            calc (1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)
                = (1 + E) ^ 2 * ((1 - (9 / 10) * u) * (1 - u)) := by ring
              _ ≤ (1 + E) ^ 2 * (1 - u) := mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
              _ = (1 - u) * (1 + E) ^ 2 := by ring
          calc s ^ 2 * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u))
              ≤ s ^ 2 * ((1 - u) * (1 + E) ^ 2) := mul_le_mul_of_nonneg_left this (sq_nonneg s)
            _ = s ^ 2 * (1 - u) * (1 + E) ^ 2 := by ring
        rw [← ha_sq] at h1
        have h2 : a ^ 2 ≤ s ^ 2 := by rw [ha_sq]; nlinarith only [hu0, sq_nonneg s]
        linarith only [h1, h2, (by ring : a ^ 2 * (1 + E) ^ 2 = a ^ 2 + a ^ 2 * (2 * E + E ^ 2))]
      have hp2 : Real.pi ^ 2 * u * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) ≤
          (4 / 25) * Real.pi ^ 2 * (1 + E) ^ 2 := by
        have h1 : u * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) ≤ (4 / 25) * (1 + E) ^ 2 := by
          rw [show u * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) =
            (u * (1 - u) * (1 - (9 / 10) * u)) * (1 + E) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right hu_poly (sq_nonneg _)
        calc Real.pi ^ 2 * u * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u))
            = Real.pi ^ 2 * (u * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u))) := by ring
          _ ≤ Real.pi ^ 2 * ((4 / 25) * (1 + E) ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = (4 / 25) * Real.pi ^ 2 * (1 + E) ^ 2 := by ring
      have hp3 : (2 * a * L + L ^ 2) * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) ≤
          (2 * a * L + L ^ 2) * (1 + E) ^ 2 := by
        have hsub : (1 - (9 / 10) * u) * (1 - u) ≤ 1 := by nlinarith only [hu0, hu_ge]
        have h1 : (1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u) ≤ (1 + E) ^ 2 := by
          rw [mul_assoc]; exact mul_le_of_le_one_right (sq_nonneg _) hsub
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have hpoly := pos_case_poly_bound ha0 hE0 hE1 hL0 hlog_E hlog_L hE_taylor3
      have hsum_nonneg : 0 ≤ s ^ 2 + Real.pi ^ 2 * u + 2 * a * L + L ^ 2 := by positivity
      calc (Real.log ‖w‖ ^ 2 + (Complex.log w).im ^ 2) * ((1 + E) ^ 2 * cf ^ 2 * (1 - u))
          ≤ (s ^ 2 + Real.pi ^ 2 * u + 2 * a * L + L ^ 2) *
              ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) :=
            mul_le_mul hsum_sq hfac_le hfac_pos hsum_nonneg
        _ = s ^ 2 * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) +
              Real.pi ^ 2 * u * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) +
              (2 * a * L + L ^ 2) * ((1 + E) ^ 2 * (1 - (9 / 10) * u) * (1 - u)) := by ring
        _ ≤ s ^ 2 + Real.pi ^ 2 := by linarith only [hp1, hp2, hp3, hpoly]
        _ ≤ c ^ 2 := by linarith only [hc_sq]

/-- Logarithmic bound for the Double-Exponential transformation
(`\label{lem:log-bound}`, Okayama 2018, Lemma 4.15). -/
theorem abs_log_one_add_exp_pi_sinh_le {x y : ℝ} (hy : |y| < Real.pi / 2) :
    ‖Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ((x : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      (1 / (Real.cos ((Real.pi / 2) * Real.sin y) * Real.cos y)) *
        (Real.pi * Real.cosh x / (1 + Real.exp (-Real.pi * Real.sinh x * Real.cos y))) := by
  rcases le_or_gt x 0 with hx | hx
  · exact abs_log_one_add_exp_pi_sinh_le_of_nonpos hx hy
  · exact abs_log_one_add_exp_pi_sinh_le_of_pos hx hy

/-! ### 4. Boundary-Treatment Bounds on `deDomain` (`\label{lem:Maki}`, `\label{lem:hoelder-DE}`) -/

/-- Uniform bound on `|(1 - exp(-z)) / z|` for `z ≠ 0` and `-γ ≤ Re z`. -/
theorem norm_one_sub_exp_neg_div_le {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : z ≠ 0)
    (hre : -γ ≤ z.re) :
    ‖(1 - Complex.exp (-z)) / z‖ ≤ (1 + Real.exp γ) / Real.log (2 + Real.exp γ) := by
  let R := Real.log (2 + Real.exp γ)
  have hexpγ : 1 < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
  have hR_pos : 0 < R := Real.log_pos (by linarith)
  have hexpR : Real.exp R = 2 + Real.exp γ := Real.exp_log (by linarith)
  by_cases hzR : ‖z‖ ≤ R
  · have hsum_c : Summable (fun k : ℕ ↦ (-z) ^ k / ((Nat.factorial k : ℝ) : ℂ)) := by
      simpa using NormedSpace.expSeries_div_summable (-z)
    have hexp_tsum : Complex.exp (-z) =
        ∑' k : ℕ, (-z) ^ k / ((Nat.factorial k : ℝ) : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      exact tsum_congr fun k ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    have hexp_eq : Complex.exp (-z) =
        1 + ∑' k : ℕ, (-z) ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ) : ℂ) := by
      rw [hexp_tsum, hsum_c.tsum_eq_zero_add]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Complex.ofReal_one, div_one]
    have hdiv_eq : (1 - Complex.exp (-z)) / z =
        ∑' k : ℕ, (-1 : ℂ) ^ k * z ^ k / ((Nat.factorial (k + 1) : ℝ) : ℂ) := by
      rw [hexp_eq, sub_add_eq_sub_sub, sub_self, zero_sub, ← tsum_neg, ← tsum_div_const]
      refine tsum_congr fun k ↦ ?_
      have hfac : ((Nat.factorial (k + 1) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hpow : -((-z) ^ (k + 1)) = (-1 : ℂ) ^ k * z ^ k * z := by
        rw [neg_pow, pow_succ, pow_succ]; ring
      rw [neg_div, div_div, ← neg_div, hpow]; field_simp [hz, hfac]
    have hsum_r : Summable (fun k : ℕ ↦ R ^ k / (Nat.factorial k : ℝ)) :=
      NormedSpace.expSeries_div_summable R
    have hsum_r_shift : Summable (fun k : ℕ ↦ R ^ k / (Nat.factorial (k + 1) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum_r
      refine div_le_div_of_nonneg_left (pow_nonneg hR_pos.le k)
        (Nat.cast_pos.mpr k.factorial_pos) ?_
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hterm_le : ∀ k : ℕ, ‖(-1 : ℂ) ^ k * z ^ k / ((Nat.factorial (k + 1) : ℝ) : ℂ)‖ ≤
        R ^ k / (Nat.factorial (k + 1) : ℝ) := by
      intro k
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_real, Real.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hzR k) (by positivity)
    have hsum_norm : Summable
        (fun k : ℕ ↦ ‖(-1 : ℂ) ^ k * z ^ k / ((Nat.factorial (k + 1) : ℝ) : ℂ)‖) :=
      hsum_r_shift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hnorm_le : ‖(1 - Complex.exp (-z)) / z‖ ≤
        ∑' k : ℕ, R ^ k / (Nat.factorial (k + 1) : ℝ) := by
      rw [hdiv_eq]
      exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_r_shift)
    have hexp_tsum_R : Real.exp R = ∑' k : ℕ, R ^ k / (Nat.factorial k : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
      exact tsum_congr fun k ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    have htsum_R : R * ∑' k : ℕ, R ^ k / (Nat.factorial (k + 1) : ℝ) = 1 + Real.exp γ := by
      rw [← tsum_mul_left, show (∑' k : ℕ, R * (R ^ k / (Nat.factorial (k + 1) : ℝ))) =
          ∑' k : ℕ, R ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) from
        tsum_congr fun k ↦ by rw [pow_succ]; ring]
      have hexp_R := hexp_tsum_R.trans (hsum_r.tsum_eq_zero_add)
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp_R
      linarith
    exact hnorm_le.trans ((le_div_iff₀' hR_pos).mpr htsum_R.le)
  · push Not at hzR
    rw [norm_div]
    have hnum : ‖1 - Complex.exp (-z)‖ ≤ 1 + Real.exp γ := by
      calc ‖1 - Complex.exp (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z)‖ := norm_sub_le _ _
        _ = 1 + Real.exp (-z.re) := by rw [norm_one, Complex.norm_exp, neg_re]
        _ ≤ 1 + Real.exp γ := by linarith [Real.exp_le_exp.mpr (by linarith : -z.re ≤ γ)]
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg z)).trans
      (div_le_div_of_nonneg_left (by positivity) hR_pos hzR.le)

/-- Boundary-weight estimate on `stripDomain d` for the DE transformation
(`\label{lem:Maki}`). -/
theorem norm_inv_log_mul_inv_one_add_exp_neg_pi_sinh_le {d : ℝ} (hd0 : 0 < d)
    (hd : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ stripDomain d) :
    ‖(1 / Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))) *
        (1 / (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ))))‖ ≤
      cD d / Real.log (1 + cD d) := by
  let z := deTransformC ζ
  have hz_mem : z ∈ deDomain d := ⟨ζ, hζ, rfl⟩
  have hz_ne : z ≠ 0 := deTransformC_ne_zero hd hζ
  rw [mem_stripDomain_iff] at hζ
  have hw_ne : (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) ≠ 0 := by
    rw [← Complex.re_add_im ζ]; exact one_add_exp_pi_sinh_ne_zero (hζ.trans hd)
  have hid : (1 / Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))) *
      (1 / (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))) =
      (1 - Complex.exp (-z)) / z := by
    have hexp : Complex.exp (-z) = (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))⁻¹ := by
      rw [Complex.exp_neg]; exact congrArg Inv.inv (Complex.exp_log hw_ne)
    rw [hexp, one_sub_inv_one_add_exp _ hw_ne]; dsimp [z]; rw [deTransformC_def]; ring
  obtain ⟨hcos_pos, _⟩ := cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)
  have hcos_lt1 : Real.cos ((Real.pi / 2) * Real.sin d) < 1 := by
    have hsd1 : Real.sin d < 1 := by
      simpa [Real.sin_pi_div_two] using
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := d) (by linarith [Real.pi_pos]) le_rfl hd
    have hsd0 : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by nlinarith only [Real.pi_pos, hsd1]) (mul_pos (by positivity) hsd0)
  let γ := -Real.log (Real.cos ((Real.pi / 2) * Real.sin d))
  have hγ_pos : 0 < γ := neg_pos.mpr (Real.log_neg hcos_pos hcos_lt1)
  have hexp_γ : Real.exp γ = 1 / Real.cos ((Real.pi / 2) * Real.sin d) := by
    dsimp [γ]; rw [Real.exp_neg, Real.exp_log hcos_pos, one_div]
  have hre : -γ ≤ z.re := by
    have h1 := norm_exp_neg_le_of_mem_deDomain hd0 hd hz_mem
    rw [Complex.norm_exp, neg_re, ← hexp_γ, Real.exp_le_exp] at h1; linarith
  rw [hid]
  have hbound := norm_one_sub_exp_neg_div_le hγ_pos hz_ne hre
  rwa [show 1 + Real.exp γ = cD d by rw [hexp_γ, cD_def],
    show 2 + Real.exp γ = 1 + cD d by rw [hexp_γ, cD_def]; ring] at hbound

/-- Rewritten boundary-weight bound on `deDomain d` (`\label{lem:rewrite-Maki}`). -/
theorem norm_one_sub_exp_neg_le_of_mem_deDomain_maki {d : ℝ} (hd0 : 0 < d)
    (hd : d < Real.pi / 2) {z : ℂ} (hz : z ∈ deDomain d) :
    ‖1 - Complex.exp (-z)‖ ≤ (cD d / Real.log (1 + cD d)) * ‖z‖ := by
  rcases hz with ⟨ζ, hζ, rfl⟩
  have hz_ne : deTransformC ζ ≠ 0 := deTransformC_ne_zero hd hζ
  have h := norm_inv_log_mul_inv_one_add_exp_neg_pi_sinh_le hd0 hd hζ
  rw [mem_stripDomain_iff] at hζ
  have hw_ne : (1 : ℂ) + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ) ≠ 0 := by
    rw [← Complex.re_add_im ζ]; exact one_add_exp_pi_sinh_ne_zero (hζ.trans hd)
  have hexp : Complex.exp (-deTransformC ζ) =
      (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))⁻¹ := by
    rw [Complex.exp_neg]; exact congrArg Inv.inv (Complex.exp_log hw_ne)
  have hid : (1 - Complex.exp (-deTransformC ζ)) / deTransformC ζ =
      (1 / Complex.log (1 + Complex.exp ((Real.pi : ℂ) * Complex.sinh ζ))) *
        (1 / (1 + Complex.exp (-((Real.pi : ℂ) * Complex.sinh ζ)))) := by
    rw [hexp, one_sub_inv_one_add_exp _ hw_ne, deTransformC_def]; ring
  rw [← div_mul_cancel₀ (1 - Complex.exp (-deTransformC ζ)) hz_ne, hid, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- Factorization `x ^ μ * x ^ (1 - μ) = x` for nonnegative `x : ℝ`. -/
theorem rpow_mul_rpow_one_sub {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) :
    x ^ μ * x ^ (1 - μ) = x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · by_cases hμ0 : μ = 0 <;> simp [hμ0]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- General Hölder decay bound for the boundary-subtracted function `boundarySub f p q z`. -/
theorem boundarySub_bound_general {H α β C1 C2 : ℝ} (hH : 0 < H) (hα0 : 0 < α) (hα : α ≤ 1)
    (hβ : β ≤ 1) (hC1 : 0 < C1) (hC2 : 0 < C2) {f : ℂ → ℂ} {p q z : ℂ} {W : ℝ} (hW : 0 ≤ W)
    (hq : ‖f z - q‖ ≤ H * W ^ α) (hp : ‖f z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ β)
    (h1 : ‖1 - Complex.exp (-z)‖ ≤ 1 / C1) (h2 : ‖Complex.exp (-z)‖ ≤ 1 / C1)
    (h3 : ‖1 - Complex.exp (-z)‖ ≤ C2 * W) :
    ‖boundarySub f p q z‖ ≤
      H * (C2 ^ α / C1 ^ (1 - α) + 1 / C1 ^ (1 - β)) * W ^ α * ‖Complex.exp (-z)‖ ^ β := by
  let u := ‖1 - Complex.exp (-z)‖
  let v := ‖Complex.exp (-z)‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have hv0 : 0 ≤ v := norm_nonneg _
  have h1_rpow : u ^ (1 - α) ≤ 1 / C1 ^ (1 - α) := by
    rw [one_div, ← Real.inv_rpow hC1.le]
    exact Real.rpow_le_rpow hu0 (by simpa using h1) (by linarith)
  have h2_rpow : v ^ (1 - β) ≤ 1 / C1 ^ (1 - β) := by
    rw [one_div, ← Real.inv_rpow hC1.le]
    exact Real.rpow_le_rpow hv0 (by simpa using h2) (by linarith)
  have h3_rpow : u ^ α ≤ C2 ^ α * W ^ α := by
    rw [← Real.mul_rpow hC2.le hW]; exact Real.rpow_le_rpow hu0 h3 hα0.le
  have h12a : u ≤ C2 ^ α * W ^ α * (1 / C1 ^ (1 - α)) :=
    (rpow_mul_rpow_one_sub hu0 α).symm.trans_le
      (mul_le_mul h3_rpow h1_rpow (Real.rpow_nonneg hu0 _) (by positivity))
  have h12b : v ≤ v ^ β * (1 / C1 ^ (1 - β)) :=
    (rpow_mul_rpow_one_sub hv0 β).symm.trans_le
      (mul_le_mul_of_nonneg_left h2_rpow (Real.rpow_nonneg hv0 _))
  rw [boundarySub_eq_split]
  calc ‖(f z - p) * (1 - Complex.exp (-z)) + (f z - q) * Complex.exp (-z)‖
      ≤ ‖f z - p‖ * u + ‖f z - q‖ * v := by
        simpa [u, v, norm_mul] using
          norm_add_le ((f z - p) * (1 - Complex.exp (-z))) ((f z - q) * Complex.exp (-z))
    _ ≤ (H * v ^ β) * (C2 ^ α * W ^ α * (1 / C1 ^ (1 - α))) +
          (H * W ^ α) * (v ^ β * (1 / C1 ^ (1 - β))) :=
        add_le_add (mul_le_mul hp h12a hu0 (by positivity))
          (mul_le_mul hq h12b hv0 (by positivity))
    _ = H * (C2 ^ α / C1 ^ (1 - α) + 1 / C1 ^ (1 - β)) * W ^ α * v ^ β := by ring

/-- Hölder decay of the boundary-subtracted function on `deDomain d` (`\label{lem:hoelder-DE}`). -/
theorem boundarySub_bound_of_mem_deDomain {d H μ : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hH : 0 < H) (hμ0 : 0 < μ) (hμ : μ ≤ 1) {f : ℂ → ℂ} {p q : ℂ}
    (hq : ∀ z ∈ deDomain d, ‖f z - q‖ ≤ H * ‖z‖ ^ μ)
    (hp : ∀ z ∈ deDomain d, ‖f z - p‖ ≤ H * ‖Complex.exp (-z)‖ ^ μ)
    {z : ℂ} (hz : z ∈ deDomain d) :
    ‖boundarySub f p q z‖ ≤
      (H / Real.cos ((Real.pi / 2) * Real.sin d) ^ (1 - μ)) *
        ((cD d / Real.log (1 + cD d)) ^ μ + 1) *
        ‖z‖ ^ μ * ‖Complex.exp (-z)‖ ^ μ := by
  obtain ⟨hcos_pos, _⟩ := cos_pi_half_sin_pos_and_le hd0 hd (by rw [abs_zero]; exact hd0.le)
  have hcD_pos : 0 < cD d / Real.log (1 + cD d) := by
    have hc : 1 < cD d := by rw [cD_def]; linarith [one_div_pos.mpr hcos_pos]
    exact div_pos (by linarith) (Real.log_pos (by linarith))
  refine (boundarySub_bound_general hH hμ0 hμ hμ hcos_pos hcD_pos (norm_nonneg z)
    (hq z hz) (hp z hz) (norm_one_sub_exp_neg_le_of_mem_deDomain hd0 hd hz)
    (norm_exp_neg_le_of_mem_deDomain hd0 hd hz)
    (norm_one_sub_exp_neg_le_of_mem_deDomain_maki hd0 hd hz)).trans_eq ?_
  ring

end Papers.arxiv_2306_15175
