module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Papers.arxiv_2302_06640.ExplicitLogIntegrals
public import Papers.arxiv_2302_06640.HigherDenominatorIntegrals

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Analysis.SpecialFunctions.LogSine
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Logarithmic Integral Examples (`Examples 1–11, 18`, and `(1.1)–(1.3)`)

This module formalizes under standard Lean axioms the introductory unit-interval logarithmic
integral identities `(1.1)–(1.3)` and Section 4 `Examples 1–11` and `18` (including
`\label{e:81}`) from Necdet Batir, *Logarithmic integrals with applications to BBP and
Euler-type sums* (`arXiv:2302.06640v1`).

## Main declarations

* `integral_unit_log_pow_two_add_one_div_sq_add_one`,
  `integral_unit_add_one_mul_log_cube_add_one_div_cube_add_one`,
  `integral_unit_sq_add_one_mul_log_pow_four_add_one_div_pow_four_add_one`.
* `intervalIntegrable_sq_add_self_mul_log_pow_five_add_one_div_pow_five_add_one`,
  `integral_unit_sq_add_self_mul_log_pow_five_add_one_div_pow_five_add_one`.
* `integral_unit_log_pow_four_add_one_div_sq_add_one`,
  `integral_unit_log_pow_four_add_one_div_sq_add_one_eq_intro_one`,
  `three_mul_sqrt_three_sub_five_div_four_pos`,
  `integral_unit_add_one_mul_log_pow_six_add_one_div_cube_add_one`,
  `example6_complex_printed_rhs_ne`,
  `integral_unit_sq_add_one_mul_log_pow_eight_add_one_div_pow_four_add_one`.
* `integral_unit_log_pow_six_add_one_div_sq_add_one`,
  `integral_unit_add_one_mul_log_pow_nine_add_one_div_cube_add_one`,
  `integral_unit_sq_add_one_mul_log_pow_twelve_add_one_div_pow_four_add_one`.
* `seventy_two_sub_thirty_two_mul_sqrt_five_div_five_pos`,
  `integral_unit_log_pow_ten_add_one_div_sq_add_one`,
  `integral_unit_log_pow_ten_add_one_div_sq_add_one_eq_intro_three_repaired`,
  `integral_unit_log_pow_ten_add_one_div_sq_add_one_ne_intro_three`.
* `intervalIntegrable_sq_add_one_mul_log_sq_add_one_div_pow_four_add_one`,
  `integral_unit_sq_add_one_mul_log_sq_add_one_div_pow_four_add_one`.
* `integrableOn_Ioi_log_cube_add_one_div_sq_add_one`,
  `integral_Ioi_log_cube_add_one_div_sq_add_one`,
  `intervalIntegrable_log_cube_add_one_div_sq_add_one`,
  `integral_unit_log_cube_add_one_div_sq_add_one`.

## Source correspondence

* `\label{e:1}`: `integral_unit_log_pow_four_add_one_div_sq_add_one_eq_intro_one`.
* `\label{e:2}`, `\label{Example8}`: `integral_unit_log_pow_six_add_one_div_sq_add_one`.
* `\label{e:3}` (repaired and disproved):
  `seventy_two_sub_thirty_two_mul_sqrt_five_div_five_pos`,
  `integral_unit_log_pow_ten_add_one_div_sq_add_one`,
  `integral_unit_log_pow_ten_add_one_div_sq_add_one_eq_intro_three_repaired`,
  `integral_unit_log_pow_ten_add_one_div_sq_add_one_ne_intro_three`.
* `\label{Example1}`: `integral_unit_log_pow_two_add_one_div_sq_add_one`.
* `\label{Example2}`: `integral_unit_add_one_mul_log_cube_add_one_div_cube_add_one`.
* `\label{Example3}`:
  `integral_unit_sq_add_one_mul_log_pow_four_add_one_div_pow_four_add_one`.
* `\label{Example4}`, `\label{e:50}`:
  `intervalIntegrable_sq_add_self_mul_log_pow_five_add_one_div_pow_five_add_one`,
  `integral_unit_sq_add_self_mul_log_pow_five_add_one_div_pow_five_add_one`.
* `\label{Example5}`: `integral_unit_log_pow_four_add_one_div_sq_add_one`.
* `\label{Example6}` (positive-argument repair and complex principal-branch disproof):
  `three_mul_sqrt_three_sub_five_div_four_pos`,
  `integral_unit_add_one_mul_log_pow_six_add_one_div_cube_add_one`,
  `example6_complex_printed_rhs_ne`.
* `\label{Example7}`:
  `integral_unit_sq_add_one_mul_log_pow_eight_add_one_div_pow_four_add_one`.
* `\label{Example9}`: `integral_unit_add_one_mul_log_pow_nine_add_one_div_cube_add_one`.
* `\label{Example10}`:
  `integral_unit_sq_add_one_mul_log_pow_twelve_add_one_div_pow_four_add_one`.
* `\label{Example11}`, `\label{e:51}`–`\label{e:57}`:
  `intervalIntegrable_sq_add_one_mul_log_sq_add_one_div_pow_four_add_one`,
  `integral_unit_sq_add_one_mul_log_sq_add_one_div_pow_four_add_one`.
* `\label{Example18}`, `\label{e:80}`–`\label{e:82}`:
  `integrableOn_Ioi_log_cube_add_one_div_sq_add_one`,
  `integral_Ioi_log_cube_add_one_div_sq_add_one`,
  `intervalIntegrable_log_cube_add_one_div_sq_add_one`,
  `integral_unit_log_cube_add_one_div_sq_add_one`.

## Formalization Notes

* In Section 1 (`\label{e:3}`, `arXiv:2302.06640v1`), the displayed evaluation
  `∫_0^1 log (x ^ 10 + 1) / (x ^ 2 + 1) dx = -π / 2 * log ((72 - 32 * √5) / 5) - 3 * G` is
  numerically false (`LHS ≈ 0.04067` whereas the printed RHS is `≈ 1.04914`). Setting `m = 5` in
  Theorem 2.4 yields the true value
  `π / 2 * log (10 + 4 * √5) - 5 * G = -π / 4 * log ((72 - 32 * √5) / 5) + 5 * π / 4 * log 2 -
  5 * G`. Both sharp forms and the inequality against `(1.3)`
  (`integral_unit_log_pow_ten_add_one_div_sq_add_one_ne_intro_three`) are proved below.
* In Section 4, Example 6 (`\label{Example6}`, `arXiv:2302.06640v1`), the logarithm argument is
  printed as `(5 - 3 * √3) / 4 < 0` due to a sign slip when rationalizing
  `(2 - √3) / (2 * (√3 + 1)) = (3 * √3 - 5) / 4 > 0`. Theorem
  `integral_unit_add_one_mul_log_pow_six_add_one_div_cube_add_one` states the evaluation with
  the strictly positive argument `(3 * √3 - 5) / 4` (guarded by
  `three_mul_sqrt_three_sub_five_div_four_pos`), and `example6_complex_printed_rhs_ne` proves
  that the printed expression evaluated with the principal complex logarithm `Complex.log` has
  nonzero imaginary part `-2 * π ^ 2 * √3 / 9` and hence differs from the real integral.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Examples 1–3 (`m = 1` at `q = 2, 3, 4`) -/

/-- Closed-form evaluation `∫ x in 0..1, log (x ^ 2 + 1) / (x ^ 2 + 1) = π / 2 * log 2 -
catalanConstant`. -/
theorem integral_unit_log_pow_two_add_one_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log (x ^ 2 + 1) / (x ^ 2 + 1)) = π / 2 * log 2 - catalanConstant := by
  have h := integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_odd (m := 1) le_rfl odd_one
  simp only [Nat.mul_one, Nat.cast_one, Nat.sub_self, Nat.zero_div, Finset.range_zero,
    Finset.sum_empty, mul_zero, add_zero] at h
  linarith

/-- Closed-form evaluation of `∫ x in 0..1, (x + 1) * log (x ^ 3 + 1) / (x ^ 3 + 1)`. -/
theorem integral_unit_add_one_mul_log_cube_add_one_div_cube_add_one :
    (∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ 3 + 1) / (x ^ 3 + 1)) =
      π * √3 * log 3 / 3 - π ^ 2 / 9 + 1 / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) := by
  have h := integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_odd
    (m := 1) le_rfl odd_one
  simp only [Nat.mul_one, Nat.cast_one, sub_self, mul_zero] at h
  linarith

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ 2 + 1) * log (x ^ 4 + 1) / (x ^ 4 + 1)`. -/
theorem integral_unit_sq_add_one_mul_log_pow_four_add_one_div_pow_four_add_one :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ 4 + 1) / (x ^ 4 + 1)) =
      1 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) - π ^ 2 * √2 / 8 +
        3 * π * √2 * log 2 / 4 := by
  have h := integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_odd
    (m := 1) le_rfl odd_one
  simp only [Nat.mul_one, Nat.cast_one, Nat.sub_self, Nat.zero_div, Finset.range_zero,
    Finset.sum_empty, mul_zero, add_zero] at h
  linarith

/-! ### Example 4 (`q = 5 / 2`, `m = 1`) -/

private lemma sin_two_pi_div_five : sin (2 * π / 5) = √(10 + 2 * √5) / 4 := by
  have hcos : cos (2 * π / 5) = (√5 - 1) / 4 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
    linear_combination (1 / 8 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hsin_pos : 0 < sin (2 * π / 5) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hrad_nonneg : 0 ≤ 10 + 2 * √5 := by positivity
  have hsq : sin (2 * π / 5) ^ 2 = (√(10 + 2 * √5) / 4) ^ 2 := by
    rw [sin_sq, hcos, div_pow, div_pow, sq_sqrt hrad_nonneg]
    linear_combination -(1 / 16 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  exact (sq_eq_sq₀ hsin_pos.le (by positivity)).mp hsq

/-- Interval integrability of `(x ^ 2 + x) * log (x ^ 5 + 1) / (x ^ 5 + 1)` on `[0, 1]`. -/
theorem intervalIntegrable_sq_add_self_mul_log_pow_five_add_one_div_pow_five_add_one :
    IntervalIntegrable
      (fun x : ℝ ↦ (x ^ 2 + x) * log (x ^ 5 + 1) / (x ^ 5 + 1)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  have hden : ContinuousOn (fun x : ℝ ↦ x ^ 5 + 1) (uIcc 0 1) :=
    (continuousOn_id.pow 5).add continuousOn_const
  have hne : ∀ x ∈ uIcc (0 : ℝ) 1, x ^ 5 + 1 ≠ 0 := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    have := hx.1; positivity
  exact (((continuousOn_id.pow 2).add continuousOn_id).mul (hden.log hne)).div hden hne

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ 2 + x) * log (x ^ 5 + 1) / (x ^ 5 + 1)`. -/
theorem integral_unit_sq_add_self_mul_log_pow_five_add_one_div_pow_five_add_one :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + x) * log (x ^ 5 + 1) / (x ^ 5 + 1)) =
      1 / 20 * (polygamma 1 (4 / 5) - polygamma 1 (3 / 10)) -
        4 * π / (5 * √(10 + 2 * √5)) * (digamma (3 / 5) - digamma 1) := by
  have hcor := integral_unit_batir_cor_one (q := 5 / 2) (by norm_num)
  let f : ℝ → ℝ := fun x ↦
    (x ^ ((5 / 2 : ℝ) - 2) + 1) * log (x ^ (5 / 2 : ℝ) + 1) / (x ^ (5 / 2 : ℝ) + 1)
  have hf_cont : ContinuousOn f ((fun u : ℝ ↦ u ^ 2) '' uIcc 0 1) := by
    refine ContinuousOn.mono (s := uIcc 0 1) ?_ (by
      rintro _ ⟨u, hu, rfl⟩
      rw [uIcc_of_le zero_le_one] at hu ⊢
      exact ⟨sq_nonneg u, by nlinarith [hu.1, hu.2]⟩)
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ ((5 / 2 : ℝ) - 2) + 1) (uIcc 0 1) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add continuousOn_const
    exact (hpow.mul (continuousOn_log_rpow_add_one_div (α := 5 / 2) (β := 5 / 2)
      (by norm_num) (by norm_num))).congr fun x _ ↦ by
      dsimp [f]; rw [mul_div_assoc]
  have hsub : (∫ u in (0 : ℝ)..1, (2 * u) * f (u ^ 2)) = ∫ x in (0 : ℝ)..1, f x := by
    have hc := intervalIntegral.integral_comp_mul_deriv'
      (f := fun u : ℝ ↦ u ^ 2) (f' := fun u : ℝ ↦ 2 * u)
      (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
      (continuousOn_const.mul continuousOn_id) hf_cont
    simpa [smul_eq_mul, mul_comm] using hc
  have hlhs : (∫ u in (0 : ℝ)..1, (2 * u) * f (u ^ 2)) =
      2 * ∫ x in (0 : ℝ)..1, (x ^ 2 + x) * log (x ^ 5 + 1) / (x ^ 5 + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hu_half : (u ^ 2) ^ ((5 / 2 : ℝ) - 2) = u := by
      rw [← rpow_natCast u 2, Nat.cast_ofNat, ← rpow_mul hu.1,
        show (2 : ℝ) * (5 / 2 - 2) = 1 by norm_num, rpow_one]
    have hu_five : (u ^ 2) ^ (5 / 2 : ℝ) = u ^ 5 := by
      rw [← rpow_natCast u 2, Nat.cast_ofNat, ← rpow_mul hu.1,
        show (2 : ℝ) * (5 / 2) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
    dsimp [f]
    rw [hu_half, hu_five]
    ring
  rw [← hsub, hlhs, show (2 * (5 / 2 : ℝ) - 1) / (2 * (5 / 2)) = 4 / 5 by norm_num,
    show ((5 / 2 : ℝ) - 1) / (2 * (5 / 2)) = 3 / 10 by norm_num,
    show (4 : ℝ) * (5 / 2) = 10 by norm_num,
    show π / (5 / 2 : ℝ) = 2 * π / 5 by ring, sin_two_pi_div_five,
    show (1 : ℝ) - 1 / (5 / 2) = 3 / 5 by norm_num] at hcor
  have hrad_ne : √(10 + 2 * √5) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have hdig_coeff : π / (5 / 2 * (√(10 + 2 * √5) / 4)) = 8 * π / (5 * √(10 + 2 * √5)) := by
    field_simp [hrad_ne]; ring
  rw [hdig_coeff] at hcor
  linear_combination (1 / 2 : ℝ) * hcor

/-! ### Examples 5–7 (`m = 2` at `q = 2, 3, 4`) and Introductory Equation `(1.1)` -/

private lemma sqrt_one_half_eq : √((1 : ℝ) / 2) = √2 / 2 := by
  rw [one_div, sqrt_inv]
  field_simp [(sqrt_pos.mpr zero_lt_two).ne']
  exact (sq_sqrt zero_le_two).symm

/-- Closed-form evaluation `∫ x in 0..1, log (x ^ 4 + 1) / (x ^ 2 + 1) = π / 2 * log (2 + √2) -
2 * catalanConstant`. -/
theorem integral_unit_log_pow_four_add_one_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log (x ^ 4 + 1) / (x ^ 2 + 1)) =
      π / 2 * log (2 + √2) - 2 * catalanConstant := by
  have h := integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_even (m := 2) le_rfl even_two
  simp only [show 2 * 2 = 4 by rfl, Nat.cast_ofNat, show (2 : ℕ) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_two_zero, sub_zero, sqrt_one_half_eq] at h
  have hlog : log 2 + log (1 + √2 / 2) = log (2 + √2) := by
    rw [← log_mul two_ne_zero (by positivity : (1 : ℝ) + √2 / 2 ≠ 0)]
    congr 1; ring
  rw [h]
  linear_combination (π / 2 : ℝ) * hlog

/-- Equivalent evaluation `∫ x in 0..1, log (x ^ 4 + 1) / (x ^ 2 + 1) =
π / 4 * log (6 + 4 * √2) - 2 * catalanConstant`. -/
theorem integral_unit_log_pow_four_add_one_div_sq_add_one_eq_intro_one :
    (∫ x in (0 : ℝ)..1, log (x ^ 4 + 1) / (x ^ 2 + 1)) =
      π / 4 * log (6 + 4 * √2) - 2 * catalanConstant := by
  rw [integral_unit_log_pow_four_add_one_div_sq_add_one]
  have hsq : (2 + √2) ^ 2 = 6 + 4 * √2 := by
    linear_combination sq_sqrt zero_le_two
  have hlog : log (6 + 4 * √2) = 2 * log (2 + √2) := by
    rw [← hsq, log_pow]; push_cast; ring
  rw [hlog]; ring

/-- Strict positivity of the radical quotient `(3 * √3 - 5) / 4`. -/
theorem three_mul_sqrt_three_sub_five_div_four_pos : 0 < (3 * √3 - 5) / 4 := by
  have h5_lt : (5 : ℝ) < 3 * √3 := by
    have hsq : (5 : ℝ) ^ 2 < (3 * √3) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [sqrt_nonneg (3 : ℝ)]
  linarith

/-- Closed-form evaluation of `∫ x in 0..1, (x + 1) * log (x ^ 6 + 1) / (x ^ 3 + 1)` with
strictly positive logarithm argument `(3 * √3 - 5) / 4 > 0`. -/
theorem integral_unit_add_one_mul_log_pow_six_add_one_div_cube_add_one :
    (∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ 6 + 1) / (x ^ 3 + 1)) =
      1 / 6 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - 2 * π ^ 2 / 9 -
        2 * π * √3 / 9 * log ((3 * √3 - 5) / 4) := by
  have h := integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_even
    (m := 2) le_rfl even_two
  simp only [show 3 * 2 = 6 by rfl, Nat.cast_ofNat, show (2 : ℕ) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_two_zero, zero_add, add_zero, log_one, sub_zero,
    sqrt_one_half_eq] at h
  have harcsin : arcsin (√2 / 2) = π / 4 := by
    rw [← sin_pi_div_four]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [harcsin, show (1 : ℝ) / 3 * (π / 4) = π / 12 by ring,
    show (2 : ℝ) / 3 * (π / 4) = π / 6 by ring, cos_pi_div_six] at h
  have hsin_pos : 0 < sin (π / 12) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hsin_sq : 2 * sin (π / 12) ^ 2 = (2 - √3) / 2 := by
    have hc := cos_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at hc
    linarith [sin_sq_add_cos_sq (π / 12)]
  have hrat : 2 * sin (π / 12) ^ 2 / (2 * (√3 / 2) + 1) = (3 * √3 - 5) / 4 := by
    rw [hsin_sq, div_eq_div_iff (by positivity : (2 : ℝ) * (√3 / 2) + 1 ≠ 0) (by norm_num)]
    ring_nf; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hlog : log 2 + (2 * log (sin (π / 12)) - log (2 * (√3 / 2) + 1)) =
      log ((3 * √3 - 5) / 4) := by
    rw [← hrat, log_div (mul_pos zero_lt_two (sq_pos_of_pos hsin_pos)).ne' (by positivity),
      log_mul two_ne_zero (sq_pos_of_pos hsin_pos).ne', log_pow]
    push_cast; ring
  rw [h]
  linear_combination -(2 * π * √3 / 9 : ℝ) * hlog

/-- Because `(5 - 3 * √3) / 4 < 0`, evaluating the complex principal logarithm
`Complex.log ((5 - 3 * √3) / 4)` introduces a nonzero imaginary part and strictly disagrees
with `∫ x in 0..1, (x + 1) * log (x ^ 6 + 1) / (x ^ 3 + 1)`. -/
theorem example6_complex_printed_rhs_ne :
    (((∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ 6 + 1) / (x ^ 3 + 1)) : ℝ) : ℂ) ≠
      1 / 6 * (Complex.polygamma 1 (5 / 6) - Complex.polygamma 1 (1 / 3)) -
        2 * (π : ℂ) ^ 2 / 9 -
        2 * (π : ℂ) * (√3 : ℂ) / 9 * Complex.log ((5 - 3 * (√3 : ℂ)) / 4) := by
  intro heq
  have him := congrArg Complex.im heq
  have hpg1 : Complex.polygamma 1 (5 / 6 : ℂ) = (polygamma 1 (5 / 6 : ℝ) : ℂ) := by
    simpa using (ofReal_polygamma_of_pos 1 (by norm_num : (0 : ℝ) < 5 / 6)).symm
  have hpg2 : Complex.polygamma 1 (1 / 3 : ℂ) = (polygamma 1 (1 / 3 : ℝ) : ℂ) := by
    simpa using (ofReal_polygamma_of_pos 1 (by norm_num : (0 : ℝ) < 1 / 3)).symm
  have hneg : (5 - 3 * √3) / 4 < 0 := by
    linarith [three_mul_sqrt_three_sub_five_div_four_pos]
  have harg_cast : ((5 - 3 * (√3 : ℂ)) / 4 : ℂ) = (((5 - 3 * √3) / 4 : ℝ) : ℂ) := by
    push_cast; rfl
  have hlog_im : (Complex.log ((5 - 3 * (√3 : ℂ)) / 4)).im = π := by
    rw [harg_cast, Complex.log_im, Complex.arg_ofReal_of_neg hneg]
  have h1_cast : (1 / 6 * (Complex.polygamma 1 (5 / 6) - Complex.polygamma 1 (1 / 3)) -
      2 * (π : ℂ) ^ 2 / 9 : ℂ) =
      ((1 / 6 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - 2 * π ^ 2 / 9 : ℝ) : ℂ) := by
    rw [hpg1, hpg2]; push_cast; rfl
  have h2_cast : (2 * (π : ℂ) * (√3 : ℂ) / 9 : ℂ) = ((2 * π * √3 / 9 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.ofReal_im, h1_cast, h2_cast, Complex.sub_im, Complex.ofReal_im, zero_sub,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hlog_im] at him
  have hpos : 0 < 2 * π * √3 / 9 * π := by positivity
  linarith

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ 2 + 1) * log (x ^ 8 + 1) / (x ^ 4 + 1)`. -/
theorem integral_unit_sq_add_one_mul_log_pow_eight_add_one_div_pow_four_add_one :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ 8 + 1) / (x ^ 4 + 1)) =
      1 / 8 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) - π ^ 2 * √2 / 4 +
        π * √2 / 4 * log (14 + 8 * √2 + 4 * √(20 + 14 * √2)) := by
  have h := integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_even
    (m := 2) le_rfl even_two
  simp only [show 4 * 2 = 8 by rfl, Nat.cast_ofNat, show (2 : ℕ) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_two_zero, sub_zero, sqrt_one_half_eq] at h
  set a : ℝ := √(1 + √2 / 2)
  have ha_pos : 0 < a := sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 1 + √2 / 2 := sq_sqrt (by positivity)
  have hrad_eq : (2 * √2 + 2) * a = √(20 + 14 * √2) := by
    have hsq : ((2 * √2 + 2) * a) ^ 2 = (√(20 + 14 * √2)) ^ 2 := by
      rw [mul_pow, ha_sq, sq_sqrt (by positivity : (0 : ℝ) ≤ 20 + 14 * √2)]
      ring_nf; rw [show √2 ^ 3 = √2 ^ 2 * √2 by ring, sq_sqrt zero_le_two]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hprod : 4 * (1 + √2 / 2) * (√2 + a) ^ 2 = 14 + 8 * √2 + 4 * √(20 + 14 * √2) := by
    have hexp : 4 * (1 + √2 / 2) * (√2 + a) ^ 2 =
        14 + 8 * √2 + 4 * ((2 * √2 + 2) * a) := by
      linear_combination (4 + 2 * √2) * ha_sq + (5 + 2 * √2 + 4 * a) * sq_sqrt zero_le_two
    rw [hexp, hrad_eq]
  have hlog : 2 * log 2 + (log (1 + √2 / 2) + 2 * log (√2 + a)) =
      log (14 + 8 * √2 + 4 * √(20 + 14 * √2)) := by
    rw [← hprod, log_mul (by positivity) (pow_pos (by positivity : 0 < √2 + a) 2).ne',
      log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, log_pow]
    push_cast; ring
  rw [h]
  linear_combination (π * √2 / 4 : ℝ) * hlog

/-! ### Examples 8–10 (`m = 3` at `q = 2, 3, 4`) and Introductory Equations `(1.2)–(1.3)` -/

/-- Closed-form evaluation `∫ x in 0..1, log (x ^ 6 + 1) / (x ^ 2 + 1) = π / 2 * log 6 -
3 * catalanConstant`. -/
theorem integral_unit_log_pow_six_add_one_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log (x ^ 6 + 1) / (x ^ 2 + 1)) =
      π / 2 * log 6 - 3 * catalanConstant := by
  have h := integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_odd
    (m := 3) (by omega) (by decide)
  simp only [show 2 * 3 = 6 by rfl, Nat.cast_ofNat, show (3 - 1) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_three_zero] at h
  have hsqrt : √((1 - (1 / 2 : ℝ)) / 2) = 1 / 2 := by
    rw [show (1 - (1 / 2 : ℝ)) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hlog : 2 * log 2 + log (1 + 1 / 2) = log 6 := by
    rw [show (2 : ℝ) * log 2 = log (2 ^ 2) by rw [log_pow]; push_cast; rfl,
      ← log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hsqrt] at h
  rw [h]
  linear_combination (π / 2 : ℝ) * hlog

/-- Closed-form evaluation of `∫ x in 0..1, (x + 1) * log (x ^ 9 + 1) / (x ^ 3 + 1)`. -/
theorem integral_unit_add_one_mul_log_pow_nine_add_one_div_cube_add_one :
    (∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ 9 + 1) / (x ^ 3 + 1)) =
      5 * π * √3 * log 3 / 9 + 1 / 4 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) -
        π ^ 2 / 3 - 4 * π * √3 / 9 * log 2 -
        2 * π * √3 / 9 * (2 * log (sin (π / 9)) - log (1 + 2 * cos (2 * π / 9))) := by
  have h := integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_odd
    (m := 3) (by omega) (by decide)
  simp only [show 3 * 3 = 9 by rfl, Nat.cast_ofNat, show (3 - 1) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_three_zero] at h
  have hsqrt1 : √((1 / 2 + 1 : ℝ) / 2) = √3 / 2 := by
    rw [show (1 / 2 + 1 : ℝ) / 2 = (√3 / 2) ^ 2 by
      rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num,
      sqrt_sq (by positivity)]
  have hsqrt2 : √((1 + 1 / 2 : ℝ) / 2) = √3 / 2 := by
    rw [show (1 + 1 / 2 : ℝ) / 2 = (1 / 2 + 1 : ℝ) / 2 by ring, hsqrt1]
  have harcsin : arcsin (√3 / 2) = π / 3 := by
    rw [← sin_pi_div_three]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [hsqrt1, hsqrt2, harcsin,
    show (1 : ℝ) / 3 * (π / 3) = π / 9 by ring,
    show (2 : ℝ) / 3 * (π / 3) = 2 * π / 9 by ring,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, log_div (by norm_num) (by norm_num),
    add_comm (2 * cos (2 * π / 9)) 1] at h
  rw [h]; ring

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ 2 + 1) * log (x ^ 12 + 1) / (x ^ 4 + 1)`. -/
theorem integral_unit_sq_add_one_mul_log_pow_twelve_add_one_div_pow_four_add_one :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ 12 + 1) / (x ^ 4 + 1)) =
      3 / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) - 3 * π ^ 2 * √2 / 8 +
        π * √2 / 4 * log 24 + π * √2 / 2 * log (2 + √3) := by
  have h := integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_odd
    (m := 3) (by omega) (by decide)
  simp only [show 4 * 3 = 12 by rfl, Nat.cast_ofNat, show (3 - 1) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_three_zero] at h
  have hsqrt : √((1 - (1 / 2 : ℝ)) / 2) = 1 / 2 := by
    rw [show (1 - (1 / 2 : ℝ)) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hrad : √2 + √(1 + (1 / 2 : ℝ)) = (2 + √3) / √2 := by
    have hsq : (√2 + √(3 / 2 : ℝ)) ^ 2 = ((2 + √3) / √2) ^ 2 := by
      have hmul : √2 * √(3 / 2 : ℝ) = √3 := by
        rw [← sqrt_mul zero_le_two]; congr 1; norm_num
      rw [add_sq, div_pow, sq_sqrt zero_le_two, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mul_assoc 2, hmul, add_sq, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hlog_rad : 2 * log ((2 + √3) / √2) = 2 * log (2 + √3) - log 2 := by
    rw [log_div (by positivity) (sqrt_pos.mpr zero_lt_two).ne']
    have hlog_sqrt2 : 2 * log √2 = log 2 := by
      rw [show (2 : ℝ) * log √2 = log (√2 ^ 2) by rw [log_pow]; push_cast; rfl,
        sq_sqrt zero_le_two]
    linarith
  have hlog24 : 3 * log 2 + log 3 = log 24 := by
    rw [show 3 * log 2 = log (2 ^ 3) by rw [log_pow]; push_cast; rfl,
      ← log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hsqrt, hrad] at h
  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, log_div (by norm_num) (by norm_num),
    hlog_rad] at h
  rw [h]
  linear_combination (π * √2 / 4 : ℝ) * hlog24

/-- Strict positivity of the radical quotient `(72 - 32 * √5) / 5`. -/
theorem seventy_two_sub_thirty_two_mul_sqrt_five_div_five_pos :
    0 < (72 - 32 * √5) / 5 := by
  have hlt : 32 * √5 < 72 := by
    have hsq : (32 * √5) ^ 2 < (72 : ℝ) ^ 2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    nlinarith [sqrt_nonneg (5 : ℝ)]
  linarith

/-- Closed-form evaluation `∫ x in 0..1, log (x ^ 10 + 1) / (x ^ 2 + 1) =
π / 2 * log (10 + 4 * √5) - 5 * catalanConstant`. -/
theorem integral_unit_log_pow_ten_add_one_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log (x ^ 10 + 1) / (x ^ 2 + 1)) =
      π / 2 * log (10 + 4 * √5) - 5 * catalanConstant := by
  have h := integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_odd
    (m := 5) (by omega) (by decide)
  simp only [show 2 * 5 = 10 by rfl, Nat.cast_ofNat, show (5 - 1) / 2 = 2 by rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, batirCosNode_five_zero,
    batirCosNode_five_one] at h
  have h5_gt : (1 : ℝ) < √5 := by
    have hsq : (1 : ℝ) ^ 2 < (√5) ^ 2 := by rw [sq_sqrt (by norm_num)]; norm_num
    nlinarith [sqrt_nonneg (5 : ℝ)]
  have hu : √((1 - (√5 + 1) / 4) / 2) = (√5 - 1) / 4 := by
    have hsq : (1 - (√5 + 1) / 4) / 2 = ((√5 - 1) / 4) ^ 2 := by
      linear_combination -(1 / 16 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [hsq, sqrt_sq (by linarith)]
  have hv : √((1 - (1 - √5) / 4) / 2) = (√5 + 1) / 4 := by
    have hsq : (1 - (1 - √5) / 4) / 2 = ((√5 + 1) / 4) ^ 2 := by
      linear_combination -(1 / 16 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [hsq, sqrt_sq (by positivity)]
  have hprod : 8 * (1 + (√5 - 1) / 4) * (1 + (√5 + 1) / 4) = 10 + 4 * √5 := by
    linear_combination (1 / 2 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hlog : 3 * log 2 + (log (1 + (√5 - 1) / 4) + log (1 + (√5 + 1) / 4)) =
      log (10 + 4 * √5) := by
    rw [← hprod, log_mul (mul_pos (by norm_num) (by linarith)).ne' (by positivity),
      log_mul (by norm_num) (by linarith), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast; ring
  rw [hu, hv] at h
  rw [h]
  linear_combination (π / 2 : ℝ) * hlog

/-- Equivalent `(72 - 32 * √5) / 5` closed form of `∫ x in 0..1, log (x ^ 10 + 1) / (x ^ 2 + 1)`. -/
theorem integral_unit_log_pow_ten_add_one_div_sq_add_one_eq_intro_three_repaired :
    (∫ x in (0 : ℝ)..1, log (x ^ 10 + 1) / (x ^ 2 + 1)) =
      -π / 4 * log ((72 - 32 * √5) / 5) + 5 * π / 4 * log 2 - 5 * catalanConstant := by
  rw [integral_unit_log_pow_ten_add_one_div_sq_add_one]
  have hpos := seventy_two_sub_thirty_two_mul_sqrt_five_div_five_pos
  have h10 : (10 + 4 * √5) ^ 2 = 180 + 80 * √5 := by
    linear_combination 16 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hprod : ((72 - 32 * √5) / 5) * (10 + 4 * √5) ^ 2 = 2 ^ 5 := by
    rw [h10]
    linear_combination -(2560 / 5 : ℝ) * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hlog : log ((72 - 32 * √5) / 5) + 2 * log (10 + 4 * √5) = 5 * log 2 := by
    have hm := congrArg log hprod
    rw [log_mul hpos.ne' (pow_pos (by positivity : 0 < 10 + 4 * √5) 2).ne', log_pow, log_pow] at hm
    push_cast at hm; linarith
  linear_combination (π / 4 : ℝ) * hlog

/-- Inequality showing `∫ x in 0..1, log (x ^ 10 + 1) / (x ^ 2 + 1)` does not equal
`-π / 2 * log ((72 - 32 * √5) / 5) - 3 * catalanConstant`. -/
theorem integral_unit_log_pow_ten_add_one_div_sq_add_one_ne_intro_three :
    (∫ x in (0 : ℝ)..1, log (x ^ 10 + 1) / (x ^ 2 + 1)) ≠
      -π / 2 * log ((72 - 32 * √5) / 5) - 3 * catalanConstant := by
  have hlhs_le : (∫ x in (0 : ℝ)..1, log (x ^ 10 + 1) / (x ^ 2 + 1)) ≤ 1 / 11 := by
    have hbound : ∀ x ∈ Icc (0 : ℝ) 1, log (x ^ 10 + 1) / (x ^ 2 + 1) ≤ x ^ 10 := fun x hx ↦ by
      have hlog : log (x ^ 10 + 1) ≤ x ^ 10 := by
        linarith [log_le_sub_one_of_pos (by positivity : 0 < x ^ 10 + 1)]
      exact (div_le_iff₀ (by positivity)).mpr
        (hlog.trans (le_mul_of_one_le_right (pow_nonneg hx.1 10) (by nlinarith [sq_nonneg x])))
    have hint := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_log_pow_two_mul_add_one_div_sq_add_one 5)
      ((continuous_pow 10).intervalIntegrable 0 1) hbound
    rw [integral_pow] at hint
    norm_num at hint ⊢
    exact hint
  have h5_gt : (2236 : ℝ) / 1000 < √5 := by
    have hsq : ((2236 : ℝ) / 1000) ^ 2 < (√5) ^ 2 := by
      rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    nlinarith [sqrt_nonneg (5 : ℝ)]
  have harg_lt : (72 - 32 * √5) / 5 < 1 / 8 := by linarith
  have hlog_lt : log ((72 - 32 * √5) / 5) < -3 * log 2 := by
    have hlt := log_lt_log seventy_two_sub_thirty_two_mul_sqrt_five_div_five_pos harg_lt
    rw [show (1 / 8 : ℝ) = (2 ^ 3 : ℝ)⁻¹ by norm_num, log_inv, log_pow, Nat.cast_ofNat] at hlt
    linarith
  have hlog2_gt : (693 : ℝ) / 1000 < log 2 := by linarith [log_two_gt_d9]
  have hneg_log_gt : (2079 : ℝ) / 1000 < -log ((72 - 32 * √5) / 5) := by linarith
  have hrhs_gt : (1 : ℝ) / 10 < -π / 2 * log ((72 - 32 * √5) / 5) - 3 * catalanConstant := by
    have hmul : (3 : ℝ) / 2 * (2079 / 1000) < π / 2 * (-log ((72 - 32 * √5) / 5)) := by
      nlinarith [pi_gt_d2]
    linarith [catalanConstant_lt_one]
  linarith

/-! ### Example 11 (`q = 2` in Theorem 2.7) -/

private lemma hasSum_centralBinom_one_eighth :
    HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) * (1 / 8 : ℝ) ^ n) √2 := by
  have hs := hasSum_centralBinomHalf_mul_pow (r := 1 / 2) (by norm_num)
  refine (hs.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    field_simp [show (4 : ℝ) ^ n ≠ 0 by positivity]
    rw [mul_assoc, ← mul_pow]; norm_num
  · rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, inv_rpow zero_le_two,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, rpow_neg zero_le_two, inv_inv, sqrt_eq_rpow]

private lemma hasSum_centralBinom_div_odd_one_eighth :
    HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / (2 * (n : ℝ) + 1) * (1 / 8 : ℝ) ^ n)
      (π * √2 / 4) := by
  let g : ℕ → ℝ → ℝ := fun n y ↦
    centralBinomHalf n / (2 * (n : ℝ) + 1) * y ^ (2 * n + 1)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ centralBinomHalf n * (y ^ 2) ^ n
  have hdom : Summable fun n : ℕ ↦ (9 / 16 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg_sum : ∀ y ∈ Ioo (-3 / 4 : ℝ) (3 / 4), Summable fun n : ℕ ↦ g n y := fun y hy ↦ by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (r := 3 / 4)
      (by norm_num) (by norm_num)) fun n ↦ ?_
    have hy_abs : |y| ≤ 3 / 4 := (abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩).le
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_centralBinomHalf,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1), abs_pow]
    have hdiv_le : centralBinomHalf n / (2 * (n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [centralBinomHalf_le_one n, Nat.cast_nonneg (α := ℝ) n]
    have hpow_le : |y| ^ (2 * n + 1) ≤ (3 / 4 : ℝ) ^ n :=
      (pow_le_pow_left₀ (abs_nonneg y) hy_abs (2 * n + 1)).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    calc centralBinomHalf n / (2 * (n : ℝ) + 1) * |y| ^ (2 * n + 1)
        ≤ 1 * (3 / 4 : ℝ) ^ n := mul_le_mul hdiv_le hpow_le (by positivity) zero_le_one
      _ = (3 / 4 : ℝ) ^ n := one_mul _
  have hd_diff : ∀ y ∈ Ioo (-3 / 4 : ℝ) (3 / 4),
      HasDerivAt ((fun z ↦ ∑' n : ℕ, g n z) - arcsin) 0 y := fun y hy ↦ by
    have hy2_lt : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    have hd_ser := hasDerivAt_tsum_of_isPreconnected hdom isOpen_Ioo isPreconnected_Ioo
      (g := g) (g' := g')
      (fun n z _ ↦ by
        refine ((hasDerivAt_pow (2 * n + 1) z).const_mul
          (centralBinomHalf n / (2 * (n : ℝ) + 1))).congr_deriv ?_
        rw [Nat.add_sub_cancel, pow_mul, show ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 by
          push_cast; ring]
        field_simp [show 2 * (n : ℝ) + 1 ≠ 0 by positivity]; rfl)
      (fun n z hz ↦ by
        have hz2 : z ^ 2 ≤ 9 / 16 := by nlinarith [hz.1, hz.2]
        rw [Real.norm_eq_abs, abs_mul, abs_centralBinomHalf, abs_pow, abs_of_nonneg (sq_nonneg z)]
        calc centralBinomHalf n * (z ^ 2) ^ n
            ≤ 1 * (9 / 16 : ℝ) ^ n := mul_le_mul (centralBinomHalf_le_one n)
              (pow_le_pow_left₀ (sq_nonneg z) hz2 n) (pow_nonneg (sq_nonneg z) n) zero_le_one
          _ = (9 / 16 : ℝ) ^ n := one_mul _)
      (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-3 / 4) (3 / 4))
      (hg_sum 0 ⟨by norm_num, by norm_num⟩) hy
    have htsum_eq : (∑' n : ℕ, g' n y) = (√(1 - y ^ 2))⁻¹ := by
      rw [(hasSum_centralBinomHalf_mul_pow (r := y ^ 2)
        (by rw [abs_of_nonneg (sq_nonneg y)]; exact hy2_lt)).tsum_eq,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, rpow_neg (by linarith), ← sqrt_eq_rpow]
    rw [htsum_eq] at hd_ser
    simpa using hd_ser.sub (hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2]))
  have hx_mem : √2 / 2 ∈ Ioo (-3 / 4 : ℝ) (3 / 4) := by
    refine ⟨by linarith [sqrt_nonneg (2 : ℝ)], ?_⟩
    have hsq : (√2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [sq_sqrt zero_le_two]; norm_num
    nlinarith [sqrt_nonneg (2 : ℝ)]
  have heq := isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
    (fun y hy ↦ (hd_diff y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hd_diff y hy).hasFDerivAt.fderiv.trans (by ext; simp))
    hx_mem (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-3 / 4) (3 / 4))
  simp only [Pi.sub_apply] at heq
  have hg0 : (∑' n : ℕ, g n 0) = 0 := by
    simp [g]
  rw [hg0, arcsin_zero, sub_zero] at heq
  have harcsin : arcsin (√2 / 2) = π / 4 := by
    rw [← sin_pi_div_four]
    exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have hval : (∑' n : ℕ, g n (√2 / 2)) = π / 4 := by linarith
  have hs0 : HasSum (fun n : ℕ ↦ g n (√2 / 2)) (π / 4) :=
    hval ▸ (hg_sum (√2 / 2) hx_mem).hasSum
  have hs := hs0.mul_left √2
  rw [show √2 * (π / 4) = π * √2 / 4 by ring] at hs
  refine hs.congr_fun fun n ↦ ?_
  dsimp [g]
  rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_succ, pow_mul,
    show (√2 / 2) ^ 2 = 1 / 2 by rw [div_pow, sq_sqrt zero_le_two]; norm_num]
  have h8 : (1 / 8 : ℝ) ^ n = (1 / 4 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  rw [h8, one_div_pow]
  field_simp [show (4 : ℝ) ^ n ≠ 0 by positivity, show 2 * (n : ℝ) + 1 ≠ 0 by positivity]
  ring_nf; rw [sq_sqrt zero_le_two]

/-- Interval integrability of `(x ^ 2 + 1) * log (x ^ 2 + 1) / (x ^ 4 + 1)` on `[0, 1]`. -/
theorem intervalIntegrable_sq_add_one_mul_log_sq_add_one_div_pow_four_add_one :
    IntervalIntegrable
      (fun x : ℝ ↦ (x ^ 2 + 1) * log (x ^ 2 + 1) / (x ^ 4 + 1)) volume 0 1 := by
  refine (intervalIntegrable_rpow_two_mul_log_div_rpow_two_mul_add_one
    (q := 2) (by norm_num)).congr fun x _ ↦ ?_
  rw [show (2 : ℝ) * 2 - 2 = 2 by norm_num, rpow_two,
    show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ 2 + 1) * log (x ^ 2 + 1) / (x ^ 4 + 1)`. -/
theorem integral_unit_sq_add_one_mul_log_sq_add_one_div_pow_four_add_one :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ 2 + 1) / (x ^ 4 + 1)) =
      1 / 32 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) - π ^ 2 * √2 / 16 +
        π * √2 / 4 * log (2 + √2) := by
  have hthm := integral_unit_rpow_two_mul_log_div_rpow_two_mul_add_one (q := 2) (by norm_num)
  have hlhs : (∫ x in (0 : ℝ)..1,
      (x ^ (2 * (2 : ℝ) - 2) + 1) * log (x ^ (2 : ℝ) + 1) / (x ^ (2 * (2 : ℝ)) + 1)) =
      ∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ 2 + 1) / (x ^ 4 + 1) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [show 2 * (2 : ℝ) - 2 = 2 by norm_num, rpow_two,
        show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hlhs, show (1 : ℝ) / (16 * 2) = 1 / 32 by norm_num,
    show (4 * (2 : ℝ) - 1) / (4 * 2) = 7 / 8 by norm_num,
    show (2 * (2 : ℝ) - 1) / (4 * 2) = 3 / 8 by norm_num] at hthm
  have hterm : ∀ n : ℕ,
      (2 : ℝ) ^ n * Gamma ((n : ℝ) + 2 - 1 / 2) * Gamma ((n : ℝ) + 1 / 2) /
          ((2 * n + 1).factorial : ℝ) *
          (digamma ((n : ℝ) + 2 - 1 / 2) - digamma (2 * (n : ℝ) + 2)) =
        π / 2 * (((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) *
            (1 / 8 : ℝ) ^ n -
          2 * log 2 * (((2 * n).choose n : ℝ) * (1 / 8 : ℝ) ^ n) +
          ((2 * n).choose n : ℝ) / (2 * (n : ℝ) + 1) * (1 / 8 : ℝ) ^ n) := fun n ↦ by
    have hgam : (2 : ℝ) ^ n * Gamma ((n : ℝ) + 2 - 1 / 2) * Gamma ((n : ℝ) + 1 / 2) /
        ((2 * n + 1).factorial : ℝ) = π / 2 * ((2 * n).choose n : ℝ) * (1 / 8 : ℝ) ^ n := by
      have hchoose := congrArg (Nat.cast (R := ℝ))
        (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
      rw [show 2 * n - n = n by omega] at hchoose
      push_cast at hchoose
      rw [show (n : ℝ) + 2 - 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
        Gamma_add_one (by positivity), Gamma_nat_add_one_half n, Nat.factorial_succ (2 * n),
        Nat.cast_mul, show ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 by push_cast; ring,
        one_div_pow, show (8 : ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h2fac_ne : ((2 * n).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
      field_simp [hfac_ne, h2fac_ne, show 2 * (n : ℝ) + 1 ≠ 0 by positivity,
        show (2 : ℝ) ^ n ≠ 0 by positivity, show (4 : ℝ) ^ n ≠ 0 by positivity]
      rw [← hchoose, sq_sqrt pi_pos.le,
        show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul', pow_mul]; norm_num]
      ring
    have hdig : digamma ((n : ℝ) + 2 - 1 / 2) - digamma (2 * (n : ℝ) + 2) =
        ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) - 2 * log 2 + 1 / (2 * (n : ℝ) + 1) := by
      have h1 := digamma_nat_add_one_eq 0
      simp only [Nat.cast_zero, zero_add, harmonic_zero, Rat.cast_zero, add_zero] at h1
      have hd12 : digamma (1 / 2) + eulerMascheroniConstant = -2 * log 2 := by
        linarith [digamma_one_half_sub_one, h1]
      rw [show (n : ℝ) + 2 - 1 / 2 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        digamma_nat_add_one_half (n + 1),
        show 2 * (n : ℝ) + 2 = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        digamma_nat_add_one_eq (2 * n + 1), show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n]
      push_cast
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show 2 * (n : ℝ) + 1 ≠ 0 by positivity,
        show 2 * (n : ℝ) + 1 + 1 ≠ 0 by positivity]
      linear_combination (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 2) * hd12
    rw [hgam, hdig]; ring
  have hs_harm := hasSum_centralBinom_mul_harmonic_sub_mul_pow
    (x := 1 / 8) (by norm_num : |(1 / 8 : ℝ)| < 1 / 4)
  rw [show 1 - 4 * (1 / 8 : ℝ) = 1 / 2 by norm_num, sqrt_one_half_eq] at hs_harm
  have hs_comb := ((hs_harm.sub (hasSum_centralBinom_one_eighth.mul_left (2 * log 2))).add
    hasSum_centralBinom_div_odd_one_eighth).mul_left (π / 2)
  have hQ : (∑' n : ℕ,
      (2 : ℝ) ^ n * Gamma ((n : ℝ) + 2 - 1 / 2) * Gamma ((n : ℝ) + 1 / 2) /
          ((2 * n + 1).factorial : ℝ) *
          (digamma ((n : ℝ) + 2 - 1 / 2) - digamma (2 * (n : ℝ) + 2))) =
      π ^ 2 * √2 / 8 - π * √2 / 2 * log (2 + √2) := by
    rw [(hs_comb.congr_fun fun n ↦ hterm n).tsum_eq]
    have hinv : -1 / (√2 / 2) = -√2 := by
      rw [div_eq_iff (by positivity)]
      ring_nf; rw [sq_sqrt zero_le_two]; ring
    have hlog : log ((1 + √2 / 2) / 2) = log (2 + √2) - 2 * log 2 := by
      rw [show (1 + √2 / 2) / 2 = (2 + √2) / 2 ^ 2 by ring,
        log_div (by positivity) (by norm_num), log_pow]
      push_cast; ring
    rw [hinv, hlog]; ring
  rw [hQ] at hthm
  linarith

/-! ### Example 18 (`log (x ^ 3 + 1) / (x ^ 2 + 1)` on `(0, ∞)` and `[0, 1]`) -/

private lemma inv_image_Ioo_zero_one : (fun x : ℝ ↦ x⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
  ext t; constructor
  · rintro ⟨x, hx, rfl⟩; exact one_lt_inv_iff₀.mpr ⟨hx.1, hx.2⟩
  · intro ht
    have ht0 : (0 : ℝ) < t := by linarith [ht.out]
    exact ⟨t⁻¹, ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht.out⟩, inv_inv t⟩

private lemma integral_unit_log_add_one_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log (x + 1) / (x ^ 2 + 1)) = π / 8 * log 2 := by
  let ψ : ℝ → ℝ := fun v ↦ (1 - v) / (1 + v)
  let g : ℝ → ℝ := fun x ↦ log (x + 1) / (x ^ 2 + 1)
  have hg_cont : ContinuousOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousOn.log (continuousOn_id.add continuousOn_const)
      fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)).div
      ((continuousOn_id.pow 2).add continuousOn_const) fun x _ ↦ (by positivity : x ^ 2 + 1 ≠ 0)
  have hψ_maps : ψ '' uIcc 0 1 ⊆ uIcc 0 1 := by
    rintro _ ⟨v, hv, rfl⟩; rw [uIcc_of_le zero_le_one] at hv ⊢
    exact ⟨div_nonneg (by linarith [hv.2]) (by linarith [hv.1]),
      (div_le_one (by linarith [hv.1])).mpr (by linarith [hv.1])⟩
  have hψ_deriv : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (-2 / (1 + v) ^ 2) v := fun v hv ↦ by
    rw [uIcc_of_le zero_le_one] at hv
    exact (((hasDerivAt_id v).const_sub 1).div ((hasDerivAt_id v).const_add 1)
      (show 1 + id v ≠ 0 by dsimp; linarith [hv.1])).congr_deriv (by dsimp only [id_eq]; ring)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := ψ) (f' := fun v ↦ -2 / (1 + v) ^ 2) hψ_deriv
    (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun v hv ↦ pow_ne_zero 2 (by linarith [hv.1]))
    (hg_cont.mono hψ_maps)
  rw [show ψ 0 = 1 by norm_num [ψ], show ψ 1 = 0 by norm_num [ψ],
    intervalIntegral.integral_symm (0 : ℝ) 1] at hsub
  have hlhs : (∫ v in (0 : ℝ)..1, (g ∘ ψ) v * (-2 / (1 + v) ^ 2)) =
      -(∫ v in (0 : ℝ)..1, (log 2 / (v ^ 2 + 1) - log (v + 1) / (v ^ 2 + 1))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    have hv1 : 0 < 1 + v := by linarith [hv.1]
    have hψ1 : ψ v + 1 = 2 / (1 + v) := by dsimp [ψ]; field_simp [hv1.ne']; ring
    have hψ2 : (ψ v) ^ 2 + 1 = 2 * (v ^ 2 + 1) / (1 + v) ^ 2 := by
      dsimp [ψ]; field_simp [hv1.ne']; ring
    dsimp [g, Function.comp_def]
    rw [hψ1, hψ2, log_div (by norm_num) hv1.ne', show 1 + v = v + 1 by ring]
    field_simp [hv1.ne', show v + 1 ≠ 0 by linarith [hv.1], show v ^ 2 + 1 ≠ 0 by positivity]
  have hint_c : IntervalIntegrable (fun v : ℝ ↦ log 2 / (v ^ 2 + 1)) volume 0 1 :=
    (ContinuousOn.div continuousOn_const ((continuousOn_id.pow 2).add continuousOn_const)
      fun v _ ↦ (by positivity : (v : ℝ) ^ 2 + 1 ≠ 0)).intervalIntegrable
  have hint_log2 : (∫ v in (0 : ℝ)..1, log 2 / (v ^ 2 + 1)) = π / 4 * log 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ log 2 * arctan v)
      (fun v _ ↦ ((hasDerivAt_arctan v).const_mul (log 2)).congr_deriv
        (by field_simp [show 1 + v ^ 2 ≠ 0 by positivity]; ring))
      hint_c, arctan_one, arctan_zero]; ring
  rw [hlhs, intervalIntegral.integral_sub hint_c hg_cont.intervalIntegrable, hint_log2] at hsub
  change -(π / 4 * log 2 - ∫ x in (0 : ℝ)..1, log (x + 1) / (x ^ 2 + 1)) =
    -∫ x in (0 : ℝ)..1, log (x + 1) / (x ^ 2 + 1) at hsub
  linarith

private lemma integrableOn_and_integral_Ioi_piece1 :
    IntegrableOn (fun t : ℝ ↦ (log (t + 1) - 1 / 2 * log (t ^ 2 + 1)) / (t ^ 2 + 1)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), (log (t + 1) - 1 / 2 * log (t ^ 2 + 1)) / (t ^ 2 + 1)) =
        catalanConstant - π / 4 * log 2 := by
  let h : ℝ → ℝ := fun t ↦ (log (t + 1) - 1 / 2 * log (t ^ 2 + 1)) / (t ^ 2 + 1)
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    ((ContinuousOn.log (continuousOn_id.add continuousOn_const)
      fun t ht ↦ (by linarith [ht.1] : t + 1 ≠ 0)).sub
      (continuousOn_const.mul (ContinuousOn.log ((continuousOn_id.pow 2).add continuousOn_const)
        fun t _ ↦ (by positivity : t ^ 2 + 1 ≠ 0)))).div
      ((continuousOn_id.pow 2).add continuousOn_const) fun t _ ↦ (by positivity : t ^ 2 + 1 ≠ 0)
  have hinv_eq : ∀ x ∈ Ioo (0 : ℝ) 1, |-(x ^ 2)⁻¹| • h x⁻¹ = h x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hx0 2))]; dsimp [h]
    have h1 : x⁻¹ + 1 = (x + 1) / x := by field_simp [hx0.ne']; ring
    have h2 : (x⁻¹) ^ 2 + 1 = (x ^ 2 + 1) / x ^ 2 := by field_simp [hx0.ne']; ring
    rw [h1, h2, log_div (by positivity) hx0.ne',
      log_div (by positivity) (pow_ne_zero 2 hx0.ne'), log_pow, Nat.cast_ofNat]
    field_simp [hx0.ne', show x ^ 2 + 1 ≠ 0 by positivity]; ring
  have hinj : InjOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) := fun _ _ _ _ e ↦ inv_injective e
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) (Ioo 0 1) x :=
    fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt
  have hh_Ioo : IntegrableOn h (Ioo 0 1) := hh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hh_Ioc : IntegrableOn h (Ioc 0 1) := hh_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hh_Ioi1 : IntegrableOn h (Ioi 1) := by
    rw [← inv_image_Ioo_zero_one,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj]
    exact hh_Ioo.congr_fun (fun x hx ↦ (hinv_eq x hx).symm) measurableSet_Ioo
  have hh_Ioi0 : IntegrableOn h (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hh_Ioc.union hh_Ioi1
  have hint_Ioi1 : (∫ t in Ioi (1 : ℝ), h t) = ∫ x in (0 : ℝ)..1, h x := by
    rw [← inv_image_Ioo_zero_one,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj,
      setIntegral_congr_fun measurableSet_Ioo hinv_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hint_Ioi0 : (∫ t in Ioi (0 : ℝ), h t) = 2 * ∫ x in (0 : ℝ)..1, h x := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hh_Ioc hh_Ioi1,
      ← intervalIntegral.integral_of_le zero_le_one, hint_Ioi1]; ring
  have hint_unit : (∫ x in (0 : ℝ)..1, h x) = catalanConstant / 2 - π / 8 * log 2 := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ log (x + 1) / (x ^ 2 + 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact (ContinuousOn.log (continuousOn_id.add continuousOn_const)
        fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)).div
        ((continuousOn_id.pow 2).add continuousOn_const) fun x _ ↦ (by positivity : x ^ 2 + 1 ≠ 0)
    have h2 : IntervalIntegrable (fun x : ℝ ↦ 1 / 2 * (log (x ^ 2 + 1) / (x ^ 2 + 1))) volume 0 1 :=
      (intervalIntegrable_log_pow_two_mul_add_one_div_sq_add_one 1).const_mul (1 / 2)
    rw [show (∫ x in (0 : ℝ)..1, h x) = ∫ x in (0 : ℝ)..1,
          (log (x + 1) / (x ^ 2 + 1) - 1 / 2 * (log (x ^ 2 + 1) / (x ^ 2 + 1))) from
        intervalIntegral.integral_congr fun x _ ↦ by dsimp [h]; ring,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      integral_unit_log_add_one_div_sq_add_one, integral_unit_log_pow_two_add_one_div_sq_add_one]
    ring
  exact ⟨hh_Ioi0, by rw [hint_Ioi0, hint_unit]; ring⟩

private noncomputable def batirQuadParamJ (β : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (log (t ^ 2 - 2 * sin β * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1)

private lemma batirQuad_bounds {β t : ℝ} (hβ : |sin β| ≤ 7 / 8) (ht : 0 ≤ t) :
    1 / 8 * (t ^ 2 + 1) ≤ t ^ 2 - 2 * sin β * t + 1 ∧
      t ^ 2 - 2 * sin β * t + 1 ≤ 2 * (t ^ 2 + 1) := by
  have h1 : |2 * sin β * t| ≤ 7 / 8 * (t ^ 2 + 1) := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg ht]
    have h2t : 2 * t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
    nlinarith [abs_nonneg (sin β)]
  have hpos : (0 : ℝ) < t ^ 2 + 1 := by positivity
  exact ⟨by linarith [(abs_le.mp h1).2], by linarith [(abs_le.mp h1).1]⟩

private lemma batirQuadParamJ_integrand_bound {β t : ℝ} (hβ : |sin β| ≤ 7 / 8) (ht : 0 ≤ t) :
    |(log (t ^ 2 - 2 * sin β * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1)| ≤
      log 8 / (t ^ 2 + 1) := by
  have hb := batirQuad_bounds hβ ht
  have hd_pos : (0 : ℝ) < t ^ 2 + 1 := by positivity
  have hq_pos : 0 < t ^ 2 - 2 * sin β * t + 1 := by linarith [hb.1]
  rw [← log_div hq_pos.ne' hd_pos.ne', abs_div, abs_of_pos hd_pos]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) hd_pos.le
  · rw [← log_inv, ← one_div]
    exact log_le_log (by norm_num) ((le_div_iff₀ hd_pos).mpr hb.1)
  · exact log_le_log (div_pos hq_pos hd_pos) ((div_le_iff₀ hd_pos).mpr (by linarith [hb.2]))

private lemma sin_abs_le_seven_eighths {β : ℝ} (hβ : β ∈ Icc (-1 / 2 : ℝ) (π / 3)) :
    |sin β| ≤ 7 / 8 := by
  rcases le_or_gt 0 β with h0 | h0
  · rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hβ.2, pi_pos]))]
    have hmono := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_pos]) hβ.2
    rw [sin_pi_div_three] at hmono
    have hsqrt3 : √3 / 2 ≤ 7 / 8 := by
      have hsq : (√3) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by rw [sq_sqrt (by norm_num)]; norm_num
      nlinarith [sqrt_nonneg 3]
    linarith
  · rw [abs_of_nonpos (by
      have := sin_pos_of_pos_of_lt_pi (neg_pos.mpr h0) (by linarith [hβ.1, pi_gt_three])
      rw [sin_neg] at this; linarith), ← sin_neg]
    exact (sin_le (by linarith)).trans (by linarith [hβ.1])

private lemma integrableOn_batirQuadParamJ {β : ℝ} (hβ : β ∈ Icc (-1 / 2 : ℝ) (π / 3)) :
    IntegrableOn
      (fun t : ℝ ↦ (log (t ^ 2 - 2 * sin β * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1)) (Ioi 0) := by
  have hbound_int : IntegrableOn (fun t : ℝ ↦ log 8 / (t ^ 2 + 1)) (Ioi 0) :=
    ((integrable_inv_one_add_sq.const_mul (log 8)).integrableOn (s := Ioi 0)).congr_fun
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (log (t ^ 2 - 2 * sin β * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1)) (Ioi 0) := by
    have hq_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2 - 2 * sin β * t + 1) (Ioi 0) :=
      ((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id)).add continuousOn_const
    refine ((ContinuousOn.log hq_cont fun t ht ↦ ?_).sub
      (ContinuousOn.log ((continuousOn_id.pow 2).add continuousOn_const)
        fun t _ ↦ (by positivity : t ^ 2 + 1 ≠ 0))).div
      ((continuousOn_id.pow 2).add continuousOn_const) fun t _ ↦ (by positivity : t ^ 2 + 1 ≠ 0)
    have hb := (batirQuad_bounds (sin_abs_le_seven_eighths hβ) ht.out.le).1
    linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]
  refine hbound_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  exact batirQuadParamJ_integrand_bound (sin_abs_le_seven_eighths hβ) ht.out.le

private lemma continuousOn_batirQuadParamJ : ContinuousOn batirQuadParamJ (Icc 0 (π / 6)) := by
  let S : Set ℝ := Icc (-1 / 2) (π / 3)
  let F : S → ℝ → ℝ := fun β t ↦
    (log (t ^ 2 - 2 * sin β.1 * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1)
  have hbound_int : Integrable (fun t : ℝ ↦ log 8 / (t ^ 2 + 1)) (volume.restrict (Ioi 0)) :=
    ((integrable_inv_one_add_sq.const_mul (log 8)).integrableOn (s := Ioi 0)).congr_fun
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hcont_S : Continuous fun β : S ↦ ∫ t in Ioi (0 : ℝ), F β t := by
    refine continuous_of_dominated
      (fun β ↦ (integrableOn_batirQuadParamJ β.2).aestronglyMeasurable)
      (fun β ↦ (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        rw [Real.norm_eq_abs]
        exact batirQuadParamJ_integrand_bound (sin_abs_le_seven_eighths β.2) ht.out.le)
      hbound_int ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have hq : Continuous fun β : S ↦ t ^ 2 - 2 * sin β.1 * t + 1 :=
      (continuous_const.sub ((continuous_const.mul (continuous_sin.comp continuous_subtype_val)).mul
        continuous_const)).add continuous_const
    exact ((hq.log fun β ↦ by
      have hb := (batirQuad_bounds (sin_abs_le_seven_eighths β.2) ht.out.le).1
      linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]).sub continuous_const).div_const _
  have hS : ContinuousOn batirQuadParamJ S := continuousOn_iff_continuous_domRestrict.mpr hcont_S
  exact hS.mono fun β hβ ↦ ⟨by linarith [hβ.1], by linarith [hβ.2, pi_pos]⟩

private lemma hasDerivAt_batirQuadParamJ {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) (π / 6)) :
    HasDerivAt batirQuadParamJ (-π / 2 * tan (β / 2) - β / sin β) β := by
  let F : ℝ → ℝ → ℝ := fun x t ↦
    (log (t ^ 2 - 2 * sin x * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1)
  let F' : ℝ → ℝ → ℝ := fun x t ↦
    -2 * t * cos x / ((t ^ 2 - 2 * sin x * t + 1) * (t ^ 2 + 1))
  let s : Set ℝ := Ioo (-1 / 2) (π / 3)
  have hβ_S : β ∈ Icc (-1 / 2 : ℝ) (π / 3) := ⟨by linarith [hβ.1], by linarith [hβ.2, pi_pos]⟩
  have hs_nhds : s ∈ 𝓝 β := isOpen_Ioo.mem_nhds ⟨by linarith [hβ.1], by linarith [hβ.2, pi_pos]⟩
  have hbound_int : Integrable (fun t : ℝ ↦ 8 / (t ^ 2 + 1)) (volume.restrict (Ioi 0)) :=
    ((integrable_inv_one_add_sq.const_mul (8 : ℝ)).integrableOn (s := Ioi 0)).congr_fun
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hF'_bound : ∀ x ∈ s, ∀ t ∈ Ioi (0 : ℝ), ‖F' x t‖ ≤ 8 / (t ^ 2 + 1) := fun x hx t ht ↦ by
    have hb := (batirQuad_bounds (sin_abs_le_seven_eighths (Ioo_subset_Icc_self hx)) ht.out.le).1
    have hq_pos : 0 < t ^ 2 - 2 * sin x * t + 1 := by
      linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]
    have ht_pos : (0 : ℝ) < t := ht.out
    rw [Real.norm_eq_abs]; dsimp [F']
    rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos ht_pos,
      abs_of_pos (mul_pos hq_pos (by positivity))]
    have hnum : 2 * t * |cos x| ≤ t ^ 2 + 1 := by
      have h2t : 2 * t ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (t - 1)]
      have hle1 : 2 * t * |cos x| ≤ 2 * t * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one x) (by positivity)
      linarith
    rw [div_le_div_iff₀ (mul_pos hq_pos (by positivity)) (by positivity)]
    nlinarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]
  have hF'_cont : ContinuousOn (F' β) (Ioi 0) := by
    have hq_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2 - 2 * sin β * t + 1) (Ioi 0) :=
      ((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id)).add continuousOn_const
    refine ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div
      (hq_cont.mul ((continuousOn_id.pow 2).add continuousOn_const)) fun t ht ↦ ?_
    have hb := (batirQuad_bounds (sin_abs_le_seven_eighths hβ_S) ht.out.le).1
    exact mul_ne_zero (by linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]) (by positivity)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F') (x₀ := β) (s := s)
    (bound := fun t ↦ 8 / (t ^ 2 + 1)) hs_nhds
    (Filter.eventually_of_mem hs_nhds fun x hx ↦
      (integrableOn_batirQuadParamJ (Ioo_subset_Icc_self hx)).aestronglyMeasurable)
    (integrableOn_batirQuadParamJ hβ_S)
    (hF'_cont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht x hx ↦ hF'_bound x hx t ht)
    hbound_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht x hx ↦ by
      have hb := (batirQuad_bounds (sin_abs_le_seven_eighths (Ioo_subset_Icc_self hx)) ht.out.le).1
      have hq_pos : 0 < t ^ 2 - 2 * sin x * t + 1 := by
        linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]
      have hd_q : HasDerivAt (fun y : ℝ ↦ t ^ 2 - 2 * sin y * t + 1) (-2 * t * cos x) x :=
        ((((hasDerivAt_sin x).const_mul 2).mul_const t).const_sub (t ^ 2) |>.add_const 1)
          |>.congr_deriv (by ring)
      exact (((hd_q.log hq_pos.ne').sub_const (log (t ^ 2 + 1))).div_const (t ^ 2 + 1)).congr_deriv
        (by dsimp [F']; rw [div_div]))).2
  have hsin_pos : 0 < sin β := sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, pi_pos])
  have hcos_pos : 0 < cos β :=
    cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], by linarith [hβ.2, pi_pos]⟩
  have hpf : ∀ t ∈ Ioi (0 : ℝ),
      F' β t = (cos β / sin β) * (1 / (t ^ 2 + 1) - 1 / (t ^ 2 - 2 * sin β * t + 1)) :=
    fun t ht ↦ by
    have hb := (batirQuad_bounds (sin_abs_le_seven_eighths hβ_S) ht.out.le).1
    have hq_ne : t ^ 2 - 2 * sin β * t + 1 ≠ 0 := by
      linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]
    have hd_ne : t ^ 2 + 1 ≠ 0 := by positivity
    dsimp [F']
    rw [div_sub_div _ _ hd_ne hq_ne, mul_div_mul_comm]
    field_simp [hsin_pos.ne', hd_ne, hq_ne]; ring
  have hint1_int : IntegrableOn (fun t : ℝ ↦ 1 / (t ^ 2 + 1)) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
  have hint1 : (∫ t in Ioi (0 : ℝ), 1 / (t ^ 2 + 1)) = π / 2 := by
    rw [show (∫ t in Ioi (0 : ℝ), 1 / (t ^ 2 + 1)) = ∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹ from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring,
      integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]
  have hint2_int : IntegrableOn (fun t : ℝ ↦ 1 / (t ^ 2 - 2 * sin β * t + 1)) (Ioi 0) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (t ^ 2 - 2 * sin β * t + 1)) (Ioi 0) :=
      continuousOn_const.div
        (((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id)).add
          continuousOn_const) fun t ht ↦ by
        have hb := (batirQuad_bounds (sin_abs_le_seven_eighths hβ_S) ht.out.le).1
        linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]
    refine hbound_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hb := (batirQuad_bounds (sin_abs_le_seven_eighths hβ_S) ht.out.le).1
    have hq_pos : 0 < t ^ 2 - 2 * sin β * t + 1 := by
      linarith [show (0 : ℝ) < t ^ 2 + 1 by positivity]
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hq_pos),
      div_le_div_iff₀ hq_pos (by positivity)]
    linarith
  have hint2 : (∫ t in Ioi (0 : ℝ), 1 / (t ^ 2 - 2 * sin β * t + 1)) = (π / 2 + β) / cos β := by
    have hlim : Tendsto (fun t : ℝ ↦ arctan ((t - sin β) / cos β) / cos β) atTop
        (𝓝 ((π / 2) / cos β)) :=
      ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hcos_pos)).div_const (cos β)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := 0) (f := fun t : ℝ ↦ arctan ((t - sin β) / cos β) / cos β)
      (f' := fun t : ℝ ↦ 1 / (t ^ 2 - 2 * sin β * t + 1))
      (fun t _ ↦ by
        have hd := ((((hasDerivAt_id t).sub_const (sin β)).div_const (cos β)).arctan).div_const
          (cos β)
        refine hd.congr_deriv ?_
        dsimp only [id_eq]
        have hcs : sin β ^ 2 + cos β ^ 2 = 1 := sin_sq_add_cos_sq β
        have hq_eq : 1 + ((t - sin β) / cos β) ^ 2 = (t ^ 2 - 2 * sin β * t + 1) / cos β ^ 2 := by
          field_simp [hcos_pos.ne']; linear_combination hcs
        have hq_ne : t ^ 2 - 2 * sin β * t + 1 ≠ 0 := by
          nlinarith [sq_nonneg (t - sin β), hcs, sq_pos_of_pos hcos_pos]
        rw [hq_eq]; field_simp [hcos_pos.ne', hq_ne])
      hint2_int hlim
    have hat0 : arctan ((0 - sin β) / cos β) = -β := by
      rw [zero_sub, neg_div, ← tan_eq_sin_div_cos, arctan_neg,
        arctan_tan (by linarith [hβ.1, pi_pos]) (by linarith [hβ.2, pi_pos])]
    rw [hftc, hat0]; ring
  refine hderiv.congr_deriv ?_
  rw [setIntegral_congr_fun measurableSet_Ioi hpf, integral_const_mul,
    integral_sub hint1_int hint2_int, hint1, hint2]
  have hhalf_sin : sin β = 2 * sin (β / 2) * cos (β / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using sin_two_mul (β / 2)
  have hhalf_cos : cos β = 1 - 2 * sin (β / 2) ^ 2 := by
    have hc := cos_two_mul (β / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at hc
    linarith [sin_sq_add_cos_sq (β / 2)]
  have hcos_half_ne : cos (β / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], by linarith [hβ.2, pi_pos]⟩).ne'
  have htrig : cos β / sin β * (π / 2 - π / 2 / cos β) = -π / 2 * tan (β / 2) := by
    rw [tan_eq_sin_div_cos, hhalf_sin, hhalf_cos]
    have hsin_h : sin (β / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, pi_pos])).ne'
    have hc_ne : 1 - 2 * sin (β / 2) ^ 2 ≠ 0 := by rw [← hhalf_cos]; exact hcos_pos.ne'
    field_simp [hsin_h, hcos_half_ne, hc_ne]; ring
  have hrem : cos β / sin β * (π / 2 - (π / 2 + β) / cos β) =
      cos β / sin β * (π / 2 - π / 2 / cos β) - β / sin β := by
    field_simp [hsin_pos.ne', hcos_pos.ne']; ring
  rw [hrem, htrig]

private lemma log_tan_half_eq_sub_log_sin {u : ℝ} (hu0 : 0 < u) (hu1 : u < π) :
    log (tan (u / 2)) = log |2 * sin (u / 2)| - log |2 * sin ((π - u) / 2)| := by
  have hs : 0 < sin (u / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos (u / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsin_pi : sin ((π - u) / 2) = cos (u / 2) := by
    rw [show (π - u) / 2 = π / 2 - u / 2 by ring, sin_pi_div_two_sub]
  rw [hsin_pi, abs_of_pos (by positivity), abs_of_pos (by positivity),
    ← log_div (by positivity) (by positivity),
    show 2 * sin (u / 2) / (2 * cos (u / 2)) = tan (u / 2) by
      rw [tan_eq_sin_div_cos]; field_simp [hc.ne']]

private lemma intervalIntegrable_log_tan_half {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) (π / 6)) :
    IntervalIntegrable (fun u : ℝ ↦ log (tan (u / 2))) volume 0 β := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ log |2 * sin (u / 2)|) volume 0 β := by
    simpa using intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 β
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ log |2 * sin ((π - u) / 2)|) volume 0 β := by
    have h := intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 (π - β) π
    simp only [pow_zero, one_mul, pow_one] at h
    have hcomp := h.comp_sub_left π
    rw [show π - (π - β) = β by ring, show π - π = 0 by ring] at hcomp; exact hcomp.symm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hβ.1]
  have hsub := ((hint1.sub hint2).def'); rw [uIoc_of_le hβ.1] at hsub
  exact (hsub.mono_set Ioo_subset_Ioc_self).congr_fun
    (fun u hu ↦ (log_tan_half_eq_sub_log_sin hu.1 (by linarith [hu.2, hβ.2, pi_pos])).symm)
    measurableSet_Ioo

private lemma integral_log_tan_half_pi_div_six :
    (∫ u in (0 : ℝ)..(π / 6), log (tan (u / 2))) = -4 / 3 * catalanConstant := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ log |2 * sin (u / 2)|) volume 0 (π / 6) := by
    simpa using intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 (π / 6)
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ log |2 * sin ((π - u) / 2)|) volume 0 (π / 6) := by
    have h := intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 (5 * π / 6) π
    simp only [pow_zero, one_mul, pow_one] at h
    have hcomp := h.comp_sub_left π
    rw [show π - 5 * π / 6 = π / 6 by ring, show π - π = 0 by ring] at hcomp; exact hcomp.symm
  have hcongr : (∫ u in (0 : ℝ)..(π / 6), log (tan (u / 2))) =
      ∫ u in (0 : ℝ)..(π / 6), (log |2 * sin (u / 2)| - log |2 * sin ((π - u) / 2)|) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo
      fun u hu ↦ log_tan_half_eq_sub_log_sin hu.1 (by linarith [hu.2, pi_pos])
  rw [hcongr, intervalIntegral.integral_sub hint1 hint2]
  have hI1 : (∫ u in (0 : ℝ)..(π / 6), log |2 * sin (u / 2)|) = -multipleClausen [2] (π / 6) := by
    rw [multipleClausen_two_eq_logSineBasic, logSineBasic_def, logSine_def]
    simp only [pow_zero, one_mul, show 2 - 1 - 0 = 1 by rfl, pow_one, neg_neg]
  have hI2 : (∫ u in (0 : ℝ)..(π / 6), log |2 * sin ((π - u) / 2)|) =
      multipleClausen [2] (5 * π / 6) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun v : ℝ ↦ log |2 * sin (v / 2)|) (a := 0) (b := π / 6) (d := π)
    rw [sub_zero, show π - π / 6 = 5 * π / 6 by ring] at hsub; rw [hsub]
    have hfull : (∫ v in (0 : ℝ)..π, log |2 * sin (v / 2)|) = 0 := by
      have h := logSineBasic_two_pi; rw [logSineBasic_def, logSine_def] at h
      simp only [pow_zero, one_mul, show 2 - 1 - 0 = 1 by rfl, pow_one] at h; linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (f := fun v : ℝ ↦ log |2 * sin (v / 2)|) (a := 0) (b := 5 * π / 6) (c := π)
      (by simpa using intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 (5 * π / 6))
      (by simpa using intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 (5 * π / 6) π)
    have h5 : (∫ v in (0 : ℝ)..(5 * π / 6), log |2 * sin (v / 2)|) =
        -multipleClausen [2] (5 * π / 6) := by
      rw [multipleClausen_two_eq_logSineBasic, logSineBasic_def, logSine_def]
      simp only [pow_zero, one_mul, show 2 - 1 - 0 = 1 by rfl, pow_one, neg_neg]
    linarith
  rw [hI1, hI2]; linarith [multipleClausen_two_pi_div_six_add_five_pi_div_six]

private lemma tendsto_mul_log_tan_half_zero :
    Tendsto (fun x : ℝ ↦ x * log (tan (x / 2))) (𝓝[Icc 0 (π / 6)] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x * log (x / 2)) (𝓝[Icc 0 (π / 6)] 0) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ ↦ 2 * ((x / 2) * log (x / 2))) :=
      continuous_const.mul (continuous_mul_log.comp (continuous_id.div_const 2))
    have h0 : Tendsto (fun x : ℝ ↦ 2 * ((x / 2) * log (x / 2))) (𝓝[Icc 0 (π / 6)] 0) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact h0.congr fun x ↦ by ring
  have h2 : Tendsto (fun x : ℝ ↦ x * log (tan (x / 2) / (x / 2))) (𝓝[Ioo 0 (π / 6)] 0) (𝓝 0) := by
    have hsin_r : Tendsto (fun x : ℝ ↦ sin (x / 2) / (x / 2)) (𝓝[Ioo 0 (π / 6)] 0) (𝓝 1) := by
      have hsl := (hasDerivAt_sin 0).tendsto_slope_zero.mono_left
        (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hy ↦ ne_of_gt hy))
      have hdiv : Tendsto (fun x : ℝ ↦ x / 2) (𝓝[Ioo 0 (π / 6)] 0) (𝓝[Ioi 0] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (f := fun x : ℝ ↦ x / 2)
          (by simpa using ((continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto
            |>.mono_left nhdsWithin_le_nhds)
          ((eventually_mem_nhdsWithin).mono fun x hx ↦ by change 0 < x / 2; linarith [hx.1])
      have hcomp := hsl.comp hdiv
      simp only [Function.comp_def, smul_eq_mul, zero_add, sin_zero, sub_zero, cos_zero] at hcomp
      exact hcomp.congr fun x ↦ by ring
    have hcos_r : Tendsto (fun x : ℝ ↦ cos (x / 2)) (𝓝[Ioo 0 (π / 6)] 0) (𝓝 1) := by
      have hc0 : Continuous (fun x : ℝ ↦ cos (x / 2)) :=
        continuous_cos.comp (continuous_id.div_const (2 : ℝ))
      simpa using (hc0.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hrat : Tendsto (fun x : ℝ ↦ tan (x / 2) / (x / 2)) (𝓝[Ioo 0 (π / 6)] 0) (𝓝 1) := by
      have hq := hsin_r.div hcos_r one_ne_zero
      rw [div_one] at hq
      exact hq.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [tan_eq_sin_div_cos, div_right_comm]
    have hlog : Tendsto (fun x : ℝ ↦ log (tan (x / 2) / (x / 2))) (𝓝[Ioo 0 (π / 6)] 0) (𝓝 0) := by
      simpa [log_one] using hrat.log one_ne_zero
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hlog
  have hlim_Ioo : Tendsto (fun x : ℝ ↦ x * log (tan (x / 2))) (𝓝[Ioo 0 (π / 6)] 0) (𝓝 0) := by
    have hsum := (h1.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)).add h2
    rw [add_zero] at hsum
    exact hsum.congr' ((eventually_mem_nhdsWithin).mono fun x hx ↦ by
      have ht : 0 < tan (x / 2) :=
        tan_pos_of_pos_of_lt_pi_div_two (by linarith [hx.1]) (by linarith [hx.2, pi_pos])
      rw [log_div ht.ne' (by linarith [hx.1])]; ring)
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_Ioo ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hlim_Ioo ε hε
  refine ⟨min δ (π / 6), lt_min hδ (by positivity), fun x hx hdist ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simpa using hε
  · have hx_lt : x < π / 6 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
      exact hdist.trans_le (min_le_right _ _)
    exact hball ⟨hx_pos, hx_lt⟩ (hdist.trans_le (min_le_left _ _))

private lemma batirQuadParamJ_pi_div_six :
    batirQuadParamJ (π / 6) = -4 / 3 * catalanConstant - π * log 2 + 2 * π / 3 * log (√3 + 2) := by
  let G : ℝ → ℝ := fun β ↦
    π * log (cos (β / 2)) - β * log (tan (β / 2)) + ∫ u in (0 : ℝ)..β, log (tan (u / 2))
  have hG_cont : ContinuousOn G (Icc 0 (π / 6)) := by
    have h1 : ContinuousOn (fun β : ℝ ↦ π * log (cos (β / 2))) (Icc 0 (π / 6)) :=
      continuousOn_const.mul (ContinuousOn.log
        (continuous_cos.comp (continuous_id.div_const 2)).continuousOn
        fun β hβ ↦ (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos],
          by linarith [hβ.2, pi_pos]⟩).ne')
    have h2 : ContinuousOn (fun β : ℝ ↦ β * log (tan (β / 2))) (Icc 0 (π / 6)) := by
      intro β hβ
      rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
      · simpa [ContinuousWithinAt] using tendsto_mul_log_tan_half_zero
      · have hc : 0 < cos (β / 2) :=
          cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [hβ.2, pi_pos]⟩
        have ht : 0 < tan (β / 2) :=
          tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [hβ.2, pi_pos])
        have htan_at : ContinuousAt (fun x : ℝ ↦ tan (x / 2)) β :=
          ContinuousAt.comp (g := tan) (f := fun x : ℝ ↦ x / 2)
            (continuousAt_tan.mpr hc.ne') (continuous_id.div_const (2 : ℝ)).continuousAt
        exact (continuousAt_id.mul (htan_at.log ht.ne')).continuousWithinAt
    have h3 : ContinuousOn (fun β : ℝ ↦ ∫ u in (0 : ℝ)..β, log (tan (u / 2))) (Icc 0 (π / 6)) := by
      have hcont_Icc := intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_log_tan_half ⟨by positivity, le_rfl⟩) left_mem_uIcc
      rwa [uIcc_of_le (by positivity)] at hcont_Icc
    exact (h1.sub h2).add h3
  have hG_deriv : ∀ β ∈ Ioo (0 : ℝ) (π / 6),
      HasDerivAt G (-π / 2 * tan (β / 2) - β / sin β) β := fun β hβ ↦ by
    have hs : 0 < sin (β / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, pi_pos])
    have hc : 0 < cos (β / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], by linarith [hβ.2, pi_pos]⟩
    have ht : 0 < tan (β / 2) :=
      tan_pos_of_pos_of_lt_pi_div_two (by linarith [hβ.1]) (by linarith [hβ.2, pi_pos])
    have hd_half : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) β := by
      simpa using (hasDerivAt_id β).div_const (2 : ℝ)
    have hcos_h : HasDerivAt (fun x : ℝ ↦ cos (x / 2)) (-sin (β / 2) / 2) β :=
      hd_half.cos.congr_deriv (by ring)
    have hd1 : HasDerivAt (fun x : ℝ ↦ π * log (cos (x / 2))) (-π / 2 * tan (β / 2)) β :=
      ((hcos_h.log hc.ne').const_mul π).congr_deriv
        (by rw [tan_eq_sin_div_cos]; field_simp [hc.ne'])
    have htan_h : HasDerivAt (fun x : ℝ ↦ tan (x / 2)) (1 / (2 * cos (β / 2) ^ 2)) β :=
      (HasDerivAt.comp (h₂ := tan) (h := fun x : ℝ ↦ x / 2) β (hasDerivAt_tan hc.ne')
        hd_half).congr_deriv (by field_simp [hc.ne'])
    have hd_ltan : HasDerivAt (fun x : ℝ ↦ log (tan (x / 2))) (1 / sin β) β := by
      refine (htan_h.log ht.ne').congr_deriv ?_
      have h2s : sin β = 2 * sin (β / 2) * cos (β / 2) := by
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using sin_two_mul (β / 2)
      rw [tan_eq_sin_div_cos, h2s]; field_simp [hs.ne', hc.ne']
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * log (tan (x / 2))) (log (tan (β / 2)) + β / sin β) β :=
      ((hasDerivAt_id β).mul hd_ltan).congr_deriv (by dsimp only [id_eq]; ring)
    have hd3 : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, log (tan (u / 2)))
        (log (tan (β / 2))) β := by
      have hct_on : ContinuousOn (fun u : ℝ ↦ log (tan (u / 2))) (Ioo 0 (π / 6)) := fun u hu ↦ by
        have hcu : 0 < cos (u / 2) :=
          cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], by linarith [hu.2, pi_pos]⟩
        have htu : 0 < tan (u / 2) :=
          tan_pos_of_pos_of_lt_pi_div_two (by linarith [hu.1]) (by linarith [hu.2, pi_pos])
        have htan_u : ContinuousAt (fun x : ℝ ↦ tan (x / 2)) u :=
          ContinuousAt.comp (g := tan) (f := fun x : ℝ ↦ x / 2)
            (continuousAt_tan.mpr hcu.ne') (continuous_id.div_const (2 : ℝ)).continuousAt
        exact (htan_u.log htu.ne').continuousWithinAt
      have hct : ContinuousAt (fun u : ℝ ↦ log (tan (u / 2))) β :=
        hct_on.continuousAt (isOpen_Ioo.mem_nhds hβ)
      exact intervalIntegral.integral_hasDerivAt_right
        (intervalIntegrable_log_tan_half ⟨hβ.1.le, hβ.2.le⟩)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hct_on β hβ) hct
    exact ((hd1.sub hd2).add hd3).congr_deriv (by ring)
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (f := fun β ↦ batirQuadParamJ β - G β)
    (f' := fun _ ↦ 0) (by positivity : (0 : ℝ) < π / 6)
    (continuousOn_batirQuadParamJ.sub hG_cont) fun β hβ ↦
      ((hasDerivAt_batirQuadParamJ hβ).sub (hG_deriv β hβ)).congr_deriv (sub_self _)
  have hJ_eq : batirQuadParamJ (π / 6) - batirQuadParamJ 0 = G (π / 6) - G 0 := by
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right
      (show π / 6 - 0 ≠ 0 by linarith [pi_pos])]
  have hJ0 : batirQuadParamJ 0 = 0 := by simp [batirQuadParamJ]
  have hG0 : G 0 = 0 := by simp [G]
  have hcos_sq : cos (π / 12) ^ 2 = (2 + √3) / 4 := by
    have hc := cos_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at hc; linarith
  have htan12 : tan (π / 12) = (√3 + 2)⁻¹ := by
    have hs6 := sin_two_mul (π / 12); have hc6 := cos_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, sin_pi_div_six] at hs6
    rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at hc6
    have hc12 : 0 < cos (π / 12) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h1 : sin (π / 12) * (√3 + 2) = cos (π / 12) := by
      have hsq : (2 * cos (π / 12)) * (sin (π / 12) * (√3 + 2) - cos (π / 12)) = 0 := by
        linear_combination (√3 + 2) * hs6.symm - hc6.symm
      rcases mul_eq_zero.mp hsq with h0 | h0 <;> linarith
    rw [tan_eq_sin_div_cos]
    exact eq_inv_of_mul_eq_one_left (by rw [div_mul_eq_mul_div, h1, div_self hc12.ne'])
  have hlog_cos : log (cos (π / 12)) = 1 / 2 * log (√3 + 2) - log 2 := by
    have h2l : 2 * log (cos (π / 12)) = log (√3 + 2) - 2 * log 2 := by
      rw [show (2 : ℝ) * log (cos (π / 12)) = log (cos (π / 12) ^ 2) by
            rw [log_pow]; push_cast; ring,
        hcos_sq, show 2 + √3 = √3 + 2 by ring,
        log_div (by positivity) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast; ring
    linarith
  have hG_val : G (π / 6) = -4 / 3 * catalanConstant - π * log 2 + 2 * π / 3 * log (√3 + 2) := by
    dsimp [G]
    rw [show π / 6 / 2 = π / 12 by ring, hlog_cos, htan12, log_inv,
      integral_log_tan_half_pi_div_six]; ring
  linarith

/-- Integrability of `log (x ^ 3 + 1) / (x ^ 2 + 1)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_log_cube_add_one_div_sq_add_one :
    IntegrableOn (fun x : ℝ ↦ log (x ^ 3 + 1) / (x ^ 2 + 1)) (Ioi 0) := by
  have h1 := integrableOn_and_integral_Ioi_piece1.1
  have h2 := integrableOn_batirQuadParamJ (β := π / 6) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h3 : IntegrableOn (fun t : ℝ ↦ 3 / 2 * (log (t ^ 2 + 1) / (t ^ 2 + 1))) (Ioi 0) :=
    ((integrableOn_Ioi_log_pow_two_mul_add_one_div_sq_add_one (m := 1) le_rfl).const_mul
      (3 / 2 : ℝ)).congr (Eventually.of_forall fun t ↦ by rw [show 2 * 1 = 2 by rfl])
  refine ((h1.add h2).add h3).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht.out
  have hq : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
  change (log (t + 1) - 1 / 2 * log (t ^ 2 + 1)) / (t ^ 2 + 1) +
      (log (t ^ 2 - 2 * sin (π / 6) * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1) +
      3 / 2 * (log (t ^ 2 + 1) / (t ^ 2 + 1)) = log (t ^ 3 + 1) / (t ^ 2 + 1)
  rw [sin_pi_div_six, show 2 * (1 / 2 : ℝ) * t = t by ring,
    show t ^ 3 + 1 = (t + 1) * (t ^ 2 - t + 1) by ring, log_mul (by positivity) hq.ne']
  ring

/-- Half-line evaluation `∫ x in (0, ∞), log (x ^ 3 + 1) / (x ^ 2 + 1) =
-catalanConstant / 3 + π / 4 * log 2 + 2 * π / 3 * log (√3 + 2)`. -/
theorem integral_Ioi_log_cube_add_one_div_sq_add_one :
    (∫ x in Set.Ioi (0 : ℝ), log (x ^ 3 + 1) / (x ^ 2 + 1)) =
      -catalanConstant / 3 + π / 4 * log 2 + 2 * π / 3 * log (√3 + 2) := by
  have h1 := integrableOn_and_integral_Ioi_piece1
  have h2_int := integrableOn_batirQuadParamJ (β := π / 6)
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h3_int : IntegrableOn (fun t : ℝ ↦ 3 / 2 * (log (t ^ 2 + 1) / (t ^ 2 + 1))) (Ioi 0) :=
    ((integrableOn_Ioi_log_pow_two_mul_add_one_div_sq_add_one (m := 1) le_rfl).const_mul
      (3 / 2 : ℝ)).congr (Eventually.of_forall fun t ↦ by rw [show 2 * 1 = 2 by rfl])
  have h3_val := integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_odd (m := 1) le_rfl odd_one
  simp only [Nat.cast_one, show 2 * 1 = 2 by rfl, show (1 - 1) / 2 = 0 by rfl,
    Finset.sum_range_zero, mul_zero, add_zero] at h3_val
  let p1 : ℝ → ℝ := fun t ↦ (log (t + 1) - 1 / 2 * log (t ^ 2 + 1)) / (t ^ 2 + 1)
  let p2 : ℝ → ℝ := fun t ↦ (log (t ^ 2 - 2 * sin (π / 6) * t + 1) - log (t ^ 2 + 1)) / (t ^ 2 + 1)
  let p3 : ℝ → ℝ := fun t ↦ 3 / 2 * (log (t ^ 2 + 1) / (t ^ 2 + 1))
  have hcongr : (∫ t in Ioi (0 : ℝ), log (t ^ 3 + 1) / (t ^ 2 + 1)) =
      ∫ t in Ioi (0 : ℝ), ((p1 t + p2 t) + p3 t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have ht0 : 0 < t := ht.out
      have hq : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
      dsimp [p1, p2, p3]
      rw [sin_pi_div_six, show 2 * (1 / 2 : ℝ) * t = t by ring,
        show t ^ 3 + 1 = (t + 1) * (t ^ 2 - t + 1) by ring, log_mul (by positivity) hq.ne']
      ring
  have h12 : IntegrableOn (fun t ↦ p1 t + p2 t) (Ioi 0) := h1.1.add h2_int
  rw [hcongr, integral_add h12 h3_int, integral_add h1.1 h2_int, integral_const_mul,
    h1.2, show (∫ t in Ioi (0 : ℝ), p2 t) = batirQuadParamJ (π / 6) from rfl,
    batirQuadParamJ_pi_div_six, h3_val]
  ring

/-- Interval integrability of `log (x ^ 3 + 1) / (x ^ 2 + 1)` on `[0, 1]`. -/
theorem intervalIntegrable_log_cube_add_one_div_sq_add_one :
    IntervalIntegrable (fun x : ℝ ↦ log (x ^ 3 + 1) / (x ^ 2 + 1)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
  exact (ContinuousOn.log ((continuousOn_id.pow 3).add continuousOn_const)
    fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦
      (add_pos_of_nonneg_of_pos (pow_nonneg hx.1 3) zero_lt_one).ne').div
    ((continuousOn_id.pow 2).add continuousOn_const) fun x _ ↦ (by positivity : x ^ 2 + 1 ≠ 0)

/-- Unit-interval evaluation `∫ x in 0..1, log (x ^ 3 + 1) / (x ^ 2 + 1) =
-5 / 3 * catalanConstant + π / 8 * log 2 + π / 3 * log (√3 + 2)`. -/
theorem integral_unit_log_cube_add_one_div_sq_add_one :
    (∫ x in (0 : ℝ)..1, log (x ^ 3 + 1) / (x ^ 2 + 1)) =
      -5 / 3 * catalanConstant + π / 8 * log 2 + π / 3 * log (√3 + 2) := by
  let f : ℝ → ℝ := fun x ↦ log (x ^ 3 + 1) / (x ^ 2 + 1)
  have hf_int_Ioc : IntegrableOn f (Ioc 0 1) := by
    have h := intervalIntegrable_log_cube_add_one_div_sq_add_one.def'
    rwa [uIoc_of_le zero_le_one] at h
  have hf_int_Ioi1 : IntegrableOn f (Ioi 1) :=
    integrableOn_Ioi_log_cube_add_one_div_sq_add_one.mono_set (Ioi_subset_Ioi zero_le_one)
  have hinj : InjOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) := fun _ _ _ _ e ↦ inv_injective e
  have hder : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) (Ioo 0 1) x :=
    fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt
  have hIoi1 : (∫ t in Ioi (1 : ℝ), f t) =
      (∫ x in (0 : ℝ)..1, f x) - 3 * ∫ x in (0 : ℝ)..1, log x / (x ^ 2 + 1) := by
    rw [← inv_image_Ioo_zero_one,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
    have hcongr : ∀ x ∈ Ioo (0 : ℝ) 1,
        |-(x ^ 2)⁻¹| • f x⁻¹ = f x - 3 * (log x / (x ^ 2 + 1)) := fun x hx ↦ by
      have hx0 : 0 < x := hx.1
      rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hx0 2))]; dsimp [f]
      have h1 : (x⁻¹) ^ 3 + 1 = (x ^ 3 + 1) / x ^ 3 := by field_simp [hx0.ne']; ring
      have h2 : (x⁻¹) ^ 2 + 1 = (x ^ 2 + 1) / x ^ 2 := by field_simp [hx0.ne']; ring
      rw [h1, h2, log_div (by positivity) (pow_ne_zero 3 hx0.ne'), log_pow, Nat.cast_ofNat]
      field_simp [hx0.ne', show x ^ 2 + 1 ≠ 0 by positivity]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_log_cube_add_one_div_sq_add_one
        (intervalIntegrable_log_div_sq_add_one.const_mul 3),
      intervalIntegral.integral_const_mul]
  have hsplit : (∫ x in Ioi (0 : ℝ), f x) = (∫ x in (0 : ℝ)..1, f x) + ∫ t in Ioi (1 : ℝ), f t := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hf_int_Ioc hf_int_Ioi1,
      ← intervalIntegral.integral_of_le zero_le_one]
  rw [hIoi1, integral_log_div_sq_add_one] at hsplit
  linarith [integral_Ioi_log_cube_add_one_div_sq_add_one]

end Papers.arxiv_2302_06640
