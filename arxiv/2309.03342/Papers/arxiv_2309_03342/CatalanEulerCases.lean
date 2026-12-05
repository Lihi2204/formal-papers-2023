module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "A note on a generalized
   double series", arXiv:2309.03342 (v1), https://arxiv.org/abs/2309.03342. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03342.MainTheorem

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Special-Case Hurwitz–Lerch Double Sums and Products Involving Catalan's and Euler's Constants

Formalizes the finite double summation, single summation, and finite double product evaluations in
Section 5 (Examples 5.1–5.8) of `arXiv:2309.03342v1` in terms of Catalan's constant
`Real.catalanConstant`, the Euler–Mascheroni constant `Real.eulerMascheroniConstant`, the trigamma
function `Real.polygamma 1` / `Complex.polygamma 1`, the Hurwitz–Lerch $s$-derivative
`Complex.lerchZetaDeriv`, the Gamma function, and trigonometric functions. All results are proved
under standard Lean axioms directly from `lerchZeta_double_sum`, `deriv_lerchZeta_double_sum`, and
the special-value bridges in `Papers.arxiv_2309_03342.MainTheorem`.

## Main declarations

* Trigamma and Catalan double/single sums:
  `Papers.arxiv_2309_03342.polygamma_catalan_double_sum_repaired`,
  `Papers.arxiv_2309_03342.polygamma_catalan_sum_repaired`.
* Hurwitz–Lerch $s$-derivative evaluations at $s = -1, 1, 2$:
  `Papers.arxiv_2309_03342.lerchZetaDeriv_neg_one_catalan_sum`,
  `Papers.arxiv_2309_03342.lerchZetaDeriv_one_euler_double_sum`,
  `Papers.arxiv_2309_03342.exp_lerchZetaDeriv_one_sixth_five_sixths`,
  `Papers.arxiv_2309_03342.exp_lerchZetaDeriv_one_sixth_five_sixths_cpow`,
  `Papers.arxiv_2309_03342.lerchZetaDeriv_two_catalan_double_sum`.
* Trigonometric and Hurwitz–Lerch finite double products:
  `Papers.arxiv_2309_03342.tan_cot_sec_double_prod`,
  `Papers.arxiv_2309_03342.lerchZeta_tan_double_prod`.

## Source correspondence

`amsproc-template.tex` (`arXiv:2309.03342v1`), Section 5:
* Example 5.1 (`\label{eq_catalan}`, `amsproc-template.tex:407-421`):
  `polygamma_catalan_double_sum_repaired`.
* Example 5.2 (`amsproc-template.tex:423-434`): `polygamma_catalan_sum_repaired`.
* Example 5.3 (`amsproc-template.tex:436-447`): `lerchZetaDeriv_neg_one_catalan_sum`.
* Example 5.4 (`\label{eq:euler}`, `amsproc-template.tex:449-464`):
  `lerchZetaDeriv_one_euler_double_sum`.
* Example 5.5 (`amsproc-template.tex:466-475`):
  `exp_lerchZetaDeriv_one_sixth_five_sixths`, `exp_lerchZetaDeriv_one_sixth_five_sixths_cpow`.
* Example 5.6 (`amsproc-template.tex:477-498`): `lerchZetaDeriv_two_catalan_double_sum`.
* Example 5.7 (`amsproc-template.tex:500-511`): `tan_cot_sec_double_prod`.
* Example 5.8 (`amsproc-template.tex:513-526`): `lerchZeta_tan_double_prod`.

## Formalization Notes

In `amsproc-template.tex:410` (Example 5.1, `arXiv:2309.03342v1`), the
$j$-independent term $16 C ((-1)^z - 1)$ is written inside $\sum_{j=1}^z$, which multiplies it by
$z$ for odd $z \ge 3$; `polygamma_catalan_double_sum_repaired` places $16 C ((-1)^z - 1)$ outside
$\sum_{j=1}^z$ (inside $\sum_{p=0}^n$), and `polygamma_catalan_sum_repaired` records the
corresponding $n \to \infty$ limit in Example 5.2 (`amsproc-template.tex:425-430`).
-/

public section

namespace Papers.arxiv_2309_03342

open Complex Filter Set
open scoped Nat Topology

/-! ### 1. Half-Shift Specializations and Principal-Branch Logarithm Helpers -/

private lemma two_mul_add_one_ne_zero' (z : ℕ) : 2 * (z : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (Nat.succ_pos (2 * z)).ne'

private lemma one_add_two_mul_ne_zero' (z : ℕ) : 1 + 2 * (z : ℂ) ≠ 0 := by
  rw [add_comm]; exact two_mul_add_one_ne_zero' z

private lemma pole_cond_zero_a (z : ℕ) :
    ∀ l : ℕ, (2 * (z : ℂ) + 1) * 0 + (2 * (l : ℂ) + 1) ≠ 0 := fun l ↦ by
  rw [mul_zero, zero_add]; exact two_mul_add_one_ne_zero' l

private lemma half_sub_arg_ne_zero {z j : ℕ} (hj : j ∈ Finset.Icc 1 z) :
    ∀ n : ℕ, (1 / 2 - (j : ℂ) / (2 * z + 1)) + n ≠ 0 := by
  obtain ⟨_, hjz⟩ := Finset.mem_Icc.mp hj
  have hre : 0 < (1 / 2 - (j : ℝ) / (2 * z + 1)) := by
    have hq : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
    rw [sub_pos, div_lt_iff₀ hq]
    have hjz' : (j : ℝ) ≤ z := Nat.cast_le.mpr hjz
    linarith
  intro n h0
  have hr := congrArg Complex.re h0
  rw [show (1 / 2 - (j : ℂ) / (2 * z + 1)) + (n : ℂ) =
      (((1 / 2 - (j : ℝ) / (2 * z + 1)) + n : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re, zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma half_add_arg_ne_zero (z j : ℕ) :
    ∀ n : ℕ, ((j : ℂ) / (2 * z + 1) + 1 / 2) + n ≠ 0 := by
  have hre : 0 < ((j : ℝ) / (2 * z + 1) + 1 / 2) := by positivity
  intro n h0
  have hr := congrArg Complex.re h0
  rw [show ((j : ℂ) / (2 * z + 1) + 1 / 2) + (n : ℂ) =
      ((((j : ℝ) / (2 * z + 1) + 1 / 2) + n : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re, zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma lerchZeta_double_sum_zero_a (k m : ℂ) (n z : ℕ)
    (hm_bot : -Complex.exp (2 * I * m / (2 * z + 1)) ∉ Complex.ofReal '' Set.Ici (1 : ℝ))
    (hm_step : ∀ p ≤ n,
      -Complex.exp (2 * I * m * (2 * z + 1) ^ p) ∉ Complex.ofReal '' Set.Ici (1 : ℝ)) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (2 * z + 1) ^ p) *
          Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k) (1 / 2)) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
          (Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
              (1 / 2 - (j : ℂ) / (2 * z + 1)) +
            Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) *
              Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ p)) (-k)
                ((j : ℂ) / (2 * z + 1) + 1 / 2))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ k) * Complex.exp (I * m * (2 * z + 1) ^ n) *
        Complex.lerchZeta (-Complex.exp (2 * I * m * (2 * z + 1) ^ n)) (-k) (1 / 2) -
      ((1 / (2 * (z : ℂ) + 1)) ^ k) * Complex.exp (I * m / (2 * z + 1)) *
        Complex.lerchZeta (-Complex.exp (2 * I * m / (2 * z + 1))) (-k) (1 / 2) := by
  have h := lerchZeta_double_sum k 0 m n z hm_bot hm_step (pole_cond_zero_a z)
  have hsub (j : ℕ) : (1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 =
      1 / 2 - (j : ℂ) / (2 * z + 1) := by ring
  simpa only [zero_mul, mul_zero, add_zero, zero_add, hsub] using h

private lemma lerchZeta_double_sum_zero_zero (k : ℂ) (n z : ℕ) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          Complex.lerchZeta (-1) (-k) (1 / 2)) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          (Complex.lerchZeta (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
            Complex.lerchZeta (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ k) * Complex.lerchZeta (-1) (-k) (1 / 2) -
      ((1 / (2 * (z : ℂ) + 1)) ^ k) * Complex.lerchZeta (-1) (-k) (1 / 2) := by
  have h := lerchZeta_double_sum_zero_a k 0 n z
    (by simpa using Complex.neg_one_not_mem_ofReal_Ici_one)
    (fun _ _ ↦ by simpa using Complex.neg_one_not_mem_ofReal_Ici_one)
  simpa only [mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one, one_mul] using h

private lemma deriv_lerchZeta_double_sum_zero_zero (k : ℂ) (n z : ℕ) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          (Complex.log ((2 * (z : ℂ) + 1) ^ p) * Complex.lerchZeta (-1) (-k) (1 / 2) -
            Complex.lerchZetaDeriv (-1) (-k) (1 / 2))) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          (Complex.log ((2 * (z : ℂ) + 1) ^ p) *
              (Complex.lerchZeta (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
                Complex.lerchZeta (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)) -
            (Complex.lerchZetaDeriv (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
              Complex.lerchZetaDeriv (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ k) *
        (Complex.log ((2 * (z : ℂ) + 1) ^ n) * Complex.lerchZeta (-1) (-k) (1 / 2) -
          Complex.lerchZetaDeriv (-1) (-k) (1 / 2)) -
      ((1 / (2 * (z : ℂ) + 1)) ^ k) *
        (Complex.log (1 / (2 * (z : ℂ) + 1)) * Complex.lerchZeta (-1) (-k) (1 / 2) -
          Complex.lerchZetaDeriv (-1) (-k) (1 / 2)) := by
  have h := deriv_lerchZeta_double_sum k 0 0 n z
    (by simpa using Complex.neg_one_not_mem_ofReal_Ici_one)
    (fun _ _ ↦ by simpa using Complex.neg_one_not_mem_ofReal_Ici_one)
    (pole_cond_zero_a z)
  have hsub (j : ℕ) : (1 - 2 * (j : ℂ) / (2 * z + 1)) / 2 =
      1 / 2 - (j : ℂ) / (2 * z + 1) := by ring
  simpa only [zero_mul, mul_zero, add_zero, zero_add, zero_div, Complex.exp_zero, mul_one,
    one_mul, hsub] using h

private lemma log_I_mul_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.log (I * (x : ℂ)) = (Real.log x : ℂ) + I * (Real.pi / 2) := by
  have harg : (x : ℂ).arg + I.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, Complex.arg_I, zero_add]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [mul_comm, (Complex.log_mul_eq_add_log_iff (Complex.ofReal_ne_zero.mpr hx.ne') I_ne_zero).mpr
      harg, Complex.ofReal_log hx.le, Complex.log_I]
  ring

private lemma log_neg_I_mul_ofReal_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.log (-(I * (x : ℂ))) = (Real.log x : ℂ) - I * (Real.pi / 2) := by
  have harg : (x : ℂ).arg + (-I).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, Complex.arg_neg_I, zero_add]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [show -(I * (x : ℂ)) = (x : ℂ) * (-I) by ring,
    (Complex.log_mul_eq_add_log_iff (Complex.ofReal_ne_zero.mpr hx.ne')
      (neg_ne_zero.mpr I_ne_zero)).mpr harg,
    Complex.ofReal_log hx.le, Complex.log_neg_I]
  ring

private lemma log_I_mul_odd_pow (z p : ℕ) :
    Complex.log (I * (2 * (z : ℂ) + 1) ^ p) =
      Complex.log ((2 * (z : ℂ) + 1) ^ p) + I * (Real.pi / 2) := by
  have hpos : (0 : ℝ) < (2 * (z : ℝ) + 1) ^ p := by positivity
  rw [show (2 * (z : ℂ) + 1) ^ p = (((2 * (z : ℝ) + 1) ^ p : ℝ) : ℂ) by push_cast; rfl,
    log_I_mul_ofReal_of_pos hpos, Complex.ofReal_log hpos.le]

private lemma log_I_div_odd (z : ℕ) :
    Complex.log (I / (2 * (z : ℂ) + 1)) =
      Complex.log (1 / (2 * (z : ℂ) + 1)) + I * (Real.pi / 2) := by
  have hpos : (0 : ℝ) < 1 / (2 * (z : ℝ) + 1) := by positivity
  rw [show I / (2 * (z : ℂ) + 1) = I * ((1 / (2 * (z : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
    show (1 / (2 * (z : ℂ) + 1)) = ((1 / (2 * (z : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
    log_I_mul_ofReal_of_pos hpos, Complex.ofReal_log hpos.le]

private lemma deriv_lerchZeta_double_sum_log_I (k : ℂ) (n z : ℕ) :
    (∑ p ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          (Complex.log (I * (2 * (z : ℂ) + 1) ^ p) * Complex.lerchZeta (-1) (-k) (1 / 2) -
            Complex.lerchZetaDeriv (-1) (-k) (1 / 2))) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
          (Complex.log (I * (2 * (z : ℂ) + 1) ^ p) *
              (Complex.lerchZeta (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
                Complex.lerchZeta (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)) -
            (Complex.lerchZetaDeriv (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
              Complex.lerchZetaDeriv (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)))) =
      (((2 * (z : ℂ) + 1) ^ n) ^ k) *
        (Complex.log (I * (2 * (z : ℂ) + 1) ^ n) * Complex.lerchZeta (-1) (-k) (1 / 2) -
          Complex.lerchZetaDeriv (-1) (-k) (1 / 2)) -
      ((1 / (2 * (z : ℂ) + 1)) ^ k) *
        (Complex.log (I / (2 * (z : ℂ) + 1)) * Complex.lerchZeta (-1) (-k) (1 / 2) -
          Complex.lerchZetaDeriv (-1) (-k) (1 / 2)) := by
  have hd := deriv_lerchZeta_double_sum_zero_zero k n z
  have hs := congrArg ((I * (Real.pi / 2)) * ·) (lerchZeta_double_sum_zero_zero k n z)
  rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hs
  have hcomb := congrArg₂ (· + ·) hd hs
  have hlhs1 :
      (∑ p ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
            (Complex.log (I * (2 * (z : ℂ) + 1) ^ p) * Complex.lerchZeta (-1) (-k) (1 / 2) -
              Complex.lerchZetaDeriv (-1) (-k) (1 / 2))) =
        (∑ p ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
            (Complex.log ((2 * (z : ℂ) + 1) ^ p) * Complex.lerchZeta (-1) (-k) (1 / 2) -
              Complex.lerchZetaDeriv (-1) (-k) (1 / 2))) +
          ∑ p ∈ Finset.range (n + 1), (I * (Real.pi / 2)) *
            (((-1 : ℂ) ^ (z + 1) + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
              Complex.lerchZeta (-1) (-k) (1 / 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [log_I_mul_odd_pow z p]; ring
  have hlhs2 :
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
          (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
            (Complex.log (I * (2 * (z : ℂ) + 1) ^ p) *
                (Complex.lerchZeta (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
                  Complex.lerchZeta (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)) -
              (Complex.lerchZetaDeriv (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
                Complex.lerchZetaDeriv (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)))) =
        (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
          (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
            (Complex.log ((2 * (z : ℂ) + 1) ^ p) *
                (Complex.lerchZeta (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
                  Complex.lerchZeta (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)) -
              (Complex.lerchZetaDeriv (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
                Complex.lerchZetaDeriv (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)))) +
          ∑ p ∈ Finset.range (n + 1), (I * (Real.pi / 2)) *
            ∑ j ∈ Finset.Icc 1 z,
              (-1 : ℂ) ^ (j + z + 1) * (((2 * (z : ℂ) + 1) ^ p) ^ k) *
                (Complex.lerchZeta (-1) (-k) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
                  Complex.lerchZeta (-1) (-k) ((j : ℂ) / (2 * z + 1) + 1 / 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [log_I_mul_odd_pow z p]; ring
  rw [hlhs1, hlhs2, log_I_mul_odd_pow z n, log_I_div_odd z]
  linear_combination hcomb

private lemma pow_cpow_neg_one (q : ℂ) (p : ℕ) : (q ^ p) ^ (-1 : ℂ) = q ^ (-(p : ℤ)) := by
  rw [Complex.cpow_neg_one, zpow_neg, zpow_natCast]

private lemma pow_cpow_neg_two (q : ℂ) (p : ℕ) : (q ^ p) ^ (-2 : ℂ) = q ^ (-(2 * (p : ℤ))) := by
  rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    ← pow_mul', zpow_neg, show (2 : ℤ) * (p : ℤ) = ((2 * p : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast]

private lemma one_div_cpow_neg_one (q : ℂ) : (1 / q) ^ (-1 : ℂ) = q := by
  rw [Complex.cpow_neg_one, one_div, inv_inv]

private lemma one_div_cpow_neg_two (q : ℂ) : (1 / q) ^ (-2 : ℂ) = q ^ 2 := by
  rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    one_div, inv_pow, inv_inv]

/-! ### 2. Trigamma and Catalan Constant Summations -/

private lemma lerchZeta_neg_one_two_pair_eq_polygamma {z j : ℕ} (hj : j ∈ Finset.Icc 1 z) :
    Complex.lerchZeta (-1) 2 (1 / 2 - (j : ℂ) / (2 * z + 1)) +
        Complex.lerchZeta (-1) 2 ((j : ℂ) / (2 * z + 1) + 1 / 2) =
      (Complex.polygamma 1 ((-2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)) +
        Complex.polygamma 1 ((2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)) -
        Complex.polygamma 1 ((-2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4)) -
        Complex.polygamma 1 ((2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4))) / 4 := by
  have hq := two_mul_add_one_ne_zero' z
  have hq4 : 8 * (z : ℂ) + 4 = 4 * (2 * (z : ℂ) + 1) := by ring
  rw [Complex.lerchZeta_neg_one_two_eq_polygamma (half_sub_arg_ne_zero hj),
    Complex.lerchZeta_neg_one_two_eq_polygamma (half_add_arg_ne_zero z j),
    show (1 / 2 - (j : ℂ) / (2 * z + 1)) / 2 = (-2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4) by
      rw [hq4]; field_simp [hq]; ring,
    show (1 / 2 - (j : ℂ) / (2 * z + 1) + 1) / 2 = (-2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4) by
      rw [hq4]; field_simp [hq]; ring,
    show ((j : ℂ) / (2 * z + 1) + 1 / 2) / 2 = (2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4) by
      rw [hq4]; field_simp [hq]; ring,
    show ((j : ℂ) / (2 * z + 1) + 1 / 2 + 1) / 2 = (2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4) by
      rw [hq4]; field_simp [hq]; ring]
  ring

/-- Repaired finite double summation of the trigamma function `Real.polygamma 1` in terms of
Catalan's constant `Real.catalanConstant`, placing the $j$-independent boundary summand
$16 G ((-1)^z - 1)$ outside $\sum_{j=1}^z$. -/
theorem polygamma_catalan_double_sum_repaired (n z : ℕ) :
    (∑ p ∈ Finset.range (n + 1), ((2 * (z : ℝ) + 1) ^ (-(2 * (p : ℤ)))) *
        (16 * Real.catalanConstant * ((-1 : ℝ) ^ z - 1) +
          ∑ j ∈ Finset.Icc 1 z, (-1 : ℝ) ^ (j + z) *
            (Real.polygamma 1 ((-2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) +
              Real.polygamma 1 ((2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) -
              Real.polygamma 1 ((-2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)) -
              Real.polygamma 1 ((2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4))))) =
      16 * Real.catalanConstant *
        ((2 * (z : ℝ) + 1) ^ 2 - (2 * (z : ℝ) + 1) ^ (-(2 * (n : ℤ)))) := by
  have h := congrArg ((-4 : ℂ) * ·) (lerchZeta_double_sum_zero_zero (-2) n z)
  rw [neg_neg, lerchZeta_neg_one_two_one_half, pow_cpow_neg_two, one_div_cpow_neg_two,
    mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h
  refine Complex.ofReal_inj.mp ?_
  push_cast
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (h.trans (by ring))
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · rw [pow_cpow_neg_two, pow_succ (-1 : ℂ)]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨_, hjz⟩ := Finset.mem_Icc.mp hj
    have hjz' : (j : ℝ) ≤ z := Nat.cast_le.mpr hjz
    have hd : (0 : ℝ) < 8 * (z : ℝ) + 4 := by positivity
    rw [lerchZeta_neg_one_two_pair_eq_polygamma hj, pow_cpow_neg_two, pow_succ (-1 : ℂ),
      Real.ofReal_polygamma_of_pos 1 (div_pos (by linarith) hd),
      Real.ofReal_polygamma_of_pos 1 (div_pos (by positivity) hd),
      Real.ofReal_polygamma_of_pos 1 (div_pos (by linarith) hd),
      Real.ofReal_polygamma_of_pos 1 (div_pos (by positivity) hd)]
    push_cast; ring

/-- Repaired $n \to \infty$ limit of `polygamma_catalan_double_sum_repaired` for $z \ge 1$,
expressing the alternating finite sum of four trigamma values in terms of Catalan's constant. -/
theorem polygamma_catalan_sum_repaired {z : ℕ} (hz : 1 ≤ z) :
    (∑ j ∈ Finset.Icc 1 z,
        ((2 * (z : ℝ) + 1) ^ 2 * (-1 : ℝ) ^ (j + z) / (4 * z * (z + 1))) *
          (Real.polygamma 1 ((-2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) +
            Real.polygamma 1 ((2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) -
            Real.polygamma 1 ((-2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)) -
            Real.polygamma 1 ((2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)))) =
      4 * Real.catalanConstant * (2 * (z : ℝ) + 1) ^ 2 *
        (4 * (z : ℝ) * (z + 1) + 1 - (-1 : ℝ) ^ z) / (z * (z + 1)) := by
  let q : ℝ := 2 * (z : ℝ) + 1
  let r : ℝ := (q ^ 2)⁻¹
  let S : ℝ := ∑ j ∈ Finset.Icc 1 z, (-1 : ℝ) ^ (j + z) *
    (Real.polygamma 1 ((-2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) +
      Real.polygamma 1 ((2 * (j : ℝ) + 2 * z + 1) / (8 * z + 4)) -
      Real.polygamma 1 ((-2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)) -
      Real.polygamma 1 ((2 * (j : ℝ) + 6 * z + 3) / (8 * z + 4)))
  let A : ℝ := 16 * Real.catalanConstant * ((-1 : ℝ) ^ z - 1) + S
  have hz1 : (1 : ℝ) ≤ z := Nat.one_le_cast.mpr hz
  have hzz_ne : (z : ℝ) * (z + 1) ≠ 0 := by positivity
  have hq_gt : 1 < q ^ 2 := by
    have hq3 : (3 : ℝ) ≤ q := by dsimp [q]; linarith
    nlinarith
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ hq_gt
  have hr_pow (k : ℕ) : q ^ (-(2 * (k : ℤ))) = r ^ k := by
    dsimp [r]
    rw [zpow_neg, show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, pow_mul, inv_pow]
  have hgeom : Tendsto (fun n : ℕ ↦ (∑ p ∈ Finset.range (n + 1), r ^ p) * A)
      atTop (𝓝 ((1 - r)⁻¹ * A)) :=
    (((hasSum_geometric_of_lt_one hr_nn hr_lt).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).mul_const A)
  have hrhs_lim : Tendsto (fun n : ℕ ↦ 16 * Real.catalanConstant * (q ^ 2 - r ^ n))
      atTop (𝓝 (16 * Real.catalanConstant * (q ^ 2 - 0))) :=
    ((tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt)).const_mul
      (16 * Real.catalanConstant))
  have hseq_eq : (fun n : ℕ ↦ (∑ p ∈ Finset.range (n + 1), r ^ p) * A) =
      fun n : ℕ ↦ 16 * Real.catalanConstant * (q ^ 2 - r ^ n) := by
    ext n
    rw [Finset.sum_mul]
    simpa only [q, A, S, hr_pow] using polygamma_catalan_double_sum_repaired n z
  have hlim_eq : (1 - r)⁻¹ * A = 16 * Real.catalanConstant * (q ^ 2 - 0) :=
    tendsto_nhds_unique hgeom (hseq_eq ▸ hrhs_lim)
  have hinv : (1 - r)⁻¹ = q ^ 2 / (4 * (z : ℝ) * (z + 1)) := by
    have hq_ne : q ^ 2 ≠ 0 := by positivity
    have h1r : 1 - r = 4 * (z : ℝ) * (z + 1) / q ^ 2 := by
      dsimp [r, q]; field_simp [hq_ne]; ring
    rw [h1r, inv_div]
  rw [hinv, sub_zero] at hlim_eq
  have hS : (q ^ 2 / (4 * (z : ℝ) * (z + 1))) * S =
      4 * Real.catalanConstant * q ^ 2 *
        (4 * (z : ℝ) * (z + 1) + 1 - (-1 : ℝ) ^ z) / (z * (z + 1)) := by
    dsimp [A] at hlim_eq
    field_simp [hzz_ne] at hlim_eq ⊢
    linear_combination hlim_eq
  rw [← hS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [q]; ring

/-! ### 3. Hurwitz–Lerch Parameter Derivative Sums Involving Catalan's and Euler's Constants -/

/-- Finite alternating sum of $\Phi'(-1, -1, 1/2 \mp j/(2z+1))$ in terms of Catalan's constant. -/
theorem lerchZetaDeriv_neg_one_catalan_sum (z : ℕ) :
    (∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ j *
        (Complex.lerchZetaDeriv (-1) (-1) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
          Complex.lerchZetaDeriv (-1) (-1) ((j : ℂ) / (2 * z + 1) + 1 / 2))) =
      (Real.catalanConstant : ℂ) * (-2 * (z : ℂ) + (-1 : ℂ) ^ (-(z : ℤ)) - 1) /
        (Real.pi * (2 * z + 1)) := by
  have hq := two_mul_add_one_ne_zero' z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hphi0 : Complex.lerchZeta (-1) (-1) (1 / 2) = 0 := by
    rw [Complex.lerchZeta_neg_one_snd Complex.neg_one_not_mem_ofReal_Ici_one
      (fun n ↦ by simpa using half_add_arg_ne_zero z 0 n)]
    norm_num
  have hd := deriv_lerchZeta_double_sum_zero_zero 1 0 z
  rw [zero_add, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton] at hd
  simp only [pow_zero, Complex.log_one, zero_mul, mul_zero, zero_sub,
    Complex.cpow_one, hphi0, mul_one, mul_neg] at hd
  rw [lerchZetaDeriv_neg_one_neg_one_one_half, Complex.ofReal_div] at hd
  have hsum_sign :
      (∑ j ∈ Finset.Icc 1 z,
          -((-1 : ℂ) ^ (j + z + 1) *
            (Complex.lerchZetaDeriv (-1) (-1) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
              Complex.lerchZetaDeriv (-1) (-1) ((j : ℂ) / (2 * z + 1) + 1 / 2)))) =
        (-1 : ℂ) ^ z * ∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ j *
          (Complex.lerchZetaDeriv (-1) (-1) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
            Complex.lerchZetaDeriv (-1) (-1) ((j : ℂ) / (2 * z + 1) + 1 / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, pow_add]; ring
  rw [hsum_sign, pow_succ (-1 : ℂ)] at hd
  have hsq : (-1 : ℂ) ^ z * (-1 : ℂ) ^ z = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hzpow : (-1 : ℂ) ^ (-(z : ℤ)) = (-1 : ℂ) ^ z := by
    rw [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left hsq
  rw [hzpow]
  generalize (∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ j *
      (Complex.lerchZetaDeriv (-1) (-1) (1 / 2 - (j : ℂ) / (2 * z + 1)) +
        Complex.lerchZetaDeriv (-1) (-1) ((j : ℂ) / (2 * z + 1) + 1 / 2))) = S at hd ⊢
  generalize (-1 : ℂ) ^ z = u at hd hsq ⊢
  field_simp [hq, hpi] at hd ⊢
  linear_combination u * hd -
    (S * (Real.pi : ℂ) * (2 * z + 1) + (2 * (z : ℂ) + 1) * Real.catalanConstant) * hsq

/-- Finite double summation identity involving $\Phi'(-1, 1, 1/2 \mp j/(2z+1))$, the
Euler–Mascheroni constant `Real.eulerMascheroniConstant`, $\Gamma(1/4)$, and $\Gamma(5/4)$. -/
theorem lerchZetaDeriv_one_euler_double_sum (n z : ℕ) :
    (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        2 * I * Complex.exp (I * Real.pi * ((j : ℂ) + z)) *
          ((2 * (z : ℂ) + 1) ^ (-(p : ℤ))) *
          (-Complex.lerchZetaDeriv (-1) 1 (1 / 2 - (j : ℂ) / (2 * z + 1)) -
            Complex.lerchZetaDeriv (-1) 1 ((j : ℂ) / (2 * z + 1) + 1 / 2) +
            Real.pi * (Complex.cos (Real.pi * (j : ℂ) / (2 * z + 1)))⁻¹ *
              Complex.log (I * (2 * (z : ℂ) + 1) ^ p))) -
      I * Real.pi * ((-1 : ℂ) ^ z - 1) *
        (∑ p ∈ Finset.range (n + 1), ((2 * (z : ℂ) + 1) ^ (-(p : ℤ))) *
          Complex.log (-(I * Complex.exp Real.eulerMascheroniConstant * (Real.pi : ℂ) ^ 3 *
            ((2 * (z : ℂ) + 1) ^ (-(p : ℤ)))) / (32 * Complex.Gamma (5 / 4) ^ 4))) =
      -I * Real.pi * ((2 * (z : ℂ) + 1) ^ (-(n : ℤ))) *
        ((2 * (z : ℂ) + 1) ^ (n + 1) *
          Complex.log (-(8 * I * Complex.exp Real.eulerMascheroniConstant *
            (Real.pi : ℂ) ^ 3 * (2 * (z : ℂ) + 1)) / Complex.Gamma (1 / 4) ^ 4) +
          Complex.log (32 * I * Complex.exp (-Real.eulerMascheroniConstant) *
            Complex.Gamma (5 / 4) ^ 4 * (2 * (z : ℂ) + 1) ^ n / (Real.pi : ℂ) ^ 3)) := by
  let R : ℝ := Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 / (32 * Real.Gamma (5 / 4) ^ 4)
  have hg54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg14_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hg_rel : Real.Gamma (5 / 4) = (1 / 4) * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hR_alt : 8 * Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 / Real.Gamma (1 / 4) ^ 4 =
      R := by
    dsimp [R]; rw [hg_rel]; field_simp [hg14_pos.ne']; ring
  have hc_g54 : Complex.Gamma (5 / 4) = (Real.Gamma (5 / 4) : ℂ) := by
    rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have hc_g14 : Complex.Gamma (1 / 4) = (Real.Gamma (1 / 4) : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have hd := congrArg ((-2 * I) * ·) (deriv_lerchZeta_double_sum_log_I (-1) n z)
  rw [neg_neg, Complex.lerchZeta_neg_one_one_one_half, lerchZetaDeriv_neg_one_one_one_half,
    pow_cpow_neg_one, one_div_cpow_neg_one, mul_add] at hd
  have hlog_p (p : ℕ) :
      Complex.log (-(I * Complex.exp Real.eulerMascheroniConstant * (Real.pi : ℂ) ^ 3 *
          ((2 * (z : ℂ) + 1) ^ (-(p : ℤ)))) / (32 * Complex.Gamma (5 / 4) ^ 4)) =
        (Real.log R : ℂ) - Complex.log (I * (2 * (z : ℂ) + 1) ^ p) := by
    let qp : ℝ := (2 * (z : ℝ) + 1) ^ p
    have hqp_pos : 0 < qp := by dsimp [qp]; positivity
    have harg_eq : -(I * Complex.exp Real.eulerMascheroniConstant * (Real.pi : ℂ) ^ 3 *
          ((2 * (z : ℂ) + 1) ^ (-(p : ℤ)))) / (32 * Complex.Gamma (5 / 4) ^ 4) =
        -(I * ((R / qp : ℝ) : ℂ)) := by
      rw [hc_g54, ← Complex.ofReal_exp, zpow_neg, zpow_natCast]
      dsimp [R, qp]; push_cast; ring
    rw [harg_eq, log_neg_I_mul_ofReal_of_pos (div_pos hR_pos hqp_pos),
      Real.log_div hR_pos.ne' hqp_pos.ne',
      show (2 * (z : ℂ) + 1) ^ p = (qp : ℂ) by dsimp [qp]; push_cast; rfl,
      log_I_mul_ofReal_of_pos hqp_pos]
    push_cast; ring
  have hlog_rhs1 :
      Complex.log (-(8 * I * Complex.exp Real.eulerMascheroniConstant *
          (Real.pi : ℂ) ^ 3 * (2 * (z : ℂ) + 1)) / Complex.Gamma (1 / 4) ^ 4) =
        (Real.log R : ℂ) - Complex.log (I / (2 * (z : ℂ) + 1)) := by
    let q : ℝ := 2 * (z : ℝ) + 1
    have hq_pos : 0 < q := by dsimp [q]; positivity
    have harg_eq : -(8 * I * Complex.exp Real.eulerMascheroniConstant *
          (Real.pi : ℂ) ^ 3 * (2 * (z : ℂ) + 1)) / Complex.Gamma (1 / 4) ^ 4 =
        -(I * ((R * q : ℝ) : ℂ)) := by
      rw [hc_g14, ← Complex.ofReal_exp, ← hR_alt]; dsimp [q]; push_cast; ring
    rw [harg_eq, log_neg_I_mul_ofReal_of_pos (mul_pos hR_pos hq_pos),
      Real.log_mul hR_pos.ne' hq_pos.ne',
      show I / (2 * (z : ℂ) + 1) = I * ((q⁻¹ : ℝ) : ℂ) by dsimp [q]; push_cast; ring,
      log_I_mul_ofReal_of_pos (inv_pos.mpr hq_pos), Real.log_inv]
    push_cast; ring
  have hlog_rhs2 :
      Complex.log (32 * I * Complex.exp (-Real.eulerMascheroniConstant) *
          Complex.Gamma (5 / 4) ^ 4 * (2 * (z : ℂ) + 1) ^ n / (Real.pi : ℂ) ^ 3) =
        Complex.log (I * (2 * (z : ℂ) + 1) ^ n) - (Real.log R : ℂ) := by
    let qn : ℝ := (2 * (z : ℝ) + 1) ^ n
    have hqn_pos : 0 < qn := by dsimp [qn]; positivity
    have harg_eq : 32 * I * Complex.exp (-Real.eulerMascheroniConstant) *
          Complex.Gamma (5 / 4) ^ 4 * (2 * (z : ℂ) + 1) ^ n / (Real.pi : ℂ) ^ 3 =
        I * ((qn / R : ℝ) : ℂ) := by
      rw [hc_g54, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg]
      dsimp [R, qn]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hexp_ne : (Real.exp Real.eulerMascheroniConstant : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      have hg_ne : (Real.Gamma (5 / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg54_pos.ne'
      push_cast; field_simp [hpi_ne, hexp_ne, hg_ne]
    rw [harg_eq, log_I_mul_ofReal_of_pos (div_pos hqn_pos hR_pos),
      Real.log_div hqn_pos.ne' hR_pos.ne',
      show (2 * (z : ℂ) + 1) ^ n = (qn : ℂ) by dsimp [qn]; push_cast; rfl,
      log_I_mul_ofReal_of_pos hqn_pos]
    push_cast; ring
  rw [sub_eq_add_neg]
  refine (add_comm _ _).trans (Eq.trans (congrArg₂ (· + ·) ?_ ?_) (hd.trans ?_))
  · rw [← neg_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hlog_p p, pow_cpow_neg_one, pow_succ (-1 : ℂ)]; push_cast; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨_, hjz⟩ := Finset.mem_Icc.mp hj
    have hj_abs : |(j : ℝ) / (2 * z + 1)| < 1 / 2 := by
      have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ hq_pos]
      linarith [show (j : ℝ) ≤ z from Nat.cast_le.mpr hjz]
    have hsymm := Complex.lerchZeta_neg_one_one_symm hj_abs
    rw [Complex.ofReal_cos] at hsymm
    push_cast at hsymm
    rw [show (1 / 2 + (j : ℂ) / (2 * z + 1)) = (j : ℂ) / (2 * z + 1) + 1 / 2 by ring,
      show (Real.pi : ℂ) * ((j : ℂ) / (2 * z + 1)) = Real.pi * j / (2 * z + 1) by ring] at hsymm
    have hexp_sign : Complex.exp (I * Real.pi * ((j : ℂ) + z)) = (-1 : ℂ) ^ (j + z) := by
      rw [show I * (Real.pi : ℂ) * ((j : ℂ) + z) = ((j + z : ℕ) : ℂ) * (Real.pi * I) by
          push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hsymm, hexp_sign, pow_cpow_neg_one, pow_succ (-1 : ℂ), div_eq_mul_inv]; ring
  · have hqn_mul : ((2 * (z : ℂ) + 1) ^ (-(n : ℤ))) * (2 * (z : ℂ) + 1) ^ (n + 1) =
        2 * (z : ℂ) + 1 := by
      rw [pow_succ, ← mul_assoc, ← zpow_natCast,
        zpow_neg_mul_zpow_self n (two_mul_add_one_ne_zero' z), one_mul]
    rw [hlog_rhs1, hlog_rhs2, mul_add]
    have hterm1 :
        (-2 * I) * (-((2 * (z : ℂ) + 1) * (Complex.log (I / (2 * (z : ℂ) + 1)) * (Real.pi / 2) -
            ((Real.pi / 2 * Real.log R : ℝ) : ℂ)))) =
          -I * Real.pi * ((2 * (z : ℂ) + 1) ^ (-(n : ℤ))) *
            ((2 * (z : ℂ) + 1) ^ (n + 1) *
              ((Real.log R : ℂ) - Complex.log (I / (2 * (z : ℂ) + 1)))) := by
      dsimp only [R]; push_cast
      linear_combination
        I * Real.pi * ((Real.log R : ℂ) - Complex.log (I / (2 * (z : ℂ) + 1))) * hqn_mul
    dsimp only [R] at hterm1 ⊢
    push_cast at hterm1 ⊢
    linear_combination hterm1

/-- Closed-form real evaluation of
$\exp\bigl(-13 (\Phi'(-1, 1, 1/6) + \Phi'(-1, 1, 5/6)) / (54 \pi)\bigr)$ obtained by specializing
`lerchZetaDeriv_one_euler_double_sum` at $n = 2, z = 1$. -/
theorem exp_lerchZetaDeriv_one_sixth_five_sixths :
    Complex.exp (-13 * (Complex.lerchZetaDeriv (-1) 1 (1 / 6) +
        Complex.lerchZetaDeriv (-1) 1 (5 / 6)) / (54 * Real.pi)) =
      ((2 : ℝ) ^ ((11 : ℝ) / 27) * Real.exp (-13 * Real.eulerMascheroniConstant / 27) *
        Real.Gamma (1 / 4) * Real.Gamma (5 / 4) ^ ((25 : ℝ) / 27) /
        ((3 : ℝ) ^ ((13 : ℝ) / 36) * Real.pi ^ ((13 : ℝ) / 9)) : ℝ) := by
  have he := lerchZetaDeriv_one_euler_double_sum 2 1
  let R : ℝ := Real.exp Real.eulerMascheroniConstant * Real.pi ^ 3 / (32 * Real.Gamma (5 / 4) ^ 4)
  have hg54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg14_pos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hg_rel : Real.Gamma (1 / 4) = 4 * Real.Gamma (5 / 4) := by
    have h := Real.Gamma_add_one (s := 1 / 4) (by norm_num)
    rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h; linarith
  have hc_g54 : Complex.Gamma (5 / 4) = (Real.Gamma (5 / 4) : ℂ) := by
    rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have hc_g14 : Complex.Gamma (1 / 4) = (Real.Gamma (1 / 4) : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.sum_range_succ, Finset.range_one] at he
  have hcos : Complex.cos (Real.pi * ((1 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1)) = 1 / 2 := by
    rw [show (Real.pi : ℂ) * ((1 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1) =
        ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; rfl
  have hexp2 : Complex.exp (I * Real.pi * (((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ))) = 1 := by
    rw [show I * (Real.pi : ℂ) * (((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ)) = 2 * Real.pi * I by
        push_cast; ring,
      Complex.exp_two_pi_mul_I]
  rw [hcos, hexp2] at he
  have hl_pos (p : ℕ) :
      Complex.log (I * (2 * ((1 : ℕ) : ℂ) + 1) ^ p) =
        (p : ℂ) * (Real.log 3 : ℂ) + I * (Real.pi / 2) := by
    rw [show (2 * ((1 : ℕ) : ℂ) + 1) ^ p = (((3 : ℝ) ^ p : ℝ) : ℂ) by push_cast; norm_num,
      log_I_mul_ofReal_of_pos (by positivity), Real.log_pow]; push_cast; rfl
  have hl_neg (p : ℕ) :
      Complex.log (-(I * Complex.exp Real.eulerMascheroniConstant * (Real.pi : ℂ) ^ 3 *
          ((2 * ((1 : ℕ) : ℂ) + 1) ^ (-(p : ℤ)))) / (32 * Complex.Gamma (5 / 4) ^ 4)) =
        (Real.log R : ℂ) - (p : ℂ) * (Real.log 3 : ℂ) - I * (Real.pi / 2) := by
    have harg : -(I * Complex.exp Real.eulerMascheroniConstant * (Real.pi : ℂ) ^ 3 *
          ((2 * ((1 : ℕ) : ℂ) + 1) ^ (-(p : ℤ)))) / (32 * Complex.Gamma (5 / 4) ^ 4) =
        -(I * ((R / (3 : ℝ) ^ p : ℝ) : ℂ)) := by
      rw [hc_g54, ← Complex.ofReal_exp, zpow_neg, zpow_natCast]
      dsimp [R]; push_cast; norm_num; ring
    rw [harg, log_neg_I_mul_ofReal_of_pos (div_pos hR_pos (by positivity)),
      Real.log_div hR_pos.ne' (by positivity), Real.log_pow]
    push_cast; rfl
  have hl_r1 :
      Complex.log (-(8 * I * Complex.exp Real.eulerMascheroniConstant *
          (Real.pi : ℂ) ^ 3 * (2 * ((1 : ℕ) : ℂ) + 1)) / Complex.Gamma (1 / 4) ^ 4) =
        (Real.log R : ℂ) + (Real.log 3 : ℂ) - I * (Real.pi / 2) := by
    have harg : -(8 * I * Complex.exp Real.eulerMascheroniConstant *
          (Real.pi : ℂ) ^ 3 * (2 * ((1 : ℕ) : ℂ) + 1)) / Complex.Gamma (1 / 4) ^ 4 =
        -(I * ((R * 3 : ℝ) : ℂ)) := by
      rw [hc_g14, ← Complex.ofReal_exp, hg_rel]; dsimp [R]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hg54_pos.ne']; ring
    rw [harg, log_neg_I_mul_ofReal_of_pos (by positivity), Real.log_mul hR_pos.ne' (by norm_num)]
    push_cast; rfl
  have hl_r2 :
      Complex.log (32 * I * Complex.exp (-Real.eulerMascheroniConstant) *
          Complex.Gamma (5 / 4) ^ 4 * (2 * ((1 : ℕ) : ℂ) + 1) ^ 2 / (Real.pi : ℂ) ^ 3) =
        2 * (Real.log 3 : ℂ) - (Real.log R : ℂ) + I * (Real.pi / 2) := by
    have harg : 32 * I * Complex.exp (-Real.eulerMascheroniConstant) *
          Complex.Gamma (5 / 4) ^ 4 * (2 * ((1 : ℕ) : ℂ) + 1) ^ 2 / (Real.pi : ℂ) ^ 3 =
        I * (((9 : ℝ) / R : ℝ) : ℂ) := by
      rw [hc_g54, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg]; dsimp [R]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne',
        Complex.ofReal_ne_zero.mpr hg54_pos.ne']
      ring
    rw [harg, log_I_mul_ofReal_of_pos (div_pos (by norm_num) hR_pos),
      Real.log_div (by norm_num) hR_pos.ne',
      show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; rfl
  rw [hl_pos 0, hl_pos 1, hl_pos 2, hl_neg 0, hl_neg 1, hl_neg 2, hl_r1, hl_r2,
    show (1 / 2 - ((1 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1)) = 1 / 6 by push_cast; norm_num,
    show (((1 : ℕ) : ℂ) / (2 * ((1 : ℕ) : ℂ) + 1) + 1 / 2) = 5 / 6 by push_cast; norm_num] at he
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlin : -13 * (Complex.lerchZetaDeriv (-1) 1 (1 / 6) +
        Complex.lerchZetaDeriv (-1) 1 (5 / 6)) / (54 * (Real.pi : ℂ)) =
      ((-(13 / 27 : ℝ) * Real.log R - (13 / 36 : ℝ) * Real.log 3 : ℝ) : ℂ) := by
    push_cast
    set L3 : ℂ := (Real.log 3 : ℂ)
    set LR : ℂ := (Real.log R : ℂ)
    set S16 : ℂ := Complex.lerchZetaDeriv (-1) 1 (1 / 6)
    set S56 : ℂ := Complex.lerchZetaDeriv (-1) 1 (5 / 6)
    have hpow0 : (2 * ((1 : ℕ) : ℂ) + 1) ^ (-(0 : ℕ) : ℤ) = 1 := by norm_num
    have hpow1 : (2 * ((1 : ℕ) : ℂ) + 1) ^ (-(1 : ℕ) : ℤ) = 1 / 3 := by norm_num
    have hpow2 : (2 * ((1 : ℕ) : ℂ) + 1) ^ (-(2 : ℕ) : ℤ) = 1 / 9 := by norm_num
    have hpow3 : (2 * ((1 : ℕ) : ℂ) + 1) ^ (2 + 1) = 27 := by norm_num
    rw [hpow0, hpow1, hpow2, hpow3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at he
    rw [div_eq_iff (mul_ne_zero (by norm_num) hpi_ne)]
    linear_combination -9 * I * he / 2 +
      (-13 * S16 - 13 * S56 + 26 * (Real.pi : ℂ) * LR + 39 / 2 * (Real.pi : ℂ) * L3) * I_sq
  have hlog_R : Real.log R = Real.eulerMascheroniConstant + 3 * Real.log Real.pi -
      5 * Real.log 2 - 4 * Real.log (Real.Gamma (5 / 4)) := by
    dsimp [R]
    rw [Real.log_div (mul_pos (Real.exp_pos _) (pow_pos Real.pi_pos 3)).ne' (by positivity),
      Real.log_mul (Real.exp_pos _).ne' (pow_pos Real.pi_pos 3).ne', Real.log_exp, Real.log_pow,
      Real.log_mul (by norm_num) (pow_pos hg54_pos 4).ne',
      show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow, Real.log_pow]
    ring
  have hlog_g14 : Real.log (Real.Gamma (1 / 4)) =
      2 * Real.log 2 + Real.log (Real.Gamma (5 / 4)) := by
    rw [hg_rel, Real.log_mul (by norm_num) hg54_pos.ne',
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    ring
  have hrhs_pos : 0 < (2 : ℝ) ^ ((11 : ℝ) / 27) *
      Real.exp (-13 * Real.eulerMascheroniConstant / 27) *
      Real.Gamma (1 / 4) * Real.Gamma (5 / 4) ^ ((25 : ℝ) / 27) /
      ((3 : ℝ) ^ ((13 : ℝ) / 36) * Real.pi ^ ((13 : ℝ) / 9)) := by positivity
  have hlog_rhs_val :
      Real.log ((2 : ℝ) ^ ((11 : ℝ) / 27) * Real.exp (-13 * Real.eulerMascheroniConstant / 27) *
          Real.Gamma (1 / 4) * Real.Gamma (5 / 4) ^ ((25 : ℝ) / 27) /
          ((3 : ℝ) ^ ((13 : ℝ) / 36) * Real.pi ^ ((13 : ℝ) / 9))) =
        -(13 / 27 : ℝ) * Real.log R - (13 / 36 : ℝ) * Real.log 3 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hg14_pos.ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow zero_lt_two, Real.log_exp, Real.log_rpow hg54_pos,
      Real.log_rpow (by norm_num), Real.log_rpow Real.pi_pos, hlog_g14, hlog_R]
    ring
  rw [hlin, ← hlog_rhs_val, ← Complex.ofReal_exp, Real.exp_log hrhs_pos]

/-- Complex-power presentation of `exp_lerchZetaDeriv_one_sixth_five_sixths`. -/
theorem exp_lerchZetaDeriv_one_sixth_five_sixths_cpow :
    Complex.exp (-13 * (Complex.lerchZetaDeriv (-1) 1 (1 / 6) +
        Complex.lerchZetaDeriv (-1) 1 (5 / 6)) / (54 * Real.pi)) =
      (2 : ℂ) ^ ((11 : ℂ) / 27) * Complex.exp (-13 * Real.eulerMascheroniConstant / 27) *
        Complex.Gamma (1 / 4) * Complex.Gamma (5 / 4) ^ ((25 : ℂ) / 27) /
        ((3 : ℂ) ^ ((13 : ℂ) / 36) * (Real.pi : ℂ) ^ ((13 : ℂ) / 9)) := by
  have hg54_nn : (0 : ℝ) ≤ Real.Gamma (5 / 4) := (Real.Gamma_pos_of_pos (by norm_num)).le
  rw [exp_lerchZetaDeriv_one_sixth_five_sixths]
  push_cast
  rw [Complex.ofReal_cpow zero_le_two, Complex.ofReal_cpow hg54_nn,
    Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), Complex.ofReal_cpow Real.pi_pos.le,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
  push_cast; norm_num

/-- Finite double summation identity involving $\Phi'(-1, 2, \cdot)$, `Complex.polygamma 1`, and
Catalan's constant `Real.catalanConstant`. -/
theorem lerchZetaDeriv_two_catalan_double_sum (n z : ℕ) :
    (∑ p ∈ Finset.range (n + 1), 4 * ((-1 : ℂ) ^ z - 1) *
        ((2 * (z : ℂ) + 1) ^ (-(2 * (p : ℤ)))) *
        (-Complex.lerchZetaDeriv (-1) 2 (1 / 2) +
          4 * (Real.catalanConstant : ℂ) * Complex.log (I * (2 * (z : ℂ) + 1) ^ p))) +
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
        (-1 : ℂ) ^ (j + z) * ((2 * (z : ℂ) + 1) ^ (-(2 * (p : ℤ)))) *
          (-4 * Complex.lerchZetaDeriv (-1) 2 (1 / 2 - (j : ℂ) / (2 * z + 1)) -
            4 * Complex.lerchZetaDeriv (-1) 2 ((j : ℂ) / (2 * z + 1) + 1 / 2) +
            (Complex.polygamma 1 ((-2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)) +
              Complex.polygamma 1 ((2 * (j : ℂ) + 2 * z + 1) / (8 * z + 4)) -
              Complex.polygamma 1 ((-2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4)) -
              Complex.polygamma 1 ((2 * (j : ℂ) + 6 * z + 3) / (8 * z + 4))) *
              Complex.log (I * (2 * (z : ℂ) + 1) ^ p))) =
      4 * ((2 * (z : ℂ) + 1) ^ (-(2 * (n : ℤ)))) *
        (Complex.lerchZetaDeriv (-1) 2 (1 / 2) -
          4 * (Real.catalanConstant : ℂ) * Complex.log (I * (2 * (z : ℂ) + 1) ^ n)) +
      4 * (2 * (z : ℂ) + 1) ^ 2 *
        (-Complex.lerchZetaDeriv (-1) 2 (1 / 2) +
          4 * (Real.catalanConstant : ℂ) * Complex.log (I / (2 * (z : ℂ) + 1))) := by
  have hd := congrArg ((-4 : ℂ) * ·) (deriv_lerchZeta_double_sum_log_I (-2) n z)
  rw [neg_neg, lerchZeta_neg_one_two_one_half, pow_cpow_neg_two, one_div_cpow_neg_two,
    mul_add, Finset.mul_sum, Finset.mul_sum] at hd
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (hd.trans (by ring))
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [pow_cpow_neg_two, pow_succ (-1 : ℂ)]; ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [lerchZeta_neg_one_two_pair_eq_polygamma hj, pow_cpow_neg_two, pow_succ (-1 : ℂ)]
    ring

/-! ### 4. Trigonometric and Hurwitz–Lerch Finite Double Products -/

private lemma tan_and_cot_odd_quarter_pi {m : ℕ} (hm : Odd m) :
    Complex.tan ((Real.pi : ℂ) * (1 + 2 * (m : ℂ)) / 4) = -1 ∧
      Complex.cot ((Real.pi : ℂ) * (1 + 2 * (m : ℂ)) / 4) = -1 := by
  obtain ⟨k, rfl⟩ := hm
  have hang : (Real.pi : ℂ) * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) / 4 =
      ((Real.pi - Real.pi / 4 + (k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have htan_r : Real.tan (Real.pi - Real.pi / 4 + (k : ℝ) * Real.pi) = -1 := by
    rw [Real.tan_add_nat_mul_pi, Real.tan_pi_sub, Real.tan_pi_div_four]
  have htan : Complex.tan ((Real.pi : ℂ) * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) / 4) = -1 := by
    rw [hang, ← Complex.ofReal_tan, htan_r, Complex.ofReal_neg, Complex.ofReal_one]
  refine ⟨htan, ?_⟩
  rw [Complex.cot_eq_cos_div_sin]
  rw [Complex.tan_eq_sin_div_cos] at htan
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) / 4) ≠ 0 :=
    fun h0 ↦ by rw [h0, div_zero] at htan; norm_num at htan
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) / 4) =
      -Complex.cos ((Real.pi : ℂ) * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) / 4) := by
    exact (div_eq_iff hcos_ne).mp htan |>.trans (by ring)
  rw [hsin, div_neg, div_self hcos_ne]

private lemma log_neg_neg_one_cpow_three_fourths :
    Complex.log (-((-1 : ℂ) ^ ((3 : ℂ) / 4))) = -I * (Real.pi / 4) := by
  have hlog_neg1 : Complex.log (-1 : ℂ) = Real.pi * I := by
    rw [Complex.log, norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_add,
      Complex.arg_neg_one]
  have hbase : -((-1 : ℂ) ^ ((3 : ℂ) / 4)) = Complex.exp ((-(Real.pi / 4) : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), hlog_neg1]
    have hmul : Complex.exp ((-(Real.pi / 4) : ℝ) * I) * Complex.exp (Real.pi * I) =
        Complex.exp ((Real.pi : ℂ) * I * ((3 : ℂ) / 4)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.exp_pi_mul_I, mul_neg_one] at hmul
    rw [← hmul, neg_neg]
  rw [hbase, Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  push_cast; ring

/-- Finite double product involving $\exp(\pi i (-1)^{j+z}\sec(j\pi/(1+2z))/(1+2z)^p)$,
$\tan(\pi(1 + 2(1 + 2z)^{1+p})/4)$, and $\cot(\pi(1 + 2(1 + 2z)^{1+n})/4)$ for $z \ge 1$. -/
theorem tan_cot_sec_double_prod (n : ℕ) {z : ℕ} (hz : 1 ≤ z) :
    (∏ p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        Complex.exp ((Real.pi * I * (-1 : ℂ) ^ (j + z) *
          (Complex.cos ((j : ℂ) * Real.pi / (1 + 2 * z)))⁻¹) / (1 + 2 * (z : ℂ)) ^ p)) *
      (∏ p ∈ Finset.range (n + 1),
        Complex.tan ((Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ (1 + p)) / 4) ^
          ((-1 + (-1 : ℂ) ^ z) / (1 + 2 * (z : ℂ)) ^ p)) =
      I * (-((-1 : ℂ) ^ ((3 : ℂ) / 4))) ^
        (((1 + 2 * (z : ℂ)) ^ (-(n : ℤ)) *
          (-1 + (-1 : ℂ) ^ z - (-1 + (-1 : ℂ) ^ z) * (1 + 2 * (z : ℂ)) ^ (1 + n))) / z) *
        (-1 : ℂ) ^ z *
        (I * Complex.cot ((Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ (1 + n)) / 4)) ^
          ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) := by
  have hq := two_mul_add_one_ne_zero' z
  have hq1 := one_add_two_mul_ne_zero' z
  have hz_ne : (z : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hodd_pow (m : ℕ) : Odd ((1 + 2 * z) ^ m) := Odd.pow ⟨z, by ring⟩
  have hexp_odd {m : ℕ} (hm : Odd m) :
      Complex.exp (I * Real.pi * (m : ℂ)) = -1 ∧
        -Complex.exp (2 * I * Real.pi * (m : ℂ)) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    obtain ⟨k, rfl⟩ := hm
    have h1 : Complex.exp (I * Real.pi * ((2 * k + 1 : ℕ) : ℂ)) = -1 := by
      rw [show I * (Real.pi : ℂ) * ((2 * k + 1 : ℕ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * I) + Real.pi * I by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        Complex.exp_pi_mul_I]
    have h2 : -Complex.exp (2 * I * Real.pi * ((2 * k + 1 : ℕ) : ℂ)) = -1 := by
      rw [show 2 * I * (Real.pi : ℂ) * ((2 * k + 1 : ℕ) : ℂ) =
          ((2 * k + 1 : ℕ) : ℂ) * (2 * Real.pi * I) by ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    exact ⟨h1, h2 ▸ Complex.neg_one_not_mem_ofReal_Ici_one⟩
  let m : ℂ := Real.pi * (2 * (z : ℂ) + 1)
  have hm_bot : -Complex.exp (2 * I * m / (2 * z + 1)) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    rw [show 2 * I * m / (2 * (z : ℂ) + 1) = 2 * Real.pi * I by dsimp [m]; field_simp [hq],
      Complex.exp_two_pi_mul_I]
    exact Complex.neg_one_not_mem_ofReal_Ici_one
  have hm_step (p : ℕ) :
      Complex.exp (I * m * (2 * z + 1) ^ p) = -1 ∧
        -Complex.exp (2 * I * m * (2 * z + 1) ^ p) ∉ Complex.ofReal '' Set.Ici (1 : ℝ) := by
    have hcast : ((1 + 2 * z) ^ (p + 1) : ℕ) = (2 * (z : ℂ) + 1) * (2 * (z : ℂ) + 1) ^ p := by
      push_cast; rw [pow_succ', add_comm (1 : ℂ)]
    have ho := hexp_odd (hodd_pow (p + 1))
    rwa [hcast, show I * (Real.pi : ℂ) * ((2 * (z : ℂ) + 1) * (2 * (z : ℂ) + 1) ^ p) =
        I * m * (2 * (z : ℂ) + 1) ^ p by dsimp [m]; ring,
      show 2 * I * (Real.pi : ℂ) * ((2 * (z : ℂ) + 1) * (2 * (z : ℂ) + 1) ^ p) =
        2 * I * m * (2 * (z : ℂ) + 1) ^ p by dsimp [m]; ring] at ho
  have hds := lerchZeta_double_sum_zero_a (-1) m n z hm_bot (fun p _ ↦ (hm_step p).2)
  have hlog_neg1 : Complex.log (-1 : ℂ) = Real.pi * I := by
    rw [Complex.log, norm_neg, norm_one, Real.log_one, Complex.ofReal_zero, zero_add,
      Complex.arg_neg_one]
  have he2_step (p : ℕ) : -Complex.exp (2 * I * m * (2 * (z : ℂ) + 1) ^ p) = -1 := by
    rw [show 2 * I * m * (2 * (z : ℂ) + 1) ^ p =
        ((2 : ℕ) : ℂ) * (I * m * (2 * (z : ℂ) + 1) ^ p) by push_cast; ring,
      Complex.exp_nat_mul, (hm_step p).1, neg_one_sq]
  have hgeom_sum :
      (∑ p ∈ Finset.range (n + 1), ((1 + 2 * (z : ℂ)) ^ p)⁻¹) =
        ((1 + 2 * (z : ℂ)) - (1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) / (2 * z) := by
    have hinv_ne1 : (1 + 2 * (z : ℂ))⁻¹ ≠ 1 := fun h ↦ by
      have hm := congrArg ((1 + 2 * (z : ℂ)) * ·) h
      rw [mul_inv_cancel₀ hq1, mul_one] at hm
      exact hz_ne (by linear_combination -hm / 2)
    have hinv_sub : (1 + 2 * (z : ℂ))⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hinv_ne1
    simp_rw [← inv_pow]
    rw [geom_sum_eq hinv_ne1, zpow_neg, zpow_natCast, pow_succ, inv_pow]
    field_simp [hq1, hinv_sub, hz_ne, pow_ne_zero n hq1]; ring
  have hsec_sum :
      (∑ p ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 z,
          (-1 : ℂ) ^ (j + z) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹ *
            (Real.pi * (Complex.cos ((j : ℂ) * Real.pi / (1 + 2 * z)))⁻¹)) =
        (Real.pi / 2) * ((1 + 2 * (z : ℂ)) - (1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) -
          ∑ p ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ z - 1) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹ * (Real.pi / 2) := by
    refine eq_sub_of_add_eq' (Eq.trans (congrArg₂ (· + ·) ?_ ?_) (hds.trans ?_))
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [(hm_step p).1, he2_step p, neg_neg, Complex.lerchZeta_neg_one_one_one_half,
        Complex.cpow_neg_one, pow_succ (-1 : ℂ), add_comm (1 : ℂ) (2 * z)]; ring
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨_, hjz⟩ := Finset.mem_Icc.mp hj
      have hj_abs : |(j : ℝ) / (2 * z + 1)| < 1 / 2 := by
        have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
        rw [abs_of_nonneg (by positivity), div_lt_iff₀ hq_pos]
        linarith [show (j : ℝ) ≤ z from Nat.cast_le.mpr hjz]
      have hsymm := Complex.lerchZeta_neg_one_one_symm hj_abs
      rw [Complex.ofReal_cos] at hsymm
      push_cast at hsymm
      rw [show (1 / 2 + (j : ℂ) / (2 * z + 1)) = (j : ℂ) / (2 * z + 1) + 1 / 2 by ring,
        show (Real.pi : ℂ) * ((j : ℂ) / (2 * z + 1)) = (j : ℂ) * Real.pi / (1 + 2 * z) by
          ring] at hsymm
      have hmp : m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
          Real.pi * (2 * (z : ℂ) + 1) ^ p := by
        dsimp [m]
        rw [mul_assoc, ← zpow_one_add₀ hq, show (1 : ℤ) + ((p : ℤ) - 1) = (p : ℤ) by ring,
          zpow_natCast]
      have hexp_j1 : Complex.exp (I * m * (-2 * (j : ℂ) + 2 * z + 1) *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) = -1 := by
        have hodd_j : Odd ((2 * (z - j) + 1) * (1 + 2 * z) ^ p) :=
          Odd.mul ⟨z - j, rfl⟩ (hodd_pow p)
        have hcast : (((2 * (z - j) + 1) * (1 + 2 * z) ^ p : ℕ) : ℂ) =
            (-2 * (j : ℂ) + 2 * z + 1) * (2 * (z : ℂ) + 1) ^ p := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hjz]; push_cast; ring
        have ho := (hexp_odd hodd_j).1
        rw [hcast] at ho
        rw [← ho]; congr 1
        linear_combination I * (-2 * (j : ℂ) + 2 * z + 1) * hmp
      have hexp_j2 : Complex.exp (4 * I * (j : ℂ) * m *
            ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) = 1 := by
        rw [show 4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
            4 * I * (j : ℂ) * (m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) by ring, hmp,
          show 4 * I * (j : ℂ) * ((Real.pi : ℂ) * (2 * (z : ℂ) + 1) ^ p) =
            ((2 * j * (2 * z + 1) ^ p : ℕ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
          Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hexp_j1, hexp_j2, one_mul, he2_step p, neg_neg, hsymm, Complex.cpow_neg_one,
        pow_succ (-1 : ℂ), add_comm (1 : ℂ) (2 * z), div_eq_mul_inv]; ring
    · have he_01 : Complex.exp (I * m / (2 * (z : ℂ) + 1)) = -1 := by
        rw [show I * m / (2 * (z : ℂ) + 1) = Real.pi * I by dsimp [m]; field_simp [hq],
          Complex.exp_pi_mul_I]
      have he_02 : -Complex.exp (2 * I * m / (2 * (z : ℂ) + 1)) = -1 := by
        rw [show 2 * I * m / (2 * (z : ℂ) + 1) = 2 * Real.pi * I by dsimp [m]; field_simp [hq],
          Complex.exp_two_pi_mul_I]
      rw [(hm_step n).1, he2_step n, he_01, he_02, neg_neg, Complex.lerchZeta_neg_one_one_one_half,
        pow_cpow_neg_one, one_div_cpow_neg_one, add_comm (1 : ℂ) (2 * z)]; ring
  have hprod1 :
      (∏ p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
          Complex.exp ((Real.pi * I * (-1 : ℂ) ^ (j + z) *
            (Complex.cos ((j : ℂ) * Real.pi / (1 + 2 * z)))⁻¹) / (1 + 2 * (z : ℂ)) ^ p)) =
        Complex.exp (I * ((Real.pi / 2) * ((1 + 2 * (z : ℂ)) - (1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) -
          ∑ p ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ z - 1) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹ * (Real.pi / 2))) := by
    simp_rw [← Complex.exp_sum]; congr 1
    rw [← hsec_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
  have hprod2 :
      (∏ p ∈ Finset.range (n + 1),
          Complex.tan ((Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ (1 + p)) / 4) ^
            ((-1 + (-1 : ℂ) ^ z) / (1 + 2 * (z : ℂ)) ^ p)) =
        Complex.exp (∑ p ∈ Finset.range (n + 1),
          (Real.pi * I) * ((-1 + (-1 : ℂ) ^ z) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹)) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have htan : Complex.tan ((Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ (1 + p)) / 4) = -1 := by
      simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        (tan_and_cot_odd_quarter_pi (hodd_pow (1 + p))).1
    rw [htan, Complex.cpow_def_of_ne_zero (by norm_num), hlog_neg1, div_eq_mul_inv]
  have hcot : Complex.cot ((Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ (1 + n)) / 4) = -1 := by
    simpa [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (tan_and_cot_odd_quarter_pi (hodd_pow (1 + n))).2
  rw [hprod1, hprod2, ← Complex.exp_add, hcot, mul_neg_one,
    Complex.cpow_def_of_ne_zero (fun h ↦ by
      have := log_neg_neg_one_cpow_three_fourths
      rw [h, Complex.log_zero] at this
      have := congrArg Complex.im this; simp [Real.pi_ne_zero] at this),
    log_neg_neg_one_cpow_three_fourths,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I]
  have hlhs_exp :
      I * ((Real.pi / 2) * ((1 + 2 * (z : ℂ)) - (1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) -
          ∑ p ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ z - 1) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹ * (Real.pi / 2)) +
        (∑ p ∈ Finset.range (n + 1),
          (Real.pi * I) * ((-1 + (-1 : ℂ) ^ z) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹)) =
        I * (Real.pi / 2) * ((1 + 2 * (z : ℂ)) - (1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) +
          I * (Real.pi / 2) * (-1 + (-1 : ℂ) ^ z) *
            (((1 + 2 * (z : ℂ)) - (1 + 2 * (z : ℂ)) ^ (-(n : ℤ))) / (2 * z)) := by
    rw [← hgeom_sum, Finset.mul_sum, mul_sub, sub_add_eq_add_sub, mul_assoc I (Real.pi / 2),
      add_sub_assoc]
    congr 1
    rw [sub_eq_add_neg, add_comm, ← neg_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hlhs_exp]
  rcases Nat.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [h1]
    have hexp_eq :
        Complex.exp (I * (Real.pi / 2) *
            ((1 + 2 * ((k + k : ℕ) : ℂ)) - (1 + 2 * ((k + k : ℕ) : ℂ)) ^ (-(n : ℤ))) +
          I * (Real.pi / 2) * (-1 + 1) *
            (((1 + 2 * ((k + k : ℕ) : ℂ)) - (1 + 2 * ((k + k : ℕ) : ℂ)) ^ (-(n : ℤ))) /
              (2 * ((k + k : ℕ) : ℂ)))) =
          Complex.exp ((k : ℂ) * (2 * Real.pi * I)) * Complex.exp (Real.pi / 2 * I) *
            Complex.exp (-(Real.pi / 2) * I * (1 + 2 * ((k + k : ℕ) : ℂ)) ^ (-(n : ℤ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_eq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_pi_div_two_mul_I, show (-1 : ℂ) + 1 = 0 by ring, zero_mul, sub_zero, mul_zero,
      zero_div, mul_zero, Complex.exp_zero, mul_one, mul_one]
  · have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [h1]
    have hzn : (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ)) *
        (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (1 + n) = 1 + 2 * ((2 * k + 1 : ℕ) : ℂ) := by
      rw [add_comm 1 n, pow_succ, ← mul_assoc, ← zpow_natCast, zpow_neg_mul_zpow_self n hq1,
        one_mul]
    have hpow_alg :
        ((1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ)) *
          ((-1 : ℂ) + -1 - ((-1 : ℂ) + -1) * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (1 + n))) /
            ((2 * k + 1 : ℕ) : ℂ) =
          2 * ((1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) -
            (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) / ((2 * k + 1 : ℕ) : ℂ) := by
      linear_combination (2 / ((2 * k + 1 : ℕ) : ℂ)) * hzn
    rw [hpow_alg, show I * Complex.exp (-I * (Real.pi / 4) *
          (2 * ((1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) -
            (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) / ((2 * k + 1 : ℕ) : ℂ))) * (-1) *
          Complex.exp (-(Real.pi / 2) * I * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) =
        Complex.exp (Real.pi / 2 * I) * Complex.exp (Real.pi * I) *
          Complex.exp (-I * (Real.pi / 4) *
            (2 * ((1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) -
              (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) / ((2 * k + 1 : ℕ) : ℂ))) *
          Complex.exp (-(Real.pi / 2) * I * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) by
        rw [Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]; ring,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hsplit :
        I * (Real.pi / 2) *
            ((1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) - (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) +
          I * (Real.pi / 2) * ((-1 : ℂ) + -1) *
            (((1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) - (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) /
              (2 * ((2 * k + 1 : ℕ) : ℂ))) =
        (k : ℂ) * (2 * Real.pi * I) +
          (Real.pi / 2 * I + Real.pi * I +
            -I * (Real.pi / 4) *
              (2 * ((1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) -
                (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) / ((2 * k + 1 : ℕ) : ℂ)) +
            -(Real.pi / 2) * I * (1 + 2 * ((2 * k + 1 : ℕ) : ℂ)) ^ (-(n : ℤ))) := by
      push_cast; field_simp [hz_ne]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]

private lemma exp_mul_lerchZeta_one_zpow_nonpos (z : ℕ) {m : ℤ} (hm : m ≤ 0) :
    -Complex.exp (2 * I * Real.pi * (1 + 2 * (z : ℂ)) ^ m) ∉
        Complex.ofReal '' Set.Ici (1 : ℝ) ∧
      -I * Complex.tan ((Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ m) / 4) ≠ 0 ∧
      Complex.exp (I * Real.pi * (1 + 2 * (z : ℂ)) ^ m) *
          Complex.lerchZeta (-Complex.exp (2 * I * Real.pi * (1 + 2 * (z : ℂ)) ^ m)) 1 (1 / 2) =
        I * Complex.log
          (-I * Complex.tan ((Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ m) / 4)) := by
  by_cases h1 : z = 0 ∨ m = 0
  · have hpow : (1 + 2 * (z : ℂ)) ^ m = 1 := by
      rcases h1 with rfl | rfl <;> simp
    rw [hpow, show 2 * I * (Real.pi : ℂ) * 1 = 2 * Real.pi * I by ring,
      show I * (Real.pi : ℂ) * 1 = Real.pi * I by ring,
      show (Real.pi : ℂ) * (1 + 2 * 1) / 4 =
        Real.pi * (1 + 2 * ((1 : ℕ) : ℂ)) / 4 by ring,
      (tan_and_cot_odd_quarter_pi (m := 1) ⟨0, rfl⟩).1, mul_neg_one, neg_neg,
      Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I,
      Complex.lerchZeta_neg_one_one_one_half, Complex.log_I]
    refine ⟨Complex.neg_one_not_mem_ofReal_Ici_one, I_ne_zero, ?_⟩
    rw [show I * (Real.pi / 2 * I) = I ^ 2 * (Real.pi / 2) by ring, I_sq]
  · push Not at h1
    obtain ⟨hz0, hm0⟩ := h1
    have hm_neg : m ≤ -1 := by omega
    have hq_ge : (3 : ℝ) ≤ 1 + 2 * (z : ℝ) := by
      have : (1 : ℝ) ≤ z := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hz0)
      linarith
    have hpow_pos : 0 < (1 + 2 * (z : ℝ)) ^ m := zpow_pos (by linarith) m
    have hpow_le : (1 + 2 * (z : ℝ)) ^ m ≤ 1 / 3 := by
      calc
        (1 + 2 * (z : ℝ)) ^ m ≤ (1 + 2 * (z : ℝ)) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by linarith) hm_neg
        _ = 1 / (1 + 2 * (z : ℝ)) := by rw [zpow_neg_one, one_div]
        _ ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq_ge
    let θr : ℝ := Real.pi * (1 + 2 * (z : ℝ)) ^ m
    have hθ_pos : 0 < θr := mul_pos Real.pi_pos hpow_pos
    have hθ_lt : θr < Real.pi / 2 := by
      dsimp [θr]; nlinarith [Real.pi_pos]
    have hθ_abs : |(θr : ℂ).re| < Real.pi / 2 := by
      rw [Complex.ofReal_re, abs_of_pos hθ_pos]; exact hθ_lt
    have hcast1 : I * (Real.pi : ℂ) * (1 + 2 * (z : ℂ)) ^ m = I * (θr : ℂ) := by
      dsimp [θr]; push_cast; ring
    have hcast2 : 2 * I * (Real.pi : ℂ) * (1 + 2 * (z : ℂ)) ^ m = 2 * I * (θr : ℂ) := by
      dsimp [θr]; push_cast; ring
    have hcast3 : (Real.pi : ℂ) * (1 + 2 * (1 + 2 * (z : ℂ)) ^ m) / 4 =
        (2 * (θr : ℂ) + Real.pi) / 4 := by
      dsimp [θr]; push_cast; ring
    have htan_ne : -I * Complex.tan ((2 * (θr : ℂ) + Real.pi) / 4) ≠ 0 := by
      rw [show (2 * (θr : ℂ) + Real.pi) / 4 = (((2 * θr + Real.pi) / 4 : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_tan]
      have htan_pos : 0 < Real.tan ((2 * θr + Real.pi) / 4) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr htan_pos.ne')
    rw [hcast1, hcast2, hcast3]
    exact ⟨Complex.neg_exp_two_I_mul_not_mem_of_abs_re_lt hθ_abs, htan_ne,
      Complex.exp_mul_lerchZeta_one_one_half_eq_log_tan hθ_abs⟩

/-- Finite double product relating exponentials of $\Phi(-e^{2i\pi(1+2z)^{-n+p}}, 1, 1/2 \mp
j/(1+2z))$ to products and powers of $\tan(\pi(1 + 2(1 + 2z)^m)/4)$. -/
theorem lerchZeta_tan_double_prod (n z : ℕ) :
    (∏ p ∈ Finset.range (n + 1), ∏ j ∈ Finset.Icc 1 z,
        Complex.exp (-(I * (-1 : ℂ) ^ (j + z) / (1 + 2 * (z : ℂ)) ^ p) *
          (Complex.exp (I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ) + p)) *
              (1 - 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta
              (-Complex.exp (2 * I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ) + p)))) 1
              (1 / 2 - (j : ℂ) / (1 + 2 * z)) +
            Complex.exp (I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ) + p)) *
              (1 + 2 * (j : ℂ) + 2 * z)) *
            Complex.lerchZeta
              (-Complex.exp (2 * I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ) + p)))) 1
              (1 / 2 + (j : ℂ) / (1 + 2 * z))))) *
      (∏ p ∈ Finset.range (n + 1),
        (-I * Complex.tan ((Real.pi : ℂ) *
          (1 + 2 * ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ) + p))) / 4)) ^
          ((-1 + (-1 : ℂ) ^ z) / (1 + 2 * (z : ℂ)) ^ p)) =
      -Complex.exp (-(Real.pi * I) / (2 * (1 + 2 * (z : ℂ)) ^ n)) *
        (-I * Complex.tan ((Real.pi : ℂ) *
          (1 + 2 * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ)))) / 4)) ^ (2 * z) *
        (I * Complex.tan ((Real.pi : ℂ) *
          (1 + 2 * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ)))) / 4)) := by
  let q : ℂ := 1 + 2 * (z : ℂ)
  have hq : q ≠ 0 := one_add_two_mul_ne_zero' z
  have hqz : 2 * (z : ℂ) + 1 = q := by dsimp [q]; ring
  let m : ℂ := Real.pi * (q ^ (-(n : ℤ)))
  have hm_step_zpow (p : ℕ) : m * (2 * (z : ℂ) + 1) ^ p = Real.pi * (q ^ (-(n : ℤ) + p)) := by
    dsimp [m]; rw [hqz, mul_assoc, ← zpow_natCast, ← zpow_add₀ hq]
  have hm_prev_zpow (p : ℕ) :
      m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) = Real.pi * (q ^ (-1 - (n : ℤ) + p)) := by
    dsimp [m]; rw [hqz, mul_assoc, ← zpow_add₀ hq]; congr 2; ring
  have hm_bot_zpow : m / (2 * (z : ℂ) + 1) = Real.pi * (q ^ (-1 - (n : ℤ))) := by
    dsimp [m]; rw [hqz, div_eq_mul_inv, ← zpow_neg_one, mul_assoc, ← zpow_add₀ hq]
    congr 2; ring
  have hbot_info := exp_mul_lerchZeta_one_zpow_nonpos z (m := -1 - (n : ℤ)) (by omega)
  have hstep_info (p : ℕ) (hp : p ≤ n) :=
    exp_mul_lerchZeta_one_zpow_nonpos z (m := -(n : ℤ) + p) (by omega)
  have hds := lerchZeta_double_sum_zero_a (-1) m n z
    (by rw [show 2 * I * m / (2 * (z : ℂ) + 1) = 2 * I * (m / (2 * (z : ℂ) + 1)) by ring,
          hm_bot_zpow, ← mul_assoc]; exact hbot_info.1)
    (fun p hp ↦ by
      rw [show 2 * I * m * (2 * (z : ℂ) + 1) ^ p = 2 * I * (m * (2 * (z : ℂ) + 1) ^ p) by ring,
        hm_step_zpow p, ← mul_assoc]
      exact (hstep_info p hp).1)
  have hexp_ds := congrArg (fun w : ℂ ↦ Complex.exp (I * w)) hds
  rw [mul_add, Complex.exp_add] at hexp_ds
  rw [mul_comm]
  refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (hexp_ds.trans ?_)
  · rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨_, htan_ne, hval⟩ := hstep_info p (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
    rw [show I * m * (2 * (z : ℂ) + 1) ^ p = I * (m * (2 * (z : ℂ) + 1) ^ p) by ring,
      show 2 * I * m * (2 * (z : ℂ) + 1) ^ p = 2 * I * (m * (2 * (z : ℂ) + 1) ^ p) by ring,
      hm_step_zpow p, ← mul_assoc I (Real.pi : ℂ), ← mul_assoc (2 * I) (Real.pi : ℂ),
      neg_neg, hqz, Complex.cpow_neg_one]
    dsimp only [q] at htan_ne hval ⊢
    rw [show I * (((-1 : ℂ) ^ (z + 1) + 1) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹ *
          Complex.exp (I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ) + p))) *
          Complex.lerchZeta (-Complex.exp (2 * I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ) + p))))
            1 (1 / 2)) =
        I * (((-1 : ℂ) ^ (z + 1) + 1) * ((1 + 2 * (z : ℂ)) ^ p)⁻¹) *
          (Complex.exp (I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ) + p))) *
            Complex.lerchZeta
              (-Complex.exp (2 * I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-(n : ℤ) + p)))) 1 (1 / 2))
        by ring,
      hval, Complex.cpow_def_of_ne_zero htan_ne]
    congr 1; rw [pow_succ (-1 : ℂ), div_eq_mul_inv]; ring_nf; rw [I_sq]; ring
  · rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    have he1 : I * m * (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
        I * Real.pi * (q ^ (-1 - (n : ℤ) + p)) * (1 - 2 * (j : ℂ) + 2 * z) := by
      rw [show I * m * (-2 * (j : ℂ) + 2 * z + 1) * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
          I * (m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) * (1 - 2 * (j : ℂ) + 2 * z) by ring,
        hm_prev_zpow p]; ring
    have he2 : Complex.exp (I * Real.pi * (q ^ (-1 - (n : ℤ) + p)) * (1 - 2 * (j : ℂ) + 2 * z)) *
          Complex.exp (4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) =
        Complex.exp (I * Real.pi * (q ^ (-1 - (n : ℤ) + p)) * (1 + 2 * (j : ℂ) + 2 * z)) := by
      rw [← Complex.exp_add, show 4 * I * (j : ℂ) * m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1)) =
          4 * I * (j : ℂ) * (m * ((2 * (z : ℂ) + 1) ^ ((p : ℤ) - 1))) by ring, hm_prev_zpow p]
      congr 1; ring
    rw [he1, ← he2,
      show 2 * I * m * (2 * (z : ℂ) + 1) ^ p = 2 * I * (m * (2 * (z : ℂ) + 1) ^ p) by ring,
      hm_step_zpow p, ← mul_assoc (2 * I) (Real.pi : ℂ), neg_neg, hqz, Complex.cpow_neg_one,
      pow_succ (-1 : ℂ), show (j : ℂ) / q + 1 / 2 = 1 / 2 + (j : ℂ) / q by ring, div_eq_mul_inv]
    dsimp only [q]; ring
  · obtain ⟨_, htan_bot_ne, hbot_val⟩ := hbot_info
    rw [mul_sub, Complex.exp_sub,
      show I * m * (2 * (z : ℂ) + 1) ^ n = I * (m * (2 * (z : ℂ) + 1) ^ n) by ring,
      show 2 * I * m * (2 * (z : ℂ) + 1) ^ n = 2 * I * (m * (2 * (z : ℂ) + 1) ^ n) by ring,
      hm_step_zpow n, show -(n : ℤ) + (n : ℤ) = 0 by ring, zpow_zero, mul_one,
      show I * (Real.pi : ℂ) = Real.pi * I by ring, Complex.exp_pi_mul_I,
      show 2 * I * (Real.pi : ℂ) = 2 * Real.pi * I by ring, Complex.exp_two_pi_mul_I,
      neg_neg, Complex.lerchZeta_neg_one_one_one_half, hqz, Complex.cpow_neg_one,
      one_div_cpow_neg_one,
      show I * m / q = I * (m / (2 * (z : ℂ) + 1)) by rw [hqz]; ring,
      show 2 * I * m / q = 2 * I * (m / (2 * (z : ℂ) + 1)) by rw [hqz]; ring,
      hm_bot_zpow, ← mul_assoc I (Real.pi : ℂ), ← mul_assoc (2 * I) (Real.pi : ℂ)]
    dsimp only [q] at htan_bot_ne hbot_val ⊢
    rw [show I * ((1 + 2 * (z : ℂ)) *
          Complex.exp (I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ)))) *
          Complex.lerchZeta (-Complex.exp (2 * I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ)))))
            1 (1 / 2)) =
        I * (1 + 2 * (z : ℂ)) *
          (Complex.exp (I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ)))) *
            Complex.lerchZeta
              (-Complex.exp (2 * I * Real.pi * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ))))) 1 (1 / 2))
        by ring,
      hbot_val, div_eq_mul_inv (Complex.exp _), ← Complex.exp_neg,
      show -(I * (1 + 2 * (z : ℂ)) *
          (I * Complex.log (-I * Complex.tan ((Real.pi : ℂ) *
            (1 + 2 * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ)))) / 4)))) =
        ((2 * z + 1 : ℕ) : ℂ) *
          Complex.log (-I * Complex.tan ((Real.pi : ℂ) *
            (1 + 2 * ((1 + 2 * (z : ℂ)) ^ (-1 - (n : ℤ)))) / 4)) by
        push_cast; ring_nf; rw [I_sq]; ring,
      Complex.exp_nat_mul, Complex.exp_log htan_bot_ne, pow_succ,
      show I * (((1 + 2 * (z : ℂ)) ^ n)⁻¹ * -1 * (Real.pi / 2)) =
        -(Real.pi * I) / (2 * (1 + 2 * (z : ℂ)) ^ n) by
        rw [show -(Real.pi * I) / (2 * (1 + 2 * (z : ℂ)) ^ n) =
          -(Real.pi * I) * (2 * (1 + 2 * (z : ℂ)) ^ n)⁻¹ by rw [div_eq_mul_inv],
          mul_inv]; ring]
    ring

end Papers.arxiv_2309_03342
