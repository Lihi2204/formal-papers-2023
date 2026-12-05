module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Binomial Fibonacci sums from Chebyshev polynomials", arXiv:2308.04567,
   https://arxiv.org/abs/2308.04567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2308_04567.Prelims

/-!
# Counterexamples for Source Discrepancies in `arXiv:2308.04567`

Compiling disproofs on genuine Mathlib/PaperLib carriers (`Polynomial.Chebyshev.T`,
`Polynomial.Chebyshev.U`, `Int.fib`, `Int.lucas`, `Real.goldenRatio`, `Real.goldenConj`,
`Real.cosh`, `Real.artanh`) for every compiled mathematical discrepancy documented in
`Papers/arxiv_2308_04567/README.md` (`## Formalization Notes`).

## Main declarations

* `counterexample_example3_line295`, `counterexample_example3_line296`,
  `counterexample_example3_line297`, `counterexample_example3_line298`: disproofs of the
  printed expressions in Example 3 (`main.tex`, lines 295--298).
* `counterexample_lemma2_odd_neg_p`, `counterexample_lemma2_even_neg_p`,
  `counterexample_thm6_neg_p`, `counterexample_thm9_neg_p`: disproofs for negative `p` when
  `0 < p` is omitted in Lemma 2, Theorem 6, and Theorem 9 (`main.tex`, lines 387--388, 445--457,
  484--498).
* `counterexample_unnumbered_line414`: disproof of the unnumbered display (`main.tex`,
  lines 414--415).
* `counterexample_example7_line543`: disproof of the third display of Example 7 (`main.tex`,
  line 543) missing `((-1)^n ± 1)`.
* `counterexample_main_id5_lower`: disproof of the lower-sign formula in `\eqref{main_id5}`
  (`main.tex`, line 701).
* `counterexample_lemma4_line749`: disproof of the `p` odd, `n` odd case of Lemma 4
  (`\label{Lem.hspwn3b}`, `main.tex`, line 749).
* `counterexample_thm16_line789`: disproof of the second display of Theorem 16 (`main.tex`,
  line 789).
* `counterexample_thm18_line832`, `counterexample_thm18_line836`: disproofs of the prefactors
  in Theorem 18 (`main.tex`, lines 832--840).
* `counterexample_eq_ormac9f`: disproof of `\eqref{eq.ormac9f}` (`main.tex`, line 887).
* `counterexample_lemma6_line899`, `counterexample_lemma6_line911`,
  `counterexample_lemma6_line911_missing_braces`: disproofs of the second and fourth displays of
  Lemma 6 (`\label{eq.r6f98dl}`, `main.tex`, lines 899 and 911).
* `counterexample_thm23_line991`, `counterexample_thm23_line996`: disproofs of the second and
  fourth displays of Theorem 23 (`\label{thm.kihhjta}`, `main.tex`, lines 991 and 996).
* `counterexample_thm24_line1051`: disproof of Theorem 24 (`main.tex`, line 1051).

## Source correspondence

* `Papers/arxiv_2308_04567/README.md` (`## Formalization Notes`) and
  `main.tex`.

## Formalization Notes

See `Papers/arxiv_2308_04567/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev Finset

private lemma fib_neg_one_val : Int.fib (-1) = 1 := by norm_num
private lemma fib_neg_two_val : Int.fib (-2) = -1 := by norm_num
private lemma fib_one_val : Int.fib 1 = 1 := Int.fib_one
private lemma fib_two_val : Int.fib 2 = 1 := Int.fib_two
private lemma fib_three_val : Int.fib 3 = 2 := by
  have h := Int.fib_add_two 1; norm_num at h; exact h
private lemma fib_four_val : Int.fib 4 = 3 := by
  have h := Int.fib_add_two 2; norm_num [fib_three_val] at h; exact h
private lemma fib_five_val : Int.fib 5 = 5 := by
  have h := Int.fib_add_two 3; norm_num [fib_three_val, fib_four_val] at h; exact h
private lemma fib_six_val : Int.fib 6 = 8 := by
  have h := Int.fib_add_two 4; norm_num [fib_four_val, fib_five_val] at h; exact h

private lemma lucas_neg_three_val : Int.lucas (-3) = -4 := by
  have h := Int.lucas_add_two (-3); norm_num at h; linarith
private lemma lucas_neg_two_val : Int.lucas (-2) = 3 := Int.lucas_neg_two
private lemma lucas_neg_one_val : Int.lucas (-1) = -1 := Int.lucas_neg_one
private lemma lucas_zero_val : Int.lucas 0 = 2 := Int.lucas_zero
private lemma lucas_one_val : Int.lucas 1 = 1 := Int.lucas_one
private lemma lucas_two_val : Int.lucas 2 = 3 := Int.lucas_two
private lemma lucas_three_val : Int.lucas 3 = 4 := by
  have h := Int.lucas_add_two 1; norm_num at h; exact h
private lemma lucas_four_val : Int.lucas 4 = 7 := by
  have h := Int.lucas_add_two 2; norm_num [lucas_three_val] at h; exact h
private lemma lucas_five_val : Int.lucas 5 = 11 := by
  have h := Int.lucas_add_two 3; norm_num [lucas_three_val, lucas_four_val] at h; exact h

private lemma real_one_le_cosh (x : ℝ) : 1 ≤ Real.cosh x := by
  nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]

/-- Source discrepancy 1(a) (Example 3, `main.tex`, line 295): at `n = 1`, the printed RHS
`T_1(√5 α / 2) + T_1(√5 β / 2) = √5 / 2` does not equal the LHS `5 / 2`. -/
theorem counterexample_example3_line295 :
    ∑ k ∈ range (1 + 1), ((1 : ℝ) / ((1 : ℝ) + k)) * ((1 + k).choose (1 - k) : ℝ) *
        (Int.lucas k : ℝ) ≠
      (T ℝ 1).eval (√5 * alpha / 2) + (T ℝ 1).eval (√5 * beta / 2) := by
  rw [sum_range_succ, sum_range_one]
  simp only [T_one, eval_X]
  intro h
  norm_num [lucas_zero_val, lucas_one_val] at h
  have h1 : (5 / 2 : ℝ) = √5 / 2 := by
    rw [h, ← add_div, ← mul_add, alpha_add_beta, mul_one]
  have hsq := congrArg (· ^ 2) h1
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

/-- Source discrepancy 1(b) (Example 3, `main.tex`, line 296): at `n = 1`, the printed RHS
`(T_1(√5 α / 2) - T_1(√5 β / 2)) / √5 = √5 / 2` does not equal the LHS `1 / 2`. -/
theorem counterexample_example3_line296 :
    ∑ k ∈ range (1 + 1), ((1 : ℝ) / ((1 : ℝ) + k)) * ((1 + k).choose (1 - k) : ℝ) *
        (Int.fib k : ℝ) ≠
      ((T ℝ 1).eval (√5 * alpha / 2) - (T ℝ 1).eval (√5 * beta / 2)) / √5 := by
  rw [sum_range_succ, sum_range_one]
  simp only [T_one, eval_X]
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  intro h
  norm_num [fib_one_val] at h
  have hrhs : (√5 * alpha / 2 - √5 * beta / 2) / √5 = √5 / 2 := by
    rw [← sub_div, ← mul_sub, alpha_sub_beta]; field_simp [hs5]
  rw [hrhs] at h
  have hsq := congrArg (· ^ 2) h
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

/-- Source discrepancy 1(c) (Example 3, `main.tex`, line 297): at `n = 1`, the printed RHS
`T_1(2α) + T_1(2β) = 2` does not equal the LHS `4`. -/
theorem counterexample_example3_line297 :
    ∑ k ∈ range (1 + 1), (4 : ℝ) ^ k * ((1 : ℝ) / ((1 : ℝ) + k)) *
        ((1 + k).choose (1 - k) : ℝ) * (Int.lucas k : ℝ) ≠
      (T ℝ 1).eval (2 * alpha) + (T ℝ 1).eval (2 * beta) := by
  rw [sum_range_succ, sum_range_one]
  simp only [T_one, eval_X]
  intro h
  norm_num [lucas_zero_val, lucas_one_val] at h
  rw [← mul_add, alpha_add_beta] at h
  norm_num at h

/-- Source discrepancy 1(d) (Example 3, `main.tex`, line 298): at `n = 2`, the printed RHS
`(T_2(2α) - T_2(2β)) / √5 = 8` does not equal the LHS `16`. -/
theorem counterexample_example3_line298 :
    ∑ k ∈ range (2 + 1), (4 : ℝ) ^ k * ((2 : ℝ) / ((2 : ℝ) + k)) *
        ((2 + k).choose (2 - k) : ℝ) * (Int.fib k : ℝ) ≠
      ((T ℝ 2).eval (2 * alpha) - (T ℝ 2).eval (2 * beta)) / √5 := by
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  simp only [T_two, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  intro h
  norm_num [fib_one_val, fib_two_val] at h
  have hrhs : (2 * (2 * alpha) ^ 2 - 2 * (2 * beta) ^ 2) / √5 = 8 := by
    rw [show 2 * (2 * alpha) ^ 2 - 2 * (2 * beta) ^ 2 =
        8 * (alpha + beta) * (alpha - beta) by ring, alpha_add_beta, alpha_sub_beta]
    field_simp [hs5]
  linarith

/-- Source discrepancy 2(a) (Lemma 2, `main.tex`, line 387): for odd
`p = -1` and `n = 1`, the LHS is `-√5 < 0` while `cosh(artanh(2 / (√5 F_{-1}))) ≥ 1 > 0`. -/
theorem counterexample_lemma2_odd_neg_p :
    (T ℝ 1).eval (√5 * (Int.fib (-1) : ℝ) / (Int.lucas (-1) : ℝ)) ≠
      Real.cosh (1 * Real.artanh (2 / (√5 * (Int.fib (-1) : ℝ)))) := by
  simp only [T_one, eval_X, fib_neg_one_val, lucas_neg_one_val, Int.cast_one, Int.cast_neg,
    mul_one, div_neg, div_one, one_mul]
  intro h
  have hcosh := real_one_le_cosh (Real.artanh (2 / √5))
  have hs5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Source discrepancy 2(b) (Lemma 2, `main.tex`, line 388): for even
`p = -2` and `n = 1`, the LHS is `-3 / √5 < 0` while `cosh(artanh(2 / L_{-2})) ≥ 1 > 0`. -/
theorem counterexample_lemma2_even_neg_p :
    (T ℝ 1).eval ((Int.lucas (-2) : ℝ) / (√5 * (Int.fib (-2) : ℝ))) ≠
      Real.cosh (1 * Real.artanh (2 / (Int.lucas (-2) : ℝ))) := by
  simp only [T_one, eval_X, lucas_neg_two_val, fib_neg_two_val, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, mul_neg, mul_one, div_neg, one_mul]
  intro h
  have hcosh := real_one_le_cosh (Real.artanh (2 / 3))
  have hpos : 0 < (3 : ℝ) / √5 := by positivity
  linarith

/-- Source discrepancy 2(c) (Theorem 6, `main.tex`, line 453): for odd
`p = -1`, `n = 1`, `t = 0`, the LHS is `2 > 0` while the RHS is `-2 / √5 * cosh(...) < 0`. -/
theorem counterexample_thm6_neg_p :
    ∑ k ∈ range (1 + 1), (-4 : ℝ) ^ k * ((1 : ℝ) / ((1 : ℝ) + k)) *
        ((1 + k).choose (1 - k) : ℝ) *
        ((Int.fib (-1 * (k : ℤ) + 0) : ℝ) / (Int.lucas (-1) : ℝ) ^ k) ≠
      Real.cosh (1 * Real.artanh (2 / (√5 * (Int.fib (-1) : ℝ)))) *
        (-(Int.lucas 0 : ℝ) / √5) := by
  rw [sum_range_succ, sum_range_one]
  intro h
  norm_num [fib_neg_one_val, lucas_neg_one_val, lucas_zero_val] at h
  have hcosh := real_one_le_cosh (Real.artanh (2 / √5))
  have hpos : 0 < Real.cosh (Real.artanh (2 / √5)) * (2 / √5) := by positivity
  have hneg : Real.cosh (Real.artanh (2 / √5)) * (-2 / √5) =
      -(Real.cosh (Real.artanh (2 / √5)) * (2 / √5)) := by ring
  linarith

/-- Source discrepancy 2(d) (Theorem 9, `main.tex`, line 494): for non-zero even `p = -2`,
`n = 1`, and `t = 0`, the LHS is `6 / 5 > 0` while the RHS is `-2 / √5 * cosh(...) < 0`. -/
theorem counterexample_thm9_neg_p :
    ∑ k ∈ range (1 / 2 + 1), (16 / (5 * (Int.fib (-2) : ℝ) ^ 2)) ^ k *
        (((1 + 2 * k).choose (1 - 2 * k) : ℝ) * (Int.fib (2 * (-2) * (k : ℤ) + 0) : ℝ) /
            ((1 : ℝ) + 2 * k) -
          if 2 * k + 1 ≤ 1 then
            (4 / (5 * (Int.fib (-2) : ℝ))) *
              ((1 + (2 * k + 1)).choose (1 - (2 * k + 1)) : ℝ) *
              (Int.lucas (-2 * (2 * (k : ℤ) + 1) + 0) : ℝ) / ((1 : ℝ) + 2 * k + 1)
          else 0) ≠
      (1 / (√5 * (1 : ℝ))) * Real.cosh (1 * Real.artanh (2 / (Int.lucas (-2) : ℝ))) *
        (-(Int.lucas 0 : ℝ)) := by
  rw [show 1 / 2 + 1 = 1 by rfl, sum_range_one]
  intro h
  norm_num [fib_neg_two_val, lucas_neg_two_val, lucas_zero_val] at h
  have hcosh := real_one_le_cosh (Real.artanh (2 / 3))
  have hpos : 0 < (√5)⁻¹ * Real.cosh (Real.artanh (2 / 3)) * 2 := by positivity
  linarith

/-- Source discrepancy 3 (unnumbered display, `main.tex`, lines 414--415): even after replacing
`625^k` by `625^n`, at `n = 1` and `p = 1` the printed LHS `6073 / 25` does not equal `313 / 25`. -/
theorem counterexample_unnumbered_line414 :
    ∑ k ∈ range (2 * 1 + 1), (4 / 5 : ℝ) ^ k * ((2 * 1 + k).choose (2 * 1 - k) : ℝ) *
        (((4 : ℝ) ^ k + (-1 : ℝ) ^ k) / (2 * 1 + k)) *
        ((Int.lucas (2 * 1) : ℝ) / (Int.fib (2 * 1) : ℝ)) ^ (2 * k) ≠
      ((625 : ℝ) ^ 1 * (Int.fib 1 : ℝ) ^ (8 * 1) + (Int.lucas 1 : ℝ) ^ (8 * 1)) /
        (2 * 1 * (25 : ℝ) ^ 1 * (Int.fib (2 * 1) : ℝ) ^ (4 * 1)) := by
  rw [show 2 * 1 + 1 = 3 by rfl, sum_range_succ, sum_range_succ, sum_range_one]
  norm_num [lucas_two_val, fib_two_val, fib_one_val, lucas_one_val]

/-- Source discrepancy 4 (Example 7, `main.tex`, line 543): at `n = 1` (lower sign `-`), the LHS
is `-4` while the printed RHS (missing `((-1)^n - 1)`) is `F_3 = 2`. -/
theorem counterexample_example7_line543 :
    ∑ k ∈ range (1 + 1), (-4 : ℝ) ^ k * ((1 : ℝ) / ((1 : ℝ) + k)) *
        ((1 + k).choose (1 - k) : ℝ) *
        ((Int.fib (2 * k) : ℝ) - (-1 : ℝ) ^ k * (Int.fib k : ℝ)) ≠
      ∑ k ∈ range (1 / 2 + 1), (Nat.choose 1 (2 * k) : ℝ) * (4 : ℝ) ^ k *
        (Int.fib (3 * (1 - k)) : ℝ) := by
  rw [sum_range_succ, sum_range_one, show 1 / 2 + 1 = 1 by rfl, sum_range_one]
  norm_num [fib_one_val, fib_two_val, fib_three_val]

/-- Source discrepancy 5 (Equation `\eqref{main_id5}`, `main.tex`, line 701): for the lower sign at
`n = 1` and `x = 0`, the LHS is `-1` while the printed RHS `+U_0(0)` is `1`. -/
theorem counterexample_main_id5_lower :
    ∑ k ∈ Icc (1 : ℕ) 1, (-2 : ℝ) ^ k * ((k : ℝ) / ((1 : ℝ) + (k : ℝ))) *
        ((1 + k).choose (1 - k) : ℝ) * (1 + (0 : ℝ)) ^ (k - 1) ≠
      (U ℝ (1 - 1 : ℤ)).eval 0 := by
  rw [Icc_self, sum_singleton]
  norm_num

/-- Source discrepancy 6 (Lemma 4, `main.tex`, line 749): for odd `p = 1`
and odd `n = 1`, `U_1(√5 F_1 / 2) = √5` does not equal `F_1 F_2 F_1 / L_1 = 1`. -/
theorem counterexample_lemma4_line749 :
    (U ℝ 1).eval (√5 * (Int.fib 1 : ℝ) / 2) ≠
      (Int.fib 1 : ℝ) * (Int.fib (1 * (1 + 1)) : ℝ) * (Int.fib 1 : ℝ) / (Int.lucas 1 : ℝ) := by
  simp only [U_one, eval_mul, eval_ofNat, eval_X]
  intro h
  norm_num [fib_one_val, fib_two_val, lucas_one_val] at h
  have h1 : √5 = 1 := by linarith
  have hsq := congrArg (· ^ 2) h1
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
  norm_num at hsq

/-- Source discrepancy 7 (Theorem 16, `main.tex`, line 789): at `n = 1` and `t = 1`, the LHS is `4`
while the printed RHS `(1/10)(4 L_5 - L_{-3})` is `24 / 5`. -/
theorem counterexample_thm16_line789 :
    ∑ k ∈ Icc (1 : ℕ) 1, (-2 : ℝ) ^ (1 - k) * ((k : ℝ) / ((1 : ℝ) + (k : ℝ))) *
        ((1 + k).choose (1 - k) : ℝ) * (Int.fib (5 * (k : ℤ) + 1) : ℝ) ≠
      (1 / 10 : ℝ) * ((4 : ℝ) ^ 1 * (Int.lucas (1 + 1 + 3) : ℝ) -
        (Int.lucas (1 - 1 - 3) : ℝ)) := by
  rw [Icc_self, sum_singleton]
  norm_num [fib_six_val, lucas_five_val, lucas_neg_three_val]

/-- Source discrepancy 8(a) (Theorem 18, `main.tex`, line 832): at `n = 1` and `t = 0`, the first
sum equals `1 / 2` while the printed RHS `-(1/2) L_1 L_3` equals `-2`. -/
theorem counterexample_thm18_line832 :
    ∑ k ∈ Icc (1 : ℕ) 1, (-4 : ℝ) ^ (k - 1) * ((k : ℝ) / ((1 : ℝ) + (k : ℝ))) *
        ((1 + k).choose (1 - k) : ℝ) * (Int.lucas ((k : ℤ) + 0) : ℝ) ≠
      -(1 / 2 : ℝ) * (Int.lucas (0 + 1) : ℝ) * (Int.lucas (3 * 1) : ℝ) := by
  rw [Icc_self, sum_singleton]
  norm_num [lucas_one_val, lucas_three_val]

/-- Source discrepancy 8(b) (Theorem 18, `main.tex`, line 836): at `n = 1` and `t = 0`, the second
sum equals `1 / 2` while the printed RHS `-(1/2) F_1 L_3` equals `-2`. -/
theorem counterexample_thm18_line836 :
    ∑ k ∈ Icc (1 : ℕ) 1, (-4 : ℝ) ^ (k - 1) * ((k : ℝ) / ((1 : ℝ) + (k : ℝ))) *
        ((1 + k).choose (1 - k) : ℝ) * (Int.fib ((k : ℤ) + 0) : ℝ) ≠
      -(1 / 2 : ℝ) * (Int.fib (0 + 1) : ℝ) * (Int.lucas (3 * 1) : ℝ) := by
  rw [Icc_self, sum_singleton]
  norm_num [fib_one_val, lucas_three_val]

/-- Source discrepancy 9 (Equation `\eqref{eq.ormac9f}`, `main.tex`, line 887): at `n = 2`,
`p = 3`, `q = 1`, the LHS is `-(3/2)i` while the printed RHS is real `17 / 10`. -/
theorem counterexample_eq_ormac9f :
    (U ℂ (2 - 1 : ℤ)).eval
        (Complex.I ^ (3 - 1 + 1 : ℤ) * (Int.fib (3 + 1) : ℂ) * (Int.fib (3 - 1) : ℂ) /
          (2 * (Int.fib 1 : ℂ) * (Int.fib 3 : ℂ))) ≠
      ((Int.fib 3 : ℂ) ^ (2 * 2) + (-1 : ℂ) ^ (3 - 1 : ℤ) * (Int.fib 1 : ℂ) ^ (2 * 2)) /
        ((Int.fib 1 : ℂ) ^ (2 - 1) * (Int.fib 3 : ℂ) ^ (2 - 1) *
          ((Int.fib 3 : ℂ) ^ 2 + (-1 : ℂ) ^ (3 - 1 : ℤ) * (Int.fib 1 : ℂ) ^ 2)) := by
  simp only [show (2 - 1 : ℤ) = 1 by rfl, U_one, eval_mul, eval_ofNat, eval_X,
    show (3 + 1 : ℤ) = 4 by rfl, show (3 - 1 : ℤ) = 2 by rfl,
    fib_four_val, fib_two_val, fib_one_val, fib_three_val]
  intro h
  have hI3 : Complex.I ^ (2 + 1 : ℤ) = -Complex.I := by
    rw [zpow_add₀ Complex.I_ne_zero, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      zpow_natCast, Complex.I_sq]; ring
  rw [hI3] at h
  have him := congrArg Complex.im h
  norm_num [Complex.div_ofNat] at him

private lemma complex_log_ofReal_of_neg {r : ℝ} (hr : r < 0) :
    Complex.log (r : ℂ) = ↑(Real.log (-r)) + ↑Real.pi * Complex.I := by
  have h : (r : ℂ) = ↑(-r) * (-1 : ℂ) := by push_cast; ring
  rw [h, Complex.log_ofReal_mul (neg_pos.mpr hr) (by norm_num), Complex.log_neg_one]

private lemma exp_pi_div_two_mul_I :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma complex_cpow_half_neg_sq {a : ℝ} (ha : 0 ≤ a) :
    ((-(a ^ 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = Complex.I * (a : ℂ) := by
  rw [Complex.ofReal_cpow_of_nonpos (by nlinarith [sq_nonneg a]),
    show (-↑(-(a ^ 2)) : ℂ) = ((a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (sq_nonneg a), ← Real.sqrt_eq_rpow, Real.sqrt_sq ha,
    show ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    exp_pi_div_two_mul_I]
  ring

private lemma complexBeta_cpow_nat_add_half (m : ℕ) :
    complexBeta ^ ((m : ℂ) + (1 : ℂ) / 2) =
      (-1 : ℂ) ^ m * Complex.I *
        ((((-beta) ^ (2 * (m : ℤ) + 1)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hb_neg : beta < 0 := beta_neg
  have hb_ne : complexBeta ≠ 0 := by
    rw [complexBeta_def]; exact Complex.ofReal_ne_zero.mpr beta_ne_zero
  rw [Complex.cpow_def_of_ne_zero hb_ne, complexBeta_def, complex_log_ofReal_of_neg hb_neg,
    show (↑(Real.log (-beta)) + ↑Real.pi * Complex.I) * ((m : ℂ) + (1 : ℂ) / 2) =
      ↑(Real.log (-beta) * ((2 * (m : ℤ) + 1 : ℤ) / 2 : ℝ)) +
        ((m : ℂ) * (↑Real.pi * Complex.I) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    exp_pi_div_two_mul_I]
  have hrp : Complex.exp ↑(Real.log (-beta) * ((2 * (m : ℤ) + 1 : ℤ) / 2 : ℝ)) =
      ((((-beta) ^ (2 * (m : ℤ) + 1)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Real.rpow_def_of_pos (neg_pos.mpr hb_neg),
      ← Real.rpow_intCast (-beta) (2 * (m : ℤ) + 1),
      ← Real.rpow_mul (neg_nonneg.mpr hb_neg.le)]
    congr 2; ring
  rw [hrp]; ring

private lemma complexBeta_cpow_three_halves :
    complexBeta ^ ((1 : ℂ) + (1 : ℂ) / 2) =
      -Complex.I * ((((-beta) ^ ((3 : ℕ) : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  simpa [show 2 * (1 : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl] using complexBeta_cpow_nat_add_half 1

private lemma complexBeta_cpow_five_halves :
    complexBeta ^ ((2 : ℂ) + (1 : ℂ) / 2) =
      Complex.I * ((((-beta) ^ ((5 : ℕ) : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  simpa [show 2 * (2 : ℤ) + 1 = ((5 : ℕ) : ℤ) by rfl] using complexBeta_cpow_nat_add_half 2

private lemma complexBeta_rpow_half_sq (n : ℕ) (hn : Odd (n : ℤ)) :
    ((((-beta) ^ (n : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = -complexBeta ^ n := by
  have hr : (((-beta) ^ (n : ℤ)) ^ (1 / 2 : ℝ)) ^ 2 = -beta ^ n := by
    rw [← Real.rpow_natCast,
      ← Real.rpow_mul (zpow_nonneg (neg_nonneg.mpr beta_neg.le) (n : ℤ)),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, Odd.neg_zpow hn beta,
      zpow_natCast]
  simpa [Complex.ofRealHom_eq_coe, complexBeta_def] using congrArg Complex.ofRealHom hr

private lemma complexBeta_pow_mul_sq_cpow_half {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (hn : Odd (n : ℤ)) :
    (((d ^ 2 : ℝ) : ℂ) * complexBeta ^ n) ^ (1 / 2 : ℂ) =
      Complex.I * (d : ℂ) * ((((-beta) ^ (n : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hpos : 0 ≤ (-beta) ^ (n : ℤ) := zpow_nonneg (neg_nonneg.mpr beta_neg.le) (n : ℤ)
  have hnn : 0 ≤ d * ((-beta) ^ (n : ℤ)) ^ (1 / 2 : ℝ) := mul_nonneg hd (Real.rpow_nonneg hpos _)
  have hr : d ^ 2 * beta ^ n = -((d * ((-beta) ^ (n : ℤ)) ^ (1 / 2 : ℝ)) ^ 2) := by
    rw [mul_pow, ← Real.rpow_natCast (((-beta) ^ (n : ℤ)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hpos, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
      Real.rpow_one, Odd.neg_zpow hn beta, zpow_natCast]
    ring
  have harg : ((d ^ 2 : ℝ) : ℂ) * complexBeta ^ n =
      ((-((d * ((-beta) ^ (n : ℤ)) ^ (1 / 2 : ℝ)) ^ 2) : ℝ) : ℂ) := by
    simpa [Complex.ofRealHom_eq_coe, complexBeta_def] using congrArg Complex.ofRealHom hr
  rw [harg, complex_cpow_half_neg_sq hnn]
  push_cast; ring

private lemma complexAlpha_inv : complexAlpha⁻¹ = -complexBeta := by
  rw [complexAlpha_def, complexBeta_def]; exact_mod_cast alpha_inv

private lemma complexBeta_sq : complexBeta ^ 2 = complexBeta + 1 := by
  rw [complexBeta_def]; exact_mod_cast beta_sq

private lemma complexBeta_cube : complexBeta ^ 3 = 2 * complexBeta + 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, complexBeta_sq]; ring_nf; rw [complexBeta_sq]; ring

private lemma complexBeta_pow_four : complexBeta ^ 4 = 3 * complexBeta + 2 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, complexBeta_sq]; ring_nf; rw [complexBeta_sq]; ring

private lemma complexBeta_pow_five : complexBeta ^ 5 = 5 * complexBeta + 3 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, complexBeta_cube, complexBeta_sq]
  ring_nf; rw [complexBeta_sq]; ring

private lemma complex_sqrt_five : (√5 : ℂ) = 1 - 2 * complexBeta := by
  rw [complexBeta_def, beta_def]; push_cast; ring

private lemma chebU_three_eval (x : ℂ) : (U ℂ 3).eval x = 8 * x ^ 3 - 4 * x := by
  have h := congrArg (Polynomial.eval x) (U_add_two ℂ 1)
  rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, U_two, U_one] at h
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_pow, eval_one] at h
  linear_combination h

/-- Source discrepancy 10(a) (Lemma 6, `main.tex`, line 899): at `n = 1`,
`p = 1`, `q = 1`, the printed exponent `(q+1)(n+5/2) + \lfloor q/2 \rfloor + p = 8` gives `-β^3`
instead of `+β^3 ≠ 0`. -/
theorem counterexample_lemma6_line899 :
    (-1 : ℂ) ^ (((1 : ℂ) + 1) * ((1 : ℂ) + 5 / 2) + ((1 / 2 : ℤ) : ℂ) + 1) *
        complexBeta ^ ((1 : ℂ) + (1 : ℂ) / 2) *
        (U ℂ (2 * 1 - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ ((1 : ℤ) + 1) * (Int.fib 1 : ℂ) ^ 2) /
              (4 * (Int.fib 1 : ℂ) * (Int.fib (1 + 1) : ℂ)) *
              complexBeta ^ (2 * 1 + 1)) ^ (1 / 2 : ℂ)) ≠
      ((Int.fib (1 + 1) : ℂ) ^ (2 * 1 + 1) * complexBeta ^ (1 * 1 + 1) -
          (Int.fib 1 : ℂ) ^ (2 * 1) * (Int.fib (1 + 1) : ℂ) *
            (-complexAlpha) ^ ((1 : ℤ) * 1 - 1) +
          (Int.fib (1 + 1) : ℂ) ^ (2 * 1) * (Int.fib 1 : ℂ) *
            complexBeta ^ (1 * 1 + 1 + 1) -
          (Int.fib 1 : ℂ) ^ (2 * 1 + 1) * (-complexAlpha) ^ ((1 : ℤ) * 1 - 1 - 1)) /
        (((Int.fib 1 : ℂ) * (Int.fib (1 + 1) : ℂ)) ^ ((1 : ℂ) - 1 / 2) *
          ((Int.fib (1 + 1) : ℂ) ^ 2 +
            (Int.fib 1 : ℂ) * (Int.fib (1 + 1) : ℂ) * (Int.lucas 1 : ℂ) +
            (-1 : ℂ) ^ (1 : ℤ) * (Int.fib 1 : ℂ) ^ 2)) := by
  have hb3_ne : complexBeta ^ 3 ≠ 0 := pow_ne_zero 3 complexBeta_ne_zero
  have hcoef : ((-1 : ℂ) ^ ((1 : ℤ) + 1) * (Int.fib 1 : ℂ) ^ 2) /
      (4 * (Int.fib 1 : ℂ) * (Int.fib (1 + 1) : ℂ)) = (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
    norm_num [fib_one_val, fib_two_val]
  have hrad := complexBeta_pow_mul_sq_cpow_half (by norm_num : (0 : ℝ) ≤ 1 / 2) 3 (by decide)
  have hexp : (-1 : ℂ) ^ (((1 : ℂ) + 1) * ((1 : ℂ) + 5 / 2) + ((0 : ℤ) : ℂ) + 1) = 1 := by
    rw [show ((1 : ℂ) + 1) * ((1 : ℂ) + 5 / 2) + ((0 : ℤ) : ℂ) + 1 = ((8 : ℤ) : ℂ) by
      push_cast; ring, Complex.cpow_intCast]; norm_num
  have hden1 : ((Int.fib 1 : ℂ) * (Int.fib (1 + 1) : ℂ)) ^ ((1 : ℂ) - 1 / 2) = 1 := by
    rw [show (Int.fib 1 : ℂ) * (Int.fib (1 + 1) : ℂ) = 1 by norm_num [fib_one_val, fib_two_val],
      Complex.one_cpow]
  intro h
  rw [show ((1 : ℤ) / 2 : ℤ) = 0 by decide, hexp, one_mul, complexBeta_cpow_three_halves,
    hcoef, show 2 * 1 + 1 = 3 by rfl, hrad, show (2 * 1 - 1 : ℤ) = 1 by rfl, U_one, eval_mul,
    eval_ofNat, eval_X, hden1, one_mul, show (1 + 1 : ℤ) = 2 by rfl] at h
  set R3 : ℂ := ((((-beta) ^ ((3 : ℕ) : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hR3 : R3 ^ 2 = -complexBeta ^ 3 := complexBeta_rpow_half_sq 3 (by decide)
  have hlhs : -Complex.I * R3 * (2 * (Complex.I * ((1 / 2 : ℝ) : ℂ) * R3)) =
      -complexBeta ^ 3 := by
    push_cast
    calc -Complex.I * R3 * (2 * (Complex.I * (1 / 2) * R3))
        = -(Complex.I ^ 2) * R3 ^ 2 := by ring
      _ = -complexBeta ^ 3 := by rw [Complex.I_sq, hR3]; ring
  rw [hlhs] at h
  norm_num [fib_two_val, fib_one_val, lucas_one_val] at h
  rw [complexAlpha_inv, complexBeta_sq, complexBeta_cube] at h
  exact hb3_ne (by rw [complexBeta_cube]; linear_combination -h / 2)

/-- Source discrepancy 10(b) (Lemma 6, `main.tex`, line 911): at `n = 1`,
`p = 1`, `q = 1`, the printed leading numerator term `L_1^3 β^2` differs from `L_2^3 β^2` by
`-26 β^2`. -/
theorem counterexample_lemma6_line911 :
    (-1 : ℂ) ^ (((1 : ℂ) + 1) * ((1 : ℂ) + 3 / 2) + 2 * ((1 / 2 : ℤ) : ℂ) + 1) *
        complexBeta ^ ((1 : ℂ) + (1 : ℂ) / 2) *
        (U ℂ (2 * 1 - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ ((1 : ℤ) + 1) * 5 * (Int.fib 1 : ℂ) ^ 2) /
              (4 * (Int.lucas 1 : ℂ) * (Int.lucas (1 + 1) : ℂ)) *
              complexBeta ^ (2 * 1 + 1)) ^ (1 / 2 : ℂ)) ≠
      ((Int.lucas 1 : ℂ) ^ (2 * 1 + 1) * complexBeta ^ (1 * 1 + 1) -
          (Int.lucas 1 : ℂ) ^ (2 * 1) * (Int.lucas (1 + 1) : ℂ) *
            (-complexAlpha) ^ ((1 : ℤ) * 1 - 1) +
          (Int.lucas (1 + 1) : ℂ) ^ (2 * 1) * (Int.lucas 1 : ℂ) *
            complexBeta ^ (1 * 1 + 1 + 1) -
          (Int.lucas 1 : ℂ) ^ (2 * 1 + 1) * (-complexAlpha) ^ ((1 : ℤ) * 1 - 1 - 1)) /
        (((Int.lucas 1 : ℂ) * (Int.lucas (1 + 1) : ℂ)) ^ ((1 : ℂ) - 1 / 2) *
          ((Int.lucas (1 + 1) : ℂ) ^ 2 +
            (Int.lucas 1 : ℂ) * (Int.lucas (1 + 1) : ℂ) * (Int.lucas 1 : ℂ) +
            (-1 : ℂ) ^ (1 : ℤ) * (Int.lucas 1 : ℂ) ^ 2)) := by
  have hcoef : ((-1 : ℂ) ^ ((1 : ℤ) + 1) * 5 * (Int.fib 1 : ℂ) ^ 2) /
      (4 * (Int.lucas 1 : ℂ) * (Int.lucas (1 + 1) : ℂ)) =
      (((√5 / (2 * √3)) ^ 2 : ℝ) : ℂ) := by
    have hr : ((-1 : ℝ) ^ ((1 : ℤ) + 1) * 5 * (Int.fib 1 : ℝ) ^ 2) /
        (4 * (Int.lucas 1 : ℝ) * (Int.lucas (1 + 1) : ℝ)) = (√5 / (2 * √3)) ^ 2 := by
      simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), show (1 + 1 : ℤ) = 2 by rfl]
      norm_num [fib_one_val, lucas_one_val, lucas_two_val]
    simpa [Complex.ofRealHom_eq_coe] using congrArg Complex.ofRealHom hr
  have hrad := complexBeta_pow_mul_sq_cpow_half (by positivity : (0 : ℝ) ≤ √5 / (2 * √3))
    3 (by decide)
  have hden_cpow : ((Int.lucas 1 : ℂ) * (Int.lucas (1 + 1) : ℂ)) ^ ((1 : ℂ) - 1 / 2) =
      (√3 : ℂ) := by
    rw [show (Int.lucas 1 : ℂ) * (Int.lucas (1 + 1) : ℂ) = ((3 : ℝ) : ℂ) by
        norm_num [lucas_one_val, lucas_two_val],
      show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.sqrt_eq_rpow]
  have hs3 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√3 : ℝ) ≠ 0)
  have hexp : (-1 : ℂ) ^ (((1 : ℂ) + 1) * ((1 : ℂ) + 3 / 2) + 2 * ((0 : ℤ) : ℂ) + 1) = 1 := by
    rw [show ((1 : ℂ) + 1) * ((1 : ℂ) + 3 / 2) + 2 * ((0 : ℤ) : ℂ) + 1 = ((6 : ℤ) : ℂ) by
      push_cast; ring, Complex.cpow_intCast]; norm_num
  intro h
  rw [show ((1 : ℤ) / 2 : ℤ) = 0 by decide, hexp, one_mul, complexBeta_cpow_three_halves,
    hcoef, show 2 * 1 + 1 = 3 by rfl, hrad, show (2 * 1 - 1 : ℤ) = 1 by rfl, U_one, eval_mul,
    eval_ofNat, eval_X, hden_cpow, show (1 + 1 : ℤ) = 2 by rfl] at h
  set R3 : ℂ := ((((-beta) ^ ((3 : ℕ) : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hR3 : R3 ^ 2 = -complexBeta ^ 3 := complexBeta_rpow_half_sq 3 (by decide)
  have hlhs : -Complex.I * R3 * (2 * (Complex.I * ((√5 / (2 * √3) : ℝ) : ℂ) * R3)) =
      (4 * complexBeta + 3) / (√3 : ℂ) := by
    push_cast
    have hstep : -Complex.I * R3 * (2 * (Complex.I * ((√5 : ℂ) / (2 * (√3 : ℂ))) * R3)) =
        -(Complex.I ^ 2) * R3 ^ 2 * (√5 : ℂ) / (√3 : ℂ) := by field_simp [hs3]
    rw [hstep, Complex.I_sq, hR3, complexBeta_cube, complex_sqrt_five]
    have hnum : -(-1 : ℂ) * -(2 * complexBeta + 1) * (1 - 2 * complexBeta) =
        4 * complexBeta + 3 := by linear_combination 4 * complexBeta_sq
    rw [hnum]
  rw [hlhs] at h
  norm_num [lucas_one_val, lucas_two_val] at h
  rw [complexAlpha_inv, complexBeta_sq, complexBeta_cube] at h
  have hmul : 44 * complexBeta + 33 = 18 * complexBeta + 7 := by
    have h' := congrArg (· * (11 * (√3 : ℂ))) h
    have h11s3 : 11 * (√3 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs3
    field_simp [hs3, h11s3] at h'; linear_combination h'
  exact pow_ne_zero 2 complexBeta_ne_zero (by linear_combination complexBeta_sq + hmul / 26)

/-- Source discrepancy 10(c) (Lemma 6, `main.tex`, line 911): even with
`L_{p+q}^{2n+1}` corrected, the unbraced `L_p^2n` parses as `L_p^2 * n`, which fails at
`n = 2`, `p = 2`, `q = 1` (`L_2^2 * 2 = 18 ≠ 81 = L_2^4`). -/
theorem counterexample_lemma6_line911_missing_braces :
    (-1 : ℂ) ^ (((1 : ℂ) + 1) * ((2 : ℂ) + 3 / 2) + 2 * ((1 / 2 : ℤ) : ℂ) + 2) *
        complexBeta ^ ((2 : ℂ) + (1 : ℂ) / 2) *
        (U ℂ (2 * 2 - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ ((1 : ℤ) + 1) * 5 * (Int.fib 1 : ℂ) ^ 2) /
              (4 * (Int.lucas 2 : ℂ) * (Int.lucas (2 + 1) : ℂ)) *
              complexBeta ^ (2 * 2 + 1)) ^ (1 / 2 : ℂ)) ≠
      ((Int.lucas (2 + 1) : ℂ) ^ (2 * 2 + 1) * complexBeta ^ (1 * 2 + 2) -
          (Int.lucas 2 : ℂ) ^ 2 * 2 * (Int.lucas (2 + 1) : ℂ) *
            (-complexAlpha) ^ ((1 : ℤ) * 2 - 2) +
          (Int.lucas (2 + 1) : ℂ) ^ (2 * 2) * (Int.lucas 2 : ℂ) *
            complexBeta ^ (1 * 2 + 2 + 1) -
          (Int.lucas 2 : ℂ) ^ (2 * 2 + 1) * (-complexAlpha) ^ ((1 : ℤ) * 2 - 2 - 1)) /
        (((Int.lucas 2 : ℂ) * (Int.lucas (2 + 1) : ℂ)) ^ ((2 : ℂ) - 1 / 2) *
          ((Int.lucas (2 + 1) : ℂ) ^ 2 +
            (Int.lucas 2 : ℂ) * (Int.lucas (2 + 1) : ℂ) * (Int.lucas 1 : ℂ) +
            (-1 : ℂ) ^ (1 : ℤ) * (Int.lucas 2 : ℂ) ^ 2)) := by
  have hcoef : ((-1 : ℂ) ^ ((1 : ℤ) + 1) * 5 * (Int.fib 1 : ℂ) ^ 2) /
      (4 * (Int.lucas 2 : ℂ) * (Int.lucas (2 + 1) : ℂ)) =
      (((√5 / (4 * √3)) ^ 2 : ℝ) : ℂ) := by
    have hr : ((-1 : ℝ) ^ ((1 : ℤ) + 1) * 5 * (Int.fib 1 : ℝ) ^ 2) /
        (4 * (Int.lucas 2 : ℝ) * (Int.lucas (2 + 1) : ℝ)) = (√5 / (4 * √3)) ^ 2 := by
      simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), show (2 + 1 : ℤ) = 3 by rfl]
      norm_num [fib_one_val, lucas_two_val, lucas_three_val]
    simpa [Complex.ofRealHom_eq_coe] using congrArg Complex.ofRealHom hr
  have hrad := complexBeta_pow_mul_sq_cpow_half (by positivity : (0 : ℝ) ≤ √5 / (4 * √3))
    5 (by decide)
  have hden_cpow : ((Int.lucas 2 : ℂ) * (Int.lucas (2 + 1) : ℂ)) ^ ((2 : ℂ) - 1 / 2) =
      24 * (√3 : ℂ) := by
    have h12 : (12 : ℝ) ^ (3 / 2 : ℝ) = 24 * √3 := by
      have hp1 : 0 ≤ (12 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
      have hp2 : 0 ≤ 24 * √3 := by positivity
      have hs1 : ((12 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 1728 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hs2 : (24 * √3) ^ 2 = 1728 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith
    rw [show (Int.lucas 2 : ℂ) * (Int.lucas (2 + 1) : ℂ) = ((12 : ℝ) : ℂ) by
        norm_num [lucas_two_val, lucas_three_val],
      show (2 : ℂ) - 1 / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 12), h12]; push_cast; ring
  have hs3 : (√3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√3 : ℝ) ≠ 0)
  have hexp : (-1 : ℂ) ^ (((1 : ℂ) + 1) * ((2 : ℂ) + 3 / 2) + 2 * ((0 : ℤ) : ℂ) + 2) = -1 := by
    rw [show ((1 : ℂ) + 1) * ((2 : ℂ) + 3 / 2) + 2 * ((0 : ℤ) : ℂ) + 2 = ((9 : ℤ) : ℂ) by
      push_cast; ring, Complex.cpow_intCast]; norm_num
  intro h
  rw [show ((1 : ℤ) / 2 : ℤ) = 0 by decide, hexp, complexBeta_cpow_five_halves, hcoef,
    show 2 * 2 + 1 = 5 by rfl, hrad, show (2 * 2 - 1 : ℤ) = 3 by rfl, chebU_three_eval,
    hden_cpow, show (2 + 1 : ℤ) = 3 by rfl] at h
  set R5 : ℂ := ((((-beta) ^ ((5 : ℕ) : ℤ)) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hR5 : R5 ^ 2 = -complexBeta ^ 5 := complexBeta_rpow_half_sq 5 (by decide)
  set x : ℂ := Complex.I * ((√5 / (4 * √3) : ℝ) : ℂ) * R5
  have hx_eq : x = Complex.I * (√5 : ℂ) * R5 / (4 * (√3 : ℂ)) := by
    simp only [x]; push_cast; ring
  have hx_sq : x ^ 2 = 5 * complexBeta ^ 5 / 48 := by
    have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hsq3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [hx_eq]
    calc (Complex.I * (√5 : ℂ) * R5 / (4 * (√3 : ℂ))) ^ 2
        = Complex.I ^ 2 * (√5 : ℂ) ^ 2 * R5 ^ 2 / (16 * (√3 : ℂ) ^ 2) := by ring
      _ = 5 * complexBeta ^ 5 / 48 := by rw [Complex.I_sq, hsq5, hR5, hsq3]; ring
  have hU3 : 8 * x ^ 3 - 4 * x =
      Complex.I * (√5 : ℂ) * R5 * (5 * complexBeta ^ 5 - 24) / (24 * (√3 : ℂ)) := by
    have hfac : 8 * x ^ 3 - 4 * x = 4 * x * (2 * x ^ 2 - 1) := by ring
    rw [hfac, hx_sq, hx_eq]; field_simp [hs3]; ring
  have hlhs : -1 * (Complex.I * R5) * (8 * x ^ 3 - 4 * x) =
      (6669 * complexBeta + 4028) / (456 * (√3 : ℂ)) := by
    rw [hU3]
    have h1 : -1 * (Complex.I * R5) *
        (Complex.I * (√5 : ℂ) * R5 * (5 * complexBeta ^ 5 - 24) / (24 * (√3 : ℂ))) =
        -(Complex.I ^ 2) * R5 ^ 2 * (√5 : ℂ) * (5 * complexBeta ^ 5 - 24) /
          (24 * (√3 : ℂ)) := by ring
    rw [h1, Complex.I_sq, hR5, complexBeta_pow_five, complex_sqrt_five]
    have hnum : -(-1 : ℂ) * -(5 * complexBeta + 3) * (1 - 2 * complexBeta) *
        (5 * (5 * complexBeta + 3) - 24) = 351 * complexBeta + 212 := by
      linear_combination (250 * complexBeta + 185) * complexBeta_sq
    rw [hnum]; field_simp [hs3]; ring
  rw [hlhs] at h
  norm_num [lucas_one_val, lucas_two_val, lucas_three_val] at h
  rw [complexAlpha_inv, complexBeta_pow_four, complexBeta_pow_five] at h
  have h' := congrArg (· * (456 * (√3 : ℂ))) h
  have h456s3 : 456 * (√3 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hs3
  field_simp [hs3, h456s3] at h'
  have h0 : (114912 : ℂ) = 0 := by linear_combination -h'
  norm_num at h0

/-- Source discrepancy 11(a) (Theorem 23, `main.tex`, line 991): at `n = 1`,
`p = 1`, `q = 1`, `t = 0`, the LHS is `2` while the printed RHS (with `- F_p^{2n} F_{t - qn}`) is
`1`. -/
theorem counterexample_thm23_line991 :
    ∑ k ∈ range (1 + 1), (-1 : ℝ) ^ ((1 : ℤ) * ((1 : ℤ) - k)) *
        ((1 + k).choose (1 - k) : ℝ) * (Int.fib 1 : ℝ) ^ (1 - k) *
        (Int.fib (1 + 1) : ℝ) ^ (1 - k) * (Int.fib 1 : ℝ) ^ (2 * k) *
        (Int.fib ((2 * 1 + 1) * (k : ℤ) + 0) : ℝ) ≠
      (1 / 2 : ℝ) * ((Int.fib (1 + 1) : ℝ) ^ (2 * 1) * (Int.fib (0 + 1 * 1) : ℝ) -
          (Int.fib 1 : ℝ) ^ (2 * 1) * (Int.fib (0 - 1 * 1) : ℝ)) +
        (Int.fib 1 : ℝ) * ((Int.fib (1 + 1) : ℝ) ^ (2 * 1) *
            ((Int.fib (1 + 1) : ℝ) * (Int.fib (1 + 0 + 1 * 1) : ℝ) +
              (Int.fib 1 : ℝ) * (Int.fib (1 + 1 + 0 + 1 * 1) : ℝ)) -
          (Int.fib 1 : ℝ) ^ (2 * 1) *
            ((Int.fib (1 + 1) : ℝ) * (Int.fib (0 + 1 - 1 * 1) : ℝ) +
              (Int.fib 1 : ℝ) * (Int.fib (1 + 1 + 0 - 1 * 1) : ℝ))) /
        (2 * ((Int.fib (1 + 1) : ℝ) ^ 2 +
          (Int.fib 1 : ℝ) * (Int.fib (1 + 1) : ℝ) * (Int.lucas 1 : ℝ) +
          (-1 : ℝ) ^ (1 : ℤ) * (Int.fib 1 : ℝ) ^ 2)) := by
  rw [sum_range_succ, sum_range_one]
  norm_num [fib_one_val, fib_two_val, fib_three_val, fib_neg_one_val, lucas_one_val]

/-- Source discrepancy 11(b) (Theorem 23, `main.tex`, line 996): at `n = 1`,
`p = 1`, `q = 1`, `t = 0`, the LHS is `14` while the printed RHS (with `L_{p+q}^{2n+1}`) is
`379 / 11`. -/
theorem counterexample_thm23_line996 :
    ∑ k ∈ range (1 + 1), (-1 : ℝ) ^ ((1 : ℤ) * ((1 : ℤ) - k)) *
        ((1 + k).choose (1 - k) : ℝ) * (Int.lucas 1 : ℝ) ^ (1 - k) *
        (Int.lucas (1 + 1) : ℝ) ^ (1 - k) * (Int.fib 1 : ℝ) ^ (2 * k) *
        (5 : ℝ) ^ k * (Int.lucas ((2 * 1 + 1) * (k : ℤ) + 0) : ℝ) ≠
      (1 / 2 : ℝ) * ((Int.lucas (1 + 1) : ℝ) ^ (2 * 1) * (Int.lucas (0 + 1 * 1) : ℝ) +
          (Int.lucas 1 : ℝ) ^ (2 * 1) * (Int.lucas (0 - 1 * 1) : ℝ)) +
        5 * (Int.fib 1 : ℝ) * ((Int.lucas (1 + 1) : ℝ) ^ (2 * 1 + 1) *
            ((Int.lucas (1 + 1) : ℝ) * (Int.fib (1 + 0 + 1 * 1) : ℝ) +
              (Int.lucas 1 : ℝ) * (Int.fib (1 + 1 + 0 + 1 * 1) : ℝ)) -
          (Int.lucas 1 : ℝ) ^ (2 * 1) *
            ((Int.lucas (1 + 1) : ℝ) * (Int.fib (1 + 0 - 1 * 1) : ℝ) +
              (Int.lucas 1 : ℝ) * (Int.fib (1 + 1 + 0 - 1 * 1) : ℝ))) /
        (2 * ((Int.lucas (1 + 1) : ℝ) ^ 2 +
          (Int.lucas 1 : ℝ) * (Int.lucas (1 + 1) : ℝ) * (Int.lucas 1 : ℝ) +
          (-1 : ℝ) ^ (1 : ℤ) * (Int.lucas 1 : ℝ) ^ 2)) := by
  rw [sum_range_succ, sum_range_one]
  norm_num [lucas_one_val, lucas_two_val, lucas_three_val, lucas_zero_val, lucas_neg_one_val,
    fib_one_val, fib_two_val, fib_three_val]

/-- Source discrepancy 12 (Theorem 24, `main.tex`, line 1051): at `n = 1` and `p = 2`, the printed
LHS with denominator `√5 F_p` gives `-191 / 5` while the RHS gives `-151 / 45`. -/
theorem counterexample_thm24_line1051 :
    ∑ k ∈ range (1 + 1), (-1 : ℝ) ^ k * ((1 + k).choose (1 - k) : ℝ) *
        (2 * (Int.lucas (2 * 2) : ℝ) / (√5 * (Int.fib 2 : ℝ))) ^ (2 * k) ≠
      (-1 : ℝ) ^ ((1 : ℤ) - 2) *
        ((Int.lucas 2 : ℝ) ^ (4 * 1 + 2) -
          (5 : ℝ) ^ (2 * 1 + 1) * (Int.fib 2 : ℝ) ^ (4 * 1 + 2)) /
        (4 * (5 : ℝ) ^ 1 * (Int.fib (2 * 2) : ℝ) ^ (2 * 1)) := by
  rw [sum_range_succ, sum_range_one]
  have hs5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [pow_zero, Nat.sub_zero, Nat.choose_self, Nat.cast_one, mul_zero, one_mul,
    pow_one, Nat.sub_self, Nat.choose_zero_right, show (2 * 2 : ℤ) = 4 by rfl,
    lucas_four_val, fib_two_val, lucas_two_val, fib_four_val, Int.cast_ofNat, Int.cast_one]
  intro h
  have hdiv : (2 * (7 : ℝ) / (√5 * 1)) ^ 2 = 196 / 5 := by
    simp only [div_pow, mul_pow, hs5]; norm_num
  rw [hdiv] at h
  norm_num at h

end Papers.arxiv_2308_04567
