module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12565.LogGammaEvaluations

/-!
# Gamma Ratio, Digamma, and Beta Integral Evaluations (`arXiv:2306.12565`)

Formalizes Examples 11 (`\label{eq:exp_lerch}`, complex right half-plane `0 < x.re` and real
specialization), 26, 27, and 30 (complex right half-plane `0 < x.re` and real specialization)
from Robert Reynolds, *Extended Blumberg–Dieckmann Series* (`arXiv:2306.12565`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2306_12565.prod_exp_deriv_hurwitzLerchCont_eq_gamma_ratio`,
  `Papers.arxiv_2306_12565.prod_exp_deriv_hurwitzLerchCont_eq_gamma_ratio_real`: Example 11
  (`main.tex:401-410`).
- `Papers.arxiv_2306_12565.prod_exp_deriv_polylogCont_eq_gamma_ratio`: Example 26
  (`main.tex:623-630`).
- `Papers.arxiv_2306_12565.sum_alternating_log_one_add_exp_eq_digamma`: Example 27
  (`main.tex:635-642`).
- `Papers.arxiv_2306_12565.prod_exp_deriv_hurwitzLerchCont_eq_integral_Ioi`,
  `Papers.arxiv_2306_12565.prod_exp_deriv_hurwitzLerchCont_eq_integral_Ioi_real`: Example 30
  (`main.tex:674-681`).

## Source correspondence (`main.tex`)

- `main.tex:401-413` (Example 11), `main.tex:623-645` (Examples 26–27),
  `main.tex:674-684` (Example 30).
-/

public section

open Complex Real Set MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2306_12565

private lemma norm_neg_exp_two_I_pi_div_le_one (n j : ℕ) :
    ‖-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))‖ ≤ 1 := by
  have hre : (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)).re = 0 := by
    rw [show 2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) =
        ((2 * Real.pi * (j : ℝ) / (2 * (n : ℝ) + 1) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [norm_neg, Complex.norm_exp, hre, Real.exp_zero]

private lemma neg_exp_two_I_pi_div_ne_one (n j : ℕ) :
    -Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) ≠ 1 := by
  intro h
  have hN : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * n + 1 ≠ 0 by omega)
  have hpow := congrArg (fun z : ℂ ↦ z ^ (2 * n + 1)) (by linear_combination -h :
    Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) = -1)
  rw [← Complex.exp_nat_mul, show ((2 * n + 1 : ℕ) : ℂ) *
      (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) =
      (j : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN],
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, Odd.neg_one_pow ⟨n, rfl⟩] at hpow
  norm_num at hpow

/-- **Example 11 (`main.tex:401-410`)**: finite exponential product of
`hurwitzLerchCont` derivatives in terms of a `Complex.Gamma` ratio on `{x : ℂ | 0 < x.re}`. -/
theorem prod_exp_deriv_hurwitzLerchCont_eq_gamma_ratio (n : ℕ) {x : ℂ} (hx : 0 < x.re) :
    ∏ j ∈ Finset.range (2 * n + 1), Complex.exp
        ((-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
          Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
          deriv (fun s ↦ Complex.hurwitzLerchCont
            (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s x) 0 /
          (2 * (n : ℂ) + 1)) =
      1 / (Real.sqrt (2 * (1 + 2 * (n : ℝ))) : ℂ) *
        Complex.Gamma (((n : ℂ) + x) / (2 + 4 * (n : ℂ))) /
        Complex.Gamma ((1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ))) := by
  have hN_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hN : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hx_ne : ∀ r : ℕ, (r : ℂ) + x ≠ 0 := natCast_add_ne_zero_of_re_pos hx
  let v' : ℂ := (x + (n : ℂ)) / (2 * (n : ℂ) + 1)
  have hv'_pos : 0 < v'.re := by
    rw [show v' = (x + (n : ℂ)) / ((2 * (n : ℝ) + 1 : ℝ) : ℂ) by dsimp [v']; push_cast; rfl,
      Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re]
    exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hN_pos
  have hv'_ne : ∀ q : ℕ, (q : ℂ) + v' ≠ 0 := natCast_add_ne_zero_of_re_pos hv'_pos
  let LHS : ℂ → ℂ := fun s ↦ ∑ j ∈ Finset.range (2 * n + 1),
    (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
      Complex.hurwitzLerchCont
        (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s x
  have heq : LHS = fun s : ℂ ↦
      (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) ^ (1 - s) * Complex.hurwitzLerchCont (-1) s v' := by
    ext s
    simpa [LHS, v', add_zero, mul_zero, Complex.exp_zero, mul_one,
      show ∀ j : ℕ, 2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) =
        2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) from fun j ↦ by ring,
      show ∀ j : ℕ, Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) =
        Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) from fun j ↦ by ring] using
      hurwitzLerchCont_multisection n s x 0 (by simp) (by simp) hx_ne
  have hd_lhs : HasDerivAt LHS (∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s x) 0) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ (Complex.differentiable_hurwitzLerchCont
      (Or.inr ⟨norm_neg_exp_two_I_pi_div_le_one n j, neg_exp_two_I_pi_div_ne_one n j⟩)
      hx_ne 0).hasDerivAt.const_mul _
  have hd_pow : HasDerivAt (fun s : ℂ ↦ (2 * (n : ℂ) + 1) ^ (1 - s))
      (-(2 * (n : ℂ) + 1) * (Real.log (2 * (n : ℝ) + 1) : ℂ)) 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat] using hasDerivAt_pos_cpow_one_sub hN_pos
  rw [heq] at hd_lhs
  have heq_d := hd_lhs.unique ((hd_pow.const_mul ((-1 : ℂ) ^ n)).fun_mul
    (Complex.differentiable_hurwitzLerchCont (z := -1)
      (Or.inr ⟨by norm_num, by norm_num⟩) hv'_ne 0).hasDerivAt)
  rw [deriv_hurwitzLerchCont_neg_one_zero hv'_pos,
    Complex.hurwitzLerchCont_zero_weight (Or.inr ⟨by norm_num, by norm_num⟩) hv'_ne,
    show (1 - (0 : ℂ)) = 1 by norm_num, Complex.cpow_one, show (1 : ℂ) - (-1 : ℂ) = 2 by norm_num,
    show v' / 2 = ((n : ℂ) + x) / (2 + 4 * (n : ℂ)) by
      dsimp [v']; rw [div_div]; congr 1 <;> ring,
    show (v' + 1) / 2 = (1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ)) by
      dsimp [v']; rw [div_add_one hN, div_div]; congr 1 <;> ring] at heq_d
  have hsum_eq : ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
        Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s x) 0 /
        (2 * (n : ℂ) + 1) =
      deriv (fun s ↦ Complex.hurwitzZetaCont s (((n : ℂ) + x) / (2 + 4 * (n : ℂ)))) 0 -
        deriv (fun s ↦ Complex.hurwitzZetaCont s ((1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ)))) 0 -
        ((Real.log (2 * (1 + 2 * (n : ℝ))) / 2 : ℝ) : ℂ) := by
    have hfact : ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
          Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
          deriv (fun s ↦ Complex.hurwitzLerchCont
            (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s x) 0 /
          (2 * (n : ℂ) + 1) =
        ((-1 : ℂ) ^ n * (2 * (n : ℂ) + 1))⁻¹ * ∑ j ∈ Finset.range (2 * n + 1),
          (-1 : ℂ) ^ j * Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
            deriv (fun s ↦ Complex.hurwitzLerchCont
              (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s x) 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_mul_inv, div_eq_mul_inv,
        mul_inv]; ring
    rw [hfact, heq_d, show ((-1 : ℂ) ^ n * (-(2 * (n : ℂ) + 1) * (Real.log (2 * (n : ℝ) + 1) : ℂ)) *
          (1 / 2) + (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) *
            (deriv (fun s ↦ Complex.hurwitzZetaCont s (((n : ℂ) + x) / (2 + 4 * (n : ℂ)))) 0 -
              deriv (fun s ↦ Complex.hurwitzZetaCont s
                ((1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ)))) 0 - (Real.log 2 : ℂ) / 2)) =
        ((-1 : ℂ) ^ n * (2 * (n : ℂ) + 1)) *
          (deriv (fun s ↦ Complex.hurwitzZetaCont s (((n : ℂ) + x) / (2 + 4 * (n : ℂ)))) 0 -
            deriv (fun s ↦ Complex.hurwitzZetaCont s
              ((1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ)))) 0 -
            ((Real.log (2 * (n : ℝ) + 1) + Real.log 2) / 2 : ℂ)) by ring,
      ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero n (by norm_num)) hN), one_mul,
      ← Complex.ofReal_add, ← Real.log_mul hN_pos.ne' (by norm_num),
      show (2 * (n : ℝ) + 1) * 2 = 2 * (1 + 2 * (n : ℝ)) by ring]
    push_cast; rfl
  have h4N : (0 : ℝ) < 2 + 4 * (n : ℝ) := by positivity
  have hr1 : 0 < (((n : ℂ) + x) / (2 + 4 * (n : ℂ))).re := by
    rw [show (((n : ℂ) + x) / (2 + 4 * (n : ℂ))) =
        ((n : ℂ) + x) / ((2 + 4 * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re]
    exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) h4N
  have hr2 : 0 < ((1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ))).re := by
    rw [show ((1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ))) =
        (1 + 3 * (n : ℂ) + x) / ((2 + 4 * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.add_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.natCast_re]
    exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) h4N
  rw [← Complex.exp_sum, hsum_eq, Complex.exp_sub, Complex.exp_sub,
    exp_deriv_hurwitzZetaCont_zero hr1, exp_deriv_hurwitzZetaCont_zero hr2,
    ← Complex.ofReal_exp, show Real.log (2 * (1 + 2 * (n : ℝ))) / 2 =
      Real.log (Real.sqrt (2 * (1 + 2 * (n : ℝ)))) by
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]; ring,
    Real.exp_log (Real.sqrt_pos.mpr (by positivity))]
  have hsq_pi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hsq_N : (Real.sqrt (2 * (1 + 2 * (n : ℝ))) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hg2_ne : Complex.Gamma ((1 + 3 * (n : ℂ) + x) / (2 + 4 * (n : ℂ))) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hr2
  field_simp [hsq_pi, hsq_N, hg2_ne]

/-- **Example 11 Real Specialization (`main.tex:401-410`)**: real form
for `0 < x`. -/
theorem prod_exp_deriv_hurwitzLerchCont_eq_gamma_ratio_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∏ j ∈ Finset.range (2 * n + 1), Complex.exp
        ((-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
          Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
          deriv (fun s ↦ Complex.hurwitzLerchCont
            (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s
            (x : ℂ)) 0 / (2 * (n : ℂ) + 1)) =
      ((1 / Real.sqrt (2 * (1 + 2 * (n : ℝ))) * Real.Gamma ((n + x) / (2 + 4 * n)) /
        Real.Gamma ((1 + 3 * n + x) / (2 + 4 * n)) : ℝ) : ℂ) := by
  rw [prod_exp_deriv_hurwitzLerchCont_eq_gamma_ratio n (x := (x : ℂ)) (by simp [hx]),
    show (((n : ℂ) + (x : ℂ)) / (2 + 4 * (n : ℂ))) =
      ((((n : ℝ) + x) / (2 + 4 * (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    show ((1 + 3 * (n : ℂ) + (x : ℂ)) / (2 + 4 * (n : ℂ))) =
      (((1 + 3 * (n : ℝ) + x) / (2 + 4 * (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast; rfl

/-- **Example 26 (`main.tex:623-630`)**: finite exponential product of `polylogCont`
derivatives at `s = 0` in terms of a Gamma ratio. -/
theorem prod_exp_deriv_polylogCont_eq_gamma_ratio (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n + 1), Complex.exp
        ((-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
          Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
          deriv (fun s ↦ Complex.polylogCont s
            (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))) 0 /
          (2 * (n : ℂ) + 1)) =
      ((Real.sqrt (4 * (n : ℝ) + 2) *
        (Real.Gamma ((3 * (n : ℝ) + 2) / (4 * (n : ℝ) + 2)) /
          Real.Gamma (((n : ℝ) + 1) / (4 * (n : ℝ) + 2))) : ℝ) : ℂ) := by
  have hx1 := prod_exp_deriv_hurwitzLerchCont_eq_gamma_ratio_real n (x := 1) zero_lt_one
  simp only [Complex.ofReal_one] at hx1
  have hcongr : ∀ j ∈ Finset.range (2 * n + 1),
      Complex.exp ((-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
        Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.polylogCont s
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)))) 0 /
        (2 * (n : ℂ) + 1)) =
      (Complex.exp ((-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
        Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        deriv (fun s ↦ Complex.hurwitzLerchCont
          (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s 1) 0 /
        (2 * (n : ℂ) + 1)))⁻¹ := fun j _ ↦ by
    rw [← Complex.exp_neg]; congr 1
    set zj := -Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))
    rw [show deriv (fun s ↦ Complex.polylogCont s zj) 0 =
          zj * deriv (fun s ↦ Complex.hurwitzLerchCont zj s 1) 0 by
        rw [show (fun s : ℂ ↦ Complex.polylogCont s zj) =
          fun s : ℂ ↦ zj * Complex.hurwitzLerchCont zj s 1 from
            funext (Complex.polylogCont_def · zj)]
        exact deriv_const_mul _ (Complex.differentiable_hurwitzLerchCont
          (Or.inr ⟨norm_neg_exp_two_I_pi_div_le_one n j, neg_exp_two_I_pi_div_ne_one n j⟩)
          (natCast_add_ne_zero_of_re_pos (by norm_num : (0 : ℝ) < (1 : ℂ).re)) 0),
      ← mul_assoc, mul_assoc _ (Complex.exp _) zj,
      show Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) * zj =
        -Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) by
        dsimp [zj]; rw [mul_neg, ← Complex.exp_add]; congr 2; ring]
    ring
  rw [Finset.prod_congr rfl hcongr, Finset.prod_inv_distrib, hx1, ← Complex.ofReal_inv]
  congr 1
  rw [show 2 * (1 + 2 * (n : ℝ)) = 4 * (n : ℝ) + 2 by ring,
    show 2 + 4 * (n : ℝ) = 4 * (n : ℝ) + 2 by ring,
    show 1 + 3 * (n : ℝ) + 1 = 3 * (n : ℝ) + 2 by ring]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 4 * (n : ℝ) + 2),
    (Real.Gamma_pos_of_pos (by positivity : 0 < ((n : ℝ) + 1) / (4 * (n : ℝ) + 2))).ne']

/-- **Example 27 (`main.tex:635-642`)**: finite alternating logarithm sum evaluated in terms of
`Complex.digamma`. -/
theorem sum_alternating_log_one_add_exp_eq_digamma (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        Complex.log (1 + Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) =
      -(1 / 2 : ℂ) * (-1 : ℂ) ^ n *
        (Complex.digamma (((n : ℂ) + 1) / (4 * (n : ℂ) + 2)) -
          Complex.digamma ((3 * (n : ℂ) + 2) / (4 * (n : ℂ) + 2))) := by
  have hms := hurwitzLerchCont_multisection n 1 1 0 (by simp) (by simp)
    (natCast_add_ne_zero_of_re_pos (by norm_num : (0 : ℝ) < (1 : ℂ).re))
  have hcongr : ∀ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
        Complex.log (1 + Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) =
      (-1 : ℂ) ^ j * Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0)) *
        Complex.hurwitzLerchCont (-Complex.exp
          (2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0))) 1 1 := fun j _ ↦ by
    set zj := -Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))
    have hpoly := Complex.polylogCont_one (z := zj)
      (Or.inr ⟨norm_neg_exp_two_I_pi_div_le_one n j, neg_exp_two_I_pi_div_ne_one n j⟩)
    rw [Complex.polylogCont_def] at hpoly
    have hexp_eq : Complex.exp (-Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) * (-zj) =
        Complex.exp (Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0)) := by
      dsimp [zj]; rw [neg_neg, ← Complex.exp_add]; congr 1; ring
    rw [show Complex.log (1 + Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) /
          (2 * (n : ℂ) + 1))) = (-zj) * Complex.hurwitzLerchCont zj 1 1 by
        rw [← show (1 : ℂ) - zj = 1 + Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) /
          (2 * (n : ℂ) + 1)) by dsimp [zj]; ring, neg_eq_iff_eq_neg.mp hpoly.symm]; ring,
      show 2 * Complex.I * (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + 0) =
        2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) by ring, ← hexp_eq]
    ring
  have hN : (2 * (n : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 2 * (n : ℝ) + 1 by positivity).ne'
  rw [Finset.sum_congr rfl hcongr, hms, show (1 : ℂ) - 1 = 0 by norm_num, Complex.cpow_zero,
    mul_one, show Complex.I * 0 * (2 * (n : ℂ) + 1) = 0 by ring, Complex.exp_zero, mul_one,
    show 2 * Complex.I * 0 * (2 * (n : ℂ) + 1) = 0 by ring, Complex.exp_zero,
    hurwitzLerchCont_neg_one_one (by
      rw [show (((1 : ℂ) + (n : ℂ)) / (2 * (n : ℂ) + 1)) =
        (((1 + (n : ℝ)) / (2 * (n : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      positivity),
    show ((1 : ℂ) + (n : ℂ)) / (2 * (n : ℂ) + 1) / 2 =
      ((n : ℂ) + 1) / (4 * (n : ℂ) + 2) by rw [div_div, add_comm 1 (n : ℂ)]; congr 1; ring,
    show (((1 : ℂ) + (n : ℂ)) / (2 * (n : ℂ) + 1) + 1) / 2 =
      (3 * (n : ℂ) + 2) / (4 * (n : ℂ) + 2) by rw [div_add_one hN, div_div]; congr 1 <;> ring]
  ring

/-- **Example 30 (`main.tex:674-681`)**: finite exponential product of `hurwitzLerchCont`
derivatives expressed as a Beta-type improper integral on `(0, ∞)` across `{x : ℂ | 0 < x.re}`. -/
theorem prod_exp_deriv_hurwitzLerchCont_eq_integral_Ioi (n : ℕ) {x : ℂ} (hx : 0 < x.re) :
    ∏ j ∈ Finset.range (2 * n + 1), Complex.exp
        ((-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
          Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
          deriv (fun s ↦ Complex.hurwitzLerchCont
            (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s x) 0 /
          (2 * (n : ℂ) + 1)) =
      1 / ((Real.sqrt (2 * Real.pi) : ℂ) * (Real.sqrt (2 * (n : ℝ) + 1) : ℂ)) *
        ∫ z in Set.Ioi (0 : ℝ),
          (z : ℂ) ^ (((n : ℂ) + x) / (4 * (n : ℂ) + 2) - 1) /
            ((z + 1 : ℝ) : ℂ) ^ ((3 * (n : ℂ) + x + 1) / (4 * (n : ℂ) + 2)) := by
  have h4N : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  have h4NC : (4 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast h4N.ne'
  have hα : 0 < (((n : ℂ) + x) / (4 * (n : ℂ) + 2)).re := by
    rw [show ((n : ℂ) + x) / (4 * (n : ℂ) + 2) =
        ((n : ℂ) + x) / ((4 * (n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.add_re, Complex.natCast_re]
    exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) h4N
  have hI := complex_betaIntegral_Ioi hα (by norm_num : 0 < (1 / 2 : ℂ).re)
  have hsum_exp : ((n : ℂ) + x) / (4 * (n : ℂ) + 2) + 1 / 2 =
      (3 * (n : ℂ) + x + 1) / (4 * (n : ℂ) + 2) := by
    rw [eq_div_iff h4NC, add_mul, div_mul_cancel₀ _ h4NC]; ring
  have hG12 : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  rw [hsum_exp, hG12] at hI
  rw [prod_exp_deriv_hurwitzLerchCont_eq_gamma_ratio n hx, hI,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
    show 1 + 2 * (n : ℝ) = 2 * (n : ℝ) + 1 by ring,
    show 2 + 4 * (n : ℂ) = 4 * (n : ℂ) + 2 by ring,
    show 1 + 3 * (n : ℂ) + x = 3 * (n : ℂ) + x + 1 by ring]
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsq_pi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsqN : (Real.sqrt (2 * (n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hg2_ne : Complex.Gamma ((3 * (n : ℂ) + x + 1) / (4 * (n : ℂ) + 2)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [← hsum_exp]; simp; linarith)
  push_cast
  field_simp [hsq2, hsq_pi, hsqN, hg2_ne]

/-- **Example 30 Real Specialization (`main.tex:674-681`)**: real improper-integral form for
`0 < x`. -/
theorem prod_exp_deriv_hurwitzLerchCont_eq_integral_Ioi_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∏ j ∈ Finset.range (2 * n + 1), Complex.exp
        ((-1 : ℂ) ^ ((j : ℤ) - (n : ℤ)) *
          Complex.exp (Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1)) *
          deriv (fun s ↦ Complex.hurwitzLerchCont
            (-Complex.exp (2 * Complex.I * Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1))) s
            (x : ℂ)) 0 / (2 * (n : ℂ) + 1)) =
      ((1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * (n : ℝ) + 1)) *
        ∫ z in Set.Ioi (0 : ℝ), z ^ (((n : ℝ) + x) / (4 * (n : ℝ) + 2) - 1) /
          (z + 1) ^ ((3 * (n : ℝ) + x + 1) / (4 * (n : ℝ) + 2)) : ℝ) : ℂ) := by
  rw [prod_exp_deriv_hurwitzLerchCont_eq_integral_Ioi n (x := (x : ℂ)) (by simp [hx])]
  have hint_coe : ∫ z in Set.Ioi (0 : ℝ),
        (z : ℂ) ^ (((n : ℂ) + (x : ℂ)) / (4 * (n : ℂ) + 2) - 1) /
          ((z + 1 : ℝ) : ℂ) ^ ((3 * (n : ℂ) + (x : ℂ) + 1) / (4 * (n : ℂ) + 2)) =
      ((∫ z in Set.Ioi (0 : ℝ), z ^ (((n : ℝ) + x) / (4 * (n : ℝ) + 2) - 1) /
        (z + 1) ^ ((3 * (n : ℝ) + x + 1) / (4 * (n : ℝ) + 2)) : ℝ) : ℂ) := by
    have hcongr : Set.EqOn (fun z : ℝ ↦ (z : ℂ) ^ (((n : ℂ) + (x : ℂ)) / (4 * (n : ℂ) + 2) - 1) /
          ((z + 1 : ℝ) : ℂ) ^ ((3 * (n : ℂ) + (x : ℂ) + 1) / (4 * (n : ℂ) + 2)))
        (fun z : ℝ ↦ ((z ^ (((n : ℝ) + x) / (4 * (n : ℝ) + 2) - 1) /
          (z + 1) ^ ((3 * (n : ℝ) + x + 1) / (4 * (n : ℝ) + 2)) : ℝ) : ℂ))
        (Set.Ioi (0 : ℝ)) := fun z (hz : 0 < z) ↦ by
      dsimp only
      rw [show ((n : ℂ) + (x : ℂ)) / (4 * (n : ℂ) + 2) - 1 =
          ((((n : ℝ) + x) / (4 * (n : ℝ) + 2) - 1 : ℝ) : ℂ) by push_cast; rfl,
        show (3 * (n : ℂ) + (x : ℂ) + 1) / (4 * (n : ℂ) + 2) =
          (((3 * (n : ℝ) + x + 1) / (4 * (n : ℝ) + 2) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hz.le, ← Complex.ofReal_cpow (by linarith), ← Complex.ofReal_div]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_ofReal
  rw [hint_coe]
  push_cast; rfl

end Papers.arxiv_2306_12565
