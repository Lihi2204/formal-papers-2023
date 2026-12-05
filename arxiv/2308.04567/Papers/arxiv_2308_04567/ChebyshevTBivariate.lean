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

public import Papers.arxiv_2308_04567.ChebyshevTIdentities

/-!
# Bivariate Girard--Waring Fibonacci and Lucas Sums from $T_{2n}(x)$

Formalization of the end of Section 2 of Adegoke, Frontczak, and Goy (`arXiv:2308.04567`, lines
643--693): complex radical evaluations of `T_{2n}` at Fibonacci and Lucas ratios, the
four-parameter bivariate Fibonacci and Lucas identities, and their step-`5` / step-`1`
specializations.

## Main declarations

* `lem3_fib`, `lem3_lucas`: complex radical `T_{2n}` evaluations for Fibonacci and Lucas arguments.
* `thm12_bivariate`: four-parameter bivariate Fibonacci and Lucas Girard--Waring identities.
* `example8_all`: step-`5` and step-`1` specializations at `(p, q) = (2, 1)` and `(p, q) = (0, 1)`.

## Source correspondence

* Section 2 (lines 643--693) of `main.tex`:
  * Lemma 3 (`\label{eq.in8cl0x}`, `lem3_fib`, `lem3_lucas`).
  * Theorem 14 (`\label{thm.awwyoac}`, `thm12_bivariate`).
  * Example 8 (`example8_all`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev Finset

/-! ### Complex radical Chebyshev evaluations and four-parameter bivariate Fibonacci/Lucas sums -/

private lemma T_eval_neg_nat {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (T R n).eval (-x) = (-1 : R) ^ n * (T R n).eval x := by
  rw [T_eval_neg]
  rcases n.even_or_odd with hn_ev | hn_odd
  · rw [Int.negOnePow_even _ (by exact_mod_cast hn_ev), hn_ev.neg_one_pow]; simp
  · rw [Int.negOnePow_odd _ (by exact_mod_cast hn_odd), hn_odd.neg_one_pow]; simp

private lemma neg_one_zpow_sq (m : ℤ) : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
    show (-1 : ℝ) ^ ((2 : ℕ) : ℤ) = 1 by rw [zpow_natCast]; norm_num, one_zpow]

private lemma chebT_two_mul_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (T R (2 * n)).eval x = (T R n).eval (2 * x ^ 2 - 1) := by
  rw [mul_comm (2 : ℤ) (n : ℤ), T_mul, eval_comp, T_two]
  congr 1; simp

private lemma complex_cpow_half_sq (c : ℂ) : (c ^ (1 / 2 : ℂ)) ^ 2 = c := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Complex.cpow_def_of_ne_zero hc, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log c * (1 / 2 : ℂ)) = Complex.log c by push_cast; ring,
      Complex.exp_log hc]

private lemma beta_zpow_eq_real (m : ℤ) : beta ^ m = (-1 : ℝ) ^ m * alpha ^ (-m) := by
  have hb : beta = (-1 : ℝ) * alpha⁻¹ := by
    field_simp [alpha_ne_zero]; linear_combination alpha_mul_beta
  rw [hb, mul_zpow, inv_zpow, ← zpow_neg]

private lemma alpha_zpow_eq_real (m : ℤ) : alpha ^ m = (-1 : ℝ) ^ m * beta ^ (-m) := by
  have ha : alpha = (-1 : ℝ) * beta⁻¹ := by
    field_simp [beta_ne_zero]; linear_combination alpha_mul_beta
  rw [ha, mul_zpow, inv_zpow, ← zpow_neg]

private lemma real_fib_alpha (m : ℤ) :
    (Int.fib m : ℝ) = 1 * (alpha ^ m - (-1 : ℝ) ^ m * alpha ^ (-m)) / √5 := by
  rw [one_mul, ← beta_zpow_eq_real m, real_fib_eq m]

private lemma real_fib_beta (m : ℤ) :
    (Int.fib m : ℝ) = (-1 : ℝ) * (beta ^ m - (-1 : ℝ) ^ m * beta ^ (-m)) / √5 := by
  rw [real_fib_eq m, alpha_zpow_eq_real m]; ring

private lemma real_lucas_alpha (m : ℤ) :
    (Int.lucas m : ℝ) = alpha ^ m + (-1 : ℝ) ^ m * alpha ^ (-m) := by
  rw [← beta_zpow_eq_real m, real_lucas_eq m]

private lemma real_lucas_beta (m : ℤ) :
    (Int.lucas m : ℝ) = beta ^ m + (-1 : ℝ) ^ m * beta ^ (-m) := by
  rw [real_lucas_eq m, alpha_zpow_eq_real m, add_comm]

private lemma eval_T_complex_of_real (m : ℤ) (r : ℝ) :
    (T ℂ m).eval (r : ℂ) = (((T ℝ m).eval r : ℝ) : ℂ) := by
  rw [← map_T Complex.ofRealHom m, Polynomial.eval_map]
  simp [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]

private lemma lem3_fib_xsq_of {p q : ℤ} (hp : p ≠ 0) (hpq : p + q ≠ 0)
    (γ : ℝ) (hγ : γ ≠ 0) (ε : ℝ) (hε : ε ^ 2 = 1)
    (hF : ∀ m : ℤ, (Int.fib m : ℝ) = ε * (γ ^ m - (-1 : ℝ) ^ m * γ ^ (-m)) / √5) :
    2 * (((-1 : ℝ) ^ (q + 1) * (Int.fib q : ℝ) ^ 2 * γ ^ (2 * p + q)) /
        (4 * (Int.fib p : ℝ) * (Int.fib (p + q) : ℝ))) - 1 =
      -((-1 : ℝ) ^ q * ((Int.fib (p + q) : ℝ) / (Int.fib p : ℝ)) * γ ^ q +
        ((-1 : ℝ) ^ q * ((Int.fib (p + q) : ℝ) / (Int.fib p : ℝ)) * γ ^ q)⁻¹) / 2 := by
  have hFp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hFpq : (Int.fib (p + q) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hpq)
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  set A := γ ^ p; set B := γ ^ q; set s := (-1 : ℝ) ^ p; set t := (-1 : ℝ) ^ q
  have hA : A ≠ 0 := zpow_ne_zero p hγ
  have hB : B ≠ 0 := zpow_ne_zero q hγ
  have ht_ne : t ≠ 0 := zpow_ne_zero q (by norm_num)
  have hs2 : s ^ 2 = 1 := neg_one_zpow_sq p
  have ht2 : t ^ 2 = 1 := neg_one_zpow_sq q
  have h1 : γ ^ (2 * p + q) = A ^ 2 * B := by
    rw [zpow_add₀ hγ, two_mul, zpow_add₀ hγ]; ring
  have hFp_e : (Int.fib p : ℝ) = ε * (A - s * A⁻¹) / √5 := by rw [hF p, zpow_neg]
  have hFq_e : (Int.fib q : ℝ) = ε * (B - t * B⁻¹) / √5 := by rw [hF q, zpow_neg]
  have hFpq_e : (Int.fib (p + q) : ℝ) = ε * (A * B - s * t * (A * B)⁻¹) / √5 := by
    rw [hF (p + q), zpow_add₀ hγ, zpow_add₀ (by norm_num), zpow_neg, zpow_add₀ hγ, mul_inv]
  have hq1 : (-1 : ℝ) ^ (q + 1) = -t := by
    rw [zpow_add₀ (by norm_num), zpow_one]; change t * (-1 : ℝ) = -t; ring
  field_simp [hFp, hFpq, hγ]
  rw [hq1, h1, hFp_e, hFq_e, hFpq_e]
  field_simp [hs5, hA, hB, ht_ne]
  rcases sq_eq_one_iff.mp hs2 with hs1 | hs1 <;>
    rcases sq_eq_one_iff.mp ht2 with ht1 | ht1 <;>
    rcases sq_eq_one_iff.mp hε with hε1 | hε1 <;>
    simp only [hs1, ht1, hε1] <;> ring

private lemma lem3_lucas_xsq_of (p q : ℤ) (γ : ℝ) (hγ : γ ≠ 0) (ε : ℝ) (hε : ε ^ 2 = 1)
    (hF : ∀ m : ℤ, (Int.fib m : ℝ) = ε * (γ ^ m - (-1 : ℝ) ^ m * γ ^ (-m)) / √5)
    (hL : ∀ m : ℤ, (Int.lucas m : ℝ) = γ ^ m + (-1 : ℝ) ^ m * γ ^ (-m)) :
    2 * ((5 * (-1 : ℝ) ^ (q + 1) * (Int.fib q : ℝ) ^ 2 * γ ^ (2 * p + q)) /
        (4 * (Int.lucas p : ℝ) * (Int.lucas (p + q) : ℝ))) - 1 =
      -((-1 : ℝ) ^ q * ((Int.lucas (p + q) : ℝ) / (Int.lucas p : ℝ)) * γ ^ q +
        ((-1 : ℝ) ^ q * ((Int.lucas (p + q) : ℝ) / (Int.lucas p : ℝ)) * γ ^ q)⁻¹) / 2 := by
  have hLp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hLpq : (Int.lucas (p + q) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero (p + q))
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have hs5_2 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set A := γ ^ p; set B := γ ^ q; set s := (-1 : ℝ) ^ p; set t := (-1 : ℝ) ^ q
  have hA : A ≠ 0 := zpow_ne_zero p hγ
  have hB : B ≠ 0 := zpow_ne_zero q hγ
  have ht_ne : t ≠ 0 := zpow_ne_zero q (by norm_num)
  have hs2 : s ^ 2 = 1 := neg_one_zpow_sq p
  have ht2 : t ^ 2 = 1 := neg_one_zpow_sq q
  have h1 : γ ^ (2 * p + q) = A ^ 2 * B := by
    rw [zpow_add₀ hγ, two_mul, zpow_add₀ hγ]; ring
  have hLp_e : (Int.lucas p : ℝ) = A + s * A⁻¹ := by rw [hL p, zpow_neg]
  have hLpq_e : (Int.lucas (p + q) : ℝ) = A * B + s * t * (A * B)⁻¹ := by
    rw [hL (p + q), zpow_add₀ hγ, zpow_add₀ (by norm_num), zpow_neg, zpow_add₀ hγ, mul_inv]
  have hFq_e : (Int.fib q : ℝ) = ε * (B - t * B⁻¹) / √5 := by rw [hF q, zpow_neg]
  have hq1 : (-1 : ℝ) ^ (q + 1) = -t := by
    rw [zpow_add₀ (by norm_num), zpow_one]; change t * (-1 : ℝ) = -t; ring
  field_simp [hLp, hLpq, hγ]
  rw [hq1, h1, hLp_e, hLpq_e, hFq_e]
  field_simp [hs5, hA, hB, ht_ne]; rw [hs5_2]
  rcases sq_eq_one_iff.mp hs2 with hs1 | hs1 <;>
    rcases sq_eq_one_iff.mp ht2 with ht1 | ht1 <;>
    rcases sq_eq_one_iff.mp hε with hε1 | hε1 <;>
    simp only [hs1, ht1, hε1] <;> ring

private lemma lem3_eval_from_xsq {γ δ : ℝ} (hγ : γ ≠ 0)
    (hγδ : ∀ q : ℤ, δ ^ q = (-1 : ℝ) ^ q * γ ^ (-q)) (C D : ℝ) (hC : C ≠ 0) (hD : D ≠ 0)
    (xsq : ℝ) (q : ℤ)
    (hxsq : 2 * xsq - 1 =
      -((-1 : ℝ) ^ q * (D / C) * γ ^ q + ((-1 : ℝ) ^ q * (D / C) * γ ^ q)⁻¹) / 2)
    (n : ℕ) :
    (T ℝ n).eval (2 * xsq - 1) =
      ((-1 : ℝ) ^ n / 2) *
        ((-1 : ℝ) ^ ((n : ℤ) * q) * (D / C) ^ n * γ ^ (q * n) + (C / D) ^ n * δ ^ (q * n)) := by
  set w : ℝ := (-1 : ℝ) ^ q * (D / C) * γ ^ q
  have hw_ne : w ≠ 0 := mul_ne_zero
    (mul_ne_zero (zpow_ne_zero q (by norm_num)) (div_ne_zero hD hC)) (zpow_ne_zero q hγ)
  rw [hxsq, show -(w + w⁻¹) / 2 = -((w + w⁻¹) / 2) by ring, T_eval_neg_nat,
    chebT_eval_half_add_inv hw_ne n]
  have h1q : ((-1 : ℝ) ^ q)⁻¹ = (-1 : ℝ) ^ q :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, neg_one_zpow_sq q])
  have hwinv : w⁻¹ ^ n = (C / D) ^ n * δ ^ (q * n) := by
    rw [show w⁻¹ = (C / D) * δ ^ q by
        simp only [w, mul_inv, inv_div, h1q, ← zpow_neg, hγδ q]; ring,
      mul_pow, ← zpow_natCast (δ ^ q) n, ← zpow_mul]
  have hwn : w ^ n = (-1 : ℝ) ^ ((n : ℤ) * q) * (D / C) ^ n * γ ^ (q * n) := by
    simp only [w, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ q) n, ← zpow_natCast (γ ^ q) n, ← zpow_mul]
    rw [mul_comm q (n : ℤ)]
  rw [hwn, hwinv]; ring

/-- Complex radical `T_{2n}` evaluations for Fibonacci arguments (both `α` and `β` conjugates)
assuming `p ≠ 0` and `p + q ≠ 0`. -/
theorem lem3_fib {p q : ℤ} (hp : p ≠ 0) (hpq : p + q ≠ 0) (n : ℕ) :
    ((T ℂ (2 * n)).eval
        ((((-1 : ℂ) ^ (q + 1) * (Int.fib q : ℂ) ^ 2 * (alpha : ℂ) ^ (2 * p + q)) /
            (4 * (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ))) ^ (1 / 2 : ℂ)) =
      ((-1 : ℂ) ^ n / 2) *
        ((-1 : ℂ) ^ (n * q) * ((Int.fib (p + q) : ℂ) / (Int.fib p : ℂ)) ^ n *
            (alpha : ℂ) ^ (q * n) +
          ((Int.fib p : ℂ) / (Int.fib (p + q) : ℂ)) ^ n * (beta : ℂ) ^ (q * n))) ∧
    ((T ℂ (2 * n)).eval
        ((((-1 : ℂ) ^ (q + 1) * (Int.fib q : ℂ) ^ 2 * (beta : ℂ) ^ (2 * p + q)) /
            (4 * (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ))) ^ (1 / 2 : ℂ)) =
      ((-1 : ℂ) ^ n / 2) *
        ((-1 : ℂ) ^ (n * q) * ((Int.fib (p + q) : ℂ) / (Int.fib p : ℂ)) ^ n *
            (beta : ℂ) ^ (q * n) +
          ((Int.fib p : ℂ) / (Int.fib (p + q) : ℂ)) ^ n * (alpha : ℂ) ^ (q * n))) := by
  have hFp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hFpq : (Int.fib (p + q) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hpq)
  have h1 := congrArg Complex.ofRealHom (lem3_eval_from_xsq alpha_ne_zero
    beta_zpow_eq_real (Int.fib p : ℝ) (Int.fib (p + q) : ℝ) hFp hFpq
    (((-1 : ℝ) ^ (q + 1) * (Int.fib q : ℝ) ^ 2 * alpha ^ (2 * p + q)) /
      (4 * (Int.fib p : ℝ) * (Int.fib (p + q) : ℝ))) q
    (lem3_fib_xsq_of hp hpq alpha alpha_ne_zero 1 (by norm_num) real_fib_alpha) n)
  have h2 := congrArg Complex.ofRealHom (lem3_eval_from_xsq beta_ne_zero
    alpha_zpow_eq_real (Int.fib p : ℝ) (Int.fib (p + q) : ℝ) hFp hFpq
    (((-1 : ℝ) ^ (q + 1) * (Int.fib q : ℝ) ^ 2 * beta ^ (2 * p + q)) /
      (4 * (Int.fib p : ℝ) * (Int.fib (p + q) : ℝ))) q
    (lem3_fib_xsq_of hp hpq beta beta_ne_zero (-1) (by norm_num) real_fib_beta) n)
  simp only [Complex.ofRealHom_eq_coe, ← eval_T_complex_of_real, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [chebT_two_mul_eval, complex_cpow_half_sq]; exact h1
  · rw [chebT_two_mul_eval, complex_cpow_half_sq]; exact h2

/-- Complex radical `T_{2n}` evaluations for Lucas arguments (both `α` and `β` conjugates) for
any `p q : ℤ` and `n : ℕ`. -/
theorem lem3_lucas (p q : ℤ) (n : ℕ) :
    ((T ℂ (2 * n)).eval
        (((5 * (-1 : ℂ) ^ (q + 1) * (Int.fib q : ℂ) ^ 2 * (alpha : ℂ) ^ (2 * p + q)) /
            (4 * (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ))) ^ (1 / 2 : ℂ)) =
      ((-1 : ℂ) ^ n / 2) *
        ((-1 : ℂ) ^ (n * q) * ((Int.lucas (p + q) : ℂ) / (Int.lucas p : ℂ)) ^ n *
            (alpha : ℂ) ^ (q * n) +
          ((Int.lucas p : ℂ) / (Int.lucas (p + q) : ℂ)) ^ n * (beta : ℂ) ^ (q * n))) ∧
    ((T ℂ (2 * n)).eval
        (((5 * (-1 : ℂ) ^ (q + 1) * (Int.fib q : ℂ) ^ 2 * (beta : ℂ) ^ (2 * p + q)) /
            (4 * (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ))) ^ (1 / 2 : ℂ)) =
      ((-1 : ℂ) ^ n / 2) *
        ((-1 : ℂ) ^ (n * q) * ((Int.lucas (p + q) : ℂ) / (Int.lucas p : ℂ)) ^ n *
            (beta : ℂ) ^ (q * n) +
          ((Int.lucas p : ℂ) / (Int.lucas (p + q) : ℂ)) ^ n * (alpha : ℂ) ^ (q * n))) := by
  have hLp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hLpq : (Int.lucas (p + q) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero (p + q))
  have h1 := congrArg Complex.ofRealHom (lem3_eval_from_xsq alpha_ne_zero
    beta_zpow_eq_real (Int.lucas p : ℝ) (Int.lucas (p + q) : ℝ) hLp hLpq
    ((5 * (-1 : ℝ) ^ (q + 1) * (Int.fib q : ℝ) ^ 2 * alpha ^ (2 * p + q)) /
      (4 * (Int.lucas p : ℝ) * (Int.lucas (p + q) : ℝ))) q
    (lem3_lucas_xsq_of p q alpha alpha_ne_zero 1 (by norm_num) real_fib_alpha real_lucas_alpha) n)
  have h2 := congrArg Complex.ofRealHom (lem3_eval_from_xsq beta_ne_zero
    alpha_zpow_eq_real (Int.lucas p : ℝ) (Int.lucas (p + q) : ℝ) hLp hLpq
    ((5 * (-1 : ℝ) ^ (q + 1) * (Int.fib q : ℝ) ^ 2 * beta ^ (2 * p + q)) /
      (4 * (Int.lucas p : ℝ) * (Int.lucas (p + q) : ℝ))) q
    (lem3_lucas_xsq_of p q beta beta_ne_zero (-1) (by norm_num) real_fib_beta real_lucas_beta) n)
  simp only [Complex.ofRealHom_eq_coe, ← eval_T_complex_of_real, Complex.ofReal_intCast,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [chebT_two_mul_eval, complex_cpow_half_sq]; exact h1
  · rw [chebT_two_mul_eval, complex_cpow_half_sq]; exact h2

private lemma thm12_step {n : ℕ} (hn : 1 ≤ n) (C D E q p : ℤ)
    (hC : (C : ℝ) ≠ 0) (hD : (D : ℝ) ≠ 0)
    (hγA : 2 * (((-1 : ℝ) ^ (q + 1) * (E : ℝ) * alpha ^ (2 * p + q)) / (4 * C * D)) - 1 =
      -((-1 : ℝ) ^ q * ((D : ℝ) / C) * alpha ^ q +
        ((-1 : ℝ) ^ q * ((D : ℝ) / C) * alpha ^ q)⁻¹) / 2)
    (hγB : 2 * (((-1 : ℝ) ^ (q + 1) * (E : ℝ) * beta ^ (2 * p + q)) / (4 * C * D)) - 1 =
      -((-1 : ℝ) ^ q * ((D : ℝ) / C) * beta ^ q +
        ((-1 : ℝ) ^ q * ((D : ℝ) / C) * beta ^ q)⁻¹) / 2)
    (t : ℤ) :
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (D : ℝ) ^ (n - k) * (C : ℝ) ^ (n - k) * (E : ℝ) ^ k *
        (Int.lucas (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * (Int.lucas (t + q * n) : ℝ) +
        (C : ℝ) ^ (2 * n) * (Int.lucas (t - q * n) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (D : ℝ) ^ (n - k) * (C : ℝ) ^ (n - k) * (E : ℝ) ^ k *
        (Int.fib (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * (Int.fib (t + q * n) : ℝ) +
        (C : ℝ) ^ (2 * n) * (Int.fib (t - q * n) : ℝ))) := by
  have h1n : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, by ring⟩]
  have hevA := lem3_eval_from_xsq alpha_ne_zero beta_zpow_eq_real C D hC hD _ q hγA n
  have hevB := lem3_eval_from_xsq beta_ne_zero alpha_zpow_eq_real C D hC hD _ q hγB n
  have hlinA := congrArg ((-1 : ℝ) ^ ((n : ℤ) * q) * (D : ℝ) ^ n * (C : ℝ) ^ n * ·)
    (sum_neg_four_pow_chebT_linear (R := ℝ) hn
      (((-1 : ℝ) ^ (q + 1) * (E : ℝ) * alpha ^ (2 * p + q)) / (4 * C * D)))
  have hlinB := congrArg ((-1 : ℝ) ^ ((n : ℤ) * q) * (D : ℝ) ^ n * (C : ℝ) ^ n * ·)
    (sum_neg_four_pow_chebT_linear (R := ℝ) hn
      (((-1 : ℝ) ^ (q + 1) * (E : ℝ) * beta ^ (2 * p + q)) / (4 * C * D)))
  rw [hevA] at hlinA
  rw [hevB] at hlinB
  have hq_inv : ((-1 : ℝ) ^ q)⁻¹ = (-1 : ℝ) ^ q :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, neg_one_zpow_sq q])
  have hrewrite : ∀ (γ : ℝ),
      (-1 : ℝ) ^ ((n : ℤ) * q) * (D : ℝ) ^ n * (C : ℝ) ^ n *
        ∑ k ∈ range (n + 1), (-4 : ℝ) ^ k * ((n : ℝ) / ((n : ℝ) + k)) *
          ((n + k).choose (n - k) : ℝ) *
          (((-1 : ℝ) ^ (q + 1) * (E : ℝ) * γ ^ (2 * p + q)) / (4 * C * D)) ^ k =
      ∑ k ∈ range (n + 1), ((-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (D : ℝ) ^ (n - k) * (C : ℝ) ^ (n - k) * (E : ℝ) ^ k) *
        (1 * γ ^ (2 * p + q)) ^ k := fun γ ↦ by
    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hD_p : (D : ℝ) ^ n = (D : ℝ) ^ (n - k) * (D : ℝ) ^ k := by
      rw [← pow_add, show (n - k) + k = n by omega]
    have hC_p : (C : ℝ) ^ n = (C : ℝ) ^ (n - k) * (C : ℝ) ^ k := by
      rw [← pow_add, show (n - k) + k = n by omega]
    have h1q : (-1 : ℝ) ^ (((n : ℤ) - k) * q) =
        (-1 : ℝ) ^ ((n : ℤ) * q) * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (q + 1)) ^ k := by
      have h1k : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨k, by ring⟩]
      rw [sub_mul, zpow_sub₀ (by norm_num), div_eq_mul_inv, mul_comm (k : ℤ) q,
        zpow_mul (-1 : ℝ) q k, zpow_natCast, ← inv_pow, hq_inv, zpow_add₀ (by norm_num),
        zpow_one, mul_pow]
      linear_combination -((-1 : ℝ) ^ ((n : ℤ) * q) * ((-1 : ℝ) ^ q) ^ k) * h1k
    rw [show (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * (4 : ℝ) ^ k by rw [← mul_pow]; ring]
    simp only [div_pow, mul_pow]
    rw [hD_p, hC_p, h1q, one_pow]; field_simp [hC, hD]
  rw [hrewrite alpha] at hlinA
  rw [hrewrite beta] at hlinB
  have hR_simp : ∀ (γ δ : ℝ),
      (-1 : ℝ) ^ ((n : ℤ) * q) * (D : ℝ) ^ n * (C : ℝ) ^ n *
        ((-1 : ℝ) ^ n * (((-1 : ℝ) ^ n / 2) *
          ((-1 : ℝ) ^ ((n : ℤ) * q) * ((D : ℝ) / C) ^ n * γ ^ (q * n) +
            ((C : ℝ) / D) ^ n * δ ^ (q * n)))) =
      (1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * γ ^ (q * n) +
        (-1 : ℝ) ^ (q * (n : ℤ)) * (C : ℝ) ^ (2 * n) * δ ^ (q * n)) := fun γ δ ↦ by
    rw [div_pow, div_pow]; field_simp [hC, hD]
    rw [sq ((-1 : ℝ) ^ n), h1n, mul_one,
      show (D : ℝ) ^ (2 * n) = ((D : ℝ) ^ n) ^ 2 by rw [mul_comm 2 n, pow_mul],
      show (C : ℝ) ^ (2 * n) = ((C : ℝ) ^ n) ^ 2 by rw [mul_comm 2 n, pow_mul],
      show (-1 : ℝ) ^ (q * (n : ℤ)) = (-1 : ℝ) ^ ((n : ℤ) * q) by rw [mul_comm q (n : ℤ)]]
    ring_nf
    rw [neg_one_zpow_sq]
    ring
  rw [hR_simp alpha beta] at hlinA
  rw [hR_simp beta alpha] at hlinB
  have hb := waring_binet_lucas_fib
    (fun k ↦ (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
      ((n + k).choose (n - k) : ℝ) * (D : ℝ) ^ (n - k) * (C : ℝ) ^ (n - k) * (E : ℝ) ^ k)
    1 (2 * p + q) t hlinA hlinB
  simp only [one_pow, mul_one, mul_comm (2 * p + q)] at hb
  have h1qn : (-1 : ℝ) ^ (q * (n : ℤ)) * (-1 : ℝ) ^ (q * (n : ℤ)) = 1 := by
    rw [← sq, neg_one_zpow_sq]
  have hab_t : (-1 : ℝ) ^ (q * (n : ℤ)) * (alpha ^ t * beta ^ (q * n)) = alpha ^ (t - q * n) := by
    rw [show (q * n : ℤ) = q * (n : ℤ) by rfl, beta_zpow_eq_real,
      mul_left_comm (alpha ^ t), ← mul_assoc, h1qn, one_mul, ← zpow_add₀ alpha_ne_zero,
      sub_eq_add_neg]
  have hba_t : (-1 : ℝ) ^ (q * (n : ℤ)) * (beta ^ t * alpha ^ (q * n)) = beta ^ (t - q * n) := by
    rw [show (q * n : ℤ) = q * (n : ℤ) by rfl, alpha_zpow_eq_real,
      mul_left_comm (beta ^ t), ← mul_assoc, h1qn, one_mul, ← zpow_add₀ beta_ne_zero,
      sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [hb.1, show alpha ^ t * ((1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * alpha ^ (q * n) +
          (-1 : ℝ) ^ (q * (n : ℤ)) * (C : ℝ) ^ (2 * n) * beta ^ (q * n))) +
        beta ^ t * ((1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * beta ^ (q * n) +
          (-1 : ℝ) ^ (q * (n : ℤ)) * (C : ℝ) ^ (2 * n) * alpha ^ (q * n))) =
        (1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * (alpha ^ t * alpha ^ (q * n) +
          beta ^ t * beta ^ (q * n)) + (C : ℝ) ^ (2 * n) *
            ((-1 : ℝ) ^ (q * (n : ℤ)) * (alpha ^ t * beta ^ (q * n)) +
              (-1 : ℝ) ^ (q * (n : ℤ)) * (beta ^ t * alpha ^ (q * n)))) by ring,
      ← zpow_add₀ alpha_ne_zero, ← zpow_add₀ beta_ne_zero, hab_t, hba_t,
      real_lucas_eq (t + q * n), real_lucas_eq (t - q * n)]
  · rw [hb.2, show (alpha ^ t * ((1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * alpha ^ (q * n) +
          (-1 : ℝ) ^ (q * (n : ℤ)) * (C : ℝ) ^ (2 * n) * beta ^ (q * n))) -
        beta ^ t * ((1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * beta ^ (q * n) +
          (-1 : ℝ) ^ (q * (n : ℤ)) * (C : ℝ) ^ (2 * n) * alpha ^ (q * n)))) / √5 =
        (1 / 2 : ℝ) * ((D : ℝ) ^ (2 * n) * ((alpha ^ t * alpha ^ (q * n) -
          beta ^ t * beta ^ (q * n)) / √5) + (C : ℝ) ^ (2 * n) *
            (((-1 : ℝ) ^ (q * (n : ℤ)) * (alpha ^ t * beta ^ (q * n)) -
              (-1 : ℝ) ^ (q * (n : ℤ)) * (beta ^ t * alpha ^ (q * n))) / √5)) by ring,
      ← zpow_add₀ alpha_ne_zero, ← zpow_add₀ beta_ne_zero, hab_t, hba_t,
      real_fib_eq (t + q * n), real_fib_eq (t - q * n)]

/-- Four-parameter bivariate Fibonacci and Lucas Girard--Waring sums for all `1 ≤ n` and
arbitrary `p q t : ℤ`. -/
theorem thm12_bivariate {n : ℕ} (hn : 1 ≤ n) (p q t : ℤ) :
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (p + q) : ℝ) ^ (n - k) *
        (Int.fib p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) *
        (Int.lucas (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.lucas (t + q * n) : ℝ) +
        (Int.fib p : ℝ) ^ (2 * n) * (Int.lucas (t - q * n) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (p + q) : ℝ) ^ (n - k) *
        (Int.fib p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) *
        (Int.fib (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.fib (t + q * n) : ℝ) +
        (Int.fib p : ℝ) ^ (2 * n) * (Int.fib (t - q * n) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ k * (Int.lucas (p + q) : ℝ) ^ (n - k) *
        (Int.lucas p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) *
        (Int.lucas (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.lucas (p + q) : ℝ) ^ (2 * n) * (Int.lucas (t + q * n) : ℝ) +
        (Int.lucas p : ℝ) ^ (2 * n) * (Int.lucas (t - q * n) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ k * (Int.lucas (p + q) : ℝ) ^ (n - k) *
        (Int.lucas p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) *
        (Int.fib (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.lucas (p + q) : ℝ) ^ (2 * n) * (Int.fib (t + q * n) : ℝ) +
        (Int.lucas p : ℝ) ^ (2 * n) * (Int.fib (t - q * n) : ℝ))) := by
  have hLp : (Int.lucas p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero p)
  have hLpq : (Int.lucas (p + q) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero (p + q))
  have hL := thm12_step hn (Int.lucas p) (Int.lucas (p + q)) (5 * Int.fib q ^ 2) q p hLp hLpq
    (by
      have h := lem3_lucas_xsq_of p q alpha alpha_ne_zero 1 (by norm_num) real_fib_alpha
        real_lucas_alpha
      push_cast; convert h using 4; ring)
    (by
      have h := lem3_lucas_xsq_of p q beta beta_ne_zero (-1) (by norm_num) real_fib_beta
        real_lucas_beta
      push_cast; convert h using 4; ring) t
  have hLw : ∀ {g : ℕ → ℝ}, ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) *
        ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
        (Int.lucas (p + q) : ℝ) ^ (n - k) * (Int.lucas p : ℝ) ^ (n - k) *
        ((5 * Int.fib q ^ 2 : ℤ) : ℝ) ^ k * g k =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ k * (Int.lucas (p + q) : ℝ) ^ (n - k) *
        (Int.lucas p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) * g k := fun {g} ↦
    sum_congr rfl fun k _ ↦ by push_cast; rw [mul_pow, pow_mul (Int.fib q : ℝ) 2 k]; ring
  simp_rw [hLw] at hL
  have hF : (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (p + q) : ℝ) ^ (n - k) *
        (Int.fib p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) *
        (Int.lucas (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.lucas (t + q * n) : ℝ) +
        (Int.fib p : ℝ) ^ (2 * n) * (Int.lucas (t - q * n) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (p + q) : ℝ) ^ (n - k) *
        (Int.fib p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) *
        (Int.fib (k * (2 * p + q) + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.fib (p + q) : ℝ) ^ (2 * n) * (Int.fib (t + q * n) : ℝ) +
        (Int.fib p : ℝ) ^ (2 * n) * (Int.fib (t - q * n) : ℝ))) := by
    have hdeg : (Int.fib (p + q) : ℝ) * (Int.fib p : ℝ) = 0 →
        ∀ (g : ℕ → ℝ), ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) *
          ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
          (Int.fib (p + q) : ℝ) ^ (n - k) * (Int.fib p : ℝ) ^ (n - k) *
          (Int.fib q : ℝ) ^ (2 * k) * g k = (1 / 2 : ℝ) * ((Int.fib q : ℝ) ^ (2 * n) * g n) :=
      fun h0 g ↦ by
      rw [sum_range_succ, sum_eq_zero (fun k hk ↦ ?_), zero_add]
      · have hn_ne : (n : ℝ) ≠ 0 := by positivity
        simp; field_simp [hn_ne]; ring
      · have hk_lt : k < n := mem_range.mp hk
        rw [show (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
            ((n + k).choose (n - k) : ℝ) * (Int.fib (p + q) : ℝ) ^ (n - k) *
            (Int.fib p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) * g k =
          (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
            ((n + k).choose (n - k) : ℝ) * ((Int.fib (p + q) : ℝ) * (Int.fib p : ℝ)) ^ (n - k) *
            (Int.fib q : ℝ) ^ (2 * k) * g k by rw [mul_pow]; ring, h0, zero_pow (by omega)]
        simp
    have hn0 : n ≠ 0 := by omega
    by_cases hp0 : p = 0
    · subst hp0; have hd := hdeg (by simp)
      refine ⟨?_, ?_⟩ <;> · rw [hd]; simp [hn0, add_comm t, mul_comm]
    · by_cases hpq0 : p + q = 0
      · have hpq : p = -q := by omega
        have hFq2 : (Int.fib (-q) : ℝ) ^ (2 * n) = (Int.fib q : ℝ) ^ (2 * n) := by
          rw [Int.fib_neg]; split_ifs <;> simp [pow_mul]
        have hd := hdeg (by simp [hpq0])
        have hidx : (n : ℤ) * (2 * -q + q) + t = t - q * n := by ring
        refine ⟨?_, ?_⟩ <;> · rw [hd, hpq, hFq2, hidx]; simp [show (-q + q : ℤ) = 0 by ring, hn0]
      · have hFp : (Int.fib p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp0)
        have hFpq : (Int.fib (p + q) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hpq0)
        have hFs := thm12_step hn (Int.fib p) (Int.fib (p + q)) (Int.fib q ^ 2) q p hFp hFpq
          (by
            have h := lem3_fib_xsq_of hp0 hpq0 alpha alpha_ne_zero 1 (by norm_num) real_fib_alpha
            push_cast; convert h using 4)
          (by
            have h := lem3_fib_xsq_of hp0 hpq0 beta beta_ne_zero (-1) (by norm_num) real_fib_beta
            push_cast; convert h using 4) t
        have hFw : ∀ {g : ℕ → ℝ}, ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) *
              ((n : ℝ) / ((n : ℝ) + k)) * ((n + k).choose (n - k) : ℝ) *
              (Int.fib (p + q) : ℝ) ^ (n - k) * (Int.fib p : ℝ) ^ (n - k) *
              ((Int.fib q ^ 2 : ℤ) : ℝ) ^ k * g k =
            ∑ k ∈ range (n + 1), (-1 : ℝ) ^ (((n : ℤ) - k) * q) * ((n : ℝ) / ((n : ℝ) + k)) *
              ((n + k).choose (n - k) : ℝ) * (Int.fib (p + q) : ℝ) ^ (n - k) *
              (Int.fib p : ℝ) ^ (n - k) * (Int.fib q : ℝ) ^ (2 * k) * g k := fun {g} ↦
          sum_congr rfl fun k _ ↦ by push_cast; rw [pow_mul (Int.fib q : ℝ) 2 k]
        simp_rw [hFw] at hFs; exact hFs
  exact ⟨hF.1, hF.2, hL.1, hL.2⟩

/-- Specializations of the bivariate Girard--Waring identities to `(p, q) = (2, 1)` and
`(p, q) = (0, 1)`. -/
theorem example8_all {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.lucas (5 * k + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.lucas (t - n) : ℝ) + (4 : ℝ) ^ n * (Int.lucas (n + t) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (Int.fib (5 * k + t) : ℝ) =
      (1 / 2 : ℝ) * ((Int.fib (t - n) : ℝ) + (4 : ℝ) ^ n * (Int.fib (n + t) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ k * (Int.lucas (k + t) : ℝ) =
      (1 / 2 : ℝ) * ((4 : ℝ) ^ n * (Int.lucas (t - n) : ℝ) + (Int.lucas (n + t) : ℝ))) ∧
    (∑ k ∈ range (n + 1), (-2 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) + k)) *
        ((n + k).choose (n - k) : ℝ) * (5 : ℝ) ^ k * (Int.fib (k + t) : ℝ) =
      (1 / 2 : ℝ) * ((4 : ℝ) ^ n * (Int.fib (t - n) : ℝ) + (Int.fib (n + t) : ℝ))) := by
  have h21 := thm12_bivariate hn 2 1 t
  have h01 := thm12_bivariate hn 0 1 t
  have hf1 : (Int.fib 1 : ℝ) = 1 := by simp
  have hf2 : (Int.fib 2 : ℝ) = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.fib_natCast]; norm_num [Nat.fib_add_two]
  have hf3 : (Int.fib 3 : ℝ) = 2 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, Int.fib_natCast]; norm_num [Nat.fib_add_two]
  have hl0 : (Int.lucas 0 : ℝ) = 2 := by simp
  have hl1 : (Int.lucas 1 : ℝ) = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Int.lucas_natCast, Nat.lucas_one]; norm_num
  have h2k : ∀ {k : ℕ}, k ≤ n → (-1 : ℝ) ^ ((n : ℤ) - k) * (2 : ℝ) ^ (n - k) =
      (-2 : ℝ) ^ (n - k) := fun {k} hk ↦ by
    rw [show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega, zpow_natCast, ← mul_pow]; norm_num
  simp only [show (2 : ℤ) + 1 = 3 by rfl, show 2 * (2 : ℤ) + 1 = 5 by rfl, one_mul, mul_one,
    hf3, hf2, hf1, one_pow, zero_add, hl1, hl0, mul_comm _ (5 : ℤ),
    show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num,
    show t + n = n + t by ring, show (2 : ℤ) * 0 + 1 = 1 by rfl] at h21 h01
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add_comm (Int.lucas (t - n) : ℝ) ((4 : ℝ) ^ n * (Int.lucas (n + t) : ℝ)), ← h21.1]
    exact sum_congr rfl fun k hk ↦ by
      rw [← h2k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring
  · rw [add_comm (Int.fib (t - n) : ℝ) ((4 : ℝ) ^ n * (Int.fib (n + t) : ℝ)), ← h21.2.1]
    exact sum_congr rfl fun k hk ↦ by
      rw [← h2k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring
  · rw [add_comm ((4 : ℝ) ^ n * (Int.lucas (t - n) : ℝ)) (Int.lucas (n + t) : ℝ), ← h01.2.2.1]
    exact sum_congr rfl fun k hk ↦ by
      rw [← h2k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring
  · rw [add_comm ((4 : ℝ) ^ n * (Int.fib (t - n) : ℝ)) (Int.fib (n + t) : ℝ), ← h01.2.2.2]
    exact sum_congr rfl fun k hk ↦ by
      rw [← h2k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring

end Papers.arxiv_2308_04567
