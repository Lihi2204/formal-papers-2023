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
public import Papers.arxiv_2308_04567.ChebyshevUSums

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex Radical $U_{2n-1}(x)$ Evaluations for Bivariate Fibonacci and Lucas Arguments

Formalization of Lemma 6 from Section 3 of Adegoke, Frontczak, and Goy
(`arXiv:2308.04567`, lines 890--914), inside `namespace Papers.arxiv_2308_04567`.

## Main declarations

* `Papers.arxiv_2308_04567.lem6_fib_alpha`,
  `Papers.arxiv_2308_04567.lem6_fib_beta`:
  complex radical `U_{2n-1}` evaluations for bivariate Fibonacci ratios with `α` and `β`.
* `Papers.arxiv_2308_04567.lem6_lucas_alpha`,
  `Papers.arxiv_2308_04567.lem6_lucas_beta`:
  complex radical `U_{2n-1}` evaluations for bivariate Lucas ratios with `α` and `β`.

## Source correspondence

* Section 3 of `main.tex` (lines 890--914), Lemma 6: `lem6_fib_alpha` (first display, lines
  892--895), `lem6_fib_beta` (second display, lines 898--901), `lem6_lucas_alpha` (third display,
  lines 904--907), `lem6_lucas_beta` (fourth display, lines 909--912).

## Formalization Notes

* Lemma 6, second display (line 899): the source printed the sign
  exponent `(q+1)(n+5/2) + \lfloor q/2 \rfloor + p` instead of `(q+1)(n+5/2) + q + p` (which
  disagrees by `-1` at `n = 1, p = 1, q = 1`); formalized with the corrected exponent `q`.
* Lemma 6, fourth display (line 911): the source printed the leading
  numerator term `L_p^{2n+1} \beta^{qn+p}` instead of `L_{p+q}^{2n+1} \beta^{qn+p}` (and omitted
  braces in `L_p^2n`, intending `L_p^{2n}`); formalized with `L_{p+q}^{2n+1}` and `L_p^{2n}`.
-/

public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev

/-! ### Private complex logarithm, power, sign, and positivity helpers -/

private lemma complex_log_ofReal_of_neg {r : ℝ} (hr : r < 0) :
    Complex.log (r : ℂ) = ↑(Real.log (-r)) + ↑Real.pi * Complex.I := by
  have h := Complex.log_ofReal_mul (neg_pos.mpr hr) (by norm_num : (-1 : ℂ) ≠ 0)
  rw [Complex.log_neg_one] at h
  simpa using h

private lemma complex_ofReal_cpow_half_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = (√r : ℂ) := by
  have hr2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hr2, ← Complex.ofReal_cpow hr, Real.sqrt_eq_rpow]

private lemma exp_pi_mul_I_mul_half :
    Complex.exp (↑Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
  rw [show (↑Real.pi * Complex.I * (1 / 2 : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma complex_ofReal_cpow_half_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = Complex.I * (√(-r) : ℂ) := by
  rw [Complex.ofReal_cpow_of_nonpos hr]
  have h1 : (-r : ℂ) ^ (1 / 2 : ℂ) = (√(-r) : ℂ) := by
    simpa using complex_ofReal_cpow_half_of_nonneg (neg_nonneg.mpr hr)
  rw [h1, exp_pi_mul_I_mul_half]; ring

private lemma cpow_half_of_ofReal_sq {z : ℂ} {y : ℝ} (hy : 0 ≤ y)
    (hz : z = ((y ^ 2 : ℝ) : ℂ)) : z ^ (1 / 2 : ℂ) = (y : ℂ) := by
  rw [hz, complex_ofReal_cpow_half_of_nonneg (sq_nonneg y), Real.sqrt_sq hy]

private lemma cpow_half_of_ofReal_neg_sq {z : ℂ} {y : ℝ} (hy : 0 ≤ y)
    (hz : z = ((-(y ^ 2) : ℝ) : ℂ)) : z ^ (1 / 2 : ℂ) = Complex.I * (y : ℂ) := by
  rw [hz, complex_ofReal_cpow_half_of_nonpos (by nlinarith [sq_nonneg y]),
    neg_neg, Real.sqrt_sq hy]

private lemma neg_one_cpow_def (w : ℂ) :
    (-1 : ℂ) ^ w = Complex.exp (↑Real.pi * Complex.I * w) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0)]
  have hlog : Complex.log (-1 : ℂ) = ↑Real.pi * Complex.I := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      complex_log_ofReal_of_neg (by norm_num : (-1 : ℝ) < 0)]
    simp
  rw [hlog]

private lemma neg_one_cpow_half : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [neg_one_cpow_def, exp_pi_mul_I_mul_half]

private lemma complexBeta_cpow (w : ℂ) :
    complexBeta ^ w = ((-beta : ℝ) : ℂ) ^ w * (-1 : ℂ) ^ w := by
  have hb_neg : beta < 0 := beta_neg
  have hb_ne : complexBeta ≠ 0 := by
    rw [complexBeta_def]; exact Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hnb_ne : ((-beta : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr beta_ne_zero)
  rw [Complex.cpow_def_of_ne_zero hb_ne, Complex.cpow_def_of_ne_zero hnb_ne, neg_one_cpow_def,
    ← Complex.exp_add]
  congr 1
  have hlog : Complex.log complexBeta = ↑(Real.log (-beta)) + ↑Real.pi * Complex.I := by
    rw [complexBeta_def, complex_log_ofReal_of_neg hb_neg]
  have hlog_nb : Complex.log ((-beta : ℝ) : ℂ) = ↑(Real.log (-beta)) := by
    rw [← Complex.ofReal_log (neg_nonneg.mpr hb_neg.le)]
  rw [hlog, hlog_nb]; ring

private lemma pos_ofReal_cpow_zpow_sub_half {D : ℝ} (hD : 0 < D) (n : ℕ) :
    (D : ℂ) ^ ((n : ℂ) - 1 / 2) = (D : ℂ) ^ n / (√D : ℂ) := by
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hDc, Complex.cpow_natCast, Complex.cpow_neg,
    complex_ofReal_cpow_half_of_nonneg hD.le, div_eq_mul_inv]

private lemma pos_ofReal_cpow_add_half {g : ℝ} (hg : 0 < g) (p q : ℤ) :
    (g : ℂ) ^ ((p : ℂ) + (q : ℂ) / 2) = (g : ℂ) ^ p * ((g ^ ((q : ℝ) / 2) : ℝ) : ℂ) := by
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  rw [Complex.cpow_add _ _ hgc, Complex.cpow_intCast,
    show (q : ℂ) / 2 = (((q : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hg.le]

private lemma neg_one_zpow_eq_of_even_sub {a b : ℤ} (h : Even (a - b)) :
    (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), neg_one_zpow_even h, one_mul]

private lemma neg_one_pow_natAbs_cast (q : ℤ) :
    (-1 : ℂ) ^ q.natAbs = (-1 : ℂ) ^ q := by
  rcases Int.even_or_odd q with hq | hq
  · rw [(Int.natAbs_even.mpr hq).neg_one_pow, neg_one_zpow_even hq]
  · rw [(Int.natAbs_odd.mpr hq).neg_one_pow, neg_one_zpow_odd hq]

private lemma fib_pos_of_pos {n : ℤ} (hn : 0 < n) : 0 < (Int.fib n : ℝ) := by
  have h : 0 < Int.fib n := by
    rw [Int.fib_of_nonneg hn.le]; exact Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  exact Int.cast_pos.mpr h

private lemma lucas_pos_of_pos {n : ℤ} (hn : 0 < n) : 0 < (Int.lucas n : ℝ) := by
  have h : 0 < Int.lucas n := by
    rw [Int.lucas_of_nonneg hn.le]; exact Nat.cast_pos.mpr (Nat.one_le_lucas _)
  exact Int.cast_pos.mpr h

private lemma fib_quad_denom_complex_ne_zero {p q : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    (Int.fib (p + q) : ℂ) ^ 2 +
      (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ) * (Int.lucas q : ℂ) +
      (-1 : ℂ) ^ q * (Int.fib p : ℂ) ^ 2 ≠ 0 := by
  have hnz := (fib_quad_denom_eq_zero_iff p q).not.mpr (by tauto)
  have hcast : ((Int.fib (p + q) ^ 2 + Int.fib p * Int.fib (p + q) * Int.lucas q +
      (-1 : ℤ) ^ q.natAbs * Int.fib p ^ 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnz
  simpa [neg_one_pow_natAbs_cast] using hcast

private lemma lucas_quad_denom_complex_ne_zero (p q : ℤ) :
    (Int.lucas (p + q) : ℂ) ^ 2 +
      (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ) * (Int.lucas q : ℂ) +
      (-1 : ℂ) ^ q * (Int.lucas p : ℂ) ^ 2 ≠ 0 := by
  have hnz := lucas_quad_denom_ne_zero p q
  have hcast : ((Int.lucas (p + q) ^ 2 + Int.lucas p * Int.lucas (p + q) * Int.lucas q +
      (-1 : ℤ) ^ q.natAbs * Int.lucas p ^ 2 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hnz
  simpa [neg_one_pow_natAbs_cast] using hcast

private lemma complexAlpha_inv : complexAlpha⁻¹ = -complexBeta := by
  rw [complexAlpha_def, complexBeta_def]; exact_mod_cast alpha_inv

private lemma complexBeta_inv : complexBeta⁻¹ = -complexAlpha := by
  rw [complexAlpha_def, complexBeta_def]; exact_mod_cast beta_inv

private lemma ofReal_sqrt5_mul_sq (x : ℝ) :
    ((√5 * x : ℝ) : ℂ) ^ 2 = 5 * (x : ℂ) ^ 2 := by
  have h5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  push_cast; rw [mul_pow, h5]

/-! ### Private Chebyshev Binet and radical core helpers -/

private lemma chebU_two_mul_sub_one_of_half_add_inv {u : ℂ} (hu : u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (u - u⁻¹) * (U ℂ (2 * n - 1 : ℤ)).eval ((u + u⁻¹) / 2) = u ^ (2 * n) - u⁻¹ ^ (2 * n) := by
  have h := sub_inv_mul_chebU_eval_eq_zpow_sub_inv hu
    (by ring : u + u⁻¹ = 2 * ((u + u⁻¹) / 2)) (((2 * n - 1 : ℕ) : ℤ) + 1)
  have h1 : ((2 * n - 1 : ℕ) : ℤ) + 1 - 1 = (2 * n - 1 : ℤ) := by omega
  have h2 : ((2 * n - 1 : ℕ) : ℤ) + 1 = ((2 * n : ℕ) : ℤ) := by omega
  rw [h1, h2, zpow_natCast, zpow_natCast] at h
  exact h

private lemma chebU_two_mul_sub_one_of_I_half_sub {w : ℂ} (hw : w ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Complex.I * (w + w⁻¹) * (U ℂ (2 * n - 1 : ℤ)).eval (Complex.I * ((w - w⁻¹) / 2)) =
      (-1 : ℂ) ^ n * (w ^ (2 * n) - w⁻¹ ^ (2 * n)) := by
  have h := chebU_two_mul_sub_one_of_half_add_inv (mul_ne_zero Complex.I_ne_zero hw) hn
  have hinv : (Complex.I * w)⁻¹ = -Complex.I * w⁻¹ := by rw [mul_inv, Complex.inv_I]
  have h1 : Complex.I * w - (Complex.I * w)⁻¹ = Complex.I * (w + w⁻¹) := by rw [hinv]; ring
  have h2 : (Complex.I * w + (Complex.I * w)⁻¹) / 2 = Complex.I * ((w - w⁻¹) / 2) := by
    rw [hinv]; ring
  have h3 : (Complex.I * w) ^ (2 * n) - (Complex.I * w)⁻¹ ^ (2 * n) =
      (-1 : ℂ) ^ n * (w ^ (2 * n) - w⁻¹ ^ (2 * n)) := by
    rw [hinv, mul_pow, mul_pow, pow_mul Complex.I 2 n, Complex.I_sq,
      pow_mul (-Complex.I) 2 n, show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]
    ring
  rwa [h1, h2, h3] at h

private lemma chebU_odd_eval_neg_one_zpow {n : ℕ} (hn : 1 ≤ n) (p : ℤ) (x : ℂ) :
    (U ℂ (2 * n - 1 : ℤ)).eval ((-1 : ℂ) ^ p * x) =
      (-1 : ℂ) ^ p * (U ℂ (2 * n - 1 : ℤ)).eval x := by
  rcases Int.even_or_odd p with hp | hp
  · rw [neg_one_zpow_even hp, one_mul, one_mul]
  · rw [neg_one_zpow_odd hp, neg_one_mul, neg_one_mul,
      show (2 * n - 1 : ℤ) = ((2 * n - 1 : ℕ) : ℤ) by omega, U_eval_neg,
      Int.negOnePow_odd _ ⟨n - 1, by omega⟩]
    simp

private lemma w_rpow_two_mul {A B g : ℝ} (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (q : ℤ) (n : ℕ) :
    (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ) ^ (2 * n) -
        (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ))⁻¹ ^ (2 * n)) =
      ((B : ℂ) ^ n / (A : ℂ) ^ n) * (g : ℂ) ^ (q * (n : ℤ)) -
        ((A : ℂ) ^ n / (B : ℂ) ^ n) * (g : ℂ) ^ (-(q * (n : ℤ))) := by
  have hsq : ((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ) ^ 2 =
      ((B : ℂ) / (A : ℂ)) * (g : ℂ) ^ q := by
    have hr : (√(B / A) * g ^ ((q : ℝ) / 2)) ^ 2 = (B / A) * g ^ q := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hB.le hA.le), ← Real.rpow_two,
        ← Real.rpow_mul hg.le, div_mul_cancel₀ _ two_ne_zero, Real.rpow_intCast]
    have hc := congrArg Complex.ofRealHom hr
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_zpow] at hc
    simpa [Complex.ofReal_mul] using hc
  have h2n : ∀ z : ℂ, z ^ (2 * n) = (z ^ 2) ^ n := fun z ↦ pow_mul z 2 n
  rw [h2n, h2n, inv_pow, hsq, mul_pow, div_pow,
    ← zpow_natCast ((g : ℂ) ^ q) n, ← zpow_mul, mul_inv, inv_div,
    mul_pow, div_pow, ← zpow_neg, ← zpow_natCast ((g : ℂ) ^ (-q)) n, ← zpow_mul, neg_mul]

private lemma w_add_mul_inv_eq {A B g : ℝ} (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (q : ℤ)
    (s : ℂ) :
    (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ) +
        s * (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ))⁻¹) =
      ((g ^ ((q : ℝ) / 2) : ℝ) : ℂ) * ((B : ℂ) + s * (A : ℂ) * (g : ℂ) ^ (-q)) /
        (√(A * B) : ℂ) := by
  have hsq : √(A * B) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hA hB)).ne'
  have hsqC : (√(A * B) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq
  have hsqAB : √A * √B ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hA).ne' (Real.sqrt_pos.mpr hB).ne'
  have hw1 : (√(B / A) : ℂ) = (B : ℂ) / (√(A * B) : ℂ) := by
    have hr : √(B / A) = B / √(A * B) := by
      rw [Real.sqrt_div hB.le, Real.sqrt_mul hA.le,
        div_eq_div_iff (Real.sqrt_pos.mpr hA).ne' hsqAB, mul_left_comm, Real.mul_self_sqrt hB.le]
      ring
    simpa [Complex.ofRealHom_eq_coe] using congrArg Complex.ofRealHom hr
  have hw2 : ((√(B / A) : ℂ))⁻¹ = (A : ℂ) / (√(A * B) : ℂ) := by
    have hr : (√(B / A))⁻¹ = A / √(A * B) := by
      rw [Real.sqrt_div hB.le, Real.sqrt_mul hA.le, inv_div,
        div_eq_div_iff (Real.sqrt_pos.mpr hB).ne' hsqAB, ← mul_assoc, Real.mul_self_sqrt hA.le]
    simpa [Complex.ofRealHom_eq_coe] using congrArg Complex.ofRealHom hr
  have hneg : (((g ^ ((q : ℝ) / 2) : ℝ) : ℂ))⁻¹ =
      (g : ℂ) ^ (-q) * ((g ^ ((q : ℝ) / 2) : ℝ) : ℂ) := by
    have hr : (g ^ ((q : ℝ) / 2))⁻¹ = g ^ (-q) * g ^ ((q : ℝ) / 2) := by
      rw [← Real.rpow_neg hg.le, ← Real.rpow_intCast g (-q), ← Real.rpow_add hg]
      congr 1; push_cast; ring
    simpa [Complex.ofRealHom_eq_coe] using congrArg Complex.ofRealHom hr
  rw [Complex.ofReal_mul, mul_inv, hw2, hw1, hneg]
  field_simp [hsqC]

private lemma lem6_core {A B g : ℝ} (hA : 0 < A) (hB : 0 < B) (hg : 0 < g) (n : ℕ) (p q : ℤ)
    (x c s D F : ℂ) (hD_ne : D ≠ 0)
    (hDF : ((B : ℂ) + s * (A : ℂ) * (g : ℂ) ^ (-q)) * F = D)
    (hU : (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ) +
        s * (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ))⁻¹) * (U ℂ (2 * n - 1 : ℤ)).eval x =
      c * (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ) ^ (2 * n) -
        (((√(B / A) * g ^ ((q : ℝ) / 2) : ℝ) : ℂ))⁻¹ ^ (2 * n))) :
    ((g : ℂ) ^ p * ((g ^ ((q : ℝ) / 2) : ℝ) : ℂ)) * (U ℂ (2 * n - 1 : ℤ)).eval x =
      c * (((B : ℂ) ^ (2 * n) * (g : ℂ) ^ (q * (n : ℤ) + p) -
          (A : ℂ) ^ (2 * n) * (g : ℂ) ^ (p - q * (n : ℤ))) * F) /
        (((A : ℂ) * (B : ℂ)) ^ ((n : ℂ) - 1 / 2) * D) := by
  have hD_pos : 0 < A * B := mul_pos hA hB
  have hsqD : (√(A * B) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_pos).ne'
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hfac_ne : (B : ℂ) + s * (A : ℂ) * (g : ℂ) ^ (-q) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hDF; exact hD_ne hDF.symm
  have hF : F ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hDF; exact hD_ne hDF.symm
  rw [w_add_mul_inv_eq hA hB hg q s, w_rpow_two_mul hA hB hg q n] at hU
  rw [← hDF, ← mul_assoc c, mul_left_comm (((A : ℂ) * (B : ℂ)) ^ _),
    ← mul_assoc ((B : ℂ) + s * (A : ℂ) * (g : ℂ) ^ (-q)), mul_div_mul_right _ _ hF,
    ← Complex.ofReal_mul, pos_ofReal_cpow_zpow_sub_half hD_pos n, Complex.ofReal_mul, mul_pow]
  apply mul_right_cancel₀ hfac_ne
  have h_lhs : ((g : ℂ) ^ p * ((g ^ ((q : ℝ) / 2) : ℝ) : ℂ)) * (U ℂ (2 * n - 1 : ℤ)).eval x *
      ((B : ℂ) + s * (A : ℂ) * (g : ℂ) ^ (-q)) =
      (g : ℂ) ^ p * (√(A * B) : ℂ) *
        ((((g ^ ((q : ℝ) / 2) : ℝ) : ℂ) * ((B : ℂ) + s * (A : ℂ) * (g : ℂ) ^ (-q)) /
          (√(A * B) : ℂ)) * (U ℂ (2 * n - 1 : ℤ)).eval x) := by
    field_simp [hsqD]
  rw [h_lhs, hU]
  have hg1 : (g : ℂ) ^ p * (g : ℂ) ^ (q * (n : ℤ)) = (g : ℂ) ^ (q * (n : ℤ) + p) := by
    rw [← zpow_add₀ hgc]; congr 1; ring
  have hg2 : (g : ℂ) ^ p * (g : ℂ) ^ (-(q * (n : ℤ))) = (g : ℂ) ^ (p - q * (n : ℤ)) := by
    rw [← zpow_add₀ hgc, ← sub_eq_add_neg]
  have h2n : ∀ z : ℂ, z ^ (2 * n) = (z ^ n) ^ 2 := fun z ↦ by rw [mul_comm, pow_mul]
  rw [← hg1, ← hg2, h2n (A : ℂ), h2n (B : ℂ)]
  field_simp [hsqD, pow_ne_zero n hAC, pow_ne_zero n hBC]

/-! ### Private Binet addition, square-root bridge, quadratic factor, and phase helpers -/

private lemma binet_pm_zpow_id (s : ℝ) {γ δ : ℝ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hγδ : γ * δ = -1)
    (p q : ℤ) :
    (γ ^ (p + q) + s * δ ^ (p + q)) * γ ^ q - (-1 : ℝ) ^ q * (γ ^ p + s * δ ^ p) =
      (γ ^ q - δ ^ q) * γ ^ (p + q) := by
  have h1 : γ ^ q * δ ^ q = (-1 : ℝ) ^ q := by rw [← mul_zpow, hγδ]
  rw [zpow_add₀ hγ, zpow_add₀ hδ]
  linear_combination (γ ^ p + s * δ ^ p) * h1

private lemma fib_alpha_zpow_id (p q : ℤ) :
    (Int.fib q : ℝ) * alpha ^ (p + q) =
      (Int.fib (p + q) : ℝ) * alpha ^ q - (-1 : ℝ) ^ q * (Int.fib p : ℝ) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := binet_pm_zpow_id (-1) alpha_ne_zero beta_ne_zero alpha_mul_beta p q
  rw [real_fib_eq q, real_fib_eq (p + q), real_fib_eq p]
  field_simp [hs5]; linarith

private lemma fib_beta_zpow_id (p q : ℤ) :
    (Int.fib q : ℝ) * beta ^ (p + q) =
      (Int.fib (p + q) : ℝ) * beta ^ q - (-1 : ℝ) ^ q * (Int.fib p : ℝ) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := binet_pm_zpow_id (-1) beta_ne_zero alpha_ne_zero beta_mul_alpha p q
  rw [real_fib_eq q, real_fib_eq (p + q), real_fib_eq p]
  field_simp [hs5]; linarith

private lemma lucas_alpha_zpow_id (p q : ℤ) :
    √5 * (Int.fib q : ℝ) * alpha ^ (p + q) =
      (Int.lucas (p + q) : ℝ) * alpha ^ q - (-1 : ℝ) ^ q * (Int.lucas p : ℝ) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := binet_pm_zpow_id 1 alpha_ne_zero beta_ne_zero alpha_mul_beta p q
  rw [real_fib_eq q, real_lucas_eq (p + q), real_lucas_eq p]
  field_simp [hs5]; linarith

private lemma lucas_beta_zpow_id (p q : ℤ) :
    -√5 * (Int.fib q : ℝ) * beta ^ (p + q) =
      (Int.lucas (p + q) : ℝ) * beta ^ q - (-1 : ℝ) ^ q * (Int.lucas p : ℝ) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := binet_pm_zpow_id 1 beta_ne_zero alpha_ne_zero beta_mul_alpha p q
  rw [real_fib_eq q, real_lucas_eq (p + q), real_lucas_eq p]
  field_simp [hs5]; linarith

private lemma neg_beta_zpow_id {A B m : ℝ} (p q : ℤ)
    (h : m * beta ^ (p + q) = B * beta ^ q - (-1 : ℝ) ^ q * A) :
    ((-1 : ℝ) ^ p * m) * (-beta) ^ (p + q) = B * (-beta) ^ q - 1 * A := by
  have h1q : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
    exact neg_one_zpow_even ⟨q, two_mul q⟩
  have h1p : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
    exact neg_one_zpow_even ⟨p, two_mul p⟩
  have hmul := congrArg ((-1 : ℝ) ^ q * ·) h
  rw [show (-1 : ℝ) ^ q * (m * beta ^ (p + q)) =
        ((-1 : ℝ) ^ p * m) * ((-1 : ℝ) ^ (p + q) * beta ^ (p + q)) by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) p q]
        linear_combination ((-1 : ℝ) ^ q * m * beta ^ (p + q)) * h1p.symm,
    show (-1 : ℝ) ^ q * (B * beta ^ q - (-1 : ℝ) ^ q * A) =
        B * ((-1 : ℝ) ^ q * beta ^ q) - ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) * A by ring,
    ← mul_zpow, ← mul_zpow, show (-1 : ℝ) * beta = -beta by ring, h1q] at hmul
  exact hmul

private lemma rpow_half_bridge {A B g m s : ℝ} (hA : 0 < A) (hB : 0 < B) (hg : 0 < g)
    (p q : ℤ) (hId : m * g ^ (p + q) = B * g ^ q - s * A) :
    m * g ^ ((p : ℝ) + (q : ℝ) / 2) / (2 * √(A * B)) =
      ((√(B / A) * g ^ ((q : ℝ) / 2)) -
        s * (√(B / A) * g ^ ((q : ℝ) / 2))⁻¹) / 2 := by
  have hsq : √(A * B) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hA hB)).ne'
  have hsqAB : √A * √B ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hA).ne' (Real.sqrt_pos.mpr hB).ne'
  have hq2 : g ^ ((q : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
  have hw1 : √(B / A) = B / √(A * B) := by
    rw [Real.sqrt_div hB.le, Real.sqrt_mul hA.le,
      div_eq_div_iff (Real.sqrt_pos.mpr hA).ne' hsqAB, mul_left_comm, Real.mul_self_sqrt hB.le]
    ring
  have hw2 : (√(B / A))⁻¹ = A / √(A * B) := by
    rw [hw1, inv_div, div_eq_div_iff hB.ne' hsq]
    exact Real.mul_self_sqrt (mul_pos hA hB).le
  have hneg : (g ^ ((q : ℝ) / 2))⁻¹ = g ^ (-((q : ℝ) / 2)) :=
    (Real.rpow_neg hg.le _).symm
  rw [mul_inv, hw2, hw1, hneg]
  field_simp [hsq]
  apply mul_right_cancel₀ hq2
  have hL : m * g ^ (((p : ℝ) * 2 + (q : ℝ)) / 2) * g ^ ((q : ℝ) / 2) = m * g ^ (p + q) := by
    rw [mul_assoc, ← Real.rpow_add hg,
      show ((p : ℝ) * 2 + (q : ℝ)) / 2 + (q : ℝ) / 2 = ((p + q : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]
  have hR : (B * g ^ ((q : ℝ) / 2) - A * s * g ^ (-((q : ℝ) / 2))) * g ^ ((q : ℝ) / 2) =
      B * g ^ q - s * A := by
    rw [sub_mul, mul_assoc, ← Real.rpow_add hg, add_halves, Real.rpow_intCast,
      mul_assoc (A * s), mul_assoc, ← Real.rpow_add hg, neg_add_cancel, Real.rpow_zero,
      mul_one, mul_comm A s]
  rw [hL, hR]; exact hId

private lemma alpha_quad_factor (A B : ℂ) (q : ℤ) :
    (B + (-1 : ℂ) ^ q * A * complexAlpha ^ (-q)) * (B + A * complexAlpha ^ q) =
      B ^ 2 + A * B * (Int.lucas q : ℂ) + (-1 : ℂ) ^ q * A ^ 2 := by
  have hinv : (-1 : ℂ) ^ q * complexAlpha ^ (-q) = complexBeta ^ q := by
    have h1q : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul]
      exact neg_one_zpow_even ⟨q, two_mul q⟩
    have hr : complexAlpha ^ (-q) = (-1 : ℂ) ^ q * complexBeta ^ q := by
      rw [complexAlpha_def, complexBeta_def, ← Complex.ofReal_zpow, alpha_zpow_neg q]
      push_cast; rfl
    rw [hr, ← mul_assoc, h1q, one_mul]
  have hL : (Int.lucas q : ℂ) = complexAlpha ^ q + complexBeta ^ q := complex_lucas_eq q
  have hmul : complexAlpha ^ (-q) * complexAlpha ^ q = 1 := by
    rw [← zpow_add₀ complexAlpha_ne_zero, neg_add_cancel, zpow_zero]
  calc
    (B + (-1 : ℂ) ^ q * A * complexAlpha ^ (-q)) * (B + A * complexAlpha ^ q)
      = B ^ 2 + A * B * (complexAlpha ^ q + (-1 : ℂ) ^ q * complexAlpha ^ (-q)) +
          (-1 : ℂ) ^ q * A ^ 2 * (complexAlpha ^ (-q) * complexAlpha ^ q) := by ring
    _ = _ := by rw [hmul, mul_one, hinv, ← hL]

private lemma neg_beta_quad_factor (A B : ℂ) (q : ℤ) :
    (B + 1 * A * (-complexBeta) ^ (-q)) * (B + (-1 : ℂ) ^ q * A * (-complexBeta) ^ q) =
      B ^ 2 + A * B * (Int.lucas q : ℂ) + (-1 : ℂ) ^ q * A ^ 2 := by
  have hnb_ne : -complexBeta ≠ 0 := neg_ne_zero.mpr complexBeta_ne_zero
  have h1 : (-complexBeta) ^ (-q) = complexAlpha ^ q := by
    rw [zpow_neg, ← inv_zpow, ← neg_inv, complexBeta_inv, neg_neg]
  have h2 : (-1 : ℂ) ^ q * (-complexBeta) ^ q = complexBeta ^ q := by
    rw [neg_eq_neg_one_mul complexBeta, mul_zpow, ← mul_assoc,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul,
      neg_one_zpow_even ⟨q, two_mul q⟩, one_mul]
  have hL : (Int.lucas q : ℂ) = complexAlpha ^ q + complexBeta ^ q := complex_lucas_eq q
  have hmul : (-complexBeta) ^ (-q) * (-complexBeta) ^ q = 1 := by
    rw [← zpow_add₀ hnb_ne, neg_add_cancel, zpow_zero]
  calc
    (B + 1 * A * (-complexBeta) ^ (-q)) * (B + (-1 : ℂ) ^ q * A * (-complexBeta) ^ q)
      = B ^ 2 + A * B * ((-complexBeta) ^ (-q) + (-1 : ℂ) ^ q * (-complexBeta) ^ q) +
          (-1 : ℂ) ^ q * A ^ 2 * ((-complexBeta) ^ (-q) * (-complexBeta) ^ q) := by ring
    _ = _ := by rw [hmul, mul_one, h1, h2, ← hL]

private lemma phase_alpha_odd {q : ℤ} (hq : Odd q) (n : ℕ) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + ((q / 2 : ℤ) : ℂ) + 1) = 1 := by
  obtain ⟨m, rfl⟩ := hq
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hdiv, show ((2 * m + 1 : ℤ) : ℂ) + 1 = 2 * ((m : ℂ) + 1) by push_cast; ring,
    show 2 * ((m : ℂ) + 1) * ((n : ℂ) + 3 / 2) + (m : ℂ) + 1 =
      ((2 * ((m + 1) * ((n : ℤ) + 2)) : ℤ) : ℂ) by push_cast; ring,
    Complex.cpow_intCast]
  exact neg_one_zpow_even ⟨(m + 1) * ((n : ℤ) + 2), by ring⟩

private lemma phase_alpha_even {q : ℤ} (hq : Even q) (n : ℕ) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + ((q / 2 : ℤ) : ℂ) + 1) =
      (-1 : ℂ) ^ n * Complex.I := by
  obtain ⟨m, rfl⟩ := hq
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, show (((m + m : ℤ) : ℂ) + 1) * ((n : ℂ) + 3 / 2) + (m : ℂ) + 1 =
      (((n : ℤ) + 2 * (m * (n : ℤ) + 2 * m + 1) : ℤ) : ℂ) + 1 / 2 by push_cast; ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_intCast, neg_one_cpow_half,
    zpow_add₀ (by norm_num) (n : ℤ) _, zpow_natCast,
    neg_one_zpow_even (n := 2 * (m * (n : ℤ) + 2 * m + 1)) ⟨m * (n : ℤ) + 2 * m + 1, by ring⟩,
    mul_one]

private lemma phase_beta_fib (p q : ℤ) (n : ℕ) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 5 / 2) + (q : ℂ) + (p : ℂ)) *
        (-1 : ℂ) ^ ((p : ℂ) + (q : ℂ) / 2) =
      (-1 : ℂ) ^ ((q + 1) * (n : ℤ) + (p - p)) * Complex.I := by
  rw [← Complex.cpow_add _ _ (by norm_num),
    show ((q : ℂ) + 1) * ((n : ℂ) + 5 / 2) + (q : ℂ) + (p : ℂ) + ((p : ℂ) + (q : ℂ) / 2) =
      (((q + 1) * (n : ℤ) + (p - p) + 2 * (2 * q + p + 1) : ℤ) : ℂ) + 1 / 2 by
      push_cast; ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_intCast, neg_one_cpow_half,
    zpow_add₀ (by norm_num) ((q + 1) * (n : ℤ) + (p - p)) _,
    neg_one_zpow_even (n := 2 * (2 * q + p + 1)) ⟨2 * q + p + 1, by ring⟩, mul_one]

private lemma phase_beta_lucas (p q : ℤ) (n : ℕ) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + 2 * ((q / 2 : ℤ) : ℂ) + (p : ℂ)) *
        (-1 : ℂ) ^ ((p : ℂ) + (q : ℂ) / 2) =
      (-1 : ℂ) ^ ((q + 1) * (n : ℤ) + (p + 1 - p)) * Complex.I := by
  rw [← Complex.cpow_add _ _ (by norm_num),
    show ((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + 2 * ((q / 2 : ℤ) : ℂ) + (p : ℂ) +
        ((p : ℂ) + (q : ℂ) / 2) =
      (((q + 1) * (n : ℤ) + (p + 1 - p) + 2 * (q + (q / 2 : ℤ) + p) : ℤ) : ℂ) + 1 / 2 by
      push_cast; ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_intCast, neg_one_cpow_half,
    zpow_add₀ (by norm_num) ((q + 1) * (n : ℤ) + (p + 1 - p)) _,
    neg_one_zpow_even (n := 2 * (q + (q / 2 : ℤ) + p)) ⟨q + (q / 2 : ℤ) + p, by ring⟩, mul_one]

private lemma beta_num_expand (A B : ℂ) (n : ℕ) (p q : ℤ) :
    (-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) *
        ((B ^ (2 * n) * (-complexBeta) ^ (q * (n : ℤ) + p) -
            A ^ (2 * n) * (-complexBeta) ^ (p - q * (n : ℤ))) *
          (B + (-1 : ℂ) ^ q * A * (-complexBeta) ^ q))) =
      B ^ (2 * n + 1) * complexBeta ^ (q * (n : ℤ) + p) -
        A ^ (2 * n) * B * (-complexAlpha) ^ (q * (n : ℤ) - p) +
        B ^ (2 * n) * A * complexBeta ^ (q * (n : ℤ) + p + q) -
        A ^ (2 * n + 1) * (-complexAlpha) ^ (q * (n : ℤ) - p - q) := by
  have h1_mul : ∀ a b : ℤ, (-1 : ℂ) ^ a * (-1 : ℂ) ^ b = (-1 : ℂ) ^ (a + b) := fun a b ↦
    (zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) a b).symm
  have hb_step : ∀ k : ℤ, (-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) *
      ((-1 : ℂ) ^ k * (-complexBeta) ^ (q * (n : ℤ) + p + k))) =
      complexBeta ^ (q * (n : ℤ) + p + k) := fun k ↦ by
    rw [neg_eq_neg_one_mul complexBeta, mul_zpow]
    have h1 : (-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) *
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (q * (n : ℤ) + p + k))) = 1 := by
      rw [h1_mul, h1_mul, h1_mul]
      exact neg_one_zpow_even
        (n := p + (q * (n : ℤ) + (k + (q * (n : ℤ) + p + k)))) ⟨p + q * (n : ℤ) + k, by ring⟩
    linear_combination (complexBeta ^ (q * (n : ℤ) + p + k)) * h1
  have ha_step : ∀ k : ℤ, (-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) *
      ((-1 : ℂ) ^ k * (-complexBeta) ^ (p - q * (n : ℤ) + k))) =
      (-complexAlpha) ^ (q * (n : ℤ) - p - k) := fun k ↦ by
    have hinv_nb : (-complexBeta)⁻¹ = complexAlpha := by
      rw [← neg_inv, complexBeta_inv, neg_neg]
    have hca : complexAlpha ^ (q * (n : ℤ) - p - k) = (-complexBeta) ^ (p - q * (n : ℤ) + k) := by
      rw [← hinv_nb, inv_zpow, ← zpow_neg,
        show -(q * (n : ℤ) - p - k) = p - q * (n : ℤ) + k by ring]
    rw [neg_eq_neg_one_mul complexAlpha, mul_zpow, hca]
    have h1 : (-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) * (-1 : ℂ) ^ k) =
        (-1 : ℂ) ^ (q * (n : ℤ) - p - k) := by
      rw [h1_mul, h1_mul]
      exact neg_one_zpow_eq_of_even_sub
        (a := p + (q * (n : ℤ) + k)) (b := q * (n : ℤ) - p - k) ⟨p + k, by ring⟩
    linear_combination ((-complexBeta) ^ (p - q * (n : ℤ) + k)) * h1
  have ht1 := hb_step 0
  have ht3 := ha_step 0
  simp only [zpow_zero, one_mul, add_zero, sub_zero] at ht1 ht3
  have hnb_ne : -complexBeta ≠ 0 := neg_ne_zero.mpr complexBeta_ne_zero
  rw [pow_succ B (2 * n), pow_succ A (2 * n)]
  calc
    (-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) *
        ((B ^ (2 * n) * (-complexBeta) ^ (q * (n : ℤ) + p) -
            A ^ (2 * n) * (-complexBeta) ^ (p - q * (n : ℤ))) *
          (B + (-1 : ℂ) ^ q * A * (-complexBeta) ^ q)))
      = B ^ (2 * n) * B * ((-1 : ℂ) ^ (p : ℤ) *
            ((-1 : ℂ) ^ (q * (n : ℤ)) * (-complexBeta) ^ (q * (n : ℤ) + p))) +
          B ^ (2 * n) * A * ((-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) *
            ((-1 : ℂ) ^ q * ((-complexBeta) ^ (q * (n : ℤ) + p) * (-complexBeta) ^ q)))) -
          A ^ (2 * n) * B * ((-1 : ℂ) ^ (p : ℤ) *
            ((-1 : ℂ) ^ (q * (n : ℤ)) * (-complexBeta) ^ (p - q * (n : ℤ)))) -
          A ^ (2 * n) * A * ((-1 : ℂ) ^ (p : ℤ) * ((-1 : ℂ) ^ (q * (n : ℤ)) *
            ((-1 : ℂ) ^ q * ((-complexBeta) ^ (p - q * (n : ℤ)) * (-complexBeta) ^ q)))) := by
          ring
    _ = _ := by
          rw [← zpow_add₀ hnb_ne, ← zpow_add₀ hnb_ne, ht1, hb_step q, ht3, ha_step q]
          ring

/-! ### Private unified `α` and `β` Lemma 6 generators -/

private lemma lem6_alpha_gen {A B M : ℝ} (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    {n : ℕ} (hn : 1 ≤ n) (p q : ℤ)
    (hId : M * alpha ^ (p + q) = B * alpha ^ q - (-1 : ℝ) ^ q * A)
    (hden_ne : (B : ℂ) ^ 2 + (A : ℂ) * (B : ℂ) * (Int.lucas q : ℂ) +
      (-1 : ℂ) ^ q * (A : ℂ) ^ 2 ≠ 0) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + ((q / 2 : ℤ) : ℂ) + 1) *
        complexAlpha ^ ((p : ℂ) + (q : ℂ) / 2) *
        (U ℂ (2 * n - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
              (4 * (A : ℂ) * (B : ℂ)) * complexAlpha ^ (2 * p + q)) ^ (1 / 2 : ℂ)) =
      ((B : ℂ) ^ (2 * n + 1) * complexAlpha ^ (q * n + p) -
          (A : ℂ) ^ (2 * n) * (B : ℂ) * (-complexBeta) ^ (q * n - p) +
          (B : ℂ) ^ (2 * n) * (A : ℂ) * complexAlpha ^ (q * n + p + q) -
          (A : ℂ) ^ (2 * n + 1) * (-complexBeta) ^ (q * n - p - q)) /
        (((A : ℂ) * (B : ℂ)) ^ ((n : ℂ) - 1 / 2) *
          ((B : ℂ) ^ 2 + (A : ℂ) * (B : ℂ) * (Int.lucas q : ℂ) +
            (-1 : ℂ) ^ q * (A : ℂ) ^ 2)) := by
  have ha : 0 < alpha := alpha_pos
  have hD_pos : 0 < A * B := mul_pos hA hB
  set y : ℝ := M * alpha ^ ((p : ℝ) + (q : ℝ) / 2) / (2 * √(A * B))
  have hy_pos : 0 < y := by positivity
  have hy_sq : y ^ 2 = M ^ 2 / (4 * A * B) * alpha ^ (2 * p + q) := by
    simp only [y, div_pow, mul_pow, Real.sq_sqrt hD_pos.le]
    have ha2 : (alpha ^ ((p : ℝ) + (q : ℝ) / 2)) ^ 2 = alpha ^ (2 * p + q) := by
      rw [sq, ← Real.rpow_add ha,
        show (p : ℝ) + (q : ℝ) / 2 + ((p : ℝ) + (q : ℝ) / 2) = ((2 * p + q : ℤ) : ℝ) by
          push_cast; ring, Real.rpow_intCast]
    rw [ha2]; ring
  set wR : ℝ := √(B / A) * alpha ^ ((q : ℝ) / 2)
  have hwC : (wR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.sqrt_pos.mpr (div_pos hB hA)) (Real.rpow_pos_of_pos ha _)).ne'
  have ha_cpow : complexAlpha ^ ((p : ℂ) + (q : ℂ) / 2) =
      complexAlpha ^ p * ((alpha ^ ((q : ℝ) / 2) : ℝ) : ℂ) := by
    rw [complexAlpha_def, pos_ofReal_cpow_add_half ha p q]
  have hnb : ∀ m : ℤ, (-complexBeta) ^ m = complexAlpha ^ (-m) := fun m ↦ by
    rw [zpow_neg, ← inv_zpow, complexAlpha_inv]
  have hnum_id :
      ((B : ℂ) ^ (2 * n) * complexAlpha ^ (q * (n : ℤ) + p) -
          (A : ℂ) ^ (2 * n) * complexAlpha ^ (p - q * (n : ℤ))) *
        ((B : ℂ) + (A : ℂ) * complexAlpha ^ q) =
      (B : ℂ) ^ (2 * n + 1) * complexAlpha ^ (q * (n : ℤ) + p) -
        (A : ℂ) ^ (2 * n) * (B : ℂ) * (-complexBeta) ^ (q * (n : ℤ) - p) +
        (B : ℂ) ^ (2 * n) * (A : ℂ) * complexAlpha ^ (q * (n : ℤ) + p + q) -
        (A : ℂ) ^ (2 * n + 1) * (-complexBeta) ^ (q * (n : ℤ) - p - q) := by
    rw [hnb (q * (n : ℤ) - p), hnb (q * (n : ℤ) - p - q),
      show -(q * (n : ℤ) - p) = p - q * (n : ℤ) by ring,
      show -(q * (n : ℤ) - p - q) = p - q * (n : ℤ) + q by ring,
      pow_succ (B : ℂ) (2 * n), pow_succ (A : ℂ) (2 * n),
      zpow_add₀ complexAlpha_ne_zero (q * (n : ℤ) + p) q,
      zpow_add₀ complexAlpha_ne_zero (p - q * (n : ℤ)) q]
    ring
  have hbridge := rpow_half_bridge hA hB ha p q hId
  rcases Int.even_or_odd q with hqe | hqo
  · have hrad : (((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
          (4 * (A : ℂ) * (B : ℂ)) * complexAlpha ^ (2 * p + q)) ^ (1 / 2 : ℂ) =
        Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2) := by
      have harg : ((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
            (4 * (A : ℂ) * (B : ℂ)) * complexAlpha ^ (2 * p + q) = ((-(y ^ 2) : ℝ) : ℂ) := by
        have hr : (-1 : ℝ) ^ (q + 1) * M ^ 2 / (4 * A * B) * alpha ^ (2 * p + q) = -(y ^ 2) := by
          rw [neg_one_zpow_odd hqe.add_one, hy_sq]; ring
        simpa [Complex.ofRealHom_eq_coe, complexAlpha_def] using congrArg Complex.ofRealHom hr
      have hy_eq : (y : ℂ) = ((wR : ℂ) - (wR : ℂ)⁻¹) / 2 := by
        rw [neg_one_zpow_even hqe, one_mul] at hbridge
        have hr' : y = (wR - wR⁻¹) / 2 := hbridge
        simpa [Complex.ofRealHom_eq_coe] using congrArg Complex.ofRealHom hr'
      rw [cpow_half_of_ofReal_neg_sq hy_pos.le harg, hy_eq]
    have hU : ((wR : ℂ) + (-1 : ℂ) ^ q * (wR : ℂ)⁻¹) *
        (U ℂ (2 * n - 1 : ℤ)).eval (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2)) =
        ((-1 : ℂ) ^ n * (-Complex.I)) * ((wR : ℂ) ^ (2 * n) - (wR : ℂ)⁻¹ ^ (2 * n)) := by
      rw [neg_one_zpow_even hqe, one_mul]
      have h := congrArg (-Complex.I * ·) (chebU_two_mul_sub_one_of_I_half_sub hwC hn)
      rw [show -Complex.I * (Complex.I * ((wR : ℂ) + (wR : ℂ)⁻¹) *
          (U ℂ (2 * n - 1 : ℤ)).eval (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2))) =
        -(Complex.I ^ 2) * (((wR : ℂ) + (wR : ℂ)⁻¹) *
          (U ℂ (2 * n - 1 : ℤ)).eval (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2))) by ring,
        Complex.I_sq] at h
      linear_combination h
    have hcore := lem6_core hA hB ha n p q (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2))
      ((-1 : ℂ) ^ n * (-Complex.I)) ((-1 : ℂ) ^ q) _
      ((B : ℂ) + (A : ℂ) * complexAlpha ^ q) hden_ne
      (alpha_quad_factor (A : ℂ) (B : ℂ) q) hU
    rw [← complexAlpha_def] at hcore
    rw [phase_alpha_even hqe n, ha_cpow, hrad, mul_assoc ((-1 : ℂ) ^ n * Complex.I),
      hcore, hnum_id, ← mul_div_assoc, ← mul_assoc]
    have h1n : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, two_mul n⟩]
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    rw [show ((-1 : ℂ) ^ n * Complex.I) * ((-1 : ℂ) ^ n * (-Complex.I)) =
      ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (Complex.I * (-Complex.I)) by ring, h1n, hI, one_mul,
      one_mul]
  · have hrad : (((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
          (4 * (A : ℂ) * (B : ℂ)) * complexAlpha ^ (2 * p + q)) ^ (1 / 2 : ℂ) =
        ((wR : ℂ) + (wR : ℂ)⁻¹) / 2 := by
      have harg : ((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
            (4 * (A : ℂ) * (B : ℂ)) * complexAlpha ^ (2 * p + q) = ((y ^ 2 : ℝ) : ℂ) := by
        have hr : (-1 : ℝ) ^ (q + 1) * M ^ 2 / (4 * A * B) * alpha ^ (2 * p + q) = y ^ 2 := by
          rw [neg_one_zpow_even hqo.add_one, hy_sq]; ring
        simpa [Complex.ofRealHom_eq_coe, complexAlpha_def] using congrArg Complex.ofRealHom hr
      have hy_eq : (y : ℂ) = ((wR : ℂ) + (wR : ℂ)⁻¹) / 2 := by
        rw [neg_one_zpow_odd hqo] at hbridge
        have hr' : y = (wR + wR⁻¹) / 2 := by linear_combination hbridge
        simpa [Complex.ofRealHom_eq_coe] using congrArg Complex.ofRealHom hr'
      rw [cpow_half_of_ofReal_sq hy_pos.le harg, hy_eq]
    have hU : ((wR : ℂ) + (-1 : ℂ) ^ q * (wR : ℂ)⁻¹) *
        (U ℂ (2 * n - 1 : ℤ)).eval (((wR : ℂ) + (wR : ℂ)⁻¹) / 2) =
        1 * ((wR : ℂ) ^ (2 * n) - (wR : ℂ)⁻¹ ^ (2 * n)) := by
      rw [neg_one_zpow_odd hqo, neg_one_mul, ← sub_eq_add_neg, one_mul]
      exact chebU_two_mul_sub_one_of_half_add_inv hwC hn
    have hcore := lem6_core hA hB ha n p q (((wR : ℂ) + (wR : ℂ)⁻¹) / 2)
      1 ((-1 : ℂ) ^ q) _ ((B : ℂ) + (A : ℂ) * complexAlpha ^ q) hden_ne
      (alpha_quad_factor (A : ℂ) (B : ℂ) q) hU
    rw [← complexAlpha_def] at hcore
    rw [phase_alpha_odd hqo n, one_mul, ha_cpow, hrad, hcore, hnum_id, one_mul]

private lemma lem6_beta_gen {A B M : ℝ} (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    {n : ℕ} (hn : 1 ≤ n) (p q r : ℤ) (φ : ℂ)
    (hId : ((-1 : ℝ) ^ r * M) * (-beta) ^ (p + q) = B * (-beta) ^ q - 1 * A)
    (hden_ne : (B : ℂ) ^ 2 + (A : ℂ) * (B : ℂ) * (Int.lucas q : ℂ) +
      (-1 : ℂ) ^ q * (A : ℂ) ^ 2 ≠ 0)
    (hphase : (-1 : ℂ) ^ φ * (-1 : ℂ) ^ ((p : ℂ) + (q : ℂ) / 2) =
      (-1 : ℂ) ^ ((q + 1) * (n : ℤ) + (r - p)) * Complex.I) :
    (-1 : ℂ) ^ φ * complexBeta ^ ((p : ℂ) + (q : ℂ) / 2) *
        (U ℂ (2 * n - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
              (4 * (A : ℂ) * (B : ℂ)) * complexBeta ^ (2 * p + q)) ^ (1 / 2 : ℂ)) =
      ((B : ℂ) ^ (2 * n + 1) * complexBeta ^ (q * n + p) -
          (A : ℂ) ^ (2 * n) * (B : ℂ) * (-complexAlpha) ^ (q * n - p) +
          (B : ℂ) ^ (2 * n) * (A : ℂ) * complexBeta ^ (q * n + p + q) -
          (A : ℂ) ^ (2 * n + 1) * (-complexAlpha) ^ (q * n - p - q)) /
        (((A : ℂ) * (B : ℂ)) ^ ((n : ℂ) - 1 / 2) *
          ((B : ℂ) ^ 2 + (A : ℂ) * (B : ℂ) * (Int.lucas q : ℂ) +
            (-1 : ℂ) ^ q * (A : ℂ) ^ 2)) := by
  have hb : 0 < -beta := neg_pos.mpr beta_neg
  have hD_pos : 0 < A * B := mul_pos hA hB
  set y : ℝ := M * (-beta) ^ ((p : ℝ) + (q : ℝ) / 2) / (2 * √(A * B))
  have hy_pos : 0 < y := by positivity
  have hy_sq : y ^ 2 = M ^ 2 / (4 * A * B) * (-beta) ^ (2 * p + q) := by
    simp only [y, div_pow, mul_pow, Real.sq_sqrt hD_pos.le]
    have hb2 : ((-beta) ^ ((p : ℝ) + (q : ℝ) / 2)) ^ 2 = (-beta) ^ (2 * p + q) := by
      rw [sq, ← Real.rpow_add hb,
        show (p : ℝ) + (q : ℝ) / 2 + ((p : ℝ) + (q : ℝ) / 2) = ((2 * p + q : ℤ) : ℝ) by
          push_cast; ring, Real.rpow_intCast]
    rw [hb2]; ring
  set wR : ℝ := √(B / A) * (-beta) ^ ((q : ℝ) / 2)
  have hwC : (wR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.sqrt_pos.mpr (div_pos hB hA)) (Real.rpow_pos_of_pos hb _)).ne'
  have hrad : (((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
        (4 * (A : ℂ) * (B : ℂ)) * complexBeta ^ (2 * p + q)) ^ (1 / 2 : ℂ) =
      (-1 : ℂ) ^ r * (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2)) := by
    have harg : ((-1 : ℂ) ^ (q + 1) * (M : ℂ) ^ 2) /
          (4 * (A : ℂ) * (B : ℂ)) * complexBeta ^ (2 * p + q) = ((-(y ^ 2) : ℝ) : ℂ) := by
      have hr : (-1 : ℝ) ^ (q + 1) * M ^ 2 / (4 * A * B) * beta ^ (2 * p + q) = -(y ^ 2) := by
        rw [show beta = (-1 : ℝ) * (-beta) by ring, mul_zpow, hy_sq]
        have h1 : (-1 : ℝ) ^ (q + 1) * (-1 : ℝ) ^ (2 * p + q) = -1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
            show q + 1 + (2 * p + q) = 1 + 2 * (p + q) by ring,
            zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) 1 _, zpow_one,
            neg_one_zpow_even (n := 2 * (p + q)) ⟨p + q, by ring⟩, mul_one]
        linear_combination (M ^ 2 / (4 * A * B) * (-beta) ^ (2 * p + q)) * h1
      simpa [Complex.ofRealHom_eq_coe, complexBeta_def] using congrArg Complex.ofRealHom hr
    have hy_eq : (y : ℂ) = (-1 : ℂ) ^ r * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2) := by
      have hbr := rpow_half_bridge hA hB hb p q hId
      have h1r : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
        exact neg_one_zpow_even ⟨r, two_mul r⟩
      have hr' : y = (-1 : ℝ) ^ r * ((wR - wR⁻¹) / 2) := by
        have hmul := congrArg ((-1 : ℝ) ^ r * ·) hbr
        have hl : (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * M * (-beta) ^ ((p : ℝ) + (q : ℝ) / 2) /
            (2 * √(A * B))) = y := by
          rw [show (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * M * (-beta) ^ ((p : ℝ) + (q : ℝ) / 2) /
              (2 * √(A * B))) = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * y by ring, h1r, one_mul]
        linarith
      have hc := congrArg Complex.ofRealHom hr'
      simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_zpow,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_inv, Complex.ofReal_ofNat] at hc
      change (y : ℂ) = (-1 : ℂ) ^ r * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2); exact hc
    rw [cpow_half_of_ofReal_neg_sq hy_pos.le harg, hy_eq]; ring
  have hU : ((wR : ℂ) + 1 * (wR : ℂ)⁻¹) *
      (U ℂ (2 * n - 1 : ℤ)).eval ((-1 : ℂ) ^ r * (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2))) =
      ((-1 : ℂ) ^ r * ((-1 : ℂ) ^ n * (-Complex.I))) *
        ((wR : ℂ) ^ (2 * n) - (wR : ℂ)⁻¹ ^ (2 * n)) := by
    rw [one_mul, chebU_odd_eval_neg_one_zpow hn]
    have hmul := congrArg ((-1 : ℂ) ^ r * (-Complex.I) * ·)
      (chebU_two_mul_sub_one_of_I_half_sub hwC hn)
    rw [show (-1 : ℂ) ^ r * -Complex.I * (Complex.I * ((wR : ℂ) + (wR : ℂ)⁻¹) *
        (U ℂ (2 * n - 1 : ℤ)).eval (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2))) =
      (-1 : ℂ) ^ r * (-(Complex.I ^ 2)) * (((wR : ℂ) + (wR : ℂ)⁻¹) *
        (U ℂ (2 * n - 1 : ℤ)).eval (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2))) by ring,
      Complex.I_sq] at hmul
    linear_combination hmul
  have hcore := lem6_core hA hB hb n p q
    ((-1 : ℂ) ^ r * (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2)))
    ((-1 : ℂ) ^ r * ((-1 : ℂ) ^ n * (-Complex.I))) 1 _
    ((B : ℂ) + (-1 : ℂ) ^ q * (A : ℂ) * (-complexBeta) ^ q) hden_ne
    (by simpa [complexBeta_def] using neg_beta_quad_factor (A : ℂ) (B : ℂ) q) hU
  have hnb_cpow : complexBeta ^ ((p : ℂ) + (q : ℂ) / 2) =
      ((-beta : ℝ) : ℂ) ^ p * (((-beta) ^ ((q : ℝ) / 2) : ℝ) : ℂ) *
        (-1 : ℂ) ^ ((p : ℂ) + (q : ℂ) / 2) := by
    rw [complexBeta_cpow, pos_ofReal_cpow_add_half hb p q]
  rw [hrad, hnb_cpow,
    show (-1 : ℂ) ^ φ *
        (((-beta : ℝ) : ℂ) ^ p * (((-beta) ^ ((q : ℝ) / 2) : ℝ) : ℂ) *
          (-1 : ℂ) ^ ((p : ℂ) + (q : ℂ) / 2)) *
        (U ℂ (2 * n - 1 : ℤ)).eval ((-1 : ℂ) ^ r * (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2))) =
      ((-1 : ℂ) ^ φ * (-1 : ℂ) ^ ((p : ℂ) + (q : ℂ) / 2)) *
        ((((-beta : ℝ) : ℂ) ^ p * (((-beta) ^ ((q : ℝ) / 2) : ℝ) : ℂ)) *
          (U ℂ (2 * n - 1 : ℤ)).eval
            ((-1 : ℂ) ^ r * (Complex.I * (((wR : ℂ) - (wR : ℂ)⁻¹) / 2)))) by ring,
    hphase, hcore]
  have h_c : ((-1 : ℂ) ^ ((q + 1) * (n : ℤ) + (r - p)) * Complex.I) *
      ((-1 : ℂ) ^ r * ((-1 : ℂ) ^ n * (-Complex.I))) =
      (-1 : ℂ) ^ p * (-1 : ℂ) ^ (q * (n : ℤ)) := by
    have h1 : (-1 : ℂ) ^ ((q + 1) * (n : ℤ) + (r - p)) * (-1 : ℂ) ^ r * (-1 : ℂ) ^ n =
        (-1 : ℂ) ^ (p + q * (n : ℤ)) := by
      rw [← zpow_natCast (-1 : ℂ) n, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
      exact neg_one_zpow_eq_of_even_sub ⟨(n : ℤ) + r - p, by ring⟩
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    calc
      ((-1 : ℂ) ^ ((q + 1) * (n : ℤ) + (r - p)) * Complex.I) *
          ((-1 : ℂ) ^ r * ((-1 : ℂ) ^ n * (-Complex.I)))
        = ((-1 : ℂ) ^ ((q + 1) * (n : ℤ) + (r - p)) * (-1 : ℂ) ^ r * (-1 : ℂ) ^ n) *
            (Complex.I * (-Complex.I)) := by ring
      _ = (-1 : ℂ) ^ (p + q * (n : ℤ)) * 1 := by rw [h1, hI]
      _ = (-1 : ℂ) ^ p * (-1 : ℂ) ^ (q * (n : ℤ)) := by
          rw [mul_one, zpow_add₀ (by norm_num)]
  rw [show ((-beta : ℝ) : ℂ) = -complexBeta by simp [complexBeta_def],
    ← mul_div_assoc, ← mul_assoc, h_c]
  congr 1
  rw [mul_assoc ((-1 : ℂ) ^ p), beta_num_expand]

/-! ### Public complex radical `U_{2n-1}` evaluations -/

/-- Complex radical `U_{2n-1}` evaluation for the bivariate Fibonacci ratio with `α`,
valid for `1 ≤ n`, `0 < p`, and `0 < q`. -/
theorem lem6_fib_alpha {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + ((q / 2 : ℤ) : ℂ) + 1) *
        complexAlpha ^ ((p : ℂ) + (q : ℂ) / 2) *
        (U ℂ (2 * n - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ (q + 1) * (Int.fib q : ℂ) ^ 2) /
              (4 * (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ)) *
              complexAlpha ^ (2 * p + q)) ^ (1 / 2 : ℂ)) =
      ((Int.fib (p + q) : ℂ) ^ (2 * n + 1) * complexAlpha ^ (q * n + p) -
          (Int.fib p : ℂ) ^ (2 * n) * (Int.fib (p + q) : ℂ) *
            (-complexBeta) ^ (q * n - p) +
          (Int.fib (p + q) : ℂ) ^ (2 * n) * (Int.fib p : ℂ) *
            complexAlpha ^ (q * n + p + q) -
          (Int.fib p : ℂ) ^ (2 * n + 1) * (-complexBeta) ^ (q * n - p - q)) /
        (((Int.fib p : ℂ) * (Int.fib (p + q) : ℂ)) ^ ((n : ℂ) - 1 / 2) *
          ((Int.fib (p + q) : ℂ) ^ 2 +
            (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ) * (Int.lucas q : ℂ) +
            (-1 : ℂ) ^ q * (Int.fib p : ℂ) ^ 2)) :=
  lem6_alpha_gen (fib_pos_of_pos hp) (fib_pos_of_pos (by omega)) (fib_pos_of_pos hq)
    hn p q (fib_alpha_zpow_id p q) (fib_quad_denom_complex_ne_zero (Or.inl hp.ne'))

/-- Complex radical `U_{2n-1}` evaluation for the bivariate Fibonacci ratio with `β`
(with repaired sign exponent `(q + 1)(n + 5/2) + q + p`), for `1 ≤ n`, `0 < p`, and `0 < q`. -/
theorem lem6_fib_beta {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 5 / 2) + (q : ℂ) + (p : ℂ)) *
        complexBeta ^ ((p : ℂ) + (q : ℂ) / 2) *
        (U ℂ (2 * n - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ (q + 1) * (Int.fib q : ℂ) ^ 2) /
              (4 * (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ)) *
              complexBeta ^ (2 * p + q)) ^ (1 / 2 : ℂ)) =
      ((Int.fib (p + q) : ℂ) ^ (2 * n + 1) * complexBeta ^ (q * n + p) -
          (Int.fib p : ℂ) ^ (2 * n) * (Int.fib (p + q) : ℂ) *
            (-complexAlpha) ^ (q * n - p) +
          (Int.fib (p + q) : ℂ) ^ (2 * n) * (Int.fib p : ℂ) *
            complexBeta ^ (q * n + p + q) -
          (Int.fib p : ℂ) ^ (2 * n + 1) * (-complexAlpha) ^ (q * n - p - q)) /
        (((Int.fib p : ℂ) * (Int.fib (p + q) : ℂ)) ^ ((n : ℂ) - 1 / 2) *
          ((Int.fib (p + q) : ℂ) ^ 2 +
            (Int.fib p : ℂ) * (Int.fib (p + q) : ℂ) * (Int.lucas q : ℂ) +
            (-1 : ℂ) ^ q * (Int.fib p : ℂ) ^ 2)) :=
  lem6_beta_gen (fib_pos_of_pos hp) (fib_pos_of_pos (by omega)) (fib_pos_of_pos hq)
    hn p q p _ (neg_beta_zpow_id p q (fib_beta_zpow_id p q))
    (fib_quad_denom_complex_ne_zero (Or.inl hp.ne')) (phase_beta_fib p q n)

/-- Complex radical `U_{2n-1}` evaluation for the bivariate Lucas ratio with `α`,
valid for `1 ≤ n`, `0 < p`, and `0 < q`. -/
theorem lem6_lucas_alpha {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + ((q / 2 : ℤ) : ℂ) + 1) *
        complexAlpha ^ ((p : ℂ) + (q : ℂ) / 2) *
        (U ℂ (2 * n - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ (q + 1) * 5 * (Int.fib q : ℂ) ^ 2) /
              (4 * (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ)) *
              complexAlpha ^ (2 * p + q)) ^ (1 / 2 : ℂ)) =
      ((Int.lucas (p + q) : ℂ) ^ (2 * n + 1) * complexAlpha ^ (q * n + p) -
          (Int.lucas p : ℂ) ^ (2 * n) * (Int.lucas (p + q) : ℂ) *
            (-complexBeta) ^ (q * n - p) +
          (Int.lucas (p + q) : ℂ) ^ (2 * n) * (Int.lucas p : ℂ) *
            complexAlpha ^ (q * n + p + q) -
          (Int.lucas p : ℂ) ^ (2 * n + 1) * (-complexBeta) ^ (q * n - p - q)) /
        (((Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ)) ^ ((n : ℂ) - 1 / 2) *
          ((Int.lucas (p + q) : ℂ) ^ 2 +
            (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ) * (Int.lucas q : ℂ) +
            (-1 : ℂ) ^ q * (Int.lucas p : ℂ) ^ 2)) := by
  have h := lem6_alpha_gen (lucas_pos_of_pos hp) (lucas_pos_of_pos (by omega))
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (fib_pos_of_pos hq))
    hn p q (lucas_alpha_zpow_id p q) (lucas_quad_denom_complex_ne_zero p q)
  rwa [ofReal_sqrt5_mul_sq, ← mul_assoc ((-1 : ℂ) ^ (q + 1))] at h

/-- Complex radical `U_{2n-1}` evaluation for the bivariate Lucas ratio with `β`
(with repaired leading numerator term `L_{p+q}^{2n+1} \beta^{qn+p}`), for `1 ≤ n`, `0 < p`,
and `0 < q`. -/
theorem lem6_lucas_beta {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hp : 0 < p) (hq : 0 < q) :
    (-1 : ℂ) ^ (((q : ℂ) + 1) * ((n : ℂ) + 3 / 2) + 2 * ((q / 2 : ℤ) : ℂ) + (p : ℂ)) *
        complexBeta ^ ((p : ℂ) + (q : ℂ) / 2) *
        (U ℂ (2 * n - 1 : ℤ)).eval
          ((((-1 : ℂ) ^ (q + 1) * 5 * (Int.fib q : ℂ) ^ 2) /
              (4 * (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ)) *
              complexBeta ^ (2 * p + q)) ^ (1 / 2 : ℂ)) =
      ((Int.lucas (p + q) : ℂ) ^ (2 * n + 1) * complexBeta ^ (q * n + p) -
          (Int.lucas p : ℂ) ^ (2 * n) * (Int.lucas (p + q) : ℂ) *
            (-complexAlpha) ^ (q * n - p) +
          (Int.lucas (p + q) : ℂ) ^ (2 * n) * (Int.lucas p : ℂ) *
            complexBeta ^ (q * n + p + q) -
          (Int.lucas p : ℂ) ^ (2 * n + 1) * (-complexAlpha) ^ (q * n - p - q)) /
        (((Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ)) ^ ((n : ℂ) - 1 / 2) *
          ((Int.lucas (p + q) : ℂ) ^ 2 +
            (Int.lucas p : ℂ) * (Int.lucas (p + q) : ℂ) * (Int.lucas q : ℂ) +
            (-1 : ℂ) ^ q * (Int.lucas p : ℂ) ^ 2)) := by
  have hId0 := neg_beta_zpow_id p q (lucas_beta_zpow_id p q)
  have hId : ((-1 : ℝ) ^ (p + 1) * (√5 * (Int.fib q : ℝ))) * (-beta) ^ (p + q) =
      (Int.lucas (p + q) : ℝ) * (-beta) ^ q - 1 * (Int.lucas p : ℝ) := by
    convert hId0 using 2
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) p 1, zpow_one]; ring
  have h := lem6_beta_gen (lucas_pos_of_pos hp) (lucas_pos_of_pos (by omega))
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (fib_pos_of_pos hq))
    hn p q (p + 1) _ hId (lucas_quad_denom_complex_ne_zero p q) (phase_beta_lucas p q n)
  rwa [ofReal_sqrt5_mul_sq, ← mul_assoc ((-1 : ℂ) ^ (q + 1))] at h

end Papers.arxiv_2308_04567
