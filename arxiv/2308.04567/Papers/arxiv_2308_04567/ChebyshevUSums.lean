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
public import Papers.arxiv_2308_04567.ChebyshevUIdentities

/-!
# Further Binomial Fibonacci and Lucas Sums from $U_n(x)$

Formalization of the second half of Section 3 of Adegoke, Frontczak, and Goy (`arXiv:2308.04567`,
lines 777--962), inside `namespace Papers.arxiv_2308_04567`.

## Main declarations

* `chebU_eval_sqrt_alpha_pow_five_div_eight`, `chebU_eval_sqrt_beta_pow_five_div_eight`,
  `sum_neg_two_pow_waring_lucas_five_mul_add`, `sum_neg_two_pow_waring_fib_five_mul_add`:
  step-`5` radical `U_{2n-1}` evaluations and alternating `(-2)^{n-k}` binomial sums.
* `chebU_eval_sqrt_alpha_cube_div_two`, `sum_neg_one_pow_waring_lucas_three_mul_add`,
  `sum_neg_one_pow_waring_fib_three_mul_add`: step-`3` radical `U_{2n-1}` evaluations and
  alternating binomial sums.
* `chebU_eval_sqrt_alpha`, `sum_neg_four_pow_waring_lucas_add`,
  `sum_neg_four_pow_waring_fib_add`: step-`1` radical `U_{2n-1}` evaluations and `(-4)^{k-1}`
  binomial sums.
* `chebU_eval_lucas_two_mul_div_sqrt_five_fib`, `sum_neg_one_pow_waring_lucas_two_mul_ratio`,
  `chebU_eval_I_pow_fib_prod_div_two_mul`, `sum_neg_one_pow_waring_fib_prod_ratio`:
  rational/radical ratio evaluations of `U_{n-1}` and quadratic-denominator binomial sums.

## Source correspondence

* Section 3 (second half) of `main.tex` (lines 777--962):
  * Lemma 5 (`\label{eq.qcelehc}`, `chebU_eval_sqrt_*_pow_five_div_eight`), Theorem 16
    (`sum_neg_two_pow_waring_*_five_mul_add`).
  * Theorem 17 (`chebU_eval_sqrt_alpha_cube_div_two`, `sum_neg_one_pow_waring_*_three_mul_add`).
  * Theorem 18 (`chebU_eval_sqrt_alpha`, `sum_neg_four_pow_waring_*_add`).
  * Theorem 19 (`\label{eq.kc1e6ox}`,
    `chebU_eval_lucas_two_mul_div_sqrt_five_fib`, `sum_neg_one_pow_waring_lucas_two_mul_ratio`).
  * Theorem 20 (`\label{eq.ormac9f}`, `chebU_eval_I_pow_fib_prod_div_two_mul`,
    `sum_neg_one_pow_waring_fib_prod_ratio`).

## Formalization Notes

* Theorem 16, second equation (line 789): the source wrote `L_{n - t - 3}` instead of
  `L_{t - n + 3}`.
* Theorem 18 (lines 832--840): the source gave prefactors `-1/2`, `5/2`, `-1/2`, `1/2` instead of
  `1/8`, `-5/8`, `1/8`, `-1/8` (off by `-4` from `(-4)^{k-1}` vs `(-4)^k`).
* `\eqref{eq.ormac9f}` (line 887): the source omitted `(i^{p-q+1})^{n-1}` and wrote
  `+ (-1)^{p-q} F_q^{2n}` instead of `- (-1)^{n(p-q+1)} F_q^{2n}`.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev

/-! ### Private Binet-Chebyshev, complex root, and golden-ratio helpers -/

private lemma chebU_two_mul_sub_one_recurrence {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (U R (2 * (n + 2 : ℕ) - 1 : ℤ)).eval x =
      (4 * x ^ 2 - 2) * (U R (2 * (n + 1 : ℕ) - 1 : ℤ)).eval x -
        (U R (2 * n - 1 : ℤ)).eval x := by
  have hk1 : (2 * (n + 2 : ℕ) - 1 : ℤ) = (2 * n + 1 : ℤ) + 2 := by push_cast; ring
  have hk2 : (2 * (n + 1 : ℕ) - 1 : ℤ) = (2 * n : ℤ) + 1 := by push_cast; ring
  have hk3 : (2 * (n : ℤ) + 1 : ℤ) = (2 * n - 1 : ℤ) + 2 := by ring
  have hU3 := congrArg (Polynomial.eval x) (U_add_two R (2 * n + 1))
  have hU2 := congrArg (Polynomial.eval x) (U_add_two R (2 * n))
  have hU1 := congrArg (Polynomial.eval x) (U_add_two R (2 * n - 1))
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hU3 hU2 hU1
  rw [hk1, hk2]
  rw [show (2 * (n : ℤ) + 1 : ℤ) + 1 = (2 * n : ℤ) + 2 by ring] at hU3
  rw [show (2 * (n : ℤ) + 1 : ℤ) = (2 * n : ℤ) + 1 by ring] at hU3
  rw [show (2 * (n : ℤ) - 1 : ℤ) + 1 = (2 * n : ℤ) by ring] at hU1
  rw [← hk3] at hU1
  linear_combination hU3 + 2 * x * hU2 + hU1

private lemma mul_chebU_two_mul_sub_one_eq {R : Type*} [Field R] {x z : R} (hz : z ≠ 0)
    (hx : 4 * x ^ 2 = z + 2 + z⁻¹) (n : ℕ) :
    (z - z⁻¹) * (x * (U R (2 * n - 1 : ℤ)).eval x) = 2 * x ^ 2 * (z ^ n - z⁻¹ ^ n) := by
  have h4x : 4 * x ^ 2 - 2 = z + z⁻¹ := by linear_combination hx
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, mul_one, show (2 : ℤ) - 1 = 1 by rfl, U_one, eval_mul, eval_ofNat,
      eval_X, pow_one]
    ring
  | more k ih0 ih1 =>
    have hrec := chebU_two_mul_sub_one_recurrence k x
    have hstep : (z - z⁻¹) * (x * (U R (2 * (k + 2 : ℕ) - 1 : ℤ)).eval x) =
        (4 * x ^ 2 - 2) * ((z - z⁻¹) * (x * (U R (2 * (k + 1 : ℕ) - 1 : ℤ)).eval x)) -
          (z - z⁻¹) * (x * (U R (2 * (k : ℕ) - 1 : ℤ)).eval x) := by
      rw [hrec]; ring
    push_cast at hstep ih0 ih1 ⊢
    rw [hstep, ih1, ih0, h4x]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    rw [pow_add z k 2, pow_add z⁻¹ k 2, pow_succ z k, pow_succ z⁻¹ k]
    linear_combination 2 * x ^ 2 * (z ^ k - z⁻¹ ^ k) * hzz

private lemma neg_one_zpow_even_or_odd {R : Type*} [Field R] (n : ℤ) :
    (-1 : R) ^ n = if Even n then 1 else -1 := by
  split_ifs with hn
  · exact neg_one_zpow_even hn
  · exact neg_one_zpow_odd (Int.not_even_iff_odd.mp hn)

private lemma complex_ofReal_cpow_half_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = (√r : ℂ) := by
  have hr2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hr2, ← Complex.ofReal_cpow hr, Real.sqrt_eq_rpow]

private lemma complex_ofReal_cpow_half_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = Complex.I * (√(-r) : ℂ) := by
  rw [Complex.ofReal_cpow_of_nonpos hr]
  have h1 : (-r : ℂ) ^ (1 / 2 : ℂ) = (√(-r) : ℂ) := by
    have hnn : 0 ≤ -r := neg_nonneg.mpr hr
    simpa using complex_ofReal_cpow_half_of_nonneg hnn
  have h2 : Complex.exp (↑Real.pi * Complex.I * (1 / 2 : ℂ)) = Complex.I := by
    rw [show (↑Real.pi * Complex.I * (1 / 2 : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [h1, h2]; ring

private lemma field_eq_of_rat_eq {R : Type*} [Field R] [CharZero R] {a b : ℚ} (h : a = b) :
    (algebraMap ℚ R) a = (algebraMap ℚ R) b :=
  congrArg (algebraMap ℚ R) h

private lemma neg_one_pow_mul_zpow_sub {R : Type*} [Field R] (n k : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ ((n : ℤ) - (k : ℤ)) = (-1 : R) ^ k := by
  rw [← zpow_natCast (-1 : R) n, ← zpow_add₀ (by norm_num : (-1 : R) ≠ 0),
    show (n : ℤ) + ((n : ℤ) - (k : ℤ)) = 2 * n - k by ring,
    zpow_sub₀ (by norm_num), zpow_mul, show (-1 : R) ^ (2 : ℤ) = 1 by norm_num,
    one_zpow, one_div, zpow_natCast, ← inv_pow, show (-1 : R)⁻¹ = -1 by norm_num]

private lemma lucas_sq_sub_five_fib_sq_of_even {p : ℤ} (hp : Even p) :
    Int.lucas p ^ 2 - 5 * Int.fib p ^ 2 = 4 := by
  have h := Int.lucas_sq_sub_five_mul_fib_sq p
  rw [(Int.natAbs_even.mpr hp).neg_one_pow] at h; linarith

private lemma eval_U_complex_of_real (m : ℤ) (r : ℝ) :
    (U ℂ m).eval (r : ℂ) = (((U ℝ m).eval r : ℝ) : ℂ) := by
  rw [← map_U Complex.ofRealHom m, Polynomial.eval_map]
  simp [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]

/-! ### Shared complex golden-ratio & Binet-Waring helpers -/

private lemma complexAlpha_sq : complexAlpha ^ 2 = complexAlpha + 1 := by
  rw [complexAlpha_def]; exact_mod_cast alpha_sq

private lemma complexBeta_sq : complexBeta ^ 2 = complexBeta + 1 := by
  rw [complexBeta_def]; exact_mod_cast beta_sq

private lemma complexAlpha_inv : complexAlpha⁻¹ = -complexBeta := by
  rw [complexAlpha_def, complexBeta_def]; exact_mod_cast alpha_inv

private lemma complexBeta_inv : complexBeta⁻¹ = -complexAlpha := by
  rw [complexAlpha_def, complexBeta_def]; exact_mod_cast beta_inv

private lemma complexAlpha_cube : complexAlpha ^ 3 = 2 * complexAlpha + 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, complexAlpha_sq]; ring_nf; rw [complexAlpha_sq]; ring

private lemma complexBeta_cube : complexBeta ^ 3 = 2 * complexBeta + 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, complexBeta_sq]; ring_nf; rw [complexBeta_sq]; ring

private lemma alpha_pow_five : alpha ^ 5 = 5 * alpha + 3 := by
  have ha3 : alpha ^ 3 = 2 * alpha + 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, alpha_sq]; ring_nf; rw [alpha_sq]; ring
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, ha3, alpha_sq]; ring_nf; rw [alpha_sq]; ring

private lemma beta_pow_five : beta ^ 5 = 5 * beta + 3 := by
  have hb3 : beta ^ 3 = 2 * beta + 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, beta_sq]; ring_nf; rw [beta_sq]; ring
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, hb3, beta_sq]; ring_nf; rw [beta_sq]; ring

private lemma three_alpha_add_one : 3 * alpha + 1 = √5 * alpha ^ 2 := by
  have ha := alpha_pos
  have ha4 : alpha ^ 4 = 3 * alpha + 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, alpha_sq]; ring_nf; rw [alpha_sq]; ring
  have hsq : (3 * alpha + 1) ^ 2 = (√5 * alpha ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, ha4,
      show (3 * alpha + 1) ^ 2 = 9 * alpha ^ 2 + 6 * alpha + 1 by ring, alpha_sq]; ring
  have hpos2 : 0 < √5 * alpha ^ 2 := by positivity
  nlinarith

private lemma three_beta_add_one : 3 * beta + 1 = -(√5 * beta ^ 2) := by
  have hb4 : beta ^ 4 = 3 * beta + 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, beta_sq]; ring_nf; rw [beta_sq]; ring
  have hsq : (3 * beta + 1) ^ 2 = (-(√5 * beta ^ 2)) ^ 2 := by
    rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, hb4,
      show (3 * beta + 1) ^ 2 = 9 * beta ^ 2 + 6 * beta + 1 by ring, beta_sq]; ring
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hneg1 : 3 * beta + 1 < 0 := by rw [beta_def]; nlinarith
  have hneg2 : -(√5 * beta ^ 2) < 0 := by
    have : 0 < beta ^ 2 := sq_pos_of_ne_zero beta_ne_zero; nlinarith
  nlinarith

private lemma waring_chebU_binet_of_z {n : ℕ} {y z : ℂ} (hz : z ≠ 0)
    (hy : 4 * y = z + 2 + z⁻¹) :
    (z - z⁻¹) * ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * y ^ k =
      (-1 : ℂ) ^ n * (2 * y) * (z ^ n - z⁻¹ ^ n) := by
  have hex : ∃ x : ℂ, x ^ 2 = y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, by norm_num⟩
    · exact ⟨y ^ (1 / 2 : ℂ), by rw [sq, ← Complex.cpow_add _ _ hy0]; norm_num⟩
  obtain ⟨x, rfl⟩ := hex
  have h7 := sum_neg_four_pow_mul_sq_chebU n x
  have hbin := mul_chebU_two_mul_sub_one_eq hz hy n
  have hsum : ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
      ((n + k).choose (n - k) : ℂ) * (x ^ 2) ^ k =
      (-1 : ℂ) ^ n * x * (U ℂ (2 * n - 1 : ℤ)).eval x := by
    rw [← h7]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]
  rw [hsum]; linear_combination (-1 : ℂ) ^ n * hbin

private lemma sum_waring_neg_four_scale (n : ℕ) (w d : ℂ) (hd : d ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (w / d) ^ k =
      ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * ((-4 / d) * w) ^ k :=
  Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, mul_pow, div_pow]; field_simp [hd]

private lemma u_waring_binet_pair {n : ℕ} (u : ℂ) (m t : ℤ) {S_A S_B : ℂ}
    (hA : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (u * complexAlpha ^ m) ^ k = S_A)
    (hB : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (u * complexBeta ^ m) ^ k = S_B) :
    (∑ k ∈ Finset.Icc 1 n, u ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.lucas (m * (k : ℤ) + t) : ℂ) =
      complexAlpha ^ t * S_A + complexBeta ^ t * S_B) ∧
    (∑ k ∈ Finset.Icc 1 n, u ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.fib (m * (k : ℤ) + t) : ℂ) =
      (complexAlpha ^ t * S_A - complexBeta ^ t * S_B) / (√5 : ℂ)) := by
  have hsumA : ∑ k ∈ Finset.Icc 1 n, u ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
      ((n + k).choose (n - k) : ℂ) * complexAlpha ^ (m * (k : ℤ) + t) =
      complexAlpha ^ t * S_A := by
    rw [← hA, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← zpow_natCast (complexAlpha ^ m) k, ← zpow_mul,
      zpow_add₀ complexAlpha_ne_zero]; ring
  have hsumB : ∑ k ∈ Finset.Icc 1 n, u ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
      ((n + k).choose (n - k) : ℂ) * complexBeta ^ (m * (k : ℤ) + t) =
      complexBeta ^ t * S_B := by
    rw [← hB, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← zpow_natCast (complexBeta ^ m) k, ← zpow_mul,
      zpow_add₀ complexBeta_ne_zero]; ring
  refine ⟨?_, ?_⟩
  · rw [← hsumA, ← hsumB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [complex_lucas_eq]; ring
  · rw [← hsumA, ← hsumB, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [complex_fib_eq, div_eq_mul_inv]; ring

private lemma binet_even_odd_sums {n : ℕ} {m t r : ℤ} {M : ℕ} {u c q : ℂ}
    (hSA : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (u * complexAlpha ^ m) ^ k =
      (-1 : ℂ) ^ n * q * complexAlpha ^ r * (complexAlpha ^ M - (-1 : ℂ) ^ n * complexBeta ^ M))
    (hSB : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (u * complexBeta ^ m) ^ k =
      (-1 : ℂ) ^ n * q * complexBeta ^ r * (complexBeta ^ M - (-1 : ℂ) ^ n * complexAlpha ^ M)) :
    (c * ∑ k ∈ Finset.Icc 1 n, u ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.lucas (m * (k : ℤ) + t) : ℂ) =
      if Even n then (c * q * 5) * (Int.fib (t + r) : ℂ) * (Int.fib (M : ℕ) : ℂ)
      else -(c * q) * (Int.lucas (t + r) : ℂ) * (Int.lucas (M : ℕ) : ℂ)) ∧
    (c * ∑ k ∈ Finset.Icc 1 n, u ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.fib (m * (k : ℤ) + t) : ℂ) =
      if Even n then (c * q) * (Int.lucas (t + r) : ℂ) * (Int.fib (M : ℕ) : ℂ)
      else -(c * q) * (Int.fib (t + r) : ℂ) * (Int.lucas (M : ℕ) : ℂ)) := by
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hp := u_waring_binet_pair u m t hSA hSB
  have hLr := complex_lucas_eq (t + r); have hFr := complexAlpha_zpow_sub_complexBeta_zpow (t + r)
  have hLM := complex_lucas_eq (M : ℕ); have hFM := complexAlpha_zpow_sub_complexBeta_zpow (M : ℕ)
  push_cast [zpow_natCast] at hLM hFM
  have ha_tr : complexAlpha ^ t * complexAlpha ^ r = complexAlpha ^ (t + r) :=
    (zpow_add₀ complexAlpha_ne_zero t r).symm
  have hb_tr : complexBeta ^ t * complexBeta ^ r = complexBeta ^ (t + r) :=
    (zpow_add₀ complexBeta_ne_zero t r).symm
  refine ⟨?_, ?_⟩
  · rw [hp.1]; split_ifs with hn
    · simp only [hn.neg_one_pow, one_mul]
      rw [show c * (complexAlpha ^ t *
            (q * complexAlpha ^ r * (complexAlpha ^ M - complexBeta ^ M)) +
          complexBeta ^ t * (q * complexBeta ^ r * (complexBeta ^ M - complexAlpha ^ M))) =
        (c * q) * ((complexAlpha ^ t * complexAlpha ^ r - complexBeta ^ t * complexBeta ^ r) *
          (complexAlpha ^ M - complexBeta ^ M)) by ring, ha_tr, hb_tr, hFr, hFM]
      ring_nf; rw [hsq5]; ring
    · simp only [(Nat.not_even_iff_odd.mp hn).neg_one_pow]
      rw [show c * (complexAlpha ^ t * (-1 * q * complexAlpha ^ r *
            (complexAlpha ^ M - -1 * complexBeta ^ M)) +
          complexBeta ^ t * (-1 * q * complexBeta ^ r *
            (complexBeta ^ M - -1 * complexAlpha ^ M))) =
        -(c * q) * ((complexAlpha ^ t * complexAlpha ^ r + complexBeta ^ t * complexBeta ^ r) *
          (complexAlpha ^ M + complexBeta ^ M)) by ring, ha_tr, hb_tr, ← hLr, ← hLM]; ring
  · rw [hp.2]; split_ifs with hn
    · simp only [hn.neg_one_pow, one_mul]
      rw [show c * ((complexAlpha ^ t * (q * complexAlpha ^ r *
              (complexAlpha ^ M - complexBeta ^ M)) -
            complexBeta ^ t * (q * complexBeta ^ r *
              (complexBeta ^ M - complexAlpha ^ M))) / (√5 : ℂ)) =
        (c * q) * ((complexAlpha ^ t * complexAlpha ^ r + complexBeta ^ t * complexBeta ^ r) *
          (complexAlpha ^ M - complexBeta ^ M)) / (√5 : ℂ) by ring, ha_tr, hb_tr, ← hLr, hFM]
      field_simp [hs5]
    · simp only [(Nat.not_even_iff_odd.mp hn).neg_one_pow]
      rw [show c * ((complexAlpha ^ t * (-1 * q * complexAlpha ^ r *
              (complexAlpha ^ M - -1 * complexBeta ^ M)) -
            complexBeta ^ t * (-1 * q * complexBeta ^ r *
              (complexBeta ^ M - -1 * complexAlpha ^ M))) / (√5 : ℂ)) =
        -(c * q) * ((complexAlpha ^ t * complexAlpha ^ r - complexBeta ^ t * complexBeta ^ r) *
          (complexAlpha ^ M + complexBeta ^ M)) / (√5 : ℂ) by ring, ha_tr, hb_tr, hFr, ← hLM]
      field_simp [hs5]

/-! ### Step-5, step-3, and step-1 radical `U_{2n-1}` evaluations and sums -/

/-- Evaluation of `√(5 / (2α)) U_{2n-1}(√(α^5 / 8))` as `2^n α^n - (-1)^n β^n / 2^n` for all
`n : ℕ`. -/
theorem chebU_eval_sqrt_alpha_pow_five_div_eight (n : ℕ) :
    √(5 / (2 * alpha)) * (U ℝ (2 * n - 1 : ℤ)).eval √(alpha ^ 5 / 8) =
      2 ^ n * alpha ^ n - (-1 : ℝ) ^ n * (beta ^ n / 2 ^ n) := by
  have ha := alpha_pos; set x := √(alpha ^ 5 / 8)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hx_sq : x ^ 2 = alpha ^ 5 / 8 := Real.sq_sqrt (by positivity)
  have h4x : 4 * x ^ 2 = 2 * alpha + 2 + (2 * alpha)⁻¹ := by
    rw [hx_sq, mul_inv, alpha_inv, alpha_pow_five]; linarith [alpha_add_beta]
  have hbin := mul_chebU_two_mul_sub_one_eq (mul_ne_zero (by norm_num) alpha_ne_zero) h4x n
  have hzz : 2 * alpha - (2 * alpha)⁻¹ = √5 * alpha ^ 2 / 2 := by
    rw [mul_inv, alpha_inv, ← three_alpha_add_one]; linarith [alpha_add_beta]
  have hprod : √(5 / (2 * alpha)) * x = √5 * alpha ^ 2 / 4 := by
    rw [show x = √(alpha ^ 5 / 8) from rfl, ← Real.sqrt_mul (by positivity),
      show 5 / (2 * alpha) * (alpha ^ 5 / 8) = (√5 * alpha ^ 2 / 4) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp [alpha_ne_zero]; ring,
      Real.sqrt_sq (by positivity)]
  have hmul := congrArg (√(5 / (2 * alpha)) * ·) hbin
  rw [hzz] at hmul
  have hlhs : √(5 / (2 * alpha)) * (√5 * alpha ^ 2 / 2 * (x * (U ℝ (2 * n - 1 : ℤ)).eval x)) =
      (√5 * alpha ^ 2 / 2 * x) * (√(5 / (2 * alpha)) * (U ℝ (2 * n - 1 : ℤ)).eval x) := by ring
  have hrhs : √(5 / (2 * alpha)) * (2 * x ^ 2 * ((2 * alpha) ^ n - (2 * alpha)⁻¹ ^ n)) =
      (√5 * alpha ^ 2 / 2 * x) * ((2 * alpha) ^ n - (2 * alpha)⁻¹ ^ n) := by
    linear_combination (2 * x * ((2 * alpha) ^ n - (2 * alpha)⁻¹ ^ n)) * hprod
  rw [hlhs, hrhs] at hmul
  rw [mul_left_cancel₀ (by positivity : √5 * alpha ^ 2 / 2 * x ≠ 0) hmul,
    mul_pow, mul_inv, alpha_inv, neg_eq_neg_one_mul, mul_pow, mul_pow, inv_pow]; ring

/-- Complex evaluation of `(5 / (2β))^{1/2} U_{2n-1}((β^5 / 8)^{1/2})` as
`2^n β^n - (-1)^n α^n / 2^n` for all `n : ℕ`. -/
theorem chebU_eval_sqrt_beta_pow_five_div_eight (n : ℕ) :
    (5 / (2 * complexBeta)) ^ (1 / 2 : ℂ) *
        (U ℂ (2 * n - 1 : ℤ)).eval ((complexBeta ^ 5 / 8) ^ (1 / 2 : ℂ)) =
      2 ^ n * complexBeta ^ n - (-1 : ℂ) ^ n * (complexAlpha ^ n / 2 ^ n) := by
  have hb_neg : beta < 0 := beta_neg
  have hb5_neg : beta ^ 5 < 0 := by
    rw [show beta ^ 5 = beta * (beta ^ 2) ^ 2 by ring]
    exact mul_neg_of_neg_of_pos hb_neg (sq_pos_of_ne_zero (pow_ne_zero 2 beta_ne_zero))
  have hb58_neg : beta ^ 5 / 8 ≤ 0 := by linarith
  have h5b_neg : 5 / (2 * beta) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)
  have hx1 : (5 / (2 * complexBeta)) ^ (1 / 2 : ℂ) = Complex.I * (√(-(5 / (2 * beta))) : ℂ) := by
    simpa [complexBeta_def] using complex_ofReal_cpow_half_of_nonpos h5b_neg
  set x : ℂ := (complexBeta ^ 5 / 8) ^ (1 / 2 : ℂ)
  have hx2 : x = Complex.I * (√(-(beta ^ 5 / 8)) : ℂ) := by
    simpa [x, complexBeta_def] using complex_ofReal_cpow_half_of_nonpos hb58_neg
  have hx_ne : x ≠ 0 := by
    rw [hx2]; exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne')
  have hx_sq : x ^ 2 = complexBeta ^ 5 / 8 := by
    rw [hx2, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (neg_nonneg.mpr hb58_neg)]
    push_cast [complexBeta_def]; ring
  have h5 : complexBeta ^ 5 = 5 * complexBeta + 3 := by
    rw [complexBeta_def]; exact_mod_cast beta_pow_five
  have h3 : (3 * complexBeta + 1 : ℂ) = -((√5 : ℂ) * complexBeta ^ 2) := by
    rw [complexBeta_def]; exact_mod_cast three_beta_add_one
  have h4x : 4 * x ^ 2 = 2 * complexBeta + 2 + (2 * complexBeta)⁻¹ := by
    rw [hx_sq, mul_inv, complexBeta_inv, h5]; linear_combination complexAlpha_add_complexBeta / 2
  have hbin := mul_chebU_two_mul_sub_one_eq (mul_ne_zero (by norm_num) complexBeta_ne_zero) h4x n
  have hzz : 2 * complexBeta - (2 * complexBeta)⁻¹ = -(√5 : ℂ) * complexBeta ^ 2 / 2 := by
    rw [mul_inv, complexBeta_inv]; linear_combination (h3 + complexAlpha_add_complexBeta) / 2
  have hprod : (5 / (2 * complexBeta)) ^ (1 / 2 : ℂ) * x = -(√5 : ℂ) * complexBeta ^ 2 / 4 := by
    rw [hx1, hx2, show Complex.I * (√(-(5 / (2 * beta))) : ℂ) *
        (Complex.I * (√(-(beta ^ 5 / 8)) : ℂ)) =
      Complex.I ^ 2 * ((√(-(5 / (2 * beta))) * √(-(beta ^ 5 / 8)) : ℝ) : ℂ) by push_cast; ring,
      Complex.I_sq, ← Real.sqrt_mul (neg_nonneg.mpr h5b_neg),
      show (-(5 / (2 * beta))) * (-(beta ^ 5 / 8)) = (√5 * beta ^ 2 / 4) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; field_simp [beta_ne_zero]; ring,
      Real.sqrt_sq (by positivity)]
    push_cast [complexBeta_def]; ring
  have hmul := congrArg ((5 / (2 * complexBeta)) ^ (1 / 2 : ℂ) * ·) hbin
  rw [hzz] at hmul
  have hlhs : (5 / (2 * complexBeta)) ^ (1 / 2 : ℂ) *
      (-(√5 : ℂ) * complexBeta ^ 2 / 2 * (x * (U ℂ (2 * n - 1 : ℤ)).eval x)) =
      (-(√5 : ℂ) * complexBeta ^ 2 / 2 * x) *
        ((5 / (2 * complexBeta)) ^ (1 / 2 : ℂ) * (U ℂ (2 * n - 1 : ℤ)).eval x) := by ring
  have hrhs : (5 / (2 * complexBeta)) ^ (1 / 2 : ℂ) *
      (2 * x ^ 2 * ((2 * complexBeta) ^ n - (2 * complexBeta)⁻¹ ^ n)) =
      (-(√5 : ℂ) * complexBeta ^ 2 / 2 * x) *
        ((2 * complexBeta) ^ n - (2 * complexBeta)⁻¹ ^ n) := by
    linear_combination (2 * x * ((2 * complexBeta) ^ n - (2 * complexBeta)⁻¹ ^ n)) * hprod
  rw [hlhs, hrhs] at hmul
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have hc : -(√5 : ℂ) * complexBeta ^ 2 / 2 * x ≠ 0 := mul_ne_zero (div_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr hs5) (pow_ne_zero 2 complexBeta_ne_zero)) (by norm_num)) hx_ne
  rw [mul_left_cancel₀ hc hmul, mul_pow, mul_inv, complexBeta_inv,
    neg_eq_neg_one_mul, mul_pow, mul_pow, inv_pow]; ring

private lemma thm16_side (n : ℕ) (a b s : ℂ) (ha : a ≠ 0) (hs : s ≠ 0) (hab : a * b = -1)
    (hadd : a + b = 1) (ha5 : a ^ 5 = 5 * a + 3) (hsa : 3 * a + 1 = s * a ^ 2) :
    ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
        ((-1 / 2 : ℂ) * a ^ 5) ^ k =
      (-1 : ℂ) ^ n * (a ^ 3 / (2 * s)) * ((2 * a) ^ n - (-b / 2) ^ n) := by
  have hb : a⁻¹ = -b := by
    apply mul_left_cancel₀ ha; rw [mul_inv_cancel₀ ha]; linear_combination hab
  have hbin := waring_chebU_binet_of_z (n := n) (y := a ^ 5 / 8) (z := 2 * a)
    (mul_ne_zero (by norm_num) ha) (by rw [mul_inv, hb, ha5]; linear_combination hadd / 2)
  have hz : 2 * a - (2 * a)⁻¹ = s * a ^ 2 / 2 := by
    rw [mul_inv, hb]; linear_combination (hsa + hadd) / 2
  rw [sum_waring_neg_four_scale n (a ^ 5) 8 (by norm_num),
    show (-4 / 8 : ℂ) = -1 / 2 by norm_num, hz, mul_inv, hb] at hbin
  have hc : s * a ^ 2 / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs (pow_ne_zero 2 ha)) (by norm_num)
  refine mul_left_cancel₀ hc ?_
  rw [hbin, show (2⁻¹ * -b : ℂ) = -b / 2 by ring]; field_simp [hs, ha]; ring

private lemma thm16_branch_simp (n : ℕ) (t : ℤ) (a b : ℂ) (ha : a ≠ 0) (hab : a * b = -1) :
    (-2 : ℂ) ^ n * (a ^ t * ((-1 : ℂ) ^ n * (a ^ 3 / (2 * (√5 : ℂ))) *
        ((2 * a) ^ n - (-b / 2) ^ n))) =
      (4 ^ n * a ^ (t + n + 3) - a ^ (t - n + 3)) / (2 * (√5 : ℂ)) := by
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have h21 : (-2 : ℂ) ^ n * (-1 : ℂ) ^ n = (2 : ℂ) ^ n := by rw [← mul_pow]; norm_num
  have h24 : (2 : ℂ) ^ (n * 2) = (4 : ℂ) ^ n := by rw [mul_comm, pow_mul]; norm_num
  have hcb : (-b) ^ n = a ^ (-(n : ℤ)) := by
    have hb : a⁻¹ = -b := by
      apply mul_left_cancel₀ ha; rw [mul_inv_cancel₀ ha]; linear_combination hab
    rw [zpow_neg, zpow_natCast, ← inv_pow, hb]
  rw [mul_pow, div_pow, show (-2 : ℂ) ^ n * (a ^ t * ((-1 : ℂ) ^ n * (a ^ 3 / (2 * (√5 : ℂ))) *
      (2 ^ n * a ^ n - (-b) ^ n / 2 ^ n))) =
      ((-2 : ℂ) ^ n * (-1 : ℂ) ^ n) * a ^ t * (a ^ 3 / (2 * (√5 : ℂ))) *
        (2 ^ n * a ^ n - (-b) ^ n / 2 ^ n) by ring, h21, hcb,
    ← zpow_natCast a n, zpow_add₀ ha (t + n) 3, zpow_add₀ ha t n,
    zpow_add₀ ha (t - n) 3, zpow_sub₀ ha t n, zpow_neg, zpow_natCast]
  field_simp [hs5, ha]; ring_nf; rw [h24]

private lemma theorem16_complex_sums {n : ℕ} (t : ℤ) :
    (∑ k ∈ Finset.Icc 1 n, (-2 : ℂ) ^ (n - k) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.lucas (5 * (k : ℤ) + t) : ℂ) =
      (1 / 2 : ℂ) * (4 ^ n * (Int.fib (t + n + 3) : ℂ) - (Int.fib (t - n + 3) : ℂ))) ∧
    (∑ k ∈ Finset.Icc 1 n, (-2 : ℂ) ^ (n - k) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.fib (5 * (k : ℤ) + t) : ℂ) =
      (1 / 10 : ℂ) * (4 ^ n * (Int.lucas (t + n + 3) : ℂ) - (Int.lucas (t - n + 3) : ℂ))) := by
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have ha5 : complexAlpha ^ 5 = 5 * complexAlpha + 3 := by
    rw [complexAlpha_def]; exact_mod_cast alpha_pow_five
  have hb5 : complexBeta ^ 5 = 5 * complexBeta + 3 := by
    rw [complexBeta_def]; exact_mod_cast beta_pow_five
  have h3a : 3 * complexAlpha + 1 = (√5 : ℂ) * complexAlpha ^ 2 := by
    rw [complexAlpha_def]; exact_mod_cast three_alpha_add_one
  have h3b : 3 * complexBeta + 1 = (-(√5 : ℂ)) * complexBeta ^ 2 := by
    have h := congrArg Complex.ofRealHom three_beta_add_one
    rw [complexBeta_def, neg_mul]
    simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_pow] using h
  have hab : complexAlpha * complexBeta = -1 := by
    rw [complexAlpha_def, complexBeta_def]; exact_mod_cast alpha_mul_beta
  have hSA_eq := thm16_side n complexAlpha complexBeta (√5 : ℂ) complexAlpha_ne_zero hs5 hab
    complexAlpha_add_complexBeta ha5 h3a
  have hSB_eq := thm16_side n complexBeta complexAlpha (-(√5 : ℂ)) complexBeta_ne_zero
    (neg_ne_zero.mpr hs5) (by rw [mul_comm]; exact hab)
    (by rw [add_comm]; exact complexAlpha_add_complexBeta) hb5 h3b
  rw [show complexBeta ^ 3 / (2 * -(√5 : ℂ)) = -complexBeta ^ 3 / (2 * (√5 : ℂ)) by ring] at hSB_eq
  have hp := u_waring_binet_pair (-1 / 2 : ℂ) 5 t hSA_eq hSB_eq
  have hscale : ∀ (f : ℤ → ℂ),
      ∑ k ∈ Finset.Icc 1 n, (-2 : ℂ) ^ (n - k) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * f k =
        (-2 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n, (-1 / 2 : ℂ) ^ k *
          ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) * f k := fun f ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have h2 : (-2 : ℂ) ^ n * (-1 / 2 : ℂ) ^ k = (-2 : ℂ) ^ (n - k) := by
      conv_lhs => rw [show n = (n - k) + k by omega, pow_add]
      rw [mul_assoc, ← mul_pow]; norm_num
    linear_combination ((k : ℂ) / ((n : ℂ) + (k : ℂ)) * ((n + k).choose (n - k) : ℂ) * f k) *
      h2.symm
  have hA_simp := thm16_branch_simp n t complexAlpha complexBeta complexAlpha_ne_zero hab
  have hB_simp := congrArg (-·) (thm16_branch_simp n t complexBeta complexAlpha
    complexBeta_ne_zero (by rw [mul_comm]; exact hab))
  rw [show -((-2 : ℂ) ^ n * (complexBeta ^ t * ((-1 : ℂ) ^ n *
      (complexBeta ^ 3 / (2 * (√5 : ℂ))) * ((2 * complexBeta) ^ n - (-complexAlpha / 2) ^ n)))) =
      (-2 : ℂ) ^ n * (complexBeta ^ t * ((-1 : ℂ) ^ n * (-complexBeta ^ 3 / (2 * (√5 : ℂ))) *
        ((2 * complexBeta) ^ n - (-complexAlpha / 2) ^ n))) by ring] at hB_simp
  refine ⟨?_, ?_⟩
  · rw [hscale (fun k ↦ (Int.lucas (5 * (k : ℤ) + t) : ℂ)), hp.1, mul_add, hA_simp, hB_simp]
    have hF1 := complexAlpha_zpow_sub_complexBeta_zpow (t + n + 3)
    have hF2 := complexAlpha_zpow_sub_complexBeta_zpow (t - n + 3)
    field_simp [hs5]; linear_combination 4 ^ n * hF1 - hF2
  · rw [hscale (fun k ↦ (Int.fib (5 * (k : ℤ) + t) : ℂ)), hp.2, mul_div_assoc', mul_sub,
      hA_simp, hB_simp, complex_lucas_eq (t + n + 3), complex_lucas_eq (t - n + 3)]
    field_simp [hs5]; rw [hsq5]; ring

/-- Step-`5` alternating `(-2)^{n-k}` Lucas binomial sum over any characteristic-zero field `R`,
for all `n : ℕ` and `t : ℤ`. -/
theorem sum_neg_two_pow_waring_lucas_five_mul_add {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-2 : R) ^ (n - k) * ((k : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (Int.lucas (5 * (k : ℤ) + t) : R) =
      (1 / 2 : R) * (4 ^ n * (Int.fib (t + (n : ℤ) + 3) : R) -
        (Int.fib (t - (n : ℤ) + 3) : R)) := by
  have hQ : ∑ k ∈ Finset.Icc 1 n, (-2 : ℚ) ^ (n - k) * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
        ((n + k).choose (n - k) : ℚ) * (Int.lucas (5 * (k : ℤ) + t) : ℚ) =
      (1 / 2 : ℚ) * (4 ^ n * (Int.fib (t + (n : ℤ) + 3) : ℚ) -
        (Int.fib (t - (n : ℤ) + 3) : ℚ)) := by
    apply Rat.cast_injective (α := ℂ); push_cast; exact (theorem16_complex_sums t).1
  simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

/-- Step-`5` alternating `(-2)^{n-k}` Fibonacci binomial sum (with corrected index `L_{t-n+3}`
replacing `L_{n-t-3}`) over any characteristic-zero field `R`, for all `n : ℕ` and `t : ℤ`. -/
theorem sum_neg_two_pow_waring_fib_five_mul_add {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-2 : R) ^ (n - k) * ((k : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (Int.fib (5 * (k : ℤ) + t) : R) =
      (1 / 10 : R) * (4 ^ n * (Int.lucas (t + (n : ℤ) + 3) : R) -
        (Int.lucas (t - (n : ℤ) + 3) : R)) := by
  have hQ : ∑ k ∈ Finset.Icc 1 n, (-2 : ℚ) ^ (n - k) * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
        ((n + k).choose (n - k) : ℚ) * (Int.fib (5 * (k : ℤ) + t) : ℚ) =
      (1 / 10 : ℚ) * (4 ^ n * (Int.lucas (t + (n : ℤ) + 3) : ℚ) -
        (Int.lucas (t - (n : ℤ) + 3) : ℚ)) := by
    apply Rat.cast_injective (α := ℂ); push_cast; exact (theorem16_complex_sums t).2
  simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

private lemma rat_even_odd_to_field {R : Type*} [Field R] [CharZero R] (n : ℕ)
    (f : ℕ → ℚ) (e o : ℚ)
    (hC : (∑ k ∈ Finset.Icc 1 n, (f k : ℂ)) = if Even n then (e : ℂ) else (o : ℂ)) :
    (∑ k ∈ Finset.Icc 1 n, (f k : R)) = if Even n then (e : R) else (o : R) := by
  have hQ : ∑ k ∈ Finset.Icc 1 n, f k = if Even n then e else o := by
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_sum]; split_ifs at hC ⊢ <;> simpa using hC
  have hR := field_eq_of_rat_eq (R := R) hQ
  split_ifs at hR ⊢ <;> simpa [map_sum] using hR

/-- Evaluation of `U_{2n-1}(√(α^3) / 2)` as `√(5 α^3) F_n` for even `n` and `√(α^3) L_n` for odd
`n`. -/
theorem chebU_eval_sqrt_alpha_cube_div_two (n : ℕ) :
    (U ℝ (2 * n - 1 : ℤ)).eval (√(alpha ^ 3) / 2) =
      if Even n then √(5 * alpha ^ 3) * (Int.fib n : ℝ)
      else √(alpha ^ 3) * (Int.lucas n : ℝ) := by
  set x := √(alpha ^ 3) / 2; have ha := alpha_pos; have hx_pos : 0 < x := by positivity
  have hx_sq : x ^ 2 = alpha ^ 3 / 4 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have h4x : 4 * x ^ 2 = alpha + 2 + alpha⁻¹ := by
    rw [hx_sq, alpha_inv, show alpha ^ 3 = 2 * alpha + 1 by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, alpha_sq]; ring_nf; rw [alpha_sq]; ring]
    linarith [alpha_add_beta]
  have hbin := mul_chebU_two_mul_sub_one_eq alpha_ne_zero h4x n
  rw [alpha_inv, sub_neg_eq_add, alpha_add_beta, one_mul, neg_pow] at hbin
  have hres : (U ℝ (2 * n - 1 : ℤ)).eval x = 2 * x * (alpha ^ n - (-1 : ℝ) ^ n * beta ^ n) :=
    mul_left_cancel₀ hx_pos.ne' (by rw [hbin]; ring)
  rw [hres, show 2 * x = √(alpha ^ 3) by dsimp [x]; ring]
  split_ifs with hn
  · rw [hn.neg_one_pow, one_mul, ← zpow_natCast alpha n, ← zpow_natCast beta n,
      alpha_zpow_sub_beta_zpow, Real.sqrt_mul (by norm_num)]; ring
  · rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow, ← zpow_natCast alpha n, ← zpow_natCast beta n,
      real_lucas_eq]; ring

private lemma theorem17_complex_sums (n : ℕ) (t : ℤ) :
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.lucas (3 * (k : ℤ) + t) : ℂ) =
      if Even n then -(5 / 2 : ℂ) * (Int.fib (t + 3) : ℂ) * (Int.fib n : ℂ)
      else (1 / 2 : ℂ) * (Int.lucas (t + 3) : ℂ) * (Int.lucas n : ℂ)) ∧
    (∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.fib (3 * (k : ℤ) + t) : ℂ) =
      if Even n then -(1 / 2 : ℂ) * (Int.lucas (t + 3) : ℂ) * (Int.fib n : ℂ)
      else (1 / 2 : ℂ) * (Int.fib (t + 3) : ℂ) * (Int.lucas n : ℂ)) := by
  have hA := waring_chebU_binet_of_z (n := n) (y := complexAlpha ^ 3 / 4) (z := complexAlpha)
    complexAlpha_ne_zero (by
      rw [complexAlpha_cube, complexAlpha_inv]; linear_combination complexAlpha_add_complexBeta)
  have hB := waring_chebU_binet_of_z (n := n) (y := complexBeta ^ 3 / 4) (z := complexBeta)
    complexBeta_ne_zero (by
      rw [complexBeta_cube, complexBeta_inv]; linear_combination complexAlpha_add_complexBeta)
  rw [complexAlpha_inv, sub_neg_eq_add, complexAlpha_add_complexBeta, one_mul,
    sum_waring_neg_four_scale n _ 4 (by norm_num), show (-4 / 4 : ℂ) = -1 by norm_num] at hA
  rw [complexBeta_inv, sub_neg_eq_add, add_comm complexBeta, complexAlpha_add_complexBeta, one_mul,
    sum_waring_neg_four_scale n _ 4 (by norm_num), show (-4 / 4 : ℂ) = -1 by norm_num] at hB
  have hSA : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
      ((n + k).choose (n - k) : ℂ) * ((-1 : ℂ) * complexAlpha ^ (3 : ℤ)) ^ k =
      (-1 : ℂ) ^ n * (1 / 2 : ℂ) * complexAlpha ^ (3 : ℤ) *
        (complexAlpha ^ n - (-1 : ℂ) ^ n * complexBeta ^ n) := by
    rw [zpow_ofNat, hA, neg_pow]; ring
  have hSB : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
      ((n + k).choose (n - k) : ℂ) * ((-1 : ℂ) * complexBeta ^ (3 : ℤ)) ^ k =
      (-1 : ℂ) ^ n * (1 / 2 : ℂ) * complexBeta ^ (3 : ℤ) *
        (complexBeta ^ n - (-1 : ℂ) ^ n * complexAlpha ^ n) := by
    rw [zpow_ofNat, hB, neg_pow]; ring
  have hres := binet_even_odd_sums (n := n) (m := 3) (t := t) (r := 3) (M := n)
    (u := (-1 : ℂ)) (c := (-1 : ℂ)) (q := (1 / 2 : ℂ)) hSA hSB
  have hflip : ∀ (f : ℤ → ℂ),
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * f (3 * (k : ℤ) + t) =
        (-1 : ℂ) * ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * f (3 * (k : ℤ) + t) := fun f ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    simp only [Nat.add_sub_cancel, pow_succ]; ring
  rcases hres with ⟨hL, hF⟩
  refine ⟨?_, ?_⟩
  · rw [hflip (fun m ↦ (Int.lucas m : ℂ)), hL]; split_ifs <;> ring
  · rw [hflip (fun m ↦ (Int.fib m : ℂ)), hF]; split_ifs <;> ring

/-- Step-`3` alternating Lucas binomial sum over any characteristic-zero field `R`:
`-(5/2) F_{t+3} F_n` for even `n` and `(1/2) L_{t+3} L_n` for odd `n`. -/
theorem sum_neg_one_pow_waring_lucas_three_mul_add {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (Int.lucas (3 * (k : ℤ) + t) : R) =
      if Even n then -(5 / 2 : R) * (Int.fib (t + 3) : R) * (Int.fib n : R)
      else (1 / 2 : R) * (Int.lucas (t + 3) : R) * (Int.lucas n : R) := by
  have h := rat_even_odd_to_field (R := R) n (fun k ↦ (-1 : ℚ) ^ (k - 1) *
      ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
      (Int.lucas (3 * (k : ℤ) + t) : ℚ))
    (-(5 / 2 : ℚ) * (Int.fib (t + 3) : ℚ) * (Int.fib n : ℚ))
    ((1 / 2 : ℚ) * (Int.lucas (t + 3) : ℚ) * (Int.lucas n : ℚ))
    (by push_cast; exact (theorem17_complex_sums n t).1)
  push_cast at h; exact h

/-- Step-`3` alternating Fibonacci binomial sum over any characteristic-zero field `R`:
`-(1/2) L_{t+3} F_n` for even `n` and `(1/2) F_{t+3} L_n` for odd `n`. -/
theorem sum_neg_one_pow_waring_fib_three_mul_add {R : Type*} [Field R] [CharZero R]
    (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (Int.fib (3 * (k : ℤ) + t) : R) =
      if Even n then -(1 / 2 : R) * (Int.lucas (t + 3) : R) * (Int.fib n : R)
      else (1 / 2 : R) * (Int.fib (t + 3) : R) * (Int.lucas n : R) := by
  have h := rat_even_odd_to_field (R := R) n (fun k ↦ (-1 : ℚ) ^ (k - 1) *
      ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
      (Int.fib (3 * (k : ℤ) + t) : ℚ))
    (-(1 / 2 : ℚ) * (Int.lucas (t + 3) : ℚ) * (Int.fib n : ℚ))
    ((1 / 2 : ℚ) * (Int.fib (t + 3) : ℚ) * (Int.lucas n : ℚ))
    (by push_cast; exact (theorem17_complex_sums n t).2)
  push_cast at h; exact h

/-- Evaluation of `U_{2n-1}(√α)` as `(√(5α) / 2) F_{3n}` for even `n` and `(√α / 2) L_{3n}` for
odd `n`. -/
theorem chebU_eval_sqrt_alpha (n : ℕ) :
    (U ℝ (2 * n - 1 : ℤ)).eval √alpha =
      if Even n then (√(5 * alpha) / 2) * (Int.fib (3 * n : ℕ) : ℝ)
      else (√alpha / 2) * (Int.lucas (3 * n : ℕ) : ℝ) := by
  have ha := alpha_pos; have hx_pos : 0 < √alpha := Real.sqrt_pos.mpr ha
  have hx_sq : (√alpha) ^ 2 = alpha := Real.sq_sqrt ha.le
  have ha3 : alpha ^ 3 = 2 * alpha + 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, alpha_sq]; ring_nf; rw [alpha_sq]; ring
  have hb3 : beta ^ 3 = 2 * beta + 1 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, beta_sq]; ring_nf; rw [beta_sq]; ring
  have hinv : (alpha ^ 3)⁻¹ = -(beta ^ 3) := by
    rw [← inv_pow, alpha_inv, neg_eq_neg_one_mul beta, mul_pow]; norm_num
  have h4x : 4 * (√alpha) ^ 2 = alpha ^ 3 + 2 + (alpha ^ 3)⁻¹ := by
    rw [hx_sq, hinv, ha3, hb3]; linarith [alpha_add_beta]
  have hbin := mul_chebU_two_mul_sub_one_eq (pow_ne_zero 3 alpha_ne_zero) h4x n
  have hzz : alpha ^ 3 - (alpha ^ 3)⁻¹ = 4 := by
    rw [hinv, ha3, hb3]; linarith [alpha_add_beta]
  rw [hzz, hx_sq, hinv, show (-(beta ^ 3)) ^ n = (-1 : ℝ) ^ n * beta ^ (3 * n) by
    rw [neg_eq_neg_one_mul (beta ^ 3), mul_pow, ← pow_mul], ← pow_mul] at hbin
  have h4 : 4 * √alpha * (U ℝ (2 * n - 1 : ℤ)).eval √alpha =
      4 * √alpha * (√alpha / 2 * (alpha ^ (3 * n) - (-1 : ℝ) ^ n * beta ^ (3 * n))) := by
    rw [mul_assoc 4 (√alpha), hbin]; ring_nf; rw [hx_sq]; ring
  rw [mul_left_cancel₀ (mul_ne_zero (by norm_num) hx_pos.ne') h4]
  split_ifs with hn
  · rw [hn.neg_one_pow, one_mul, ← zpow_natCast alpha (3 * n), ← zpow_natCast beta (3 * n),
      alpha_zpow_sub_beta_zpow, Real.sqrt_mul (by norm_num)]; push_cast; ring
  · rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow, ← zpow_natCast alpha (3 * n),
      ← zpow_natCast beta (3 * n), real_lucas_eq]; push_cast; ring

private lemma theorem18_complex_sums (n : ℕ) (t : ℤ) :
    (∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ (k - 1) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.lucas ((k : ℤ) + t) : ℂ) =
      if Even n then -(5 / 8 : ℂ) * (Int.fib (t + 1) : ℂ) * (Int.fib (3 * n : ℕ) : ℂ)
      else (1 / 8 : ℂ) * (Int.lucas (t + 1) : ℂ) * (Int.lucas (3 * n : ℕ) : ℂ)) ∧
    (∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ (k - 1) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * (Int.fib ((k : ℤ) + t) : ℂ) =
      if Even n then -(1 / 8 : ℂ) * (Int.lucas (t + 1) : ℂ) * (Int.fib (3 * n : ℕ) : ℂ)
      else (1 / 8 : ℂ) * (Int.fib (t + 1) : ℂ) * (Int.lucas (3 * n : ℕ) : ℂ)) := by
  have ha3i : (complexAlpha ^ 3)⁻¹ = -(complexBeta ^ 3) := by
    rw [← inv_pow, complexAlpha_inv, neg_eq_neg_one_mul complexBeta, mul_pow]; norm_num
  have hb3i : (complexBeta ^ 3)⁻¹ = -(complexAlpha ^ 3) := by
    rw [← inv_pow, complexBeta_inv, neg_eq_neg_one_mul complexAlpha, mul_pow]; norm_num
  have hA := waring_chebU_binet_of_z (n := n) (y := complexAlpha) (z := complexAlpha ^ 3)
    (pow_ne_zero 3 complexAlpha_ne_zero) (by
      rw [ha3i, complexAlpha_cube, complexBeta_cube]
      linear_combination 2 * complexAlpha_add_complexBeta)
  have hB := waring_chebU_binet_of_z (n := n) (y := complexBeta) (z := complexBeta ^ 3)
    (pow_ne_zero 3 complexBeta_ne_zero) (by
      rw [hb3i, complexAlpha_cube, complexBeta_cube]
      linear_combination 2 * complexAlpha_add_complexBeta)
  have hzA : complexAlpha ^ 3 - (complexAlpha ^ 3)⁻¹ = 4 := by
    rw [ha3i, complexAlpha_cube, complexBeta_cube]
    linear_combination 2 * complexAlpha_add_complexBeta
  have hzB : complexBeta ^ 3 - (complexBeta ^ 3)⁻¹ = 4 := by
    rw [hb3i, complexAlpha_cube, complexBeta_cube]
    linear_combination 2 * complexAlpha_add_complexBeta
  rw [hzA, ha3i, show (-(complexBeta ^ 3)) ^ n = (-1 : ℂ) ^ n * complexBeta ^ (3 * n) by
    rw [neg_eq_neg_one_mul (complexBeta ^ 3), mul_pow, ← pow_mul], ← pow_mul] at hA
  rw [hzB, hb3i, show (-(complexAlpha ^ 3)) ^ n = (-1 : ℂ) ^ n * complexAlpha ^ (3 * n) by
    rw [neg_eq_neg_one_mul (complexAlpha ^ 3), mul_pow, ← pow_mul], ← pow_mul] at hB
  have hSA : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
      ((n + k).choose (n - k) : ℂ) * ((-4 : ℂ) * complexAlpha ^ (1 : ℤ)) ^ k =
      (-1 : ℂ) ^ n * (1 / 2 : ℂ) * complexAlpha ^ (1 : ℤ) *
        (complexAlpha ^ (3 * n) - (-1 : ℂ) ^ n * complexBeta ^ (3 * n)) := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * complexAlpha ^ k =
        ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * ((-4 : ℂ) * complexAlpha ^ (1 : ℤ)) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [zpow_one, mul_pow]; ring
    rw [← hsum, zpow_one]; linear_combination hA / 4
  have hSB : ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
      ((n + k).choose (n - k) : ℂ) * ((-4 : ℂ) * complexBeta ^ (1 : ℤ)) ^ k =
      (-1 : ℂ) ^ n * (1 / 2 : ℂ) * complexBeta ^ (1 : ℤ) *
        (complexBeta ^ (3 * n) - (-1 : ℂ) ^ n * complexAlpha ^ (3 * n)) := by
    have hsum : ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
        ((n + k).choose (n - k) : ℂ) * complexBeta ^ k =
        ∑ k ∈ Finset.Icc 1 n, ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * ((-4 : ℂ) * complexBeta ^ (1 : ℤ)) ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [zpow_one, mul_pow]; ring
    rw [← hsum, zpow_one]; linear_combination hB / 4
  have hres := binet_even_odd_sums (c := (-1 / 4 : ℂ)) (t := t) hSA hSB
  have hdiv : ∀ (f : ℤ → ℂ),
      ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ (k - 1) * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * f ((k : ℤ) + t) =
        (-1 / 4 : ℂ) * ∑ k ∈ Finset.Icc 1 n, (-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) *
          ((n + k).choose (n - k) : ℂ) * f (1 * (k : ℤ) + t) := fun f ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    simp only [Nat.add_sub_cancel, one_mul, pow_succ]; ring
  rcases hres with ⟨hL, hF⟩
  refine ⟨?_, ?_⟩
  · rw [hdiv (fun m ↦ (Int.lucas m : ℂ)), hL]; split_ifs <;> ring
  · rw [hdiv (fun m ↦ (Int.fib m : ℂ)), hF]; split_ifs <;> ring

/-- Step-`1` Lucas binomial sum with `(-4)^{k-1}` weight (corrected prefactors `-(5/8)` and `1/8`)
over any characteristic-zero field `R`. -/
theorem sum_neg_four_pow_waring_lucas_add {R : Type*} [Field R] [CharZero R] (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-4 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (Int.lucas ((k : ℤ) + t) : R) =
      if Even n then -(5 / 8 : R) * (Int.fib (t + 1) : R) * (Int.fib (3 * n : ℕ) : R)
      else (1 / 8 : R) * (Int.lucas (t + 1) : R) * (Int.lucas (3 * n : ℕ) : R) := by
  have h := rat_even_odd_to_field (R := R) n (fun k ↦ (-4 : ℚ) ^ (k - 1) *
      ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
      (Int.lucas ((k : ℤ) + t) : ℚ))
    (-(5 / 8 : ℚ) * (Int.fib (t + 1) : ℚ) * (Int.fib (3 * n : ℕ) : ℚ))
    ((1 / 8 : ℚ) * (Int.lucas (t + 1) : ℚ) * (Int.lucas (3 * n : ℕ) : ℚ))
    (by push_cast; exact (theorem18_complex_sums n t).1)
  push_cast at h; exact h

/-- Step-`1` Fibonacci binomial sum with `(-4)^{k-1}` weight (corrected prefactors `-(1/8)` and
`1/8`) over any characteristic-zero field `R`. -/
theorem sum_neg_four_pow_waring_fib_add {R : Type*} [Field R] [CharZero R] (n : ℕ) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (-4 : R) ^ (k - 1) * ((k : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (Int.fib ((k : ℤ) + t) : R) =
      if Even n then -(1 / 8 : R) * (Int.lucas (t + 1) : R) * (Int.fib (3 * n : ℕ) : R)
      else (1 / 8 : R) * (Int.fib (t + 1) : R) * (Int.lucas (3 * n : ℕ) : R) := by
  have h := rat_even_odd_to_field (R := R) n (fun k ↦ (-4 : ℚ) ^ (k - 1) *
      ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
      (Int.fib ((k : ℤ) + t) : ℚ))
    (-(1 / 8 : ℚ) * (Int.lucas (t + 1) : ℚ) * (Int.fib (3 * n : ℕ) : ℚ))
    ((1 / 8 : ℚ) * (Int.fib (t + 1) : ℚ) * (Int.lucas (3 * n : ℕ) : ℚ))
    (by push_cast; exact (theorem18_complex_sums n t).2)
  push_cast at h; exact h

/-! ### Ratio `U_{n-1}` evaluations and quadratic-denominator binomial sums -/

/-- Evaluation of `U_{n-1}(L_{2p} / (√5 F_{2p}))` as
`(-1)^p (L_p^{2n} - 5^n F_p^{2n}) / (4 (√5 F_{2p})^{n-1})` for `1 ≤ n` and `p ≠ 0`. -/
theorem chebU_eval_lucas_two_mul_div_sqrt_five_fib {n : ℕ} (hn : 1 ≤ n) {p : ℤ} (hp : p ≠ 0) :
    (U ℝ (n - 1 : ℤ)).eval ((Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) =
      (-1 : ℝ) ^ p * ((Int.lucas p : ℝ) ^ (2 * n) - (5 : ℝ) ^ n * (Int.fib p : ℝ) ^ (2 * n)) /
        (4 * (√5 * (Int.fib (2 * p) : ℝ)) ^ (n - 1)) := by
  have h2p : 2 * p ≠ 0 := by omega
  have hF2p : (Int.fib (2 * p) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp h2p)
  set d : ℝ := √5 * (Int.fib (2 * p) : ℝ)
  have hd : d ≠ 0 := mul_ne_zero (by positivity) hF2p
  have hnorm : (Int.lucas (2 * p) : ℝ) ^ 2 - 5 * (Int.fib (2 * p) : ℝ) ^ 2 = 4 := by
    exact_mod_cast lucas_sq_sub_five_fib_sq_of_even ⟨p, by ring⟩
  have hs : (2 / d) ^ 2 = ((Int.lucas (2 * p) : ℝ) / d) ^ 2 - 1 := by
    rw [div_pow, div_pow, show d ^ 2 = 5 * (Int.fib (2 * p) : ℝ) ^ 2 by
      rw [show d = √5 * (Int.fib (2 * p) : ℝ) from rfl, mul_pow, Real.sq_sqrt (by norm_num)]]
    field_simp [hF2p]; linarith
  have hbin := two_mul_chebU_eval_of_sq hs (n - 1)
  rw [Nat.sub_add_cancel hn, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hbin
  have hadd := congrArg (Int.cast (R := ℝ)) (int_lucas_two_mul_add_two p)
  have hsub := congrArg (Int.cast (R := ℝ)) (int_lucas_two_mul_sub_two p)
  push_cast at hadd hsub
  have hdiff : ((Int.lucas (2 * p) : ℝ) / d + 2 / d) ^ n -
      ((Int.lucas (2 * p) : ℝ) / d - 2 / d) ^ n =
      (-1 : ℝ) ^ p * ((Int.lucas p : ℝ) ^ (2 * n) - (5 : ℝ) ^ n * (Int.fib p : ℝ) ^ (2 * n)) /
        d ^ n := by
    rw [← add_div, ← sub_div, div_pow, div_pow, ← sub_div]; congr 1
    rcases Int.even_or_odd p with hpe | hpo
    · simp only [hpe, ↓reduceIte] at hadd hsub
      rw [neg_one_zpow_even hpe, one_mul, hadd, hsub, ← pow_mul, mul_pow, ← pow_mul]
    · have hnot : ¬ Even p := Int.not_even_iff_odd.mpr hpo
      simp only [hnot, ↓reduceIte] at hadd hsub
      rw [neg_one_zpow_odd hpo, hadd, hsub, mul_pow, ← pow_mul, ← pow_mul]; ring
  rw [hdiff, show d ^ n = d * d ^ (n - 1) by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']] at hbin
  have h2d : (2 : ℝ) * (2 / d) ≠ 0 := mul_ne_zero (by norm_num) (div_ne_zero (by norm_num) hd)
  apply mul_left_cancel₀ h2d; rw [hbin]; field_simp [hd]; norm_num

/-- Alternating binomial sum of `(2 L_{2p} / (√5 F_{2p}))^{2k}` for `n : ℕ` and `p ≠ 0`. -/
theorem sum_neg_one_pow_waring_lucas_two_mul_ratio (n : ℕ) {p : ℤ} (hp : p ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) *
        ((n + k).choose (n - k) : ℝ) *
        (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) =
      (-1 : ℝ) ^ p * ((Int.lucas (2 * p) : ℝ) *
        ((Int.lucas p : ℝ) ^ (4 * n) - (5 : ℝ) ^ (2 * n) * (Int.fib p : ℝ) ^ (4 * n))) /
          (4 * (√5 * (Int.fib (2 * p) : ℝ)) ^ (2 * n)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have h7 := sum_neg_four_pow_mul_sq_chebU n
      ((Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ)))
    have hU := chebU_eval_lucas_two_mul_div_sqrt_five_fib (by omega : 1 ≤ 2 * n) hp
    rw [show ((2 * n : ℕ) : ℤ) - 1 = 2 * (n : ℤ) - 1 by omega] at hU
    rw [hU, show 2 * (2 * n) = 4 * n by ring] at h7
    have hmul := congrArg ((-1 : ℝ) ^ n * ·) h7; rw [Finset.mul_sum] at hmul
    have hlhs : ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ n *
        ((-4 : ℝ) ^ k * ((k : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n + k).choose (n - k) : ℝ) *
          ((Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k)) =
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) *
          ((k : ℝ) / ((n : ℝ) + (k : ℝ))) * ((n + k).choose (n - k) : ℝ) *
          (2 * (Int.lucas (2 * p) : ℝ) / (√5 * (Int.fib (2 * p) : ℝ))) ^ (2 * k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hnk' : (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
        apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
        rw [neg_one_pow_mul_zpow_sub, ← mul_assoc, ← pow_add, ← two_mul,
          Even.neg_one_pow ⟨n, two_mul n⟩, one_mul]
      have h4k : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
      have hneg4 : (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * 4 ^ k := by
        rw [show (-4 : ℝ) = (-1) * 4 by norm_num, mul_pow]
      rw [hnk', hneg4]; simp only [div_pow, mul_pow, h4k]; ring
    rw [hlhs] at hmul; rw [hmul]
    have h1n : (-1 : ℝ) ^ (n * 2) = 1 := Even.neg_one_pow ⟨n, Nat.mul_two n⟩
    have hF2p : √5 * (Int.fib (2 * p) : ℝ) ≠ 0 :=
      mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp (by omega)))
    have hdenpow : (√5 * (Int.fib (2 * p) : ℝ)) ^ (2 * n) =
        (√5 * (Int.fib (2 * p) : ℝ)) * (√5 * (Int.fib (2 * p) : ℝ)) ^ (2 * n - 1) := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
    field_simp [hF2p]; rw [hdenpow]; ring_nf; rw [h1n]; ring

private lemma I_pow_succ_sq (d : ℤ) : (Complex.I ^ (d + 1)) ^ 2 = -(-1 : ℂ) ^ d := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  simp [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]

private lemma fib_den_cast_ne_zero {p q : ℤ}
    (hden : Int.fib p ^ 2 + (if Even (p - q) then 1 else -1) * Int.fib q ^ 2 ≠ 0) :
    (Int.fib p : ℂ) ^ 2 + (-1 : ℂ) ^ (p - q) * (Int.fib q : ℂ) ^ 2 ≠ 0 := by
  rw [neg_one_zpow_even_or_odd]
  have h' : ((Int.fib p ^ 2 + (if Even (p - q) then 1 else -1) * Int.fib q ^ 2 : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr hden
  push_cast at h'; split_ifs at h' ⊢ <;> simpa using h'

private lemma fib_add_mul_fib_sub (p q : ℤ) :
    (Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) =
      (Int.fib p : ℂ) ^ 2 - (-1 : ℂ) ^ (p - q) * (Int.fib q : ℂ) ^ 2 := by
  have hs5 : (√5 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (√5 : ℝ) ≠ 0)
  have hsq5 : (√5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hmul_ab : complexAlpha * complexBeta = -1 := by
    rw [complexAlpha_def, complexBeta_def]; exact_mod_cast alpha_mul_beta
  have hab : complexAlpha ^ p * complexBeta ^ p = (-1 : ℂ) ^ p := by rw [← mul_zpow, hmul_ab]
  have hcd : complexAlpha ^ q * complexBeta ^ q = (-1 : ℂ) ^ q := by rw [← mul_zpow, hmul_ab]
  have h1q : (-1 : ℂ) ^ q * (-1 : ℂ) ^ q = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, neg_one_zpow_even ⟨q, two_mul q⟩]
  have haq : complexAlpha ^ (-q) = (-1 : ℂ) ^ q * complexBeta ^ q := by
    apply mul_left_cancel₀ (zpow_ne_zero q complexAlpha_ne_zero)
    rw [← zpow_add₀ complexAlpha_ne_zero, add_neg_cancel, zpow_zero, mul_left_comm, hcd, h1q]
  have hbq : complexBeta ^ (-q) = (-1 : ℂ) ^ q * complexAlpha ^ q := by
    apply mul_left_cancel₀ (zpow_ne_zero q complexBeta_ne_zero)
    rw [← zpow_add₀ complexBeta_ne_zero, add_neg_cancel, zpow_zero, mul_left_comm,
      mul_comm (complexBeta ^ q), hcd, h1q]
  have hep : (-1 : ℂ) ^ q * (-1 : ℂ) ^ (p + -q) = (-1 : ℂ) ^ p := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring
  rw [complex_fib_eq, complex_fib_eq, complex_fib_eq, complex_fib_eq]
  field_simp [hs5, hsq5]
  rw [zpow_add₀ complexAlpha_ne_zero, zpow_add₀ complexBeta_ne_zero,
    sub_eq_add_neg p q, zpow_add₀ complexAlpha_ne_zero, zpow_add₀ complexBeta_ne_zero, haq, hbq]
  set A := complexAlpha ^ p; set B := complexBeta ^ p
  set C := complexAlpha ^ q; set D := complexBeta ^ q
  set s := (-1 : ℂ) ^ q; set r := (-1 : ℂ) ^ (p + -q)
  have hs2 : s ^ 2 = 1 := by dsimp [s]; rw [sq]; exact h1q
  have hab' : A * B = s * r := by dsimp [s, r]; rw [hab, ← hep]
  have hcd' : C * D = s := hcd
  calc
    (A * C - B * D) * (A * (s * D) - B * (s * C))
      = s * ((C * D) * (A ^ 2 + B ^ 2) - (A * B) * (C ^ 2 + D ^ 2)) := by ring
    _ = s * (s * (A ^ 2 + B ^ 2) - (s * r) * (C ^ 2 + D ^ 2)) := by rw [hcd', hab']
    _ = s ^ 2 * ((A - B) ^ 2 - r * (C - D) ^ 2 + 2 * (A * B - r * (C * D))) := by ring
    _ = 1 * ((A - B) ^ 2 - r * (C - D) ^ 2 + 2 * (s * r - r * s)) := by rw [hs2, hab', hcd']
    _ = (A - B) ^ 2 - r * (C - D) ^ 2 := by ring

/-- Complex evaluation of `U_{n-1}(i^{p-q+1} F_{p+q} F_{p-q} / (2 F_q F_p))` (including the
missing `(i^{p-q+1})^{n-1}` factor and corrected `- (-1)^{n(p-q+1)} F_q^{2n}` numerator) for
`1 ≤ n`, `p ≠ 0`, `q ≠ 0`, and `F_p^2 + (-1)^{p-q} F_q^2 ≠ 0`. -/
theorem chebU_eval_I_pow_fib_prod_div_two_mul {n : ℕ} (hn : 1 ≤ n) {p q : ℤ} (hp : p ≠ 0)
    (hq : q ≠ 0)
    (hden : Int.fib p ^ 2 + (if Even (p - q) then 1 else -1) * Int.fib q ^ 2 ≠ 0) :
    (U ℂ (n - 1 : ℤ)).eval (Complex.I ^ (p - q + 1) * (Int.fib (p + q) : ℂ) *
        (Int.fib (p - q) : ℂ) / (2 * (Int.fib q : ℂ) * (Int.fib p : ℂ))) =
      (Complex.I ^ (p - q + 1)) ^ (n - 1) *
        ((Int.fib p : ℂ) ^ (2 * n) -
          (-1 : ℂ) ^ ((n : ℤ) * (p - q + 1)) * (Int.fib q : ℂ) ^ (2 * n)) /
        ((Int.fib q : ℂ) ^ (n - 1) * (Int.fib p : ℂ) ^ (n - 1) *
          ((Int.fib p : ℂ) ^ 2 + (-1 : ℂ) ^ (p - q) * (Int.fib q : ℂ) ^ 2)) := by
  have hfp : (Int.fib p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
  have hfq : (Int.fib q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hq)
  have hdenC := fib_den_cast_ne_zero hden
  set e1 : ℂ := Complex.I ^ (p - q + 1)
  have he1 : e1 ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
  have he1_sq : e1 ^ 2 = -(-1 : ℂ) ^ (p - q) := I_pow_succ_sq (p - q)
  set x : ℂ := e1 * (Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) /
    (2 * (Int.fib q : ℂ) * (Int.fib p : ℂ))
  set s : ℂ := e1 * ((Int.fib p : ℂ) ^ 2 + (-1 : ℂ) ^ (p - q) * (Int.fib q : ℂ) ^ 2) /
    (2 * (Int.fib p : ℂ) * (Int.fib q : ℂ))
  have hs_ne : s ≠ 0 := div_ne_zero (mul_ne_zero he1 hdenC)
    (mul_ne_zero (mul_ne_zero (by norm_num) hfp) hfq)
  have h1q : ((-1 : ℂ) ^ (p - q)) ^ 2 = 1 := by
    rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul]
    exact neg_one_zpow_even ⟨p - q, two_mul (p - q)⟩
  have hs : s ^ 2 = x ^ 2 - 1 := by
    have hf := fib_add_mul_fib_sub p q
    simp only [x, s, div_pow, mul_pow, he1_sq]; field_simp [hfp, hfq]
    rw [show (-1 : ℂ) ^ (p - q) * (Int.fib (p + q) : ℂ) ^ 2 * (Int.fib (p - q) : ℂ) ^ 2 =
      (-1 : ℂ) ^ (p - q) * ((Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ)) ^ 2 by ring, hf]
    ring_nf; rw [h1q]; ring
  have hbin := two_mul_chebU_eval_of_sq hs (n - 1)
  rw [Nat.sub_add_cancel hn, show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega] at hbin
  have hxp : x + s = e1 * ((Int.fib p : ℂ) / (Int.fib q : ℂ)) := by
    simp only [x, s]; field_simp [hfp, hfq]; rw [fib_add_mul_fib_sub]; ring
  have hxm : x - s = -e1 * (-1 : ℂ) ^ (p - q) * ((Int.fib q : ℂ) / (Int.fib p : ℂ)) := by
    simp only [x, s]; field_simp [hfp, hfq]; rw [fib_add_mul_fib_sub]; ring_nf
  rw [hxp, hxm, mul_pow, mul_pow, show (-e1 * (-1 : ℂ) ^ (p - q)) ^ n =
      e1 ^ n * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ (p - q)) ^ n) by
    rw [mul_pow, neg_eq_neg_one_mul e1, mul_pow]; ring] at hbin
  have hneg_pow : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (p - q)) ^ n =
      (-1 : ℂ) ^ ((n : ℤ) * (p - q + 1)) := by
    rw [← zpow_natCast (-1 : ℂ) n, ← zpow_natCast ((-1 : ℂ) ^ (p - q)) n, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring
  rw [hneg_pow] at hbin
  have he1n : e1 ^ n = e1 * e1 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hfpn : (Int.fib p : ℂ) ^ n = (Int.fib p : ℂ) * (Int.fib p : ℂ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hfqn : (Int.fib q : ℂ) ^ n = (Int.fib q : ℂ) * (Int.fib q : ℂ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have h2n : ∀ a : ℂ, a ^ (2 * n) = (a ^ n) ^ 2 := fun a ↦ by rw [mul_comm, pow_mul]
  have h2s : (2 : ℂ) * s ≠ 0 := mul_ne_zero (by norm_num) hs_ne
  apply mul_left_cancel₀ h2s
  rw [hbin]; simp only [s, div_pow]; field_simp [hfp, hfq, hdenC]
  rw [h2n (Int.fib p : ℂ), h2n (Int.fib q : ℂ), he1n, hfpn, hfqn]; ring

/-- Alternating binomial sum of `(F_{p+q} F_{p-q} / (F_p F_q))^{2k}` over any characteristic-zero
field `R`, for `n : ℕ`, `p ≠ 0`, `q ≠ 0`, and `F_p^2 + (-1)^{p-q} F_q^2 ≠ 0`. -/
theorem sum_neg_one_pow_waring_fib_prod_ratio {R : Type*} [Field R] [CharZero R] (n : ℕ)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hden : Int.fib p ^ 2 + (if Even (p - q) then 1 else -1) * Int.fib q ^ 2 ≠ 0) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : R) ^ ((p - q) * ((n : ℤ) - (k : ℤ))) *
        ((k : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        ((Int.fib (p + q) : R) * (Int.fib (p - q) : R) /
          ((Int.fib p : R) * (Int.fib q : R))) ^ (2 * k) =
      ((Int.fib p : R) ^ (4 * n) - (Int.fib q : R) ^ (4 * n)) *
          (Int.fib (p + q) : R) * (Int.fib (p - q) : R) /
        (2 * ((Int.fib p : R) ^ 2 + (-1 : R) ^ (p - q) * (Int.fib q : R) ^ 2) *
          (Int.fib q : R) ^ (2 * n) * (Int.fib p : R) ^ (2 * n)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hQ : ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ ((p - q) * ((n : ℤ) - (k : ℤ))) *
          ((k : ℚ) / ((n : ℚ) + (k : ℚ))) * ((n + k).choose (n - k) : ℚ) *
          ((Int.fib (p + q) : ℚ) * (Int.fib (p - q) : ℚ) /
            ((Int.fib p : ℚ) * (Int.fib q : ℚ))) ^ (2 * k) =
        ((Int.fib p : ℚ) ^ (4 * n) - (Int.fib q : ℚ) ^ (4 * n)) *
            (Int.fib (p + q) : ℚ) * (Int.fib (p - q) : ℚ) /
          (2 * ((Int.fib p : ℚ) ^ 2 + (-1 : ℚ) ^ (p - q) * (Int.fib q : ℚ) ^ 2) *
            (Int.fib q : ℚ) ^ (2 * n) * (Int.fib p : ℚ) ^ (2 * n)) := by
      apply Rat.cast_injective (α := ℂ); push_cast
      have hfp : (Int.fib p : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hp)
      have hfq : (Int.fib q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hq)
      have hdenC := fib_den_cast_ne_zero hden
      set e1 : ℂ := Complex.I ^ (p - q + 1)
      have he1_sq : e1 ^ 2 = -(-1 : ℂ) ^ (p - q) := I_pow_succ_sq (p - q)
      have h7 := sum_neg_four_pow_mul_sq_chebU n (e1 * (Int.fib (p + q) : ℂ) *
        (Int.fib (p - q) : ℂ) / (2 * (Int.fib q : ℂ) * (Int.fib p : ℂ)))
      have hU := chebU_eval_I_pow_fib_prod_div_two_mul (by omega : 1 ≤ 2 * n) hp hq hden
      rw [show ((2 * n : ℕ) : ℤ) - 1 = 2 * (n : ℤ) - 1 by omega] at hU
      have h2np : (-1 : ℂ) ^ (((2 * n : ℕ) : ℤ) * (p - q + 1)) = 1 := by
        rw [show ((2 * n : ℕ) : ℤ) * (p - q + 1) = 2 * ((n : ℤ) * (p - q + 1)) by push_cast; ring,
          zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      rw [hU, show 2 * (2 * n) = 4 * n by ring, h2np, one_mul] at h7
      have hmul := congrArg ((-1 : ℂ) ^ ((p - q) * (n : ℤ)) * ·) h7; rw [Finset.mul_sum] at hmul
      have hlhs : ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ ((p - q) * (n : ℤ)) *
          ((-4 : ℂ) ^ k * ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
            (e1 * (Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) /
              (2 * (Int.fib q : ℂ) * (Int.fib p : ℂ))) ^ (2 * k)) =
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ ((p - q) * ((n : ℤ) - (k : ℤ))) *
            ((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ) *
            ((Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) /
              ((Int.fib p : ℂ) * (Int.fib q : ℂ))) ^ (2 * k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs1 : (-1 : ℂ) ^ ((p - q) * (n : ℤ)) * ((-1 : ℂ) ^ (p - q)) ^ k =
            (-1 : ℂ) ^ ((p - q) * ((n : ℤ) - (k : ℤ))) := by
          rw [← zpow_natCast ((-1 : ℂ) ^ (p - q)) k, ← zpow_mul,
            ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
            show (p - q) * (n : ℤ) + (p - q) * (k : ℤ) =
              (p - q) * ((n : ℤ) - (k : ℤ)) + 2 * ((p - q) * (k : ℤ)) by ring,
            zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
            neg_one_zpow_even ⟨(p - q) * k, two_mul _⟩, mul_one]
        have h1k : (-1 : ℂ) ^ (k * 2) = 1 := Even.neg_one_pow ⟨k, Nat.mul_two k⟩
        have hneg4 : (-4 : ℂ) ^ k = (-1 : ℂ) ^ k * 4 ^ k := by
          rw [show (-4 : ℂ) = (-1) * 4 by norm_num, mul_pow]
        have h24k : (2 : ℂ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
        have hp2 : (-4 : ℂ) ^ k * (e1 * (Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) /
            (2 * (Int.fib q : ℂ) * (Int.fib p : ℂ))) ^ (2 * k) =
            ((-1 : ℂ) ^ (p - q)) ^ k * ((Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) /
              ((Int.fib p : ℂ) * (Int.fib q : ℂ))) ^ (2 * k) := by
          rw [hneg4, div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, pow_mul e1 2 k, he1_sq,
            neg_eq_neg_one_mul ((-1 : ℂ) ^ (p - q)), mul_pow, h24k]
          field_simp [hfp, hfq]; ring_nf; rw [h1k]; ring
        linear_combination (((k : ℂ) / ((n : ℂ) + (k : ℂ))) * ((n + k).choose (n - k) : ℂ)) *
          (((-1 : ℂ) ^ ((p - q) * (n : ℤ)) * hp2) +
            ((Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) /
              ((Int.fib p : ℂ) * (Int.fib q : ℂ))) ^ (2 * k) * hs1)
      rw [hlhs] at hmul; rw [hmul]
      have hpe : (-1 : ℂ) ^ ((p - q) * (n : ℤ)) *
          ((-1 : ℂ) ^ n * (e1 * e1 ^ (2 * n - 1))) = 1 := by
        rw [show e1 * e1 ^ (2 * n - 1) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ ((p - q) * (n : ℤ)) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega), pow_mul, he1_sq, neg_pow,
            ← zpow_natCast ((-1 : ℂ) ^ (p - q)) n, ← zpow_mul]]
        have h1n : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow ⟨n, two_mul n⟩]
        have h1pn : (-1 : ℂ) ^ ((p - q) * (n : ℤ)) * (-1 : ℂ) ^ ((p - q) * (n : ℤ)) = 1 := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul]
          exact neg_one_zpow_even ⟨(p - q) * (n : ℤ), two_mul _⟩
        rw [show (-1 : ℂ) ^ ((p - q) * (n : ℤ)) * ((-1 : ℂ) ^ n *
            ((-1 : ℂ) ^ n * (-1 : ℂ) ^ ((p - q) * (n : ℤ)))) =
          ((-1 : ℂ) ^ ((p - q) * (n : ℤ)) * (-1 : ℂ) ^ ((p - q) * (n : ℤ))) *
            ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) by ring, h1pn, h1n, mul_one]
      have hq2n : (Int.fib q : ℂ) ^ (2 * n) = (Int.fib q : ℂ) * (Int.fib q : ℂ) ^ (2 * n - 1) := by
        conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
      have hp2n : (Int.fib p : ℂ) ^ (2 * n) = (Int.fib p : ℂ) * (Int.fib p : ℂ) ^ (2 * n - 1) := by
        conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
      field_simp [hfp, hfq, hdenC]
      have hfac : (-1 : ℂ) ^ ((p - q) * (n : ℤ)) * (-1 : ℂ) ^ n * e1 *
          (Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) * e1 ^ (2 * n - 1) *
          ((Int.fib p : ℂ) ^ (4 * n) - (Int.fib q : ℂ) ^ (4 * n)) *
          (Int.fib q : ℂ) ^ (2 * n) * (Int.fib p : ℂ) ^ (2 * n) =
          ((-1 : ℂ) ^ ((p - q) * (n : ℤ)) * ((-1 : ℂ) ^ n * (e1 * e1 ^ (2 * n - 1)))) *
          ((Int.fib (p + q) : ℂ) * (Int.fib (p - q) : ℂ) *
            ((Int.fib p : ℂ) ^ (4 * n) - (Int.fib q : ℂ) ^ (4 * n)) *
            (Int.fib q : ℂ) ^ (2 * n) * (Int.fib p : ℂ) ^ (2 * n)) := by ring
      rw [hfac, hpe, one_mul, hq2n, hp2n]; ring
    simpa [map_sum] using field_eq_of_rat_eq (R := R) hQ

end Papers.arxiv_2308_04567
