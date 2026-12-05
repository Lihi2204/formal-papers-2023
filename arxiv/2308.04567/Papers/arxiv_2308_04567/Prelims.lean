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

public import PaperLib.Data.Int.Lucas
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Preliminaries for Binomial Fibonacci Sums from Chebyshev Polynomials

Foundational identities for the formalization of Adegoke, Frontczak, and Goy (arXiv:2308.04567),
placed inside `namespace Papers.arxiv_2308_04567`. Includes:

* Real and complex Binet formulas (`real_fib_eq`, `real_lucas_eq`, `complex_fib_eq`,
  `complex_lucas_eq`), negative-index symmetries, and addition/duplication/norm laws for
  bilateral Fibonacci and Lucas sequences (`Int.fib`, `Int.lucas`) alongside the golden ratio
  `α = (1 + √5) / 2` and `β = (1 - √5) / 2`.
* Polynomial, trigonometric, hyperbolic, and square-root Binet evaluations of Chebyshev
  polynomials `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U`
  (`two_mul_chebT_eval_eq_zpow_add_inv`, `sub_inv_mul_chebU_eval_eq_zpow_sub_inv`,
  `chebT_eq_sum_choose`, `chebU_eq_sum_choose`).
* Algebraic proof of the shifted-Chebyshev expansion and the Girard--Waring bridge linking
  `n / (n + k) * (n + k).choose (n - k)` with `Nat.waringCoeff`.
* Positivity and non-vanishing of the quadratic Fibonacci and Lucas denominators appearing in
  mixed binomial sums.

## Main declarations

* `Papers.arxiv_2308_04567.alpha`, `Papers.arxiv_2308_04567.beta`: real golden ratio and its
  conjugate.
* `Papers.arxiv_2308_04567.complexAlpha`, `Papers.arxiv_2308_04567.complexBeta`: complex
  embeddings of `alpha` and `beta`.
* `Papers.arxiv_2308_04567.real_fib_eq`, `Papers.arxiv_2308_04567.real_lucas_eq`,
  `Papers.arxiv_2308_04567.complex_fib_eq`, `Papers.arxiv_2308_04567.complex_lucas_eq`:
  bilateral Binet formulas in `ℝ` and `ℂ`.
* `Papers.arxiv_2308_04567.two_mul_chebT_eval_eq_zpow_add_inv`,
  `Papers.arxiv_2308_04567.sub_inv_mul_chebU_eval_eq_zpow_sub_inv`:
  complex Binet formulas for Chebyshev polynomials of the first and second kinds.
* `Papers.arxiv_2308_04567.sum_neg_two_pow_mul_one_sub_chebT`,
  `Papers.arxiv_2308_04567.sum_neg_two_pow_waring_chebT`,
  `Papers.arxiv_2308_04567.sum_neg_two_pow_waring_chebT_comp`,
  `Papers.arxiv_2308_04567.sum_neg_two_pow_waring_chebU`,
  `Papers.arxiv_2308_04567.sum_four_pow_chebT`,
  `Papers.arxiv_2308_04567.sum_four_pow_chebU`:
  master Chebyshev identities over any characteristic-zero field.
* `Papers.arxiv_2308_04567.chebU_mul_sub_one_eq_comp`,
  `Papers.arxiv_2308_04567.ratio_mul_choose_eq_triple_choose`:
  Chebyshev composition and binomial rewriting identities.
* `Papers.arxiv_2308_04567.fib_quad_denom_eq_zero_iff`,
  `Papers.arxiv_2308_04567.lucas_quad_denom_ne_zero`: denominator characterizations.

## Source correspondence

* Section 1 (*Preliminaries*) of `main.tex` (arXiv:2308.04567).

## Formalization Notes

None in Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2308_04567

open Polynomial Polynomial.Chebyshev

/-! ### Golden ratio and bilateral Binet formulas in `ℝ` and `ℂ` -/

/-- Real golden ratio `α = (1 + √5) / 2`. -/
noncomputable def alpha : ℝ := Real.goldenRatio

/-- Real conjugate of the golden ratio `β = (1 - √5) / 2`. -/
noncomputable def beta : ℝ := Real.goldenConj

/-- Complex embedding of the golden ratio `α`. -/
noncomputable def complexAlpha : ℂ := (alpha : ℂ)

/-- Complex embedding of the conjugate golden ratio `β`. -/
noncomputable def complexBeta : ℂ := (beta : ℂ)

lemma alpha_def : alpha = (1 + √5) / 2 := rfl

lemma beta_def : beta = (1 - √5) / 2 := rfl

lemma complexAlpha_def : complexAlpha = (alpha : ℂ) := rfl

lemma complexBeta_def : complexBeta = (beta : ℂ) := rfl

@[simp, grind =]
lemma alpha_mul_beta : alpha * beta = -1 := Real.goldenRatio_mul_goldenConj

@[simp, grind =]
lemma beta_mul_alpha : beta * alpha = -1 := Real.goldenConj_mul_goldenRatio

@[simp, grind =]
lemma alpha_add_beta : alpha + beta = 1 := Real.goldenRatio_add_goldenConj

@[simp, grind =]
lemma alpha_sub_beta : alpha - beta = √5 := Real.goldenRatio_sub_goldenConj

@[simp]
lemma alpha_ne_zero : alpha ≠ 0 := Real.goldenRatio_ne_zero

@[simp]
lemma beta_ne_zero : beta ≠ 0 := Real.goldenConj_ne_zero

lemma alpha_pos : 0 < alpha := Real.goldenRatio_pos

lemma beta_neg : beta < 0 := Real.goldenConj_neg

@[simp]
lemma alpha_sq : alpha ^ 2 = alpha + 1 := Real.goldenRatio_sq

@[simp]
lemma beta_sq : beta ^ 2 = beta + 1 := Real.goldenConj_sq

lemma alpha_inv : alpha⁻¹ = -beta := Real.inv_goldenRatio

lemma beta_inv : beta⁻¹ = -alpha := Real.inv_goldenConj

lemma alpha_zpow_neg (k : ℤ) : alpha ^ (-k) = (-1 : ℝ) ^ k * beta ^ k := by
  rw [zpow_neg, ← inv_zpow, alpha_inv, neg_eq_neg_one_mul, mul_zpow]

lemma beta_zpow_neg (k : ℤ) : beta ^ (-k) = (-1 : ℝ) ^ k * alpha ^ k := by
  rw [zpow_neg, ← inv_zpow, beta_inv, neg_eq_neg_one_mul, mul_zpow]

@[simp, grind =]
lemma complexAlpha_mul_complexBeta : complexAlpha * complexBeta = -1 := by
  simp only [complexAlpha_def, complexBeta_def, ← Complex.ofReal_mul, alpha_mul_beta,
    Complex.ofReal_neg, Complex.ofReal_one]

@[simp, grind =]
lemma complexAlpha_add_complexBeta : complexAlpha + complexBeta = 1 := by
  simp only [complexAlpha_def, complexBeta_def, ← Complex.ofReal_add, alpha_add_beta,
    Complex.ofReal_one]

@[simp, grind =]
lemma complexAlpha_sub_complexBeta : complexAlpha - complexBeta = (√5 : ℂ) := by
  simp only [complexAlpha_def, complexBeta_def, ← Complex.ofReal_sub, alpha_sub_beta]

@[simp]
lemma complexAlpha_ne_zero : complexAlpha ≠ 0 := by
  simp [complexAlpha_def]

@[simp]
lemma complexBeta_ne_zero : complexBeta ≠ 0 := by
  simp [complexBeta_def]

lemma complexAlpha_zpow_neg (k : ℤ) : complexAlpha ^ (-k) = (-1 : ℂ) ^ k * complexBeta ^ k := by
  have hr : ((alpha ^ (-k) : ℝ) : ℂ) = (((-1 : ℝ) ^ k * beta ^ k : ℝ) : ℂ) :=
    congrArg ((↑) : ℝ → ℂ) (alpha_zpow_neg k)
  simpa [complexAlpha_def, complexBeta_def] using hr

lemma complexBeta_zpow_neg (k : ℤ) : complexBeta ^ (-k) = (-1 : ℂ) ^ k * complexAlpha ^ k := by
  have hr : ((beta ^ (-k) : ℝ) : ℂ) = (((-1 : ℝ) ^ k * alpha ^ k : ℝ) : ℂ) :=
    congrArg ((↑) : ℝ → ℂ) (beta_zpow_neg k)
  simpa [complexAlpha_def, complexBeta_def] using hr

/-- Real bilateral Binet formula for Fibonacci numbers (`Int.fib`). -/
theorem real_fib_eq (n : ℤ) : (Int.fib n : ℝ) = (alpha ^ n - beta ^ n) / √5 :=
  Real.coe_intFib_eq n

/-- Real bilateral Binet formula for Lucas numbers (`Int.lucas`). -/
theorem real_lucas_eq (n : ℤ) : (Int.lucas n : ℝ) = alpha ^ n + beta ^ n := by
  rw [Int.lucas_eq_fib_sub_one_add_fib_add_one, Int.cast_add, real_fib_eq, real_fib_eq]
  have ha : alpha ≠ 0 := alpha_ne_zero
  have hb : beta ≠ 0 := beta_ne_zero
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  rw [zpow_sub_one₀ ha, zpow_add_one₀ ha, zpow_sub_one₀ hb, zpow_add_one₀ hb,
    alpha_inv, beta_inv]
  field_simp [hs5]
  rw [← alpha_sub_beta]
  ring

/-- Complex bilateral Binet formula for Fibonacci numbers (`Int.fib`). -/
theorem complex_fib_eq (n : ℤ) :
    (Int.fib n : ℂ) = (complexAlpha ^ n - complexBeta ^ n) / (√5 : ℂ) := by
  have h := congrArg ((↑) : ℝ → ℂ) (real_fib_eq n)
  simpa [complexAlpha_def, complexBeta_def] using h

/-- Complex bilateral Binet formula for Lucas numbers (`Int.lucas`). -/
theorem complex_lucas_eq (n : ℤ) :
    (Int.lucas n : ℂ) = complexAlpha ^ n + complexBeta ^ n := by
  have h := congrArg ((↑) : ℝ → ℂ) (real_lucas_eq n)
  simpa [complexAlpha_def, complexBeta_def] using h

/-- Combined real Binet identity: `α ^ n - β ^ n = √5 * F_n`. -/
lemma alpha_zpow_sub_beta_zpow (n : ℤ) :
    alpha ^ n - beta ^ n = √5 * (Int.fib n : ℝ) := by
  have hs5 : (√5 : ℝ) ≠ 0 := by positivity
  have h := real_fib_eq n
  rw [eq_div_iff hs5] at h
  linarith

lemma complexAlpha_zpow_sub_complexBeta_zpow (n : ℤ) :
    complexAlpha ^ n - complexBeta ^ n = (√5 : ℂ) * (Int.fib n : ℂ) := by
  have h := congrArg ((↑) : ℝ → ℂ) (alpha_zpow_sub_beta_zpow n)
  simpa [complexAlpha_def, complexBeta_def] using h

lemma alpha_zpow_eq_half_lucas_add_fib (n : ℤ) :
    2 * alpha ^ n = (Int.lucas n : ℝ) + √5 * (Int.fib n : ℝ) := by
  linarith [real_lucas_eq n, alpha_zpow_sub_beta_zpow n]

lemma beta_zpow_eq_half_lucas_sub_fib (n : ℤ) :
    2 * beta ^ n = (Int.lucas n : ℝ) - √5 * (Int.fib n : ℝ) := by
  linarith [real_lucas_eq n, alpha_zpow_sub_beta_zpow n]

/-! ### Bilateral Fibonacci/Lucas algebraic identities used across Sections 2–4 -/

lemma neg_one_pow_int_add (a b : ℤ) : (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ b :=
  zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) a b

private lemma neg_one_pow_natAbs_eq_ite (p : ℤ) :
    (-1 : ℤ) ^ p.natAbs = if Even p then 1 else -1 := by
  obtain ⟨k, rfl | rfl⟩ := p.eq_nat_or_neg
  · rcases k.even_or_odd with hk | hk
    · simp [hk, hk.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]
  · rcases k.even_or_odd with hk | hk
    · simp [hk, hk.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr hk, hk.neg_one_pow]

lemma int_lucas_two_mul_sub_two (p : ℤ) :
    Int.lucas (2 * p) - 2 = if Even p then 5 * Int.fib p ^ 2 else Int.lucas p ^ 2 := by
  have h1 := Int.lucas_two_mul p
  have h2 := Int.lucas_sq_sub_five_mul_fib_sq p
  rw [neg_one_pow_natAbs_eq_ite] at h1 h2
  split_ifs with hp
  · simp only [hp, ↓reduceIte] at h1 h2
    omega
  · simp only [hp, ↓reduceIte] at h1 h2
    omega

lemma int_lucas_two_mul_add_two (p : ℤ) :
    Int.lucas (2 * p) + 2 = if Even p then Int.lucas p ^ 2 else 5 * Int.fib p ^ 2 := by
  have h1 := int_lucas_two_mul_sub_two p
  have h2 := Int.lucas_sq_sub_five_mul_fib_sq p
  rw [neg_one_pow_natAbs_eq_ite] at h2
  split_ifs with hp
  · simp only [hp, ↓reduceIte] at h1 h2
    omega
  · simp only [hp, ↓reduceIte] at h1 h2
    omega

lemma fib_add_lucas_mul_comm (r s : ℤ) :
    Int.lucas r * Int.fib s + Int.lucas s * Int.fib r = 2 * Int.fib (r + s) := by
  linarith [Int.two_mul_fib_add r s]

lemma lucas_mul_lucas_add_five_fib_mul_fib (r s : ℤ) :
    Int.lucas r * Int.lucas s + 5 * Int.fib r * Int.fib s = 2 * Int.lucas (r + s) := by
  linarith [Int.two_mul_lucas_add r s]

lemma neg_one_zpow_even {R : Type*} [Field R] {n : ℤ} (hn : Even n) :
    (-1 : R) ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul, zpow_mul, show (-1 : R) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

lemma neg_one_zpow_odd {R : Type*} [Field R] {n : ℤ} (hn : Odd n) :
    (-1 : R) ^ n = -1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : R) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
    zpow_one, one_mul]

private lemma neg_one_zpow_natCast {R : Type*} [DivisionRing R] (n : ℕ) :
    (-1 : R) ^ (n : ℤ) = (-1 : R) ^ n := by
  simp

/-! ### Chebyshev polynomial Binet, product, derivative, and series representations -/

/-- `T_n(x)` Binet identity over `ℂ`: if `w + w⁻¹ = 2 * x` and `w ≠ 0`, then
`2 * (T ℂ n).eval x = w ^ n + w⁻¹ ^ n` for all `n : ℤ`. -/
theorem two_mul_chebT_eval_eq_zpow_add_inv {x w : ℂ} (hw : w ≠ 0) (hx : w + w⁻¹ = 2 * x)
    (n : ℤ) : 2 * (T ℂ n).eval x = w ^ n + w⁻¹ ^ n := by
  have hpos : ∀ m : ℕ, 2 * (T ℂ (m : ℤ)).eval x = w ^ (m : ℤ) + w⁻¹ ^ (m : ℤ) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
      simp only [Nat.cast_zero, T_zero, eval_one, mul_one, zpow_zero]
      ring
    | one => simp [hx]
    | more k ih0 ih1 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk2, T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← hk1]
      have hrec : 2 * x * (w ^ (k + 1 : ℤ) + w⁻¹ ^ (k + 1 : ℤ)) -
          (w ^ (k : ℤ) + w⁻¹ ^ (k : ℤ)) = w ^ ((k : ℤ) + 2) + w⁻¹ ^ ((k : ℤ) + 2) := by
        have h2x : 2 * x = w + w⁻¹ := hx.symm
        have hw2 : w ^ ((k : ℤ) + 2) = w ^ (k : ℤ) * (w * w) := by
          rw [zpow_add₀ hw k 2, zpow_two]
        have hwi2 : w⁻¹ ^ ((k : ℤ) + 2) = w⁻¹ ^ (k : ℤ) * (w⁻¹ * w⁻¹) := by
          rw [zpow_add₀ (inv_ne_zero hw) k 2, zpow_two]
        have hw1 : w ^ ((k : ℤ) + 1) = w ^ (k : ℤ) * w := zpow_add_one₀ hw k
        have hwi1 : w⁻¹ ^ ((k : ℤ) + 1) = w⁻¹ ^ (k : ℤ) * w⁻¹ :=
          zpow_add_one₀ (inv_ne_zero hw) k
        have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
        rw [h2x, hw1, hwi1, hw2, hwi2]
        linear_combination (w ^ (k : ℤ) + w⁻¹ ^ (k : ℤ)) * hww
      have hstep : 2 * (2 * x * (T ℂ ((k + 1 : ℕ) : ℤ)).eval x - (T ℂ (k : ℤ)).eval x) =
          2 * x * (2 * (T ℂ ((k + 1 : ℕ) : ℤ)).eval x) - 2 * (T ℂ (k : ℤ)).eval x := by
        ring
      rw [hstep, ih1, ih0, hk1]
      exact hrec
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hpos m
  · rw [T_neg, zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, inv_inv, add_comm]
    exact hpos m

/-- `U_{n - 1}(x)` Binet identity over `ℂ`: if `w + w⁻¹ = 2 * x` and `w ≠ 0`, then
`(w - w⁻¹) * (U ℂ (n - 1)).eval x = w ^ n - w⁻¹ ^ n` for all `n : ℤ`. -/
theorem sub_inv_mul_chebU_eval_eq_zpow_sub_inv {x w : ℂ} (hw : w ≠ 0) (hx : w + w⁻¹ = 2 * x)
    (n : ℤ) : (w - w⁻¹) * (U ℂ (n - 1)).eval x = w ^ n - w⁻¹ ^ n := by
  have hpos : ∀ m : ℕ, (w - w⁻¹) * (U ℂ ((m : ℤ) - 1)).eval x = w ^ (m : ℤ) - w⁻¹ ^ (m : ℤ) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more k ih0 ih1 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℤ) - 1) + 1 := by push_cast; ring
      have hk1' : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hk2' : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [hk2, U_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← hk1]
      have hrec : 2 * x * (w ^ (k + 1 : ℤ) - w⁻¹ ^ (k + 1 : ℤ)) -
          (w ^ (k : ℤ) - w⁻¹ ^ (k : ℤ)) = w ^ ((k : ℤ) + 2) - w⁻¹ ^ ((k : ℤ) + 2) := by
        have h2x : 2 * x = w + w⁻¹ := hx.symm
        have hw2 : w ^ ((k : ℤ) + 2) = w ^ (k : ℤ) * (w * w) := by
          rw [zpow_add₀ hw k 2, zpow_two]
        have hwi2 : w⁻¹ ^ ((k : ℤ) + 2) = w⁻¹ ^ (k : ℤ) * (w⁻¹ * w⁻¹) := by
          rw [zpow_add₀ (inv_ne_zero hw) k 2, zpow_two]
        have hw1 : w ^ ((k : ℤ) + 1) = w ^ (k : ℤ) * w := zpow_add_one₀ hw k
        have hwi1 : w⁻¹ ^ ((k : ℤ) + 1) = w⁻¹ ^ (k : ℤ) * w⁻¹ :=
          zpow_add_one₀ (inv_ne_zero hw) k
        have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
        rw [h2x, hw1, hwi1, hw2, hwi2]
        linear_combination (w ^ (k : ℤ) - w⁻¹ ^ (k : ℤ)) * hww
      have hstep : (w - w⁻¹) * (2 * x * (U ℂ (↑(k + 1) - 1)).eval x - (U ℂ (↑k - 1)).eval x) =
          2 * x * ((w - w⁻¹) * (U ℂ (↑(k + 1) - 1)).eval x) -
            (w - w⁻¹) * (U ℂ (↑k - 1)).eval x := by
        ring
      rw [hstep, ih1, ih0, hk1', hk2']
      exact hrec
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hpos m
  · have hnegU : (U ℂ (-(m : ℤ) - 1)).eval x = -(U ℂ ((m : ℤ) - 1)).eval x := by
      have h := congrArg (Polynomial.eval x) (U_neg_sub_one ℂ (m : ℤ))
      simpa using h
    rw [hnegU, zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, inv_inv]
    linear_combination -(hpos m)

/-- Binet formula `2 * T_n(x) = (x + s)^n + (x - s)^n` for any `s` with `s ^ 2 = x ^ 2 - 1`
in any commutative ring `R` (avoiding square-root branch choices!). -/
theorem two_mul_chebT_eval_of_sq {R : Type*} [CommRing R] {x s : R} (hs : s ^ 2 = x ^ 2 - 1)
    (n : ℕ) : 2 * (T R n).eval x = (x + s) ^ n + (x - s) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp; ring
  | more k ih0 ih1 =>
    have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hk2, T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← hk1]
    have hmul : (x + s) * (x - s) = 1 := by linear_combination -hs
    have halg : 2 * x * ((x + s) ^ (k + 1) + (x - s) ^ (k + 1)) -
        ((x + s) ^ k + (x - s) ^ k) = (x + s) ^ (k + 2) + (x - s) ^ (k + 2) := by
      rw [pow_succ _ k, pow_succ _ k, pow_add _ k 2, pow_add _ k 2]
      linear_combination ((x + s) ^ k + (x - s) ^ k) * hmul
    linear_combination 2 * x * ih1 - ih0 + halg

/-- Binet formula `2 * s * U_n(x) = (x + s)^(n+1) - (x - s)^(n+1)` whenever `s^2 = x^2 - 1`. -/
theorem two_mul_chebU_eval_of_sq {R : Type*} [CommRing R] {x s : R} (hs : s ^ 2 = x ^ 2 - 1)
    (n : ℕ) : 2 * s * (U R n).eval x = (x + s) ^ (n + 1) - (x - s) ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp; ring
  | more k ih0 ih1 =>
    have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hk2, U_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← hk1]
    have hmul : (x + s) * (x - s) = 1 := by linear_combination -hs
    have halg : 2 * x * ((x + s) ^ (k + 2) - (x - s) ^ (k + 2)) -
        ((x + s) ^ (k + 1) - (x - s) ^ (k + 1)) = (x + s) ^ (k + 3) - (x - s) ^ (k + 3) := by
      rw [pow_succ _ (k + 1), pow_succ _ (k + 1), pow_add _ (k + 1) 2, pow_add _ (k + 1) 2]
      linear_combination ((x + s) ^ (k + 1) - (x - s) ^ (k + 1)) * hmul
    linear_combination 2 * x * ih1 - ih0 + halg

/-- Hyperbolic cosine / artanh identity for `(x - y)^n + (x + y)^n` (proof helper in Section 2). -/
theorem real_sub_pow_add_add_pow_eq_cosh {x y : ℝ} (hx : 0 < x) (hy : |y| < x) (n : ℕ) :
    (x - y) ^ n + (x + y) ^ n =
      2 * (√(x ^ 2 - y ^ 2)) ^ n * Real.cosh (n * Real.artanh (y / x)) := by
  have hlt1 : y / x < 1 := (div_lt_one hx).mpr (abs_lt.mp hy).2
  have hgt_neg1 : -1 < y / x := by
    rw [lt_div_iff₀ hx, neg_one_mul]
    exact (abs_lt.mp hy).1
  have hy_mem : y / x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hgt_neg1, hlt1⟩
  have hsq : 0 < x ^ 2 - y ^ 2 := by
    nlinarith [sq_abs y, abs_nonneg y]
  have h1sq : 0 < 1 - (y / x) ^ 2 := by
    have hlt_sq : (y / x) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hx)]
      nlinarith [sq_abs y]
    linarith
  have hrad : √(x ^ 2 - y ^ 2) = x * √(1 - (y / x) ^ 2) := by
    rw [show x ^ 2 - y ^ 2 = x ^ 2 * (1 - (y / x) ^ 2) by field_simp [hx.ne'],
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hcosh : Real.cosh (Real.artanh (y / x)) = 1 / √(1 - (y / x) ^ 2) :=
    Real.cosh_artanh hy_mem
  have hsinh : Real.sinh (Real.artanh (y / x)) = (y / x) / √(1 - (y / x) ^ 2) :=
    Real.sinh_artanh hy_mem
  have hrhs_arg : (T ℝ n).eval (Real.cosh (Real.artanh (y / x))) =
      Real.cosh (n * Real.artanh (y / x)) :=
    T_real_cosh (Real.artanh (y / x)) n
  rw [← hrhs_arg]
  have hs_id : (Real.sinh (Real.artanh (y / x))) ^ 2 =
      (Real.cosh (Real.artanh (y / x))) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (Real.artanh (y / x))]
  have hbin := two_mul_chebT_eval_of_sq hs_id n
  have hcp : Real.cosh (Real.artanh (y / x)) + Real.sinh (Real.artanh (y / x)) =
      (x + y) / √(x ^ 2 - y ^ 2) := by
    rw [hcosh, hsinh, hrad]
    field_simp [hx.ne', (Real.sqrt_pos.mpr h1sq).ne']
  have hcm : Real.cosh (Real.artanh (y / x)) - Real.sinh (Real.artanh (y / x)) =
      (x - y) / √(x ^ 2 - y ^ 2) := by
    rw [hcosh, hsinh, hrad]
    field_simp [hx.ne', (Real.sqrt_pos.mpr h1sq).ne']
  rw [hcp, hcm] at hbin
  have hsr_ne : (√(x ^ 2 - y ^ 2)) ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr hsq).ne'
  rw [div_pow, div_pow, ← add_div, eq_div_iff hsr_ne] at hbin
  linarith

private lemma sum_choose_even_step {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
        ((m + 1).choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (m + 1 - 2 * k) =
      x * ∑ k ∈ Finset.range (m / 2 + 1),
          (m.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (m - 2 * k) +
        (x ^ 2 - 1) * ∑ k ∈ Finset.range (m / 2 + 1),
          (m.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (m - 1 - 2 * k) := by
  rcases m with _ | m
  · simp
  · set M := m + 1
    let a : ℕ → R := fun k ↦ (M.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (M - 2 * k)
    let b : ℕ → R := fun k ↦ (M.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (M - 1 - 2 * k)
    have hsplit : ∀ k ∈ Finset.range ((M + 1) / 2 + 1),
        ((M + 1).choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (M + 1 - 2 * k) =
          (if 2 * k ≤ M then x * a k else 0) +
            (if 1 ≤ k ∧ 2 * k - 1 ≤ M then (x ^ 2 - 1) * b (k - 1) else 0) := by
      intro k hk
      cases k with
      | zero => simp [a, pow_succ']
      | succ k =>
        have hk_le : k + 1 ≤ (M + 1) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h2k_le : 2 * k + 1 ≤ M := by omega
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ', Nat.cast_add]
        rw [show M + 1 - (2 * k + 1 + 1) = M + 1 - 2 * (k + 1) by omega,
          show 2 * k + 1 + 1 = 2 * (k + 1) by ring]
        have hstep1 : (if 2 * (k + 1) ≤ M then x * a (k + 1) else 0) =
            (M.choose (2 * (k + 1)) : R) * (x ^ 2 - 1) ^ (k + 1) * x ^ (M + 1 - 2 * (k + 1)) := by
          split_ifs with hle
          · simp only [a]
            rw [show M + 1 - 2 * (k + 1) = (M - 2 * (k + 1)) + 1 by omega, pow_succ']
            ring
          · rw [Nat.choose_eq_zero_of_lt (by omega)]
            simp
        have hstep2 : (if 1 ≤ k + 1 ∧ 2 * (k + 1) - 1 ≤ M then (x ^ 2 - 1) * b k else 0) =
            (M.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ (k + 1) * x ^ (M + 1 - 2 * (k + 1)) := by
          split_ifs with hcond
          · simp only [b]
            rw [show M - 1 - 2 * k = M + 1 - 2 * (k + 1) by omega, pow_succ]
            ring
          · exfalso
            exact hcond ⟨by omega, by omega⟩
        rw [Nat.add_sub_cancel, hstep1, hstep2]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hL : ∑ k ∈ Finset.range ((M + 1) / 2 + 1), (if 2 * k ≤ M then x * a k else 0) =
        x * ∑ k ∈ Finset.range (M / 2 + 1), a k := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hk
        simp only [a]
        rw [Nat.choose_eq_zero_of_lt (by omega : M < 2 * k)]
        simp
    have hR : ∑ k ∈ Finset.range ((M + 1) / 2 + 1),
          (if 1 ≤ k ∧ 2 * k - 1 ≤ M then (x ^ 2 - 1) * b (k - 1) else 0) =
        (x ^ 2 - 1) * ∑ k ∈ Finset.range (M / 2 + 1), b k := by
      rw [Finset.sum_range_succ' _ ((M + 1) / 2)]
      have hz0 : (if 1 ≤ 0 ∧ 2 * 0 - 1 ≤ M then (x ^ 2 - 1) * b (0 - 1) else 0) = 0 := by
        split_ifs with hcond
        · omega
        · rfl
      rw [hz0, add_zero, Finset.mul_sum]
      have hsub : ∀ k ∈ Finset.range ((M + 1) / 2),
          (if 1 ≤ k + 1 ∧ 2 * (k + 1) - 1 ≤ M then (x ^ 2 - 1) * b (k + 1 - 1) else 0) =
            (x ^ 2 - 1) * b k := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        split_ifs with hcond
        · simp
        · exfalso
          exact hcond ⟨by omega, by omega⟩
      rw [Finset.sum_congr rfl hsub]
      rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : (M + 1) / 2 = r := by omega
        have h2 : M / 2 + 1 = r + 1 := by omega
        rw [h1, h2, Finset.sum_range_succ]
        have hz : (x ^ 2 - 1) * b r = 0 := by
          simp [b, Nat.choose_eq_zero_of_lt (by omega : M < 2 * r + 1)]
        rw [hz, add_zero]
      · have h1 : (M + 1) / 2 = r + 1 := by omega
        have h2 : M / 2 + 1 = r + 1 := by omega
        rw [h1, h2]
    rw [hL, hR]

private lemma sum_choose_odd_step {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    ∑ k ∈ Finset.range ((m + 1) / 2 + 1),
        ((m + 1).choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (m - 2 * k) =
      ∑ k ∈ Finset.range (m / 2 + 1),
          (m.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (m - 2 * k) +
        x * ∑ k ∈ Finset.range (m / 2 + 1),
          (m.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (m - 1 - 2 * k) := by
  rcases m with _ | m
  · simp
  · set M := m + 1
    let a : ℕ → R := fun k ↦ (M.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (M - 2 * k)
    let b : ℕ → R := fun k ↦ (M.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (M - 1 - 2 * k)
    have hsplit : ∀ k ∈ Finset.range ((M + 1) / 2 + 1),
        ((M + 1).choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (M - 2 * k) =
          (if 2 * k ≤ M then a k else 0) +
            (if 2 * k + 1 ≤ M then x * b k else 0) := by
      intro k _
      rw [Nat.choose_succ_succ', Nat.cast_add]
      have h1 : (if 2 * k ≤ M then a k else 0) =
          (M.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (M - 2 * k) := by
        split_ifs with hle
        · rfl
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      have h2 : (if 2 * k + 1 ≤ M then x * b k else 0) =
          (M.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (M - 2 * k) := by
        split_ifs with hle
        · simp only [b]
          rw [show M - 2 * k = (M - 1 - 2 * k) + 1 by omega, pow_succ']
          ring
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      rw [h1, h2]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hL : ∑ k ∈ Finset.range ((M + 1) / 2 + 1), (if 2 * k ≤ M then a k else 0) =
        ∑ k ∈ Finset.range (M / 2 + 1), a k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hk
        simp only [a]
        rw [Nat.choose_eq_zero_of_lt (by omega : M < 2 * k)]
        simp
    have hR : ∑ k ∈ Finset.range ((M + 1) / 2 + 1), (if 2 * k + 1 ≤ M then x * b k else 0) =
        x * ∑ k ∈ Finset.range (M / 2 + 1), b k := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_filter, Finset.mem_range] at hk
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hk
        simp only [b]
        rw [Nat.choose_eq_zero_of_lt (by omega : M < 2 * k + 1)]
        simp
    rw [hL, hR]

/-- Master recurrence proof for `ChebRep1` and `ChebRep2` simultaneously over any `[CommRing R]`:
`(T R n).eval x = ∑_{k=0}^{⌊n/2⌋} C(n, 2k) (x^2 - 1)^k x^{n - 2k}` for all `n : ℕ`, and for
`n ≥ 1`, `(U R (n - 1)).eval x = ∑_{k=0}^{⌊(n-1)/2⌋} C(n, 2k+1) (x^2 - 1)^k x^{n - 1 - 2k}`. -/
theorem chebT_and_chebU_eq_sum_choose {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (T R n).eval x =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (n.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (n - 2 * k) ∧
      (n ≥ 1 →
        (U R (n - 1 : ℕ)).eval x =
          ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
            (n.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (n - 1 - 2 * k)) := by
  let f : ℕ → R := fun m ↦
    ∑ k ∈ Finset.range (m / 2 + 1),
      (m.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (m - 2 * k)
  let g : ℕ → R := fun m ↦
    ∑ k ∈ Finset.range (m / 2 + 1),
      (m.choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (m - 1 - 2 * k)
  have hf_rec : ∀ m : ℕ, f (m + 1) = x * f m + (x ^ 2 - 1) * g m :=
    fun m ↦ sum_choose_even_step x m
  have hg_rec : ∀ m : ℕ, g (m + 1) = f m + x * g m :=
    fun m ↦ sum_choose_odd_step x m
  have hf_two : ∀ m : ℕ, f (m + 2) = 2 * x * f (m + 1) - f m := by
    intro m
    have h1 := hf_rec (m + 1)
    have h2 := hf_rec m
    have h3 := hg_rec m
    linear_combination h1 - x * h2 + (x ^ 2 - 1) * h3
  have hg_two : ∀ m : ℕ, g (m + 2) = 2 * x * g (m + 1) - g m := by
    intro m
    have h1 := hg_rec (m + 1)
    have h2 := hg_rec m
    have h3 := hf_rec m
    linear_combination h1 - x * h2 + h3
  have hT : ∀ m : ℕ, (T R m).eval x = f m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [f]
    | one => simp [f]
    | more k ih0 ih1 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk2, T_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← hk1, ih0, ih1, hf_two k]
  have hU : ∀ m : ℕ, (U R m).eval x = g (m + 1) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [g]
    | one =>
      simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X, g]
      norm_num [Finset.sum_range_succ]
    | more k ih0 ih1 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [hk2, U_add_two]
      simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← hk1, ih0, ih1, hg_two (k + 1)]
  refine ⟨hT n, fun hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.add_sub_cancel]
  rw [hU m]
  dsimp only [g]
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h1 : (m + 1) / 2 + 1 = m / 2 + 1 := by omega
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]
  · have h1 : (m + 1) / 2 + 1 = m / 2 + 2 := by omega
    rw [h1, Finset.sum_range_succ _ (m / 2 + 1)]
    have hz : ((m + 1).choose (2 * (m / 2 + 1) + 1) : R) * (x ^ 2 - 1) ^ (m / 2 + 1) *
        x ^ (m + 1 - 1 - 2 * (m / 2 + 1)) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel]

/-- Explicit finite-sum representation `ChebRep1`:
`T_n(x) = ∑ k ∈ range (n / 2 + 1), (n.choose (2 * k)) * (x ^ 2 - 1) ^ k * x ^ (n - 2 * k)`. -/
theorem chebT_eq_sum_choose {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (T R n).eval x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * k) : R) * (x ^ 2 - 1) ^ k * x ^ (n - 2 * k) :=
  (chebT_and_chebU_eq_sum_choose n x).1

/-- Explicit finite-sum representation `ChebRep2`: `U_n(x)` equals
`∑ k ∈ range (n / 2 + 1), ((n + 1).choose (2 * k + 1)) * (x ^ 2 - 1) ^ k * x ^ (n - 2 * k)`. -/
theorem chebU_eq_sum_choose {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (U R n).eval x =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((n + 1).choose (2 * k + 1) : R) * (x ^ 2 - 1) ^ k * x ^ (n - 2 * k) :=
  (chebT_and_chebU_eq_sum_choose (n + 1) x).2 (by omega)

/-! ### Shifted Chebyshev expansions (`main_id1`–`main_id7`) -/

private def chebWaringNat (n k : ℕ) : ℕ :=
  if k = 0 then 2 else (n + k).choose (2 * k) + (n + k - 1).choose (2 * k)

private lemma chebWaringNat_zero (n : ℕ) : chebWaringNat n 0 = 2 := by
  simp [chebWaringNat]

private lemma chebWaringNat_of_lt {n k : ℕ} (hk : n < k) : chebWaringNat n k = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp only [chebWaringNat, hk0, ↓reduceIte]
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

private lemma chebWaringNat_mul_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (n + k) * chebWaringNat n k = 2 * n * (n + k).choose (n - k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [chebWaringNat_zero, add_zero, Nat.sub_zero, Nat.choose_self]
    ring
  · simp only [chebWaringNat, hk0, ↓reduceIte]
    rcases eq_or_ne k n with rfl | hne
    · have hz : (k + k - 1).choose (2 * k) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega : k + k - 1 < 2 * k)
      rw [hz, add_zero, Nat.sub_self, Nat.choose_zero_right, ← two_mul, Nat.choose_self]
    · have hsym1 : (n + k).choose (n - k) = (n + k).choose (2 * k) := by
        rw [← Nat.choose_symm (by omega : n - k ≤ n + k), show n + k - (n - k) = 2 * k by omega]
      have hsym2 : (n + k - 1).choose (2 * k) = (n + k - 1).choose (n - k - 1) := by
        rw [← Nat.choose_symm (by omega : 2 * k ≤ n + k - 1),
          show n + k - 1 - 2 * k = n - k - 1 by omega]
      rw [hsym1, hsym2]
      have hm := Nat.add_one_mul_choose_eq (n + k - 1) (n - k - 1)
      rw [show n + k - 1 + 1 = n + k by omega, show n - k - 1 + 1 = n - k by omega] at hm
      rw [hsym1] at hm
      calc
        (n + k) * ((n + k).choose (2 * k) + (n + k - 1).choose (n - k - 1))
          = (n + k) * (n + k).choose (2 * k) + (n + k) * (n + k - 1).choose (n - k - 1) := by
              ring
        _ = (n + k) * (n + k).choose (2 * k) + (n + k).choose (2 * k) * (n - k) := by
              rw [hm]
        _ = ((n + k) + (n - k)) * (n + k).choose (2 * k) := by ring
        _ = 2 * n * (n + k).choose (2 * k) := by
              rw [show n + k + (n - k) = 2 * n by omega]

private lemma chebWaringNat_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    chebWaringNat (n + 2) k + chebWaringNat n k =
      2 * chebWaringNat (n + 1) k + chebWaringNat (n + 1) (k - 1) := by
  rcases eq_or_ne k 1 with rfl | hk2
  · simp only [chebWaringNat, one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.add_sub_cancel]
    have c1 : (n + 3).choose 2 = n + 2 + (n + 2).choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ (n + 2) 1
    have c2 : (n + 2).choose 2 = n + 1 + (n + 1).choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ (n + 1) 1
    have c3 : (n + 1).choose 2 = n + n.choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ n 1
    rw [show n + 2 + 1 = n + 3 by omega, show 2 * 1 = 2 by omega,
      show n + 1 + 1 = n + 2 by omega]
    omega
  · have hkm : k - 1 ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    simp only [chebWaringNat, hk0, ↓reduceIte, hkm]
    have p1 := Nat.choose_succ_succ (n + k + 1) (2 * k - 1)
    have p2 := Nat.choose_succ_succ (n + k) (2 * k - 1)
    have p3 := Nat.choose_succ_succ (n + k) (2 * k - 2)
    have p4 := Nat.choose_succ_succ (n + k - 1) (2 * k - 2)
    have p5 := Nat.choose_succ_succ (n + k - 1) (2 * k - 1)
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n + k + 1 + 1 = n + 2 + k by omega,
      show 2 * k - 1 + 1 = 2 * k by omega] at p1
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show 2 * k - 1 + 1 = 2 * k by omega] at p2
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show 2 * k - 2 + 1 = 2 * k - 1 by omega] at p3 p4
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show n + k - 1 + 1 = n + k by omega,
      show 2 * k - 1 + 1 = 2 * k by omega] at p5
    rw [show n + k - 1 + 1 = n + k by omega] at p4
    rw [show n + 2 + k - 1 = n + k + 1 by omega, show n + 1 + k = n + k + 1 by omega,
      show n + k + 1 - 1 = n + k by omega, show n + 1 + (k - 1) = n + k by omega,
      show 2 * (k - 1) = 2 * k - 2 by omega]
    omega

/-- Over any characteristic-zero field `R` (e.g. `ℚ`, `ℝ`, `ℂ`), for `1 ≤ n`,
`∑ k ∈ range (n + 1), (-2)^k * (n / (n + k)) * C(n + k, n - k) * (1 - x)^k = (T R n).eval x`. -/
theorem sum_neg_two_pow_mul_one_sub_chebT {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - x) ^ k =
      (T R n).eval x := by
  have hQ : ∀ y : ℚ, ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1),
          (-2 : ℚ) ^ k * ((m : ℚ) / ((m : ℚ) + (k : ℚ))) *
            ((m + k).choose (m - k) : ℚ) * (1 - y) ^ k =
        (T ℚ m).eval y := by
    intro y m hm
    have hcoeff_eq : ∀ r : ℕ, 1 ≤ r →
        ∑ k ∈ Finset.range (r + 1),
            (-2 : ℚ) ^ k * ((r : ℚ) / ((r : ℚ) + (k : ℚ))) *
              ((r + k).choose (r - k) : ℚ) * (1 - y) ^ k =
          ∑ k ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ k * (if k = 0 then (1 / 2 : ℚ) else (2 : ℚ) ^ (k - 1)) *
              (chebWaringNat r k : ℚ) * (1 - y) ^ k := by
      intro r hr
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : (r : ℚ) + (k : ℚ) ≠ 0 := by positivity
      have hnat := congrArg (Nat.cast (R := ℚ)) (chebWaringNat_mul_eq hr hkr)
      push_cast at hnat
      have hdiv : ((r : ℚ) / ((r : ℚ) + (k : ℚ))) * ((r + k).choose (r - k) : ℚ) =
          (chebWaringNat r k : ℚ) / 2 := by
        rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_eq_iff hne]
        linarith
      rw [mul_assoc ((-2 : ℚ) ^ k), hdiv, show (-2 : ℚ) ^ k = (-1 : ℚ) ^ k * (2 : ℚ) ^ k by
        rw [← mul_pow]; ring]
      rcases k with _ | k
      · simp [chebWaringNat_zero]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [pow_succ (2 : ℚ) k]
        ring
    let w : ℕ → ℕ → ℚ := fun r j ↦
      (-1 : ℚ) ^ j * (if j = 0 then (1 / 2 : ℚ) else (2 : ℚ) ^ (j - 1)) *
        (chebWaringNat r j : ℚ) * (1 - y) ^ j
    have hall : ∀ d : ℕ, ∑ j ∈ Finset.range (d + 2), w (d + 1) j =
        (T ℚ (d + 1 : ℕ)).eval y := by
      intro d
      induction d using Nat.twoStepInduction with
      | zero =>
        simp only [w, Nat.zero_add, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, ↓reduceIte, pow_zero, one_mul, mul_one,
          pow_one, chebWaringNat, one_ne_zero, Nat.choose_self]
        norm_num
      | one =>
        simp only [w, Finset.sum_range_succ, Finset.range_one,
          Finset.sum_singleton, ↓reduceIte, pow_zero, one_mul, mul_one,
          pow_one, chebWaringNat, one_ne_zero, Nat.choose_self]
        rw [show ((1 + 1 : ℕ) : ℤ) = 2 by rfl, T_two]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X]
        norm_num [Nat.choose_self]
        ring
      | more k ih0 ih1 =>
        have hk2 : ((k + 3 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
        have hk1 : ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [show k + 2 + 1 = k + 3 by omega, hk2, T_add_two]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ← hk1]
        rw [← ih0, ← ih1]
        have hw_zero : ∀ r : ℕ, w r (r + 1) = 0 := fun r ↦ by
          simp [w, chebWaringNat_of_lt (by omega : r < r + 1)]
        have h_ext2 : ∑ j ∈ Finset.range (k + 3), w (k + 2) j =
            ∑ j ∈ Finset.range (k + 4), w (k + 2) j := by
          rw [Finset.sum_range_succ _ (k + 3), hw_zero, add_zero]
        have h_ext1 : ∑ j ∈ Finset.range (k + 2), w (k + 1) j =
            ∑ j ∈ Finset.range (k + 4), w (k + 1) j := by
          rw [Finset.sum_range_succ _ (k + 3), Finset.sum_range_succ _ (k + 2),
            hw_zero, show w (k + 1) (k + 3) = 0 by
              simp [w, chebWaringNat_of_lt (by omega : k + 1 < k + 3)],
            add_zero, add_zero]
        change ∑ j ∈ Finset.range (k + 4), w (k + 3) j =
          2 * y * ∑ j ∈ Finset.range (k + 3), w (k + 2) j -
            ∑ j ∈ Finset.range (k + 2), w (k + 1) j
        rw [h_ext2, h_ext1]
        have hy_split : 2 * y * (∑ j ∈ Finset.range (k + 4), w (k + 2) j) =
            2 * ∑ j ∈ Finset.range (k + 4), w (k + 2) j -
              2 * (1 - y) * ∑ j ∈ Finset.range (k + 4), w (k + 2) j := by
          ring
        rw [hy_split, Finset.mul_sum, Finset.mul_sum]
        have hshift :
            ∑ j ∈ Finset.range (k + 4), 2 * (1 - y) * w (k + 2) j =
              ∑ j ∈ Finset.range (k + 4),
                (if j = 0 then 0 else
                  (-1 : ℚ) ^ (j - 1) * (2 : ℚ) *
                    (if j - 1 = 0 then (1 / 2 : ℚ) else (2 : ℚ) ^ (j - 2)) *
                    (chebWaringNat (k + 2) (j - 1) : ℚ) * (1 - y) ^ j) := by
          rw [Finset.sum_range_succ _ (k + 3)]
          have hz1 : 2 * (1 - y) * w (k + 2) (k + 3) = 0 := by
            simp [w, chebWaringNat_of_lt (by omega : k + 2 < k + 3)]
          rw [hz1, add_zero, Finset.sum_range_succ' _ (k + 3)]
          simp only [↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, w, pow_succ]
          rcases j with _ | j
          · simp
            ring
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            rw [show j + 1 - 1 = j by omega, show j + 1 + 1 - 2 = j by omega]
            ring
        rw [hshift, sub_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases j with _ | j
        · simp [w, chebWaringNat_zero]
          ring
        · have hrec := congrArg (Nat.cast (R := ℚ))
            (chebWaringNat_recurrence (n := k + 1) (k := j + 1) (by omega) (by omega))
          push_cast at hrec
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, w]
          rcases j with _ | j
          · simp only [↓reduceIte, pow_zero, mul_one, one_mul]
            rw [chebWaringNat_zero] at hrec
            rw [chebWaringNat_zero]
            push_cast at hrec ⊢
            linear_combination -(1 - y) * hrec
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            rw [show j + 1 + 1 = j + 2 by omega] at hrec ⊢
            rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hrec
            rw [show j + 2 - 2 = j by omega]
            simp only [pow_add, pow_one, pow_two]
            linear_combination (-1 : ℚ) ^ j * (2 : ℚ) ^ j * (1 - y) ^ j * (1 - y) ^ 2 * 2 * hrec
    rw [hcoeff_eq m hm]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : m ≠ 0)
    exact hall d
  have hpoly : ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-2 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
        ((n + k).choose (n - k) : ℚ)) * (1 - Polynomial.X) ^ k = T ℚ n := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X] using hQ y n hn
  have hmap := congrArg (Polynomial.eval x ∘ Polynomial.map (algebraMap ℚ R)) hpoly
  simp only [Function.comp_apply, map_T, Polynomial.map_sum] at hmap
  rw [Polynomial.eval_finsetSum] at hmap
  have hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.eval x
      (Polynomial.map (algebraMap ℚ R)
        (Polynomial.C ((-2 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
          ((n + k).choose (n - k) : ℚ)) * (1 - Polynomial.X) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - x) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [map_pow, map_neg, map_div₀, map_add, map_natCast, map_ofNat]
  rwa [hsum] at hmap

/-- Combined `±` master identity (`main_id1`) over any characteristic-zero field `R` for `1 ≤ n`. -/
theorem sum_neg_two_pow_waring_chebT {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (x : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - x) ^ k = (T R n).eval x ∧
    ∑ k ∈ Finset.range (n + 1),
        (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 + x) ^ k = (-1 : R) ^ n * (T R n).eval x := by
  refine ⟨sum_neg_two_pow_mul_one_sub_chebT hn x, ?_⟩
  have h := sum_neg_two_pow_mul_one_sub_chebT hn (-x)
  rw [sub_neg_eq_add, T_eval_neg] at h
  rcases n.even_or_odd with hn_ev | hn_odd
  · rw [Int.negOnePow_even _ (by exact_mod_cast hn_ev)] at h
    simpa [hn_ev.neg_one_pow] using h
  · rw [Int.negOnePow_odd _ (by exact_mod_cast hn_odd)] at h
    simpa [hn_odd.neg_one_pow] using h

/-- Composed master identity (`main_id2`) over any characteristic-zero field `R` for `1 ≤ n`:
substituting `x ↦ T_m(x)` in `main_id1` gives `(±1)^n * T_{n * m}(x)`. -/
theorem sum_neg_two_pow_waring_chebT_comp {R : Type*} [Field R] [CharZero R]
    {n : ℕ} (hn : 1 ≤ n) (m : ℤ) (x : R) :
    ∑ k ∈ Finset.range (n + 1),
        (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - (T R m).eval x) ^ k =
      (T R ((n : ℤ) * m)).eval x ∧
    ∑ k ∈ Finset.range (n + 1),
        (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 + (T R m).eval x) ^ k =
      (-1 : R) ^ n * (T R ((n : ℤ) * m)).eval x := by
  have h := sum_neg_two_pow_waring_chebT hn ((T R m).eval x)
  rwa [← Polynomial.eval_comp, ← T_mul] at h

/-- Master Chebyshev-II expansion (`main_id5`, corrected lower-sign phase `(-1)^n`):
over any characteristic-zero field `R` and `n : ℕ`. -/
theorem sum_neg_two_pow_waring_chebU {R : Type*} [Field R] [CharZero R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.Icc 1 n,
        (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - x) ^ (k - 1) =
      -(U R (n - 1 : ℤ)).eval x ∧
    ∑ k ∈ Finset.Icc 1 n,
        (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 + x) ^ (k - 1) =
      (-1 : R) ^ n * (U R (n - 1 : ℤ)).eval x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hpoly :
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-2 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * (1 - Polynomial.X) ^ k = T ℚ n := by
      apply Polynomial.funext
      intro y
      rw [Polynomial.eval_finsetSum]
      simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X] using sum_neg_two_pow_mul_one_sub_chebT hn y
    have hderiv := congrArg Polynomial.derivative hpoly
    rw [Polynomial.derivative_sum, T_derivative_eq_U] at hderiv
    have hterm : ∀ k ∈ Finset.range (n + 1),
        Polynomial.derivative
          (Polynomial.C ((-2 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * (1 - Polynomial.X) ^ k) =
          if k = 0 then 0 else
            Polynomial.C (-((n : ℚ) * ((-2 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
              ((n + k).choose (n - k) : ℚ)))) * (1 - Polynomial.X) ^ (k - 1) := by
      intro k _
      rcases k with _ | k
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Polynomial.derivative_C_mul]
        have hd : Polynomial.derivative ((1 - Polynomial.X : ℚ[X]) ^ (k + 1)) =
            -((Polynomial.C (k : ℚ) + 1) * (1 - Polynomial.X) ^ k) := by
          have h1 : Polynomial.derivative (1 - Polynomial.X : ℚ[X]) = -1 := by simp
          have h2 := Polynomial.derivative_pow (1 - Polynomial.X : ℚ[X]) (k + 1)
          rw [h1, mul_neg_one] at h2
          simpa [Polynomial.C_eq_natCast] using h2
        rw [hd]
        have hCmul : Polynomial.C ((-2 : ℚ) ^ (k + 1) * ((n : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
            ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) *
              (-((Polynomial.C (k : ℚ) + 1) * (1 - Polynomial.X) ^ k)) =
            Polynomial.C (-((n : ℚ) * ((-2 : ℚ) ^ (k + 1) *
              (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
              ((n + (k + 1)).choose (n - (k + 1)) : ℚ)))) * (1 - Polynomial.X) ^ k := by
          have hc1 : Polynomial.C (k : ℚ) + 1 = Polynomial.C ((k : ℚ) + 1) := by
            simp
          have hc2 : -(Polynomial.C ((-2 : ℚ) ^ (k + 1) *
              ((n : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
              ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) * Polynomial.C ((k : ℚ) + 1)) =
              Polynomial.C (-((n : ℚ) * ((-2 : ℚ) ^ (k + 1) *
                (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                ((n + (k + 1)).choose (n - (k + 1)) : ℚ)))) := by
            rw [← Polynomial.C_mul, ← Polynomial.C_neg]
            congr 1
            push_cast
            ring
          rw [hc1]
          calc
            Polynomial.C ((-2 : ℚ) ^ (k + 1) * ((n : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) *
                -(Polynomial.C ((k : ℚ) + 1) * (1 - Polynomial.X) ^ k)
              = -(Polynomial.C ((-2 : ℚ) ^ (k + 1) *
                  ((n : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                  ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) *
                  Polynomial.C ((k : ℚ) + 1)) * (1 - Polynomial.X) ^ k := by ring
            _ = Polynomial.C (-((n : ℚ) * ((-2 : ℚ) ^ (k + 1) *
                  (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                  ((n + (k + 1)).choose (n - (k + 1)) : ℚ)))) * (1 - Polynomial.X) ^ k := by
                  rw [hc2]
        exact hCmul
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ' _ n] at hderiv
    simp only [↓reduceIte, add_zero] at hderiv
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ by omega⟩
    have hev1 :
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((-2 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * (1 - Polynomial.X) ^ (k - 1) =
          -U ℚ (n - 1 : ℤ) := by
      rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      have hdiv_n : (n : ℚ[X]) ≠ 0 := by
        rw [← Polynomial.C_eq_natCast]
        exact Polynomial.C_ne_zero.mpr (by exact_mod_cast hn0)
      apply mul_left_cancel₀ hdiv_n
      have hs :
          (n : ℚ[X]) * ∑ k ∈ Finset.range n,
            Polynomial.C ((-2 : ℚ) ^ (k + 1) *
              (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
              ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) * (1 - Polynomial.X) ^ k =
            -(∑ k ∈ Finset.range n,
              (if k + 1 = 0 then 0 else
                Polynomial.C (-((n : ℚ) * ((-2 : ℚ) ^ (k + 1) *
                  (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                  ((n + (k + 1)).choose (n - (k + 1)) : ℚ)))) * (1 - Polynomial.X) ^ k)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Polynomial.C_neg, ← Polynomial.C_eq_natCast]
        rw [← mul_assoc (Polynomial.C (n : ℚ)), ← Polynomial.C_mul]
        push_cast
        ring
      have hLHS :
          ∑ x_1 ∈ Finset.range n,
            Polynomial.C ((-2 : ℚ) ^ (x_1 + 1) *
              (↑(x_1 + 1) / (↑n + ↑(x_1 + 1))) * ↑((n + (x_1 + 1)).choose (n - (x_1 + 1)))) *
              (1 - Polynomial.X) ^ (x_1 + 1 - 1) =
            ∑ k ∈ Finset.range n,
              Polynomial.C ((-2 : ℚ) ^ (k + 1) *
                (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) * (1 - Polynomial.X) ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by simp
      have hderiv' :
          ∑ k ∈ Finset.range n,
            (if k + 1 = 0 then 0 else
              Polynomial.C (-((n : ℚ) * ((-2 : ℚ) ^ (k + 1) *
                (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                ((n + (k + 1)).choose (n - (k + 1)) : ℚ)))) * (1 - Polynomial.X) ^ k) =
            (n : ℚ[X]) * U ℚ (n - 1 : ℤ) := by
        simpa only [Nat.add_sub_cancel, Int.cast_natCast] using hderiv
      rw [hLHS, hs, hderiv']
      ring
    have hev_map1 := congrArg (Polynomial.eval x ∘ Polynomial.map (algebraMap ℚ R)) hev1
    simp only [Function.comp_apply, map_U, Polynomial.map_neg, Polynomial.eval_neg,
      Polynomial.map_sum] at hev_map1
    rw [Polynomial.eval_finsetSum] at hev_map1
    have hev_sum1 : ∑ k ∈ Finset.Icc 1 n, Polynomial.eval x
        (Polynomial.map (algebraMap ℚ R)
          (Polynomial.C ((-2 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * (1 - Polynomial.X) ^ (k - 1))) =
        ∑ k ∈ Finset.Icc 1 n, (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 - x) ^ (k - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [map_pow, map_neg, map_div₀, map_add, map_natCast, map_ofNat]
    rw [hev_sum1] at hev_map1
    refine ⟨hev_map1, ?_⟩
    have hev_map2 := congrArg (Polynomial.eval (-x) ∘ Polynomial.map (algebraMap ℚ R)) hev1
    simp only [Function.comp_apply, map_U, Polynomial.map_neg, Polynomial.eval_neg,
      Polynomial.map_sum] at hev_map2
    rw [Polynomial.eval_finsetSum] at hev_map2
    have hev_sum2 : ∑ k ∈ Finset.Icc 1 n, Polynomial.eval (-x)
        (Polynomial.map (algebraMap ℚ R)
          (Polynomial.C ((-2 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * (1 - Polynomial.X) ^ (k - 1))) =
        ∑ k ∈ Finset.Icc 1 n, (-2 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (1 + x) ^ (k - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [map_pow, map_neg, map_div₀, map_add, map_natCast, map_ofNat, sub_neg_eq_add]
    rw [hev_sum2] at hev_map2
    have hUneg : (U R ((n : ℤ) - 1)).eval (-x) =
        ((-1 : R) ^ (n - 1)) * (U R ((n : ℤ) - 1)).eval x := by
      have hm : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [← hm, U_eval_neg]
      rcases (n - 1).even_or_odd with h | h
      · rw [Int.negOnePow_even _ (by exact_mod_cast h), h.neg_one_pow]
        simp
      · rw [Int.negOnePow_odd _ (by exact_mod_cast h), h.neg_one_pow]
        simp
    rw [hUneg] at hev_map2
    have hpow_neg : -((-1 : R) ^ (n - 1)) = (-1 : R) ^ n := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn_eq, pow_succ]
      ring
    rw [hev_map2]
    linear_combination (U R ((n : ℤ) - 1)).eval x * hpow_neg

/-- Double-angle identity `T_n(2 * x ^ 2 - 1) = T_{2n}(x)` over any `[CommRing R]`. -/
theorem chebT_two_mul_sq_sub_one {R : Type*} [CommRing R] (n : ℤ) (x : R) :
    (T R n).eval (2 * x ^ 2 - 1) = (T R (2 * n)).eval x := by
  have h2 : (T R 2).eval x = 2 * x ^ 2 - 1 := by
    simp [T_two]
  rw [← h2, ← Polynomial.eval_comp, ← T_mul, mul_comm 2 n]

/-- Composition formula for Chebyshev polynomials of the second kind over any `[CommRing R]`:
`(U R (n * m - 1)).eval x = (U R (n - 1)).eval ((T R m).eval x) * (U R (m - 1)).eval x`. -/
theorem chebU_mul_sub_one_eq_comp {R : Type*} [CommRing R] (n m : ℕ) (x : R) :
    (U R ((n : ℤ) * (m : ℤ) - 1)).eval x =
      (U R ((n : ℤ) - 1)).eval ((T R m).eval x) * (U R ((m : ℤ) - 1)).eval x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hQ : ∀ (a b : ℕ) (y : ℚ), a ≠ 0 → b ≠ 0 →
          (U ℚ ((a : ℤ) * (b : ℤ) - 1)).eval y =
            (U ℚ ((a : ℤ) - 1)).eval ((T ℚ b).eval y) * (U ℚ ((b : ℤ) - 1)).eval y := by
        intro a b y ha hb
        have hcomp : (T ℚ a).comp (T ℚ b) = T ℚ (a * b : ℕ) := by
          simpa using (T_mul ℚ (a : ℤ) (b : ℤ)).symm
        have hd := congrArg Polynomial.derivative hcomp
        rw [Polynomial.derivative_comp, T_derivative_eq_U, T_derivative_eq_U,
          T_derivative_eq_U] at hd
        have hev := congrArg (Polynomial.eval y) hd
        simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_intCast] at hev
        push_cast at hev
        have hab : ((a : ℚ) * (b : ℚ)) ≠ 0 := by positivity
        apply mul_left_cancel₀ hab
        linear_combination -hev
      have hpoly : U ℤ ((n : ℤ) * (m : ℤ) - 1) =
          (U ℤ ((n : ℤ) - 1)).comp (T ℤ m) * U ℤ ((m : ℤ) - 1) := by
        apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
        apply Polynomial.funext
        intro y
        have hy := hQ n m y hn0 hm0
        simpa [Polynomial.map_mul, Polynomial.map_comp, map_U, map_T] using hy
      have hm := congrArg (Polynomial.eval x ∘ Polynomial.map (Int.castRingHom R)) hpoly
      simpa [Polynomial.map_mul, Polynomial.map_comp, map_U, map_T] using hm

/-- `main_id3` and `main_id4` over any characteristic-zero field `R` for `1 ≤ n`. -/
theorem sum_four_pow_chebT {R : Type*} [Field R] [CharZero R] {n : ℕ} (hn : 1 ≤ n) (x : R) :
    ∑ k ∈ Finset.range (n + 1),
        (4 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (x ^ 2 - 1) ^ k = (T R (2 * n)).eval x ∧
    ∑ k ∈ Finset.range (n + 1),
        (-4 : R) ^ k * ((n : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * x ^ (2 * k) = (-1 : R) ^ n * (T R (2 * n)).eval x := by
  have h := sum_neg_two_pow_waring_chebT hn (2 * x ^ 2 - 1)
  rw [chebT_two_mul_sq_sub_one] at h
  refine ⟨?_, ?_⟩
  · rw [← h.1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (1 - (2 * x ^ 2 - 1)) ^ k = (-2 : R) ^ k * (x ^ 2 - 1) ^ k by
      rw [← mul_pow]; ring_nf]
    rw [show (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        ((-2 : R) ^ k * (x ^ 2 - 1) ^ k) =
      ((-2 : R) ^ k * (-2 : R) ^ k) * ((n : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * (x ^ 2 - 1) ^ k by ring,
      ← mul_pow, show (-2 : R) * (-2 : R) = (4 : R) by norm_num]
  · rw [← h.2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (1 + (2 * x ^ 2 - 1)) ^ k = (2 : R) ^ k * x ^ (2 * k) by
      rw [show 1 + (2 * x ^ 2 - 1) = 2 * x ^ 2 by ring, mul_pow, ← pow_mul, pow_mul]]
    rw [show (-2 : R) ^ k * ((n : R) / ((n : R) + (k : R))) * ((n + k).choose (n - k) : R) *
        ((2 : R) ^ k * x ^ (2 * k)) =
      ((-2 : R) ^ k * (2 : R) ^ k) * ((n : R) / ((n : R) + (k : R))) *
        ((n + k).choose (n - k) : R) * x ^ (2 * k) by ring,
      ← mul_pow, show (-2 : R) * (2 : R) = (-4 : R) by norm_num]

/-- `main_id6` and `main_id7` over any characteristic-zero field `R` for `n : ℕ`. -/
theorem sum_four_pow_chebU {R : Type*} [Field R] [CharZero R] (n : ℕ) (x : R) :
    ∑ k ∈ Finset.Icc 1 n,
        (4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * (x ^ 2 - 1) ^ (k - 1) * x =
      (U R (2 * n - 1 : ℤ)).eval x ∧
    ∑ k ∈ Finset.Icc 1 n,
        (-4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
          ((n + k).choose (n - k) : R) * x ^ (2 * k) =
      (-1 : R) ^ n * x * (U R (2 * n - 1 : ℤ)).eval x := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ by omega⟩
    have h2n : (2 * (n : ℚ[X])) ≠ 0 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul]
      exact Polynomial.C_ne_zero.mpr (by exact_mod_cast (by omega : 2 * n ≠ 0))
    have h4 :
        ∑ k ∈ Finset.Icc 1 n,
          (4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
            ((n + k).choose (n - k) : R) * (x ^ 2 - 1) ^ (k - 1) * x =
          (U R (2 * n - 1 : ℤ)).eval x := by
      have hpoly :
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C ((4 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
              ((n + k).choose (n - k) : ℚ)) * (Polynomial.X ^ 2 - 1) ^ k = T ℚ (2 * n) := by
        apply Polynomial.funext; intro y; rw [Polynomial.eval_finsetSum]
        simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_one, Polynomial.eval_X] using (sum_four_pow_chebT hn y).1
      have hderiv := congrArg Polynomial.derivative hpoly
      rw [Polynomial.derivative_sum, T_derivative_eq_U] at hderiv
      have hterm : ∀ k ∈ Finset.range (n + 1),
          Polynomial.derivative
            (Polynomial.C ((4 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
              ((n + k).choose (n - k) : ℚ)) * (Polynomial.X ^ 2 - 1) ^ k) =
            if k = 0 then 0 else
              Polynomial.C (2 * (n : ℚ)) *
                (Polynomial.C ((4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
                  ((n + k).choose (n - k) : ℚ)) * (Polynomial.X ^ 2 - 1) ^ (k - 1) *
                  Polynomial.X) := by
        intro k _
        rcases k with _ | k
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Polynomial.derivative_C_mul]
          have h1 : Polynomial.derivative (Polynomial.X ^ 2 - 1 : ℚ[X]) = 2 * Polynomial.X := by
            simp; ring
          have hd : Polynomial.derivative ((Polynomial.X ^ 2 - 1 : ℚ[X]) ^ (k + 1)) =
              Polynomial.C (((k + 1 : ℕ) : ℚ) * 2) * (Polynomial.X ^ 2 - 1) ^ k * Polynomial.X := by
            rw [Polynomial.derivative_pow, h1, Polynomial.C_mul, Polynomial.C_eq_natCast,
              Polynomial.C_ofNat]
            push_cast; ring
          have hc : Polynomial.C ((4 : ℚ) ^ (k + 1) * ((n : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
              ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) *
                Polynomial.C (((k + 1 : ℕ) : ℚ) * 2) =
              Polynomial.C (2 * (n : ℚ)) *
                Polynomial.C ((4 : ℚ) ^ (k + 1) *
                  (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                  ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) := by
            rw [← Polynomial.C_mul, ← Polynomial.C_mul]; congr 1; push_cast; ring
          rw [hd, show Polynomial.C _ * (Polynomial.C (((k + 1 : ℕ) : ℚ) * 2) *
              (Polynomial.X ^ 2 - 1) ^ k * Polynomial.X) =
              (Polynomial.C _ * Polynomial.C (((k + 1 : ℕ) : ℚ) * 2)) *
                (Polynomial.X ^ 2 - 1) ^ k * Polynomial.X by ring, hc]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ' _ n] at hderiv
      simp only [↓reduceIte, add_zero] at hderiv
      have hev_p :
          ∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
              ((n + k).choose (n - k) : ℚ)) * (Polynomial.X ^ 2 - 1) ^ (k - 1) *
              Polynomial.X = U ℚ (2 * n - 1 : ℤ) := by
        rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
        apply mul_left_cancel₀ h2n
        have hderiv' :
            Polynomial.C (2 * (n : ℚ)) * ∑ k ∈ Finset.range n,
              Polynomial.C ((4 : ℚ) ^ (k + 1) *
                (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) *
                (Polynomial.X ^ 2 - 1) ^ (k + 1 - 1) * Polynomial.X =
              2 * (n : ℚ[X]) * U ℚ (2 * (n : ℤ) - 1) := by
          rw [Finset.mul_sum]
          simpa [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_assoc] using hderiv
        rw [show Polynomial.C (2 * (n : ℚ)) = 2 * (n : ℚ[X]) by
          simp [Polynomial.C_mul, Polynomial.C_ofNat]] at hderiv'
        simpa [mul_assoc] using hderiv'
      have hm := congrArg (Polynomial.eval x ∘ Polynomial.map (algebraMap ℚ R)) hev_p
      simp only [Function.comp_apply, map_U, Polynomial.map_sum] at hm
      rw [Polynomial.eval_finsetSum] at hm
      have hsum : ∑ k ∈ Finset.Icc 1 n, Polynomial.eval x
          (Polynomial.map (algebraMap ℚ R)
            (Polynomial.C ((4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
              ((n + k).choose (n - k) : ℚ)) * (Polynomial.X ^ 2 - 1) ^ (k - 1) *
              Polynomial.X)) =
          ∑ k ∈ Finset.Icc 1 n,
            (4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
              ((n + k).choose (n - k) : R) * (x ^ 2 - 1) ^ (k - 1) * x :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp [map_pow, map_div₀, map_add, map_natCast, map_ofNat]
      rwa [hsum] at hm
    refine ⟨h4, ?_⟩
    have hpoly :
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-4 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * Polynomial.X ^ (2 * k) =
          Polynomial.C ((-1 : ℚ) ^ n) * T ℚ (2 * n) := by
      apply Polynomial.funext; intro y; rw [Polynomial.eval_finsetSum]
      simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using
        (sum_four_pow_chebT hn y).2
    have hderiv := congrArg Polynomial.derivative hpoly
    rw [Polynomial.derivative_sum, Polynomial.derivative_C_mul, T_derivative_eq_U] at hderiv
    have hterm : ∀ k ∈ Finset.range (n + 1),
        Polynomial.derivative
          (Polynomial.C ((-4 : ℚ) ^ k * ((n : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * Polynomial.X ^ (2 * k)) =
          if k = 0 then 0 else
            Polynomial.C (2 * (n : ℚ)) *
              (Polynomial.C ((-4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
                ((n + k).choose (n - k) : ℚ)) * Polynomial.X ^ (2 * k - 1)) := by
      intro k _
      rcases k with _ | k
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ← mul_assoc, ← Polynomial.C_mul,
          ← mul_assoc, ← Polynomial.C_mul]
        congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ' _ n] at hderiv
    simp only [↓reduceIte, add_zero] at hderiv
    have hev_p :
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((-4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * Polynomial.X ^ (2 * k) =
          (-1 : ℚ[X]) ^ n * Polynomial.X * U ℚ (2 * n - 1 : ℤ) := by
      have hmulX :
          ∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((-4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
              ((n + k).choose (n - k) : ℚ)) * Polynomial.X ^ (2 * k) =
            Polynomial.X * ∑ k ∈ Finset.Icc 1 n,
              Polynomial.C ((-4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
                ((n + k).choose (n - k) : ℚ)) * Polynomial.X ^ (2 * k - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
        ring
      rw [hmulX, show (-1 : ℚ[X]) ^ n * Polynomial.X * U ℚ (2 * n - 1 : ℤ) =
          Polynomial.X * ((-1 : ℚ[X]) ^ n * U ℚ (2 * n - 1 : ℤ)) by ring]
      congr 1
      rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      apply mul_left_cancel₀ h2n
      have hderiv' :
          Polynomial.C (2 * (n : ℚ)) * ∑ k ∈ Finset.range n,
              Polynomial.C ((-4 : ℚ) ^ (k + 1) *
                (((k + 1 : ℕ) : ℚ) / ((n : ℚ) + ((k + 1 : ℕ) : ℚ))) *
                ((n + (k + 1)).choose (n - (k + 1)) : ℚ)) *
                Polynomial.X ^ (2 * (k + 1) - 1) =
            (-1 : ℚ[X]) ^ n * ((2 * (n : ℚ[X])) * U ℚ (2 * (n : ℤ) - 1)) := by
        rw [Finset.mul_sum]
        simpa [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Polynomial.C_pow,
          Polynomial.C_neg] using hderiv
      rw [show Polynomial.C (2 * (n : ℚ)) = 2 * (n : ℚ[X]) by
        simp [Polynomial.C_mul, Polynomial.C_ofNat]] at hderiv'
      change (2 * (n : ℚ[X])) * ∑ x_1 ∈ Finset.range n,
          Polynomial.C ((-4 : ℚ) ^ (x_1 + 1) *
            (((x_1 + 1 : ℕ) : ℚ) / ((n : ℚ) + ((x_1 + 1 : ℕ) : ℚ))) *
            ((n + (x_1 + 1)).choose (n - (x_1 + 1)) : ℚ)) * Polynomial.X ^ (2 * (x_1 + 1) - 1) =
        2 * (n : ℚ[X]) * ((-1 : ℚ[X]) ^ n * U ℚ (2 * (n : ℤ) - 1))
      rw [hderiv']; ring
    have hm := congrArg (Polynomial.eval x ∘ Polynomial.map (algebraMap ℚ R)) hev_p
    simp only [Function.comp_apply, Polynomial.map_sum] at hm
    rw [Polynomial.eval_finsetSum] at hm
    have hsum : ∑ k ∈ Finset.Icc 1 n, Polynomial.eval x
        (Polynomial.map (algebraMap ℚ R)
          (Polynomial.C ((-4 : ℚ) ^ k * ((k : ℚ) / ((n : ℚ) + (k : ℚ))) *
            ((n + k).choose (n - k) : ℚ)) * Polynomial.X ^ (2 * k))) =
        ∑ k ∈ Finset.Icc 1 n,
          (-4 : R) ^ k * ((k : R) / ((n : R) + (k : R))) *
            ((n + k).choose (n - k) : R) * x ^ (2 * k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp [map_pow, map_neg, map_div₀, map_add, map_natCast, map_ofNat]
    rw [hsum] at hm
    simpa [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_X, map_U] using hm

/-! ### Rewriting `n / (n + k) * C(n + k, n - k)` via triple binomial coefficients -/

/-- Binomial three-term rewriting identity (Section 1 & Section 5):
for `1 ≤ n` and `k ≤ n`, `n / (n + k) * C(n + k, n - k) = C(n + k - 1, k) * C(n, k) / C(2k, k)`
in any field `K` of characteristic zero. -/
theorem ratio_mul_choose_eq_triple_choose {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((n : K) / ((n : K) + (k : K))) * ((n + k).choose (n - k) : K) =
      ((n + k - 1).choose k : K) * (n.choose k : K) / ((2 * k).choose k : K) := by
  have hnat : n * (n + k).choose (n - k) * (2 * k).choose k =
      (n + k) * (n + k - 1).choose k * n.choose k := by
    have ha : (2 * k).choose k * (n + k).choose (n - k) = (n + k).choose k * n.choose k := by
      have h1 : (n + k).choose (n - k) = (n + k).choose (2 * k) := by
        rw [← Nat.choose_symm (by omega : n - k ≤ n + k), show n + k - (n - k) = 2 * k by omega]
      rw [h1, mul_comm ((2 * k).choose k), Nat.choose_mul (by omega : k ≤ 2 * k) (n := n + k),
        show n + k - k = n by omega, show 2 * k - k = k by omega]
    have hb : (n + k) * (n + k - 1).choose k = n * (n + k).choose k := by
      have hsym1 : (n + k - 1).choose k = (n + k - 1).choose (n - 1) := by
        rw [← Nat.choose_symm (by omega : k ≤ n + k - 1), show n + k - 1 - k = n - 1 by omega]
      have hsym2 : (n + k).choose k = (n + k).choose n := by
        rw [← Nat.choose_symm (by omega : k ≤ n + k), show n + k - k = n by omega]
      rw [hsym1, hsym2]
      have h2 := Nat.add_one_mul_choose_eq (n + k - 1) (n - 1)
      rw [show n + k - 1 + 1 = n + k by omega, show n - 1 + 1 = n by omega] at h2
      linarith
    calc
      n * (n + k).choose (n - k) * (2 * k).choose k
        = n * ((2 * k).choose k * (n + k).choose (n - k)) := by ring
      _ = n * ((n + k).choose k * n.choose k) := by rw [ha]
      _ = (n * (n + k).choose k) * n.choose k := by ring
      _ = ((n + k) * (n + k - 1).choose k) * n.choose k := by rw [hb]
      _ = (n + k) * (n + k - 1).choose k * n.choose k := by ring
  have hcast := congrArg (Nat.cast (R := K)) hnat
  push_cast [Nat.cast_sub (by omega : 1 ≤ n + k)] at hcast
  have hden1 : (n : K) + (k : K) ≠ 0 := by exact_mod_cast (by omega : n + k ≠ 0)
  have hden2 : ((2 * k).choose k : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
  rw [div_mul_eq_mul_div, div_eq_div_iff hden1 hden2]
  rw [hcast]
  ring

/-! ### Non-vanishing of quadratic Fibonacci and Lucas denominators -/

private lemma not_sq_eq_five_mul_sq_of_ne_zero {a b : ℤ} (hb : b ≠ 0) : a ^ 2 ≠ 5 * b ^ 2 := by
  intro h
  have h5_irr : Irrational √5 := Nat.Prime.irrational_sqrt (by norm_num)
  have hsq : ((|(a : ℝ) / (b : ℝ)|) : ℝ) ^ 2 = 5 := by
    have hb_r : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hcast : (a : ℝ) ^ 2 = 5 * (b : ℝ) ^ 2 := by exact_mod_cast h
    rw [sq_abs, div_pow, hcast]
    field_simp [hb_r]
  have hsqrt : √5 = |((a : ℚ) / (b : ℚ) : ℝ)| := by
    calc
      √5 = √((|(a : ℝ) / (b : ℝ)|) ^ 2) := by rw [hsq]
      _ = |(a : ℝ) / (b : ℝ)| := Real.sqrt_sq (abs_nonneg _)
      _ = |((a : ℚ) / (b : ℚ) : ℝ)| := by push_cast; rfl
  have hr : √5 = ((|(a : ℚ) / (b : ℚ)| : ℚ) : ℝ) := by
    rw [hsqrt]
    push_cast
    rfl
  exact h5_irr.ne_rat (|(a : ℚ) / (b : ℚ)|) hr

/-- Characterization of when the quadratic Fibonacci denominator
`F_{p+q}^2 + F_p F_{p+q} L_q + (-1)^q F_p^2` vanishes: it equals `0` iff `p = 0 ∧ q = 0`. -/
theorem fib_quad_denom_eq_zero_iff (p q : ℤ) :
    Int.fib (p + q) ^ 2 + Int.fib p * Int.fib (p + q) * Int.lucas q +
        (-1 : ℤ) ^ q.natAbs * Int.fib p ^ 2 = 0 ↔
      p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hnorm := Int.lucas_sq_sub_five_mul_fib_sq q
    have hsq : (2 * Int.fib (p + q) + Int.fib p * Int.lucas q) ^ 2 =
        5 * (Int.fib p * Int.fib q) ^ 2 := by
      linear_combination 4 * h + Int.fib p ^ 2 * hnorm
    by_cases hfp : Int.fib p = 0
    · have hp0 : p = 0 := Int.fib_eq_zero.mp hfp
      subst hp0
      simp only [zero_add, Int.fib_zero, zero_mul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at h
      have hfq0 : Int.fib q = 0 := sq_eq_zero_iff.mp h
      exact ⟨rfl, Int.fib_eq_zero.mp hfq0⟩
    · by_cases hfq : Int.fib q = 0
      · have hq0 : q = 0 := Int.fib_eq_zero.mp hfq
        subst hq0
        simp only [add_zero, Int.lucas_zero, mul_two, Int.natAbs_zero, pow_zero, one_mul] at h
        have hsum : Int.fib p ^ 2 = 0 := by nlinarith [sq_nonneg (Int.fib p)]
        have hf0 : Int.fib p = 0 := sq_eq_zero_iff.mp hsum
        exact absurd hf0 hfp
      · exfalso
        exact not_sq_eq_five_mul_sq_of_ne_zero (mul_ne_zero hfp hfq) hsq
  · rintro ⟨rfl, rfl⟩
    simp

/-- The quadratic Lucas denominator `L_{p+q}^2 + L_p L_{p+q} L_q + (-1)^q L_p^2` never vanishes
for any integers `p q : ℤ`. -/
theorem lucas_quad_denom_ne_zero (p q : ℤ) :
    Int.lucas (p + q) ^ 2 + Int.lucas p * Int.lucas (p + q) * Int.lucas q +
        (-1 : ℤ) ^ q.natAbs * Int.lucas p ^ 2 ≠ 0 := by
  intro h
  have hnorm := Int.lucas_sq_sub_five_mul_fib_sq q
  have hsq : (2 * Int.lucas (p + q) + Int.lucas p * Int.lucas q) ^ 2 =
      5 * (Int.lucas p * Int.fib q) ^ 2 := by
    linear_combination 4 * h + Int.lucas p ^ 2 * hnorm
  by_cases hfq : Int.fib q = 0
  · have hq0 : q = 0 := Int.fib_eq_zero.mp hfq
    subst hq0
    simp only [add_zero, Int.lucas_zero, mul_two, Int.natAbs_zero, pow_zero, one_mul] at h
    have hL : Int.lucas p ^ 2 = 0 := by nlinarith [sq_nonneg (Int.lucas p)]
    have hp0 : Int.lucas p = 0 := sq_eq_zero_iff.mp hL
    exact Int.lucas_ne_zero p hp0
  · exact not_sq_eq_five_mul_sq_of_ne_zero (mul_ne_zero (Int.lucas_ne_zero p) hfq) hsq

end Papers.arxiv_2308_04567
