module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli
import Papers.arxiv_2311_07610.TrigModFive
import TauCeti.NumberTheory.ZetaValues

/-!
# Odd Bernoulli Polynomial Generating Series Modulo 5

Lean 4 formalization (under standard Lean axioms) of the Bernoulli polynomial infinite series
identities, Raabe consequences, and modulo-5 trigonometric series from Section 5 of Kunle Adegoke,
Robert Frontczak, and Taras Goy, *Fibonacci sums modulo 5* (`arXiv:2311.07610v1`), expressed in
terms of `bernoulliFun`, `Polynomial.bernoulli`, `Real.goldenRatio` ($\alpha = (1 + \sqrt{5}) / 2$),
and `Real.goldenConj` ($\beta = (1 - \sqrt{5}) / 2$).

## Main declarations (in namespace `Papers.arxiv_2311_07610`)

- **Rational and real odd Bernoulli polynomial evaluations**:
  - `bernoulli_odd_eval_two_eq_mul_add`, `bernoulliFun_odd_two_eq_mul_add`
  - `bernoulli_odd_eval_three_div_two`, `bernoulliFun_odd_three_div_two`
- **Leeming sine-quotient generating series (`|t| < π`)**:
  - `hasSum_bernoulliFun_odd_eq_sin_div_sin`, `tsum_bernoulliFun_odd_eq_sin_div_sin`
  - `hasSum_bernoulliFun_odd_mul_sin`, `tsum_bernoulliFun_odd_pow_mul_sin`
  - `summable_bernoulliFun_odd_pow`
- **Modulo-5 odd Bernoulli polynomial series at `t = π / 5`**:
  - `hasSum_bernoulliFun_five_mul_div_two_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_pi_div_five`
  - `hasSum_bernoulliFun_five_mul_div_two_add_half_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_half_pi_div_five`
  - `hasSum_bernoulliFun_five_mul_div_two_add_one_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_one_pi_div_five`
  - `hasSum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five`
  - `hasSum_bernoulliFun_five_mul_div_two_add_two_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_two_pi_div_five`
- **Special `m = 0` series and cosine-tail evaluations**:
  - `hasSum_bernoulliFun_three_div_two_pi_div_five`,
    `tsum_bernoulliFun_three_div_two_pi_div_five`
  - `hasSum_bernoulliFun_two_pi_div_five`, `tsum_bernoulliFun_two_pi_div_five`
  - `hasSum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub`,
    `tsum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub`,
    `hasSum_two_pow_four_mul_bernoulliFun_three_div_two`,
    `tsum_two_pow_four_mul_bernoulliFun_three_div_two`
  - `hasSum_pi_div_five_even_eq_goldenRatio_div_two_sub_one`,
    `tsum_pi_div_five_even_eq_goldenRatio_div_two_sub_one`,
    `hasSum_pi_div_five_even_eq_neg_goldenConj_sq_div_two`,
    `tsum_pi_div_five_even_eq_neg_goldenConj_sq_div_two`
  - `hasSum_two_pow_pi_div_five_even`, `tsum_two_pow_pi_div_five_even`
- **Modulo-5 odd Bernoulli polynomial series at `t = 3π / 5` and statement discrepancy**:
  - `hasSum_bernoulliFun_five_mul_div_two_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_three_pi_div_five`
  - `hasSum_bernoulliFun_five_mul_div_two_add_half_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_half_three_pi_div_five`
  - `hasSum_bernoulliFun_five_mul_div_two_add_one_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_one_three_pi_div_five`
  - `hasSum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five`
  - `not_series2_ber2_without_nine_pow`,
    `hasSum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five`
  - `hasSum_bernoulliFun_three_div_two_three_pi_div_five`,
    `tsum_bernoulliFun_three_div_two_three_pi_div_five`,
    `hasSum_bernoulliFun_two_three_pi_div_five`,
    `tsum_bernoulliFun_two_three_pi_div_five`

## Source correspondence

- `arXiv:2311.07610v1`, Section 5 (declarations in `Papers.arxiv_2311_07610`):
  - Leeming sine-quotient generating series:
    `hasSum_bernoulliFun_odd_eq_sin_div_sin`, `tsum_bernoulliFun_odd_eq_sin_div_sin`,
    `hasSum_bernoulliFun_odd_mul_sin`, `tsum_bernoulliFun_odd_pow_mul_sin`,
    `summable_bernoulliFun_odd_pow`.
  - First theorem of Section 5:
    `hasSum_bernoulliFun_five_mul_div_two_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_pi_div_five`,
    `hasSum_bernoulliFun_five_mul_div_two_add_half_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_half_pi_div_five`,
    `hasSum_bernoulliFun_five_mul_div_two_add_one_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_one_pi_div_five`,
    `hasSum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five`,
    `hasSum_bernoulliFun_five_mul_div_two_add_two_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_two_pi_div_five`.
  - Special $m = 0$ evaluations, Raabe identity, and even cosine-tail consequences:
    `hasSum_bernoulliFun_three_div_two_pi_div_five`,
    `tsum_bernoulliFun_three_div_two_pi_div_five`,
    `hasSum_bernoulliFun_two_pi_div_five`, `tsum_bernoulliFun_two_pi_div_five`,
    `bernoulli_odd_eval_two_eq_mul_add`, `bernoulliFun_odd_two_eq_mul_add`,
    `hasSum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub`,
    `tsum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub`,
    `hasSum_two_pow_four_mul_bernoulliFun_three_div_two`,
    `tsum_two_pow_four_mul_bernoulliFun_three_div_two`,
    `bernoulli_odd_eval_three_div_two`, `bernoulliFun_odd_three_div_two`,
    `hasSum_pi_div_five_even_eq_goldenRatio_div_two_sub_one`,
    `tsum_pi_div_five_even_eq_goldenRatio_div_two_sub_one`,
    `hasSum_pi_div_five_even_eq_neg_goldenConj_sq_div_two`,
    `tsum_pi_div_five_even_eq_neg_goldenConj_sq_div_two`,
    `hasSum_two_pow_pi_div_five_even`, `tsum_two_pow_pi_div_five_even`.
  - Second theorem of Section 5 and $m = 0$
    specializations:
    `hasSum_bernoulliFun_five_mul_div_two_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_three_pi_div_five`,
    `hasSum_bernoulliFun_five_mul_div_two_add_half_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_half_three_pi_div_five`,
    `hasSum_bernoulliFun_five_mul_div_two_add_one_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_one_three_pi_div_five`,
    `hasSum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five`,
    `not_series2_ber2_without_nine_pow`,
    `hasSum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five`,
    `tsum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five`,
    `hasSum_bernoulliFun_three_div_two_three_pi_div_five`,
    `tsum_bernoulliFun_three_div_two_three_pi_div_five`,
    `hasSum_bernoulliFun_two_three_pi_div_five`,
    `tsum_bernoulliFun_two_three_pi_div_five`.

## Formalization Notes

- In `\label{series2_ber2}` (Section 5, second theorem, fifth display), the factor $9^k$ in
  $9^k \pi^{2k} / 25^k$ (corresponding to $t = 3\pi / 5$, and present in the companion $m = 0$
  specialization immediately following the theorem) is omitted in the printed display. Without
  $9^k$, the left-hand side coincides with `\label{series2_ber}` and evaluates to $(-1)^m \alpha$
  rather than $(-1)^m \beta$ (`not_series2_ber2_without_nine_pow`); the intended identity with
  $9^k \pi^{2k} / 25^k$ holds unconditionally
  (`hasSum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five`,
  `tsum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five`).
- In `\label{sin/sin}`, the quotient $\sin(xt) / \sin t$ has a removable singularity at $t = 0$:
  for $t \ne 0$ with $|t| < \pi$ the series sums directly to $\sin(xt) / \sin t$
  (`hasSum_bernoulliFun_odd_eq_sin_div_sin`), while the cleared-denominator form and summability
  hold across the entire open interval $|t| < \pi$ including $t = 0$
  (`hasSum_bernoulliFun_odd_mul_sin`, `summable_bernoulliFun_odd_pow`).
- In the first display of both Section 5 theorems, $(-1)^{m-1}$ for non-negative integer $m$ uses
  signed integer subtraction `((m : ℤ) - 1)` so that $m = 0$ evaluates to $(-1)^{-1} = -1$.
-/

public section

namespace Papers.arxiv_2311_07610

/-- Raabe duplication relation for odd Bernoulli polynomials at $2 \in \mathbb{Q}$:
$B_{2k+1}(2) = 2^{2k} (B_{2k+1}(1) + B_{2k+1}(3/2))$. -/
theorem bernoulli_odd_eval_two_eq_mul_add (k : ℕ) :
    (Polynomial.bernoulli (2 * k + 1)).eval (2 : ℚ) =
      (2 : ℚ) ^ (2 * k) *
        ((Polynomial.bernoulli (2 * k + 1)).eval 1 +
          (Polynomial.bernoulli (2 * k + 1)).eval (3 / 2)) := by
  have hraabe := Polynomial.bernoulli_eval_raabe (2 * k + 1) 2 (by positivity) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hraabe
  have hexp : (1 : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = -((2 * k : ℕ) : ℤ) := by omega
  simp only [hexp, zpow_neg, zpow_natCast, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hraabe
  rw [show (1 : ℚ) + 0 / 2 = 1 by norm_num, show (1 : ℚ) + 1 / 2 = 3 / 2 by norm_num,
    mul_one] at hraabe
  have hpow0 : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
  rw [eq_inv_mul_iff_mul_eq₀ hpow0] at hraabe
  linarith

/-- Explicit evaluation of odd Bernoulli polynomials at $3 / 2 \in \mathbb{Q}$:
$B_{2k+1}(3 / 2) = (2k + 1) / 2^{2k}$. -/
theorem bernoulli_odd_eval_three_div_two (k : ℕ) :
    (Polynomial.bernoulli (2 * k + 1)).eval (3 / 2 : ℚ) =
      ((2 * k + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (2 * k) := by
  have hrefl := Polynomial.bernoulli_eval_one_sub (2 * k + 1) (1 / 2 : ℚ)
  norm_num [pow_add, pow_mul] at hrefl
  have hhalf : (Polynomial.bernoulli (2 * k + 1)).eval (1 / 2 : ℚ) = 0 := by linarith
  have hshift := Polynomial.bernoulli_eval_one_add (2 * k + 1) (1 / 2 : ℚ)
  rw [show (1 : ℚ) + 1 / 2 = 3 / 2 by norm_num, hhalf, zero_add, Nat.add_sub_cancel] at hshift
  rw [hshift, one_div, inv_pow, div_eq_mul_inv]


private lemma sin_ne_zero_of_ne_zero_of_abs_lt_pi {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < Real.pi) :
    Real.sin t ≠ 0 := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hpos' : 0 < -t := neg_pos.mpr hneg
    have hsin : 0 < Real.sin (-t) := Real.sin_pos_of_pos_of_lt_pi hpos' (by linarith [abs_lt.mp ht])
    rw [Real.sin_neg] at hsin
    linarith
  · exact absurd rfl ht0
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp ht).2).ne'

private lemma bernoulliGenKernel_two_mul_I_im (x : ℝ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < Real.pi) :
    (Bernoulli.bernoulliGenKernel (((1 + x) / 2 : ℝ) : ℂ) (2 * Complex.I * (t : ℂ))).im =
      t * Real.sin (x * t) / Real.sin t := by
  set z : ℂ := 2 * Complex.I * (t : ℂ)
  have hz0 : z ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht0)
  have hexp_sub : Complex.exp z - 1 =
      Complex.exp ((t : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin t : ℂ)) := by
    have hprod : Complex.exp ((t : ℂ) * Complex.I) *
        (Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((-(t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp z - 1 := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (t : ℂ) * Complex.I + (t : ℂ) * Complex.I = z := by dsimp [z]; ring
      have h2 : (t : ℂ) * Complex.I + (-(t : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [h1, h2, Complex.exp_zero]
    rw [← hprod]
    congr 1
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hexp_num : Complex.exp ((((1 + x) / 2 : ℝ) : ℂ) * z) =
      Complex.exp ((t : ℂ) * Complex.I) *
        ((Real.cos (x * t) : ℂ) + (Real.sin (x * t) : ℂ) * Complex.I) := by
    have harg : (((1 + x) / 2 : ℝ) : ℂ) * z =
        (t : ℂ) * Complex.I + ((x * t : ℝ) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_mul_I ((x * t : ℝ) : ℂ), ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hexp_ne : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h2I_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsin_ne : (Real.sin t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_ne_zero_of_ne_zero_of_abs_lt_pi ht0 ht)
  have hval : Bernoulli.bernoulliGenKernel (((1 + x) / 2 : ℝ) : ℂ) z =
      ((t * Real.cos (x * t) / Real.sin t : ℝ) : ℂ) +
        ((t * Real.sin (x * t) / Real.sin t : ℝ) : ℂ) * Complex.I := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero _ hz0, hexp_num, hexp_sub]
    dsimp [z]
    push_cast
    field_simp [hexp_ne, h2I_ne, hsin_ne]
  rw [hval, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

/-- Leeming's odd Bernoulli polynomial generating series on $0 < |t| < \pi$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} B_{2k+1}\!\left(\frac{1 + x}{2}\right) t^{2k}
= \frac{\sin(xt)}{\sin t}$. -/
theorem hasSum_bernoulliFun_odd_eq_sin_div_sin (x : ℝ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < Real.pi) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        bernoulliFun (2 * k + 1) ((1 + x) / 2) * t ^ (2 * k))
      (Real.sin (x * t) / Real.sin t) := by
  set y : ℝ := (1 + x) / 2
  set z : ℂ := 2 * Complex.I * (t : ℂ)
  have hz : ‖z‖ < 2 * Real.pi := by
    dsimp [z]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    linarith
  have hgen := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (y : ℂ) hz
  have him : HasSum
      (fun n : ℕ ↦
        (Polynomial.aeval (y : ℂ) (Polynomial.bernoulli n) * z ^ n / (n.factorial : ℂ)).im)
      (t * Real.sin (x * t) / Real.sin t) := by
    rw [← bernoulliGenKernel_two_mul_I_im x ht0 ht]
    exact Complex.imCLM.hasSum hgen
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by dsimp at hab; omega
  have heven : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1) →
      (Polynomial.aeval (y : ℂ) (Polynomial.bernoulli n) * z ^ n / (n.factorial : ℂ)).im = 0 := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [← ofReal_bernoulliFun_eq_aeval]
      have hz_even : z ^ (2 * k) = (((-1 : ℝ) ^ k * (2 * t) ^ (2 * k) : ℝ) : ℂ) := by
        dsimp [z]
        rw [mul_pow, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
        push_cast
        ring
      have hreal : (bernoulliFun (2 * k) y : ℂ) * z ^ (2 * k) / (((2 * k).factorial : ℕ) : ℂ) =
          ((bernoulliFun (2 * k) y * ((-1 : ℝ) ^ k * (2 * t) ^ (2 * k)) /
            ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
        rw [hz_even]; push_cast; rfl
      rw [hreal, Complex.ofReal_im]
    · exact absurd ⟨k, rfl⟩ hn
  have hodd := (hinj.hasSum_iff heven).mpr him
  have hodd_term : ∀ k : ℕ,
      (Polynomial.aeval (y : ℂ) (Polynomial.bernoulli (2 * k + 1)) * z ^ (2 * k + 1) /
        (((2 * k + 1).factorial : ℕ) : ℂ)).im =
        (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
          bernoulliFun (2 * k + 1) y * t ^ (2 * k + 1) := fun k ↦ by
    rw [← ofReal_bernoulliFun_eq_aeval]
    have hz_odd : z ^ (2 * k + 1) =
        (((-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) * t ^ (2 * k + 1) : ℝ) : ℂ) * Complex.I := by
      dsimp [z]
      rw [pow_succ, mul_pow, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
      push_cast
      ring
    have hval : (bernoulliFun (2 * k + 1) y : ℂ) * z ^ (2 * k + 1) /
        (((2 * k + 1).factorial : ℕ) : ℂ) =
        (((-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
          bernoulliFun (2 * k + 1) y * t ^ (2 * k + 1) : ℝ) : ℂ) * Complex.I := by
      rw [hz_odd]; push_cast; ring
    rw [hval, Complex.mul_I_im, Complex.ofReal_re]
  have hmul := (hodd.congr_fun fun k ↦ (hodd_term k).symm).mul_right t⁻¹
  have hrhs : t * Real.sin (x * t) / Real.sin t * t⁻¹ = Real.sin (x * t) / Real.sin t := by
    field_simp [ht0]
  rw [hrhs] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [pow_succ t (2 * k), ← mul_assoc _ (t ^ (2 * k)) t, mul_inv_cancel_right₀ ht0]

/-- `tsum` form of Leeming's odd Bernoulli polynomial generating series for $t \ne 0$ with
$|t| < \pi$. -/
theorem tsum_bernoulliFun_odd_eq_sin_div_sin (x : ℝ) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < Real.pi) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        bernoulliFun (2 * k + 1) ((1 + x) / 2) * t ^ (2 * k)) =
      Real.sin (x * t) / Real.sin t :=
  (hasSum_bernoulliFun_odd_eq_sin_div_sin x ht0 ht).tsum_eq

/-- Cleared-denominator form of Leeming's odd Bernoulli polynomial generating series, valid across
all $|t| < \pi$ including $t = 0$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} B_{2k+1}\!\left(\frac{1 + x}{2}\right) t^{2k}
\sin t = \sin(xt)$. -/
theorem hasSum_bernoulliFun_odd_mul_sin (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        bernoulliFun (2 * k + 1) ((1 + x) / 2) * t ^ (2 * k) * Real.sin t)
      (Real.sin (x * t)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have h := (hasSum_bernoulliFun_odd_eq_sin_div_sin x ht0 ht).mul_right (Real.sin t)
    rwa [div_mul_cancel₀ _ (sin_ne_zero_of_ne_zero_of_abs_lt_pi ht0 ht)] at h

/-- Summability of Leeming's odd Bernoulli polynomial generating series across the entire open
interval $|t| < \pi$ (including $t = 0$). -/
theorem summable_bernoulliFun_odd_pow (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
      bernoulliFun (2 * k + 1) ((1 + x) / 2) * t ^ (2 * k)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    simp [zero_pow (by omega : 2 * k ≠ 0)]
  · exact (hasSum_bernoulliFun_odd_eq_sin_div_sin x ht0 ht).summable

/-- Cleared-denominator `tsum` form of Leeming's odd Bernoulli polynomial generating series across
all $|t| < \pi$ (including $t = 0$). -/
theorem tsum_bernoulliFun_odd_pow_mul_sin (x : ℝ) {t : ℝ} (ht : |t| < Real.pi) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        bernoulliFun (2 * k + 1) ((1 + x) / 2) * t ^ (2 * k)) * Real.sin t =
      Real.sin (x * t) := by
  rw [← tsum_mul_right]
  exact (hasSum_bernoulliFun_odd_mul_sin x ht).tsum_eq

private lemma hasSum_bernoulliFun_pi_div_five_aux (n : ℤ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) ((1 + (n : ℝ)) / 2))
      (if n % 5 = 0 then 0
       else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5)
       else (-1 : ℝ) ^ (n / 5) * Real.goldenRatio) := by
  have ht0 : Real.pi / 5 ≠ 0 := by positivity
  have ht : |Real.pi / 5| < Real.pi := by
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  have hleem := hasSum_bernoulliFun_odd_eq_sin_div_sin (n : ℝ) ht0 ht
  rw [show (n : ℝ) * (Real.pi / 5) = (n : ℝ) * Real.pi / 5 by ring,
    sin_intCast_mul_pi_div_five_div_sin] at hleem
  refine hleem.congr_fun fun k ↦ ?_
  have hpow : (Real.pi / 5) ^ (2 * k) = Real.pi ^ (2 * k) / 25 ^ k := by
    rw [div_pow, pow_mul 5 2 k]
    norm_num
  rw [hpow]
  ring

private lemma hasSum_bernoulliFun_three_pi_div_five_aux (n : ℤ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) ((1 + (n : ℝ)) / 2))
      (if n % 5 = 0 then 0
       else if n % 5 = 1 ∨ n % 5 = 4 then (-1 : ℝ) ^ (n / 5)
       else (-1 : ℝ) ^ (n / 5) * Real.goldenConj) := by
  have ht0 : 3 * Real.pi / 5 ≠ 0 := by positivity
  have ht : |3 * Real.pi / 5| < Real.pi := by
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  have hleem := hasSum_bernoulliFun_odd_eq_sin_div_sin (n : ℝ) ht0 ht
  rw [show (n : ℝ) * (3 * Real.pi / 5) = 3 * (n : ℝ) * Real.pi / 5 by ring,
    sin_three_mul_intCast_mul_pi_div_five_div_sin] at hleem
  refine hleem.congr_fun fun k ↦ ?_
  have hpow : (3 * Real.pi / 5) ^ (2 * k) = 9 ^ k * Real.pi ^ (2 * k) / 25 ^ k := by
    rw [div_pow, mul_pow, pow_mul 3 2 k, pow_mul 5 2 k]
    norm_num
  rw [hpow]
  ring

/-- Odd Bernoulli polynomial series at $5m / 2$ with $t = \pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(5m / 2)
= (-1)^{m - 1}$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2))
      ((-1 : ℝ) ^ ((m : ℤ) - 1)) := by
  have h := hasSum_bernoulliFun_pi_div_five_aux (5 * (m : ℤ) - 1)
  have hmod : (5 * (m : ℤ) - 1) % 5 = 4 := by omega
  have hdiv : (5 * (m : ℤ) - 1) / 5 = (m : ℤ) - 1 := by omega
  have harg : (1 + ((5 * (m : ℤ) - 1 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 := by push_cast; ring
  simpa [hmod, hdiv, harg] using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2$ with $t = \pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2)) =
      (-1 : ℝ) ^ ((m : ℤ) - 1) :=
  (hasSum_bernoulliFun_five_mul_div_two_pi_div_five m).tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2 + 1 / 2$ with $t = \pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(5m / 2 + 1 / 2)
= 0$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_half_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1 / 2))
      0 := by
  have h := (hasSum_bernoulliFun_pi_div_five_aux (5 * (m : ℤ))).mul_left (1 / 2 : ℝ)
  have hmod : (5 * (m : ℤ)) % 5 = 0 := by omega
  have harg : (1 + ((5 * (m : ℤ) : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
  rw [hmod, ite_eq_left rfl, mul_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [harg, pow_succ (2 : ℝ) (2 * k)]
  ring

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 1 / 2$ with
$t = \pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_add_half_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1 / 2)) =
      0 :=
  (hasSum_bernoulliFun_five_mul_div_two_add_half_pi_div_five m).tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2 + 1$ with $t = \pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(5m / 2 + 1)
= (-1)^m$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_one_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1))
      ((-1 : ℝ) ^ m) := by
  have h := hasSum_bernoulliFun_pi_div_five_aux (5 * (m : ℤ) + 1)
  have hmod : (5 * (m : ℤ) + 1) % 5 = 1 := by omega
  have hdiv : (5 * (m : ℤ) + 1) / 5 = (m : ℤ) := by omega
  have harg : (1 + ((5 * (m : ℤ) + 1 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 1 := by push_cast; ring
  rw [hmod, hdiv, harg] at h
  simpa using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 1$ with $t = \pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_add_one_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1)) =
      (-1 : ℝ) ^ m :=
  (hasSum_bernoulliFun_five_mul_div_two_add_one_pi_div_five m).tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2 + 3 / 2$ with $t = \pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(5m / 2 + 3 / 2)
= (-1)^m \varphi$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 3 / 2))
      ((-1 : ℝ) ^ m * Real.goldenRatio) := by
  have h := hasSum_bernoulliFun_pi_div_five_aux (5 * (m : ℤ) + 2)
  have hmod : (5 * (m : ℤ) + 2) % 5 = 2 := by omega
  have hdiv : (5 * (m : ℤ) + 2) / 5 = (m : ℤ) := by omega
  have harg : (1 + ((5 * (m : ℤ) + 2 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 3 / 2 := by
    push_cast; ring
  rw [hmod, hdiv, harg] at h
  simpa using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 3 / 2$ with
$t = \pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 3 / 2)) =
      (-1 : ℝ) ^ m * Real.goldenRatio :=
  (hasSum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five m).tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2 + 2$ with $t = \pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(5m / 2 + 2)
= (-1)^m \varphi$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_two_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 2))
      ((-1 : ℝ) ^ m * Real.goldenRatio) := by
  have h := hasSum_bernoulliFun_pi_div_five_aux (5 * (m : ℤ) + 3)
  have hmod : (5 * (m : ℤ) + 3) % 5 = 3 := by omega
  have hdiv : (5 * (m : ℤ) + 3) / 5 = (m : ℤ) := by omega
  have harg : (1 + ((5 * (m : ℤ) + 3 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 2 := by push_cast; ring
  rw [hmod, hdiv, harg] at h
  simpa using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 2$ with $t = \pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_add_two_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 2)) =
      (-1 : ℝ) ^ m * Real.goldenRatio :=
  (hasSum_bernoulliFun_five_mul_div_two_add_two_pi_div_five m).tsum_eq

/-- Special $m = 0$ series representation of the golden ratio $\varphi$ via $B_{2k+1}(3 / 2)$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(3 / 2)
= \varphi$. -/
theorem hasSum_bernoulliFun_three_div_two_pi_div_five :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (3 / 2))
      Real.goldenRatio := by
  simpa using hasSum_bernoulliFun_five_mul_div_two_add_three_halves_pi_div_five 0

/-- `tsum` form of the $B_{2k+1}(3 / 2)$ series for $\varphi$. -/
theorem tsum_bernoulliFun_three_div_two_pi_div_five :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (3 / 2)) =
      Real.goldenRatio :=
  hasSum_bernoulliFun_three_div_two_pi_div_five.tsum_eq

/-- Special $m = 0$ series representation of the golden ratio $\varphi$ via $B_{2k+1}(2)$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(2) = \varphi$. -/
theorem hasSum_bernoulliFun_two_pi_div_five :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) 2)
      Real.goldenRatio := by
  simpa using hasSum_bernoulliFun_five_mul_div_two_add_two_pi_div_five 0

/-- `tsum` form of the $B_{2k+1}(2)$ series for $\varphi$. -/
theorem tsum_bernoulliFun_two_pi_div_five :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) 2) =
      Real.goldenRatio :=
  hasSum_bernoulliFun_two_pi_div_five.tsum_eq

/-- Raabe duplication relation for real odd Bernoulli polynomial evaluations at $2$:
$B_{2k+1}(2) = 2^{2k} (B_{2k+1}(1) + B_{2k+1}(3 / 2))$. -/
theorem bernoulliFun_odd_two_eq_mul_add (k : ℕ) :
    bernoulliFun (2 * k + 1) 2 =
      (2 : ℝ) ^ (2 * k) * (bernoulliFun (2 * k + 1) 1 + bernoulliFun (2 * k + 1) (3 / 2)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (bernoulli_odd_eval_two_eq_mul_add k)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_add,
    ← TauCeti.bernoulliFun_ratCast] at h
  norm_num at h
  exact h

private lemma goldenRatio_sub_three_eq_sqrt_five_mul_goldenConj :
    Real.goldenRatio - 3 = Real.sqrt 5 * Real.goldenConj := by
  rw [Real.goldenRatio, Real.goldenConj]
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- Shifted Raabe series identity for $B_{2k+1}(3 / 2)$ summing to $\varphi - 3$:
$\sum_{k=1}^\infty (-1)^k \frac{2^{4k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(3 / 2)
= \varphi - 3$. -/
theorem hasSum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (4 * (k + 1) + 1) /
          ((2 * (k + 1) + 1).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1)) *
          bernoulliFun (2 * (k + 1) + 1) (3 / 2))
      (Real.goldenRatio - 3) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_bernoulliFun_two_pi_div_five
  rw [Finset.sum_range_one] at hshift
  have h0 : (-1 : ℝ) ^ 0 * (2 : ℝ) ^ (2 * 0 + 1) / ((2 * 0 + 1).factorial : ℝ) *
      (Real.pi ^ (2 * 0) / 25 ^ 0) * bernoulliFun (2 * 0 + 1) 2 = 3 := by
    simp [bernoulliFun_one]
    norm_num
  rw [h0] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  have hb1 : bernoulliFun (2 * (k + 1) + 1) 1 = 0 := by
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero,
      bernoulli_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega), Rat.cast_zero]
  rw [bernoulliFun_odd_two_eq_mul_add (k + 1), hb1, zero_add]
  have hpow : (2 : ℝ) ^ (4 * (k + 1) + 1) =
      (2 : ℝ) ^ (2 * (k + 1) + 1) * (2 : ℝ) ^ (2 * (k + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  ring

/-- `tsum` form of the shifted $2^{4k+1} B_{2k+1}(3 / 2)$ series equal to $\varphi - 3$. -/
theorem tsum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub :
    (∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (4 * (k + 1) + 1) /
          ((2 * (k + 1) + 1).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1)) *
          bernoulliFun (2 * (k + 1) + 1) (3 / 2)) =
      Real.goldenRatio - 3 :=
  hasSum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub.tsum_eq

/-- Shifted Raabe series identity for $B_{2k+1}(3 / 2)$ summing to $\sqrt{5}\psi$:
$\sum_{k=1}^\infty (-1)^k \frac{2^{4k+1}}{(2k+1)!} \frac{\pi^{2k}}{25^k} B_{2k+1}(3 / 2)
= \sqrt{5}\psi$. -/
theorem hasSum_two_pow_four_mul_bernoulliFun_three_div_two :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (4 * (k + 1) + 1) /
          ((2 * (k + 1) + 1).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1)) *
          bernoulliFun (2 * (k + 1) + 1) (3 / 2))
      (Real.sqrt 5 * Real.goldenConj) := by
  rw [← goldenRatio_sub_three_eq_sqrt_five_mul_goldenConj]
  exact hasSum_two_pow_four_mul_bernoulliFun_three_div_two_eq_sub

/-- `tsum` form of the shifted $2^{4k+1} B_{2k+1}(3 / 2)$ series equal to $\sqrt{5}\psi$. -/
theorem tsum_two_pow_four_mul_bernoulliFun_three_div_two :
    (∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (4 * (k + 1) + 1) /
          ((2 * (k + 1) + 1).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1)) *
          bernoulliFun (2 * (k + 1) + 1) (3 / 2)) =
      Real.sqrt 5 * Real.goldenConj :=
  hasSum_two_pow_four_mul_bernoulliFun_three_div_two.tsum_eq

/-- Explicit evaluation of real odd Bernoulli polynomials at $3 / 2$:
$B_{2k+1}(3 / 2) = (2k + 1) / 2^{2k}$. -/
theorem bernoulliFun_odd_three_div_two (k : ℕ) :
    bernoulliFun (2 * k + 1) (3 / 2) = ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * k) := by
  rw [show (3 / 2 : ℝ) = ((3 / 2 : ℚ) : ℝ) by norm_num, TauCeti.bernoulliFun_ratCast,
    bernoulli_odd_eval_three_div_two]
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

/-- Even-power Taylor tail $\sum_{k=1}^\infty \frac{(-1)^k}{(2k)!} \frac{\pi^{2k}}{25^k}
= \varphi / 2 - 1$. -/
theorem hasSum_pi_div_five_even_eq_goldenRatio_div_two_sub_one :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1)))
      (Real.goldenRatio / 2 - 1) := by
  have hhalf := hasSum_bernoulliFun_three_div_two_pi_div_five.mul_left (1 / 2 : ℝ)
  have hcongr : HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * (Real.pi ^ (2 * k) / 25 ^ k))
      (Real.goldenRatio / 2) := by
    rw [show Real.goldenRatio / 2 = 1 / 2 * Real.goldenRatio by ring]
    refine hhalf.congr_fun fun k ↦ ?_
    rw [bernoulliFun_odd_three_div_two k, Nat.factorial_succ (2 * k), pow_succ (2 : ℝ) (2 * k)]
    have hk0 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2k : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    have hfac : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [hk0, h2k, hfac]
  have hshift := (hasSum_nat_add_iff' 1).mpr hcongr
  rw [Finset.sum_range_one] at hshift
  simpa using hshift

/-- `tsum` form of $\sum_{k=1}^\infty \frac{(-1)^k}{(2k)!} \frac{\pi^{2k}}{25^k}
= \varphi / 2 - 1$. -/
theorem tsum_pi_div_five_even_eq_goldenRatio_div_two_sub_one :
    (∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1))) =
      Real.goldenRatio / 2 - 1 :=
  hasSum_pi_div_five_even_eq_goldenRatio_div_two_sub_one.tsum_eq

/-- Even-power Taylor tail $\sum_{k=1}^\infty \frac{(-1)^k}{(2k)!} \frac{\pi^{2k}}{25^k}
= -\psi^2 / 2$. -/
theorem hasSum_pi_div_five_even_eq_neg_goldenConj_sq_div_two :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1)))
      (-Real.goldenConj ^ 2 / 2) := by
  have hrhs : Real.goldenRatio / 2 - 1 = -Real.goldenConj ^ 2 / 2 := by
    linarith [Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]
  rw [← hrhs]
  exact hasSum_pi_div_five_even_eq_goldenRatio_div_two_sub_one

/-- `tsum` form of $\sum_{k=1}^\infty \frac{(-1)^k}{(2k)!} \frac{\pi^{2k}}{25^k} = -\psi^2 / 2$. -/
theorem tsum_pi_div_five_even_eq_neg_goldenConj_sq_div_two :
    (∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) / ((2 * (k + 1)).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1))) =
      -Real.goldenConj ^ 2 / 2 :=
  hasSum_pi_div_five_even_eq_neg_goldenConj_sq_div_two.tsum_eq

/-- Even-power Taylor tail $\sum_{k=1}^\infty (-1)^k \frac{2^{2k+1}}{(2k)!} \frac{\pi^{2k}}{25^k}
= \sqrt{5}\psi$. -/
theorem hasSum_two_pow_pi_div_five_even :
    HasSum (fun k : ℕ ↦
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k + 1) + 1) / ((2 * (k + 1)).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1)))
      (Real.sqrt 5 * Real.goldenConj) := by
  refine hasSum_two_pow_four_mul_bernoulliFun_three_div_two.congr_fun fun k ↦ ?_
  rw [bernoulliFun_odd_three_div_two (k + 1), Nat.factorial_succ (2 * (k + 1))]
  have hpow : (2 : ℝ) ^ (4 * (k + 1) + 1) =
      (2 : ℝ) ^ (2 * (k + 1) + 1) * (2 : ℝ) ^ (2 * (k + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have hk0 : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ (2 * (k + 1)) ≠ 0 := by positivity
  have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hpow]
  push_cast
  field_simp [hk0, h2k, hfac]

/-- `tsum` form of $\sum_{k=1}^\infty (-1)^k \frac{2^{2k+1}}{(2k)!} \frac{\pi^{2k}}{25^k}
= \sqrt{5}\psi$. -/
theorem tsum_two_pow_pi_div_five_even :
    (∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k + 1) + 1) / ((2 * (k + 1)).factorial : ℝ) *
          (Real.pi ^ (2 * (k + 1)) / 25 ^ (k + 1))) =
      Real.sqrt 5 * Real.goldenConj :=
  hasSum_two_pow_pi_div_five_even.tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2$ with $t = 3\pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{9^k \pi^{2k}}{25^k} B_{2k+1}(5m / 2)
= (-1)^{m - 1}$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_three_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2))
      ((-1 : ℝ) ^ ((m : ℤ) - 1)) := by
  have h := hasSum_bernoulliFun_three_pi_div_five_aux (5 * (m : ℤ) - 1)
  have hmod : (5 * (m : ℤ) - 1) % 5 = 4 := by omega
  have hdiv : (5 * (m : ℤ) - 1) / 5 = (m : ℤ) - 1 := by omega
  have harg : (1 + ((5 * (m : ℤ) - 1 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 := by push_cast; ring
  simpa [hmod, hdiv, harg] using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2$ with $t = 3\pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_three_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2)) =
      (-1 : ℝ) ^ ((m : ℤ) - 1) :=
  (hasSum_bernoulliFun_five_mul_div_two_three_pi_div_five m).tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2 + 1 / 2$ with $t = 3\pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k}}{(2k+1)!} \frac{9^k \pi^{2k}}{25^k} B_{2k+1}(5m / 2 + 1 / 2)
= 0$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_half_three_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) *
        bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1 / 2))
      0 := by
  have h := (hasSum_bernoulliFun_three_pi_div_five_aux (5 * (m : ℤ))).mul_left (1 / 2 : ℝ)
  have hmod : (5 * (m : ℤ)) % 5 = 0 := by omega
  have harg : (1 + ((5 * (m : ℤ) : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
  rw [hmod, ite_eq_left rfl, mul_zero] at h
  refine h.congr_fun fun k ↦ ?_
  rw [harg, pow_succ (2 : ℝ) (2 * k)]
  ring

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 1 / 2$ with
$t = 3\pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_add_half_three_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) *
        bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1 / 2)) =
      0 :=
  (hasSum_bernoulliFun_five_mul_div_two_add_half_three_pi_div_five m).tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2 + 1$ with $t = 3\pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{9^k \pi^{2k}}{25^k} B_{2k+1}(5m / 2 + 1)
= (-1)^m$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_one_three_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1))
      ((-1 : ℝ) ^ m) := by
  have h := hasSum_bernoulliFun_three_pi_div_five_aux (5 * (m : ℤ) + 1)
  have hmod : (5 * (m : ℤ) + 1) % 5 = 1 := by omega
  have hdiv : (5 * (m : ℤ) + 1) / 5 = (m : ℤ) := by omega
  have harg : (1 + ((5 * (m : ℤ) + 1 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 1 := by push_cast; ring
  rw [hmod, hdiv, harg] at h
  simpa using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 1$ with $t = 3\pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_add_one_three_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 1)) =
      (-1 : ℝ) ^ m :=
  (hasSum_bernoulliFun_five_mul_div_two_add_one_three_pi_div_five m).tsum_eq

/-- Odd Bernoulli polynomial series at $5m / 2 + 3 / 2$ with $t = 3\pi / 5$ for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{9^k \pi^{2k}}{25^k}
B_{2k+1}(5m / 2 + 3 / 2) = (-1)^m \psi$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) *
        bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 3 / 2))
      ((-1 : ℝ) ^ m * Real.goldenConj) := by
  have h := hasSum_bernoulliFun_three_pi_div_five_aux (5 * (m : ℤ) + 2)
  have hmod : (5 * (m : ℤ) + 2) % 5 = 2 := by omega
  have hdiv : (5 * (m : ℤ) + 2) / 5 = (m : ℤ) := by omega
  have harg : (1 + ((5 * (m : ℤ) + 2 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 3 / 2 := by
    push_cast; ring
  rw [hmod, hdiv, harg] at h
  simpa using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 3 / 2$ with
$t = 3\pi / 5$. -/
theorem tsum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) *
        bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 3 / 2)) =
      (-1 : ℝ) ^ m * Real.goldenConj :=
  (hasSum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five m).tsum_eq

/-- Without the $9^k$ factor in $\pi^{2k} / 25^k$, the series at $5m / 2 + 2$ does not equal
$(-1)^m \psi$ for all $m \in \mathbb{N}$: at $m = 0$ it evaluates to $\varphi \ne \psi$. -/
theorem not_series2_ber2_without_nine_pow :
    ¬ ∀ m : ℕ,
      (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
          (Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 2)) =
        (-1 : ℝ) ^ m * Real.goldenConj := by
  intro h
  have h0 := h 0
  norm_num at h0
  rw [tsum_bernoulliFun_two_pi_div_five] at h0
  linarith [Real.goldenConj_neg, Real.goldenRatio_pos]

/-- Odd Bernoulli polynomial series at $5m / 2 + 2$ with $t = 3\pi / 5$ (including the $9^k$
factor) for $m \in \mathbb{N}$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{9^k \pi^{2k}}{25^k} B_{2k+1}(5m / 2 + 2)
= (-1)^m \psi$. -/
theorem hasSum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five (m : ℕ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 2))
      ((-1 : ℝ) ^ m * Real.goldenConj) := by
  have h := hasSum_bernoulliFun_three_pi_div_five_aux (5 * (m : ℤ) + 3)
  have hmod : (5 * (m : ℤ) + 3) % 5 = 3 := by omega
  have hdiv : (5 * (m : ℤ) + 3) / 5 = (m : ℤ) := by omega
  have harg : (1 + ((5 * (m : ℤ) + 3 : ℤ) : ℝ)) / 2 = 5 * (m : ℝ) / 2 + 2 := by push_cast; ring
  rw [hmod, hdiv, harg] at h
  simpa using h

/-- `tsum` evaluation of the odd Bernoulli polynomial series at $5m / 2 + 2$ with $t = 3\pi / 5$
(including the $9^k$ factor). -/
theorem tsum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five (m : ℕ) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (5 * (m : ℝ) / 2 + 2)) =
      (-1 : ℝ) ^ m * Real.goldenConj :=
  (hasSum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five m).tsum_eq

/-- Special $m = 0$ series representation of the golden ratio conjugate $\psi$ via $B_{2k+1}(3 / 2)$
at $t = 3\pi / 5$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{9^k \pi^{2k}}{25^k} B_{2k+1}(3 / 2)
= \psi$. -/
theorem hasSum_bernoulliFun_three_div_two_three_pi_div_five :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (3 / 2))
      Real.goldenConj := by
  simpa using hasSum_bernoulliFun_five_mul_div_two_add_three_halves_three_pi_div_five 0

/-- `tsum` form of the $B_{2k+1}(3 / 2)$ series at $t = 3\pi / 5$ for $\psi$. -/
theorem tsum_bernoulliFun_three_div_two_three_pi_div_five :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) (3 / 2)) =
      Real.goldenConj :=
  hasSum_bernoulliFun_three_div_two_three_pi_div_five.tsum_eq

/-- Special $m = 0$ series representation of the golden ratio conjugate $\psi$ via $B_{2k+1}(2)$ at
$t = 3\pi / 5$:
$\sum_{k=0}^\infty (-1)^k \frac{2^{2k+1}}{(2k+1)!} \frac{9^k \pi^{2k}}{25^k} B_{2k+1}(2) = \psi$. -/
theorem hasSum_bernoulliFun_two_three_pi_div_five :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) 2)
      Real.goldenConj := by
  simpa using hasSum_bernoulliFun_five_mul_div_two_add_two_three_pi_div_five 0

/-- `tsum` form of the $B_{2k+1}(2)$ series at $t = 3\pi / 5$ for $\psi$. -/
theorem tsum_bernoulliFun_two_three_pi_div_five :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (2 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) *
        (9 ^ k * Real.pi ^ (2 * k) / 25 ^ k) * bernoulliFun (2 * k + 1) 2) =
      Real.goldenConj :=
  hasSum_bernoulliFun_two_three_pi_div_five.tsum_eq

end Papers.arxiv_2311_07610
