module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Munesh Kumari, Rabiranjan
   Mohanta, Hrishikesh Mahato, "The sequence of higher order Mersenne numbers and associated
   binomial transforms", arXiv:2307.08073, https://arxiv.org/abs/2307.08073. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08073.Defs
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generating Functions, Partial Sums, and Binomial Sums for Higher-Order Mersenne Numbers

This module formalizes the ordinary and exponential generating functions (Theorems 2.13–2.14,
both as formal power series and as convergent real analytic series) and the finite partial-sum
and binomial-sum identities (Theorems 2.17–2.20) from Subsections 2.2 and 2.3 of
*The sequence of higher order Mersenne numbers and associated binomial transforms*
(`arXiv:2307.08073v1`).

## Main declarations

- `Papers.arxiv_2307_08073.higherOrderMersenneOGF`: formal ordinary generating series
  `G(X, k) = ∑_{n ≥ 0} M_n^{(k)} X^n`.
- `Papers.arxiv_2307_08073.higherOrderMersenneOGF_mul_eq_X`,
  `Papers.arxiv_2307_08073.tsum_higherOrderMersenne_mul_pow`,
  `Papers.arxiv_2307_08073.tsum_mersenne_mul_pow`: formal and real-analytic ordinary generating
  function identities `G(x, k) = x / ((x - 1)(2^k x - 1))` and `G(x, 1) = x / (1 - 3x + 2x^2)`.
- `Papers.arxiv_2307_08073.egf_higherOrderMersenne`,
  `Papers.arxiv_2307_08073.hasSum_higherOrderMersenne_egf`,
  `Papers.arxiv_2307_08073.tsum_higherOrderMersenne_egf`: formal (`PowerSeries.egf`) and
  real-analytic exponential generating function `E(x, k) = (e^{2^k x} - e^x) / (2^k - 1)`.
- `Papers.arxiv_2307_08073.sum_Icc_higherOrderMersenne`,
  `Papers.arxiv_2307_08073.sum_Icc_higherOrderMersenne_two_mul`,
  `Papers.arxiv_2307_08073.sum_range_higherOrderMersenne_two_mul_add_one`: partial sums over
  all, even, and odd indices.
- `Papers.arxiv_2307_08073.binomial_sum_higherOrderMersenne`,
  `Papers.arxiv_2307_08073.alternating_binomial_sum_higherOrderMersenne`: weighted and
  alternating binomial sums of `M_n^{(k)}`.

## Source correspondence

- `main.tex` (`arXiv:2307.08073v1`):
  - Theorem 2.13 (`\label{thmGenfun}`, L309–334): `higherOrderMersenneOGF_mul_eq_X`,
    `higherOrderMersenneOGF_mul_quad_eq_X`, `hasSum_higherOrderMersenne_mul_pow`,
    `tsum_higherOrderMersenne_mul_pow`, `higherOrderMersenneOGF_one_mul_eq_X`,
    `tsum_mersenne_mul_pow`.
  - Theorem 2.14 (L335–347): `egf_higherOrderMersenne`, `hasSum_higherOrderMersenne_egf`,
    `tsum_higherOrderMersenne_egf`.
  - Theorem 2.17 (Partial sum, L423–437): `mul_sum_Icc_higherOrderMersenne`,
    `sum_Icc_higherOrderMersenne`, `sum_Icc_higherOrderMersenne_nat`.
  - Theorem 2.18 (Even-index partial sum, L439–455): `sum_Icc_higherOrderMersenne_two_mul`,
    `sum_Icc_higherOrderMersenne_two_mul_nat`.
  - Theorem 2.19 (Odd-index partial sum, L457–465):
    `sum_range_higherOrderMersenne_two_mul_add_one`,
    `sum_range_higherOrderMersenne_two_mul_add_one_nat`.
  - Theorem 2.20 (Binomial sum, L467–494): `binomial_sum_higherOrderMersenne`,
    `alternating_binomial_sum_higherOrderMersenne`.

## Formalization Notes

None in the statements formalized here (in Theorem 2.20, the upper index `s - 1` and nonnegative
integer exponent `s - 2` tacitly take `1 ≤ s` in part 1 and `2 ≤ s` in part 2).
-/

public section

namespace Papers.arxiv_2307_08073

section GeneratingFunctions

/-- Formal ordinary generating series `G(X, k) = ∑_{n ≥ 0} M_n^{(k)} X^n` over a semiring `R`. -/
def higherOrderMersenneOGF (R : Type*) [Semiring R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (higherOrderMersenne k n : R)

/-- Definitional equation for `higherOrderMersenneOGF`. -/
theorem higherOrderMersenneOGF_def (R : Type*) [Semiring R] (k : ℕ) :
    higherOrderMersenneOGF R k = PowerSeries.mk fun n ↦ (higherOrderMersenne k n : R) := by
  rfl

@[simp]
theorem coeff_higherOrderMersenneOGF (R : Type*) [Semiring R] (k n : ℕ) :
    PowerSeries.coeff n (higherOrderMersenneOGF R k) = (higherOrderMersenne k n : R) := by
  simp [higherOrderMersenneOGF_def]

@[simp]
theorem constantCoeff_higherOrderMersenneOGF (R : Type*) [Semiring R] (k : ℕ) :
    PowerSeries.constantCoeff (higherOrderMersenneOGF R k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_higherOrderMersenneOGF,
    higherOrderMersenne_zero, Nat.cast_zero]

/-- Formal quadratic denominator identity for the ordinary generating series of `M_n^{(k)}`:
`G(X, k) * (1 - (2^k + 1) X + 2^k X^2) = X` over any commutative ring `R` for `k ≥ 1`. -/
theorem higherOrderMersenneOGF_mul_quad_eq_X {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    higherOrderMersenneOGF R k *
        (1 - PowerSeries.C ((2 : R) ^ k + 1) * PowerSeries.X +
          PowerSeries.C ((2 : R) ^ k) * PowerSeries.X ^ 2) =
      PowerSeries.X := by
  have hmul :
      higherOrderMersenneOGF R k *
          (1 - PowerSeries.C ((2 : R) ^ k + 1) * PowerSeries.X +
            PowerSeries.C ((2 : R) ^ k) * PowerSeries.X ^ 2) =
        higherOrderMersenneOGF R k -
          PowerSeries.C ((2 : R) ^ k + 1) * (PowerSeries.X * higherOrderMersenneOGF R k) +
          PowerSeries.C ((2 : R) ^ k) *
            (PowerSeries.X * (PowerSeries.X * higherOrderMersenneOGF R k)) := by
    ring
  rw [hmul]
  ext n
  rcases n with _ | _ | n
  · simp
  · rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    simp [higherOrderMersenne_one hk]
  · have hne : n + 2 ≠ 1 := by omega
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_higherOrderMersenneOGF, coeff_higherOrderMersenneOGF, coeff_higherOrderMersenneOGF,
      PowerSeries.coeff_X, cast_higherOrderMersenne_add_two hk n]
    simp only [hne, ↓reduceIte]
    ring

/-- Formal rational generating-function identity for `M_n^{(k)}`:
`G(X, k) * ((X - 1) * (2^k X - 1)) = X` over any commutative ring `R` for `k ≥ 1`. -/
theorem higherOrderMersenneOGF_mul_eq_X {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    higherOrderMersenneOGF R k *
        ((PowerSeries.X - 1) * (PowerSeries.C ((2 : R) ^ k) * PowerSeries.X - 1)) =
      PowerSeries.X := by
  have hfac :
      ((PowerSeries.X : PowerSeries R) - 1) *
          (PowerSeries.C ((2 : R) ^ k) * PowerSeries.X - 1) =
        1 - PowerSeries.C ((2 : R) ^ k + 1) * PowerSeries.X +
          PowerSeries.C ((2 : R) ^ k) * PowerSeries.X ^ 2 := by
    rw [map_add, map_one]
    ring
  rw [hfac]
  exact higherOrderMersenneOGF_mul_quad_eq_X hk

/-- Specialization at `k = 1` of the formal ordinary generating series:
`G(X, 1) * (1 - 3 X + 2 X^2) = X` over any commutative ring `R`. -/
theorem higherOrderMersenneOGF_one_mul_eq_X (R : Type*) [CommRing R] :
    higherOrderMersenneOGF R 1 * (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) =
      PowerSeries.X := by
  have h := higherOrderMersenneOGF_mul_quad_eq_X (R := R) (k := 1) le_rfl
  have hcoef :
      (1 : PowerSeries R) - PowerSeries.C ((2 : R) ^ 1 + 1) * PowerSeries.X +
          PowerSeries.C ((2 : R) ^ 1) * PowerSeries.X ^ 2 =
        1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
    norm_num [map_add, map_ofNat]
  rwa [hcoef] at h

/-- Analytic ordinary generating function for `M_n^{(k)}` over `ℝ`: for `k ≥ 1` and
`|x| < 1 / 2^k`, `∑_{n=0}^∞ M_n^{(k)} x^n = x / ((x - 1)(2^k x - 1))`. -/
theorem hasSum_higherOrderMersenne_mul_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1 / (2 : ℝ) ^ k) :
    HasSum (fun n : ℕ ↦ (higherOrderMersenne k n : ℝ) * x ^ n)
      (x / ((x - 1) * ((2 : ℝ) ^ k * x - 1))) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hx_lt_one : |x| < 1 := by
    have hinv : 1 / (2 : ℝ) ^ k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2k_ge2
    linarith
  have h2kx_lt_one : |(2 : ℝ) ^ k * x| < 1 := by
    rw [abs_mul, abs_of_pos h2k_pos]
    exact (lt_div_iff₀' h2k_pos).mp hx
  have hg1 : HasSum (fun n : ℕ ↦ ((2 : ℝ) ^ k * x) ^ n) (1 - (2 : ℝ) ^ k * x)⁻¹ :=
    hasSum_geometric_of_abs_lt_one h2kx_lt_one
  have hg2 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hx_lt_one
  have hcomb := (hg1.sub hg2).div_const ((2 : ℝ) ^ k - 1)
  have hfun :
      (fun n : ℕ ↦ (((2 : ℝ) ^ k * x) ^ n - x ^ n) / ((2 : ℝ) ^ k - 1)) =
        fun n : ℕ ↦ (higherOrderMersenne k n : ℝ) * x ^ n := by
    ext n
    rw [higherOrderMersenne_binet (K := ℝ) hk n, mul_pow]
    ring
  have hx1_ne : x - 1 ≠ 0 := by
    have := (abs_lt.mp hx_lt_one).2
    linarith
  have h1x_ne : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx_lt_one).2]
  have h2kx_ne : (2 : ℝ) ^ k * x - 1 ≠ 0 := by
    have := (abs_lt.mp h2kx_lt_one).2
    linarith
  have h12kx_ne : 1 - (2 : ℝ) ^ k * x ≠ 0 := by linarith [(abs_lt.mp h2kx_lt_one).2]
  have hc_ne : (2 : ℝ) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  have hval :
      ((1 - (2 : ℝ) ^ k * x)⁻¹ - (1 - x)⁻¹) / ((2 : ℝ) ^ k - 1) =
        x / ((x - 1) * ((2 : ℝ) ^ k * x - 1)) := by
    field_simp [hx1_ne, h1x_ne, h2kx_ne, h12kx_ne, hc_ne]
    ring
  rwa [hfun, hval] at hcomb

/-- Summability of the ordinary generating series `∑_{n=0}^∞ M_n^{(k)} x^n` for `k ≥ 1` and
`|x| < 1 / 2^k`. -/
theorem summable_higherOrderMersenne_mul_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1 / (2 : ℝ) ^ k) :
    Summable (fun n : ℕ ↦ (higherOrderMersenne k n : ℝ) * x ^ n) :=
  (hasSum_higherOrderMersenne_mul_pow hk hx).summable

/-- Analytic ordinary generating function formula `∑' n, M_n^{(k)} x^n = x / ((x - 1)(2^k x - 1))`
for `k ≥ 1` and `|x| < 1 / 2^k`. -/
theorem tsum_higherOrderMersenne_mul_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| < 1 / (2 : ℝ) ^ k) :
    (∑' n : ℕ, (higherOrderMersenne k n : ℝ) * x ^ n) =
      x / ((x - 1) * ((2 : ℝ) ^ k * x - 1)) :=
  (hasSum_higherOrderMersenne_mul_pow hk hx).tsum_eq

/-- Specialization at `k = 1`: for `|x| < 1 / 2`, the ordinary generating function of the
classical Mersenne sequence satisfies `∑' n, M_n x^n = x / (1 - 3x + 2x^2)`. -/
theorem tsum_mersenne_mul_pow {x : ℝ} (hx : |x| < 1 / 2) :
    (∑' n : ℕ, (mersenne n : ℝ) * x ^ n) = x / (1 - 3 * x + 2 * x ^ 2) := by
  have hx1 : |x| < 1 / (2 : ℝ) ^ 1 := by simpa using hx
  have h := tsum_higherOrderMersenne_mul_pow (k := 1) le_rfl hx1
  have hterm : (fun n : ℕ ↦ (higherOrderMersenne 1 n : ℝ) * x ^ n) =
      fun n : ℕ ↦ (mersenne n : ℝ) * x ^ n := by
    ext n
    have hm := higherOrderMersenne_mul_mersenne 1 n
    have hm1 : mersenne 1 = 1 := by norm_num [mersenne]
    rw [hm1, mul_one, one_mul] at hm
    rw [hm]
  rw [hterm] at h
  rw [h]
  congr 1
  ring

/-- Formal exponential generating series (`PowerSeries.egf`) for `M_n^{(k)}` over any
characteristic-zero field `K` and `k ≥ 1`:
`egf (M_n^{(k)}) = (2^k - 1)⁻¹ • (exp(2^k X) - exp(X))`. -/
theorem egf_higherOrderMersenne {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.egf (fun n ↦ (higherOrderMersenne k n : K)) =
      ((2 : K) ^ k - 1)⁻¹ •
        (PowerSeries.rescale ((2 : K) ^ k) (PowerSeries.exp K) - PowerSeries.exp K) := by
  ext n
  simp only [PowerSeries.coeff_egf, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, higherOrderMersenne_binet hk n]
  ring

/-- Analytic exponential generating function for `M_n^{(k)}` over `ℝ`: for every `k ≥ 1` and
every `x : ℝ`, `∑_{n=0}^∞ M_n^{(k)} x^n / n! = (e^{2^k x} - e^x) / (2^k - 1)`. -/
theorem hasSum_higherOrderMersenne_egf {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (higherOrderMersenne k n : ℝ) * (x ^ n / (n.factorial : ℝ)))
      ((Real.exp ((2 : ℝ) ^ k * x) - Real.exp x) / ((2 : ℝ) ^ k - 1)) := by
  have he1 : HasSum (fun n : ℕ ↦ ((2 : ℝ) ^ k * x) ^ n / (n.factorial : ℝ))
      (Real.exp ((2 : ℝ) ^ k * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ((2 : ℝ) ^ k * x)
  have he2 : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hcomb := (he1.sub he2).div_const ((2 : ℝ) ^ k - 1)
  refine hcomb.congr_fun fun n ↦ ?_
  rw [higherOrderMersenne_binet (K := ℝ) hk n, mul_pow]
  ring

/-- Summability of the exponential generating series `∑_{n=0}^∞ M_n^{(k)} x^n / n!` for all
`k ≥ 1` and `x : ℝ`. -/
theorem summable_higherOrderMersenne_egf {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    Summable (fun n : ℕ ↦ (higherOrderMersenne k n : ℝ) * (x ^ n / (n.factorial : ℝ))) :=
  (hasSum_higherOrderMersenne_egf hk x).summable

/-- Analytic exponential generating function formula
`∑' n, M_n^{(k)} (x^n / n!) = (e^{2^k x} - e^x) / (2^k - 1)` for all `k ≥ 1` and `x : ℝ`. -/
theorem tsum_higherOrderMersenne_egf {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    (∑' n : ℕ, (higherOrderMersenne k n : ℝ) * (x ^ n / (n.factorial : ℝ))) =
      (Real.exp ((2 : ℝ) ^ k * x) - Real.exp x) / ((2 : ℝ) ^ k - 1) :=
  (hasSum_higherOrderMersenne_egf hk x).tsum_eq

end GeneratingFunctions

section PartialAndBinomialSums

private lemma mul_sum_Icc_higherOrderMersenne_int {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (mersenne k : ℤ) * (∑ i ∈ Finset.Icc 1 n, (higherOrderMersenne k i : ℤ)) =
      (2 : ℤ) ^ k * (higherOrderMersenne k n : ℤ) - (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih]
    have hsucc : (higherOrderMersenne k (n + 1) : ℤ) =
        (2 : ℤ) ^ k * (higherOrderMersenne k n : ℤ) + 1 := by
      exact_mod_cast higherOrderMersenne_succ hk n
    rw [cast_mersenne_eq, hsucc]
    push_cast
    ring

/-- Cleared-denominator partial sum identity over any commutative ring `R`:
`M_k * ∑_{i=1}^n M_i^{(k)} = 2^k * M_n^{(k)} - n` for `k ≥ 1` and `n : ℕ`. -/
theorem mul_sum_Icc_higherOrderMersenne {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (mersenne k : R) * (∑ i ∈ Finset.Icc 1 n, (higherOrderMersenne k i : R)) =
      (2 : R) ^ k * (higherOrderMersenne k n : R) - (n : R) := by
  have h := congrArg (Int.cast (R := R)) (mul_sum_Icc_higherOrderMersenne_int hk n)
  push_cast at h
  exact h

/-- Partial sum of higher-order Mersenne numbers over any characteristic-zero field `K`:
`∑_{i=1}^n M_i^{(k)} = (2^k * M_n^{(k)} - n) / M_k` for `k ≥ 1` and `n : ℕ`. -/
theorem sum_Icc_higherOrderMersenne {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (higherOrderMersenne k i : K)) =
      ((2 : K) ^ k * (higherOrderMersenne k n : K) - (n : K)) / (mersenne k : K) := by
  have hm_ne : (mersenne k : K) ≠ 0 := by
    rw [cast_mersenne_eq]
    exact two_pow_sub_one_ne_zero hk
  rw [eq_div_iff hm_ne, mul_comm]
  exact mul_sum_Icc_higherOrderMersenne hk n

/-- Exact `ℕ` partial sum formula `∑_{i=1}^n M_i^{(k)} = (2^k * M_n^{(k)} - n) / M_k`
for `k ≥ 1` and `n : ℕ`. -/
theorem sum_Icc_higherOrderMersenne_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, higherOrderMersenne k i) =
      (2 ^ k * higherOrderMersenne k n - n) / mersenne k := by
  have hpos : 0 < mersenne k := mersenne_pos.mpr hk
  have hz := mul_sum_Icc_higherOrderMersenne_int hk n
  have hle : n ≤ 2 ^ k * higherOrderMersenne k n := by
    have hnonneg : (0 : ℤ) ≤ (mersenne k : ℤ) *
        (∑ i ∈ Finset.Icc 1 n, (higherOrderMersenne k i : ℤ)) := by positivity
    rw [hz] at hnonneg
    exact_mod_cast sub_nonneg.mp hnonneg
  have hmul : (∑ i ∈ Finset.Icc 1 n, higherOrderMersenne k i) * mersenne k =
      2 ^ k * higherOrderMersenne k n - n := by
    zify [hle]
    linarith [hz]
  exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm

private lemma mul_sum_Icc_higherOrderMersenne_two_mul_int {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (mersenne k : ℤ) * (∑ i ∈ Finset.Icc 1 n, (higherOrderMersenne k (2 * i) : ℤ)) =
      (2 : ℤ) ^ (2 * k) * (higherOrderMersenne (2 * k) n : ℤ) - (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), mul_add, ih]
    have hm1 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (2 * (n + 1))
    have hsucc : (higherOrderMersenne (2 * k) (n + 1) : ℤ) =
        (2 : ℤ) ^ (2 * k) * (higherOrderMersenne (2 * k) n : ℤ) + 1 := by
      exact_mod_cast higherOrderMersenne_succ (by omega : 1 ≤ 2 * k) n
    have hm2 := mul_cast_higherOrderMersenne_eq (R := ℤ) (2 * k) n
    rw [cast_mersenne_eq, hm1, hsucc]
    have hexp : ((2 : ℤ) ^ k) ^ (2 * (n + 1)) =
        (2 : ℤ) ^ (2 * k) * ((2 : ℤ) ^ (2 * k)) ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hexp]
    push_cast
    linear_combination -(2 : ℤ) ^ (2 * k) * hm2

/-- Even-index partial sum of higher-order Mersenne numbers over any characteristic-zero field `K`:
`∑_{i=1}^n M_{2i}^{(k)} = (2^{2k} * M_n^{(2k)} - n) / M_k` for `k ≥ 1` and `n : ℕ`. -/
theorem sum_Icc_higherOrderMersenne_two_mul {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (higherOrderMersenne k (2 * i) : K)) =
      ((2 : K) ^ (2 * k) * (higherOrderMersenne (2 * k) n : K) - (n : K)) / (mersenne k : K) := by
  have hm_ne : (mersenne k : K) ≠ 0 := by
    rw [cast_mersenne_eq]
    exact two_pow_sub_one_ne_zero hk
  rw [eq_div_iff hm_ne, mul_comm]
  have h := congrArg (Int.cast (R := K)) (mul_sum_Icc_higherOrderMersenne_two_mul_int hk n)
  push_cast at h
  exact h

/-- Exact `ℕ` even-index partial sum formula
`∑_{i=1}^n M_{2i}^{(k)} = (2^{2k} * M_n^{(2k)} - n) / M_k` for `k ≥ 1` and `n : ℕ`. -/
theorem sum_Icc_higherOrderMersenne_two_mul_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, higherOrderMersenne k (2 * i)) =
      (2 ^ (2 * k) * higherOrderMersenne (2 * k) n - n) / mersenne k := by
  have hpos : 0 < mersenne k := mersenne_pos.mpr hk
  have hz := mul_sum_Icc_higherOrderMersenne_two_mul_int hk n
  have hle : n ≤ 2 ^ (2 * k) * higherOrderMersenne (2 * k) n := by
    have hnonneg : (0 : ℤ) ≤ (mersenne k : ℤ) *
        (∑ i ∈ Finset.Icc 1 n, (higherOrderMersenne k (2 * i) : ℤ)) := by positivity
    rw [hz] at hnonneg
    exact_mod_cast sub_nonneg.mp hnonneg
  have hmul : (∑ i ∈ Finset.Icc 1 n, higherOrderMersenne k (2 * i)) * mersenne k =
      2 ^ (2 * k) * higherOrderMersenne (2 * k) n - n := by
    zify [hle]
    linarith [hz]
  exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm

private lemma mul_sum_range_higherOrderMersenne_two_mul_add_one_int {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (mersenne k : ℤ) * (∑ i ∈ Finset.range (n + 1), (higherOrderMersenne k (2 * i + 1) : ℤ)) =
      (2 : ℤ) ^ k * (higherOrderMersenne (2 * k) (n + 1) : ℤ) - (n : ℤ) - 1 := by
  induction n with
  | zero =>
    simp [higherOrderMersenne_one hk, higherOrderMersenne_one (by omega : 1 ≤ 2 * k),
      cast_mersenne_eq]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hm1 := mul_cast_higherOrderMersenne_eq (R := ℤ) k (2 * (n + 1) + 1)
    have hsucc : (higherOrderMersenne (2 * k) (n + 2) : ℤ) =
        (2 : ℤ) ^ (2 * k) * (higherOrderMersenne (2 * k) (n + 1) : ℤ) + 1 := by
      exact_mod_cast higherOrderMersenne_succ (by omega : 1 ≤ 2 * k) (n + 1)
    have hm2 := mul_cast_higherOrderMersenne_eq (R := ℤ) (2 * k) (n + 1)
    rw [cast_mersenne_eq, hm1, hsucc]
    have hexp : ((2 : ℤ) ^ k) ^ (2 * (n + 1) + 1) =
        (2 : ℤ) ^ k * ((2 : ℤ) ^ (2 * k)) ^ (n + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    have hexp2 : (2 : ℤ) ^ (2 * k) = ((2 : ℤ) ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    rw [hexp]
    push_cast
    linear_combination -(2 : ℤ) ^ k * hm2

/-- Odd-index partial sum of higher-order Mersenne numbers over any characteristic-zero field `K`:
`∑_{i=0}^n M_{2i+1}^{(k)} = (2^k * M_{n+1}^{(2k)} - n - 1) / M_k` for `k ≥ 1` and `n : ℕ`. -/
theorem sum_range_higherOrderMersenne_two_mul_add_one {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (higherOrderMersenne k (2 * i + 1) : K)) =
      ((2 : K) ^ k * (higherOrderMersenne (2 * k) (n + 1) : K) - (n : K) - 1) /
        (mersenne k : K) := by
  have hm_ne : (mersenne k : K) ≠ 0 := by
    rw [cast_mersenne_eq]
    exact two_pow_sub_one_ne_zero hk
  rw [eq_div_iff hm_ne, mul_comm]
  have h := congrArg (Int.cast (R := K))
    (mul_sum_range_higherOrderMersenne_two_mul_add_one_int hk n)
  push_cast at h
  exact h

/-- Exact `ℕ` odd-index partial sum formula
`∑_{i=0}^n M_{2i+1}^{(k)} = (2^k * M_{n+1}^{(2k)} - n - 1) / M_k` for `k ≥ 1` and `n : ℕ`. -/
theorem sum_range_higherOrderMersenne_two_mul_add_one_nat {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), higherOrderMersenne k (2 * i + 1)) =
      (2 ^ k * higherOrderMersenne (2 * k) (n + 1) - (n + 1)) / mersenne k := by
  have hpos : 0 < mersenne k := mersenne_pos.mpr hk
  have hz := mul_sum_range_higherOrderMersenne_two_mul_add_one_int hk n
  have hle : n + 1 ≤ 2 ^ k * higherOrderMersenne (2 * k) (n + 1) := by
    have hnonneg : (0 : ℤ) ≤ (mersenne k : ℤ) *
        (∑ i ∈ Finset.range (n + 1), (higherOrderMersenne k (2 * i + 1) : ℤ)) := by positivity
    rw [hz] at hnonneg
    have : ((n : ℤ) + 1) ≤ (2 : ℤ) ^ k * (higherOrderMersenne (2 * k) (n + 1) : ℤ) := by linarith
    exact_mod_cast this
  have hmul : (∑ i ∈ Finset.range (n + 1), higherOrderMersenne k (2 * i + 1)) * mersenne k =
      2 ^ k * higherOrderMersenne (2 * k) (n + 1) - (n + 1) := by
    zify [hle]
    linarith [hz]
  exact (Nat.div_eq_of_eq_mul_left hpos hmul.symm).symm

/-- Weighted binomial sum of higher-order Mersenne numbers over any characteristic-zero field `K`:
`∑_{n=0}^{s-1} C(s-1, n) * M_n^{(k)} = ((1 + 2^k)^{s-1} - 2^{s-1}) / (2^k - 1)` for `k ≥ 1` and
`s : ℕ`. -/
theorem binomial_sum_higherOrderMersenne {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (hk : 1 ≤ k) (s : ℕ) :
    (∑ n ∈ Finset.Icc 0 (s - 1), ((s - 1).choose n : K) * (higherOrderMersenne k n : K)) =
      ((1 + (2 : K) ^ k) ^ (s - 1) - (2 : K) ^ (s - 1)) / ((2 : K) ^ k - 1) := by
  have hc : (2 : K) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  have hrange : Finset.Icc 0 (s - 1) = Finset.range ((s - 1) + 1) := by
    ext n
    simp
  rw [hrange, eq_div_iff hc, mul_comm, Finset.mul_sum]
  have hsum :
      (∑ n ∈ Finset.range ((s - 1) + 1),
          ((2 : K) ^ k - 1) * (((s - 1).choose n : K) * (higherOrderMersenne k n : K))) =
        (∑ n ∈ Finset.range ((s - 1) + 1), ((s - 1).choose n : K) * ((2 : K) ^ k) ^ n) -
          (∑ n ∈ Finset.range ((s - 1) + 1), ((s - 1).choose n : K) * 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hm := mul_cast_higherOrderMersenne_eq (R := K) k n
    linear_combination ((s - 1).choose n : K) * hm
  rw [hsum, ← PaperLib.Combinatorics.binomialTransform_apply,
    ← PaperLib.Combinatorics.binomialTransform_apply,
    PaperLib.Combinatorics.binomialTransform_pow,
    PaperLib.Combinatorics.binomialTransform_const, mul_one, add_comm ((2 : K) ^ k) 1]

private lemma alternating_binomial_sum_higherOrderMersenne_int {k s : ℕ} (hk : 1 ≤ k)
    (hs : 2 ≤ s) :
    (∑ n ∈ Finset.Icc 0 (s - 1),
        (-1 : ℤ) ^ n * ((s - 1).choose n : ℤ) * (higherOrderMersenne k n : ℤ)) =
      (-1 : ℤ) ^ (s - 1) * (mersenne k : ℤ) ^ (s - 2) := by
  have hc : (2 : ℤ) ^ k - 1 ≠ 0 := two_pow_sub_one_ne_zero hk
  refine mul_left_cancel₀ hc ?_
  have hrange : Finset.Icc 0 (s - 1) = Finset.range ((s - 1) + 1) := by
    ext n
    simp
  rw [hrange, Finset.mul_sum]
  have hsum :
      (∑ n ∈ Finset.range ((s - 1) + 1),
          ((2 : ℤ) ^ k - 1) *
            ((-1 : ℤ) ^ n * ((s - 1).choose n : ℤ) * (higherOrderMersenne k n : ℤ))) =
        (∑ n ∈ Finset.range ((s - 1) + 1),
            (-((2 : ℤ) ^ k)) ^ n * (1 : ℤ) ^ ((s - 1) - n) * ((s - 1).choose n : ℤ)) -
          (∑ n ∈ Finset.range ((s - 1) + 1),
            (-1 : ℤ) ^ n * (1 : ℤ) ^ ((s - 1) - n) * ((s - 1).choose n : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hm := mul_cast_higherOrderMersenne_eq (R := ℤ) k n
    have hneg : (-((2 : ℤ) ^ k)) ^ n = (-1 : ℤ) ^ n * ((2 : ℤ) ^ k) ^ n := neg_pow ((2 : ℤ) ^ k) n
    rw [one_pow, mul_one, mul_one, hneg]
    linear_combination (-1 : ℤ) ^ n * ((s - 1).choose n : ℤ) * hm
  rw [hsum, ← add_pow (-((2 : ℤ) ^ k)) 1 (s - 1), ← add_pow (-1 : ℤ) 1 (s - 1)]
  have hzero : ((-1 : ℤ) + 1) ^ (s - 1) = 0 := by
    rw [neg_add_cancel, zero_pow (by omega : s - 1 ≠ 0)]
  rw [hzero, sub_zero]
  have hbase : (-((2 : ℤ) ^ k) + 1) = (-1 : ℤ) * (mersenne k : ℤ) := by
    rw [cast_mersenne_eq]
    ring
  have hexp : s - 1 = (s - 2) + 1 := by omega
  rw [hbase, mul_pow, hexp, pow_succ (mersenne k : ℤ) (s - 2), cast_mersenne_eq]
  ring

/-- Alternating binomial sum of higher-order Mersenne numbers over any commutative ring `R`:
`∑_{n=0}^{s-1} (-1)^n C(s-1, n) * M_n^{(k)} = (-1)^{s-1} * M_k^{s-2}` for `k ≥ 1` and `s ≥ 2`. -/
theorem alternating_binomial_sum_higherOrderMersenne {R : Type*} [CommRing R] {k s : ℕ}
    (hk : 1 ≤ k) (hs : 2 ≤ s) :
    (∑ n ∈ Finset.Icc 0 (s - 1),
        (-1 : R) ^ n * ((s - 1).choose n : R) * (higherOrderMersenne k n : R)) =
      (-1 : R) ^ (s - 1) * (mersenne k : R) ^ (s - 2) := by
  have h := congrArg (Int.cast (R := R)) (alternating_binomial_sum_higherOrderMersenne_int hk hs)
  push_cast at h
  exact h

end PartialAndBinomialSums

end Papers.arxiv_2307_08073
