module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Smolík, "An elementary proof of
   Stirling's formula", arXiv:2310.04872, https://arxiv.org/abs/2310.04872. Original paper
   copyright (c) 2023–2026 Jakub Smolík, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Double-Factorial Identities and the Wallis Factorial-Ratio Limit

This module formalizes the double-factorial product characterizations, parity-factorial
identities, and the Wallis factorial-ratio limit $\lim_{n \to \infty} \frac{4^n (n!)^2}{\sqrt{n}
(2n)!} = \sqrt{\pi}$ from Jakub Smolík, *"An elementary proof of Stirling's formula"*
(`arXiv:2310.04872`), under standard Lean axioms. Following the paper's proof, the limit is
derived directly from the Wallis product (`Mathlib.Analysis.Real.Pi.Wallis`) and double-factorial
identities (`PaperLib.Data.Nat.DoubleFactorial`) without importing Stirling's formula.

## Main declarations

* `Papers.arxiv_2310_04872.even_doubleFactorial_eq_prod_Icc`: closed-interval product
  representation $(2n)!! = \prod_{i=1}^n (2i)$ for all $n \in \mathbb{N}$.
* `Papers.arxiv_2310_04872.odd_intDoubleFactorial_eq_prod_Icc` and
  `Papers.arxiv_2310_04872.odd_doubleFactorial_eq_prod_Icc`: closed-interval product
  representation $(2n - 1)!! = \prod_{i=1}^n (2i - 1)$ via `Int.doubleFactorial` for all
  $n \in \mathbb{N}$ (taking value $1$ at $n = 0$) and via `Nat.doubleFactorial` for $1 \le n$.
* `Papers.arxiv_2310_04872.even_mul_odd_intDoubleFactorial`,
  `Papers.arxiv_2310_04872.even_mul_odd_doubleFactorial`, and
  `Papers.arxiv_2310_04872.doubleFactorial_identities`: the identities
  $(2n)!! (2n - 1)!! = (2n)!$ and $(2n)!! = 2^n n!$.
* `Papers.arxiv_2310_04872.wallis_doubleFactorial_eq_pow_four_div`,
  `Papers.arxiv_2310_04872.tendsto_wallis_doubleFactorial`,
  `Papers.arxiv_2310_04872.tendsto_two_pow_four_mul_factorial_pow_four_div`, and
  `Papers.arxiv_2310_04872.tendsto_four_pow_mul_sq_factorial_div_sqrt_two_mul_add_one`:
  intermediate algebraic and limit steps rewriting the Wallis product in terms of factorials and
  square roots.
* `Papers.arxiv_2310_04872.tendsto_four_pow_mul_sq_factorial_div`: convergence
  $\lim_{n \to \infty} \frac{4^n (n!)^2}{\sqrt{n}\,(2n)!} = \sqrt{\pi}$.
* `Papers.arxiv_2310_04872.doubleFactorial_wallis_benchmark_witness`: explicit evaluation of
  the double-factorial identities and Wallis partial ratio at $n = 3$.

## Source correspondence

* `stirling.tex`, lines 60–62 (Definition 1) —
  `even_doubleFactorial_eq_prod_Icc`, `odd_intDoubleFactorial_eq_prod_Icc`,
  `odd_doubleFactorial_eq_prod_Icc`.
* `stirling.tex`, lines 63–65 (Observation) —
  `even_mul_odd_intDoubleFactorial`, `even_mul_odd_doubleFactorial`,
  `doubleFactorial_identities`.
* `stirling.tex`, lines 67–84 (Lemma 2 and proof) —
  `wallis_doubleFactorial_eq_pow_four_div`, `tendsto_wallis_doubleFactorial`,
  `tendsto_two_pow_four_mul_factorial_pow_four_div`,
  `tendsto_four_pow_mul_sq_factorial_div_sqrt_two_mul_add_one`,
  `tendsto_four_pow_mul_sq_factorial_div`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology Nat

namespace Papers.arxiv_2310_04872

/-! ### Closed-interval product characterizations of double factorials -/

private theorem prod_range_add_one_eq_prod_Icc {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ i ∈ Finset.range n, f (i + 1)) = ∏ i ∈ Finset.Icc 1 n, f i := by
  refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ h
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _
    rfl

/-- For every natural number `n`, the even double factorial `(2 * n)‼` equals the product
`∏ i ∈ Finset.Icc 1 n, (2 * i)` of the first `n` positive even integers (taking the empty-product
value `1` at `n = 0`). -/
theorem even_doubleFactorial_eq_prod_Icc (n : ℕ) :
    (2 * n)‼ = ∏ i ∈ Finset.Icc 1 n, (2 * i) := by
  rw [Nat.doubleFactorial_eq_prod_even, prod_range_add_one_eq_prod_Icc (fun i ↦ 2 * i)]

/-- For every natural number `n`, the integer-indexed odd double factorial
`Int.doubleFactorial (2 * (n : ℤ) - 1)` equals the product `∏ i ∈ Finset.Icc 1 n, (2 * i - 1)`
of the first `n` positive odd integers (taking the boundary value `1` at `n = 0` without natural
subtraction truncation). -/
theorem odd_intDoubleFactorial_eq_prod_Icc (n : ℕ) :
    Int.doubleFactorial (2 * (n : ℤ) - 1) = ∏ i ∈ Finset.Icc 1 n, (2 * i - 1) := by
  rw [Nat.intDoubleFactorial_two_mul_sub_one, Nat.doubleFactorial_two_mul_sub_one_eq_prod,
    ← prod_range_add_one_eq_prod_Icc (fun i ↦ 2 * i - 1)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  omega

/-- For every positive natural number `1 ≤ n`, the odd double factorial `(2 * n - 1)‼` equals the
product `∏ i ∈ Finset.Icc 1 n, (2 * i - 1)` of the first `n` positive odd integers. -/
theorem odd_doubleFactorial_eq_prod_Icc {n : ℕ} (hn : 1 ≤ n) :
    (2 * n - 1)‼ = ∏ i ∈ Finset.Icc 1 n, (2 * i - 1) := by
  have hcast : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  rw [← Int.doubleFactorial_natCast, hcast, odd_intDoubleFactorial_eq_prod_Icc]

/-! ### Parity-splitting factorial identities -/

/-- For every natural number `n`, the product of the even double factorial `(2 * n)‼` and the
integer-indexed odd double factorial `Int.doubleFactorial (2 * (n : ℤ) - 1)` equals `(2 * n)!`. -/
theorem even_mul_odd_intDoubleFactorial (n : ℕ) :
    (2 * n)‼ * Int.doubleFactorial (2 * (n : ℤ) - 1) = (2 * n)! := by
  rw [Nat.factorial_two_mul_eq_intDoubleFactorial, Nat.doubleFactorial_two_mul]
  ring

/-- For every positive natural number `1 ≤ n`, the product `(2 * n)‼ * (2 * n - 1)‼` of
complementary double factorials equals `(2 * n)!`. -/
theorem even_mul_odd_doubleFactorial {n : ℕ} (hn : 1 ≤ n) :
    (2 * n)‼ * (2 * n - 1)‼ = (2 * n)! := by
  have hsub : 2 * n - 1 + 1 = 2 * n := by omega
  simpa only [hsub] using (Nat.factorial_eq_mul_doubleFactorial (2 * n - 1)).symm

/-- Combined double-factorial identities valid for all `n : ℕ`:
`(2 * n)‼ * Int.doubleFactorial (2 * (n : ℤ) - 1) = (2 * n)!` and `(2 * n)‼ = 2 ^ n * n !`. -/
theorem doubleFactorial_identities (n : ℕ) :
    (2 * n)‼ * Int.doubleFactorial (2 * (n : ℤ) - 1) = (2 * n)! ∧ (2 * n)‼ = 2 ^ n * n ! :=
  ⟨even_mul_odd_intDoubleFactorial n, Nat.doubleFactorial_two_mul n⟩

/-! ### Wallis product ratio and factorial-ratio limits -/

/-- Expanding the double-factorial Wallis ratio by multiplying numerator and denominator by
`((2 * n)‼ : ℝ) ^ 2` and applying `(2 * n)‼ * Int.doubleFactorial (2 * n - 1) = (2 * n)!` and
`(2 * n)‼ = 2 ^ n * n !` yields `2 ^ (4 * n) * (n !) ^ 4 / (((2 * n)!) ^ 2 * (2 * n + 1))`. -/
theorem wallis_doubleFactorial_eq_pow_four_div (n : ℕ) :
    (((2 * n)‼ : ℝ) ^ 2) /
        ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) =
      (2 : ℝ) ^ (4 * n) * (n.factorial : ℝ) ^ 4 /
        (((2 * n).factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) := by
  have hne : ((2 * n)‼ : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * n)).ne')
  have heven : ((2 * n)‼ : ℝ) = (2 : ℝ) ^ n * (n.factorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_two_mul n
  have hmul :
      ((2 * n)‼ : ℝ) * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) =
        ((2 * n).factorial : ℝ) := by
    exact_mod_cast even_mul_odd_intDoubleFactorial n
  have hpow : ((2 : ℝ) ^ n) ^ 4 = (2 : ℝ) ^ (4 * n) := by
    rw [← pow_mul, mul_comm]
  calc
    (((2 * n)‼ : ℝ) ^ 2) /
        ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ^ 2 * (2 * (n : ℝ) + 1))
      = (((2 * n)‼ : ℝ) ^ 2 * ((2 * n)‼ : ℝ) ^ 2) /
          (((2 * n)‼ : ℝ) ^ 2 *
            ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ^ 2 * (2 * (n : ℝ) + 1))) :=
        (mul_div_mul_left _ _ hne).symm
    _ = (((2 * n)‼ : ℝ) ^ 4) /
          ((((2 * n)‼ : ℝ) * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) ^ 2 *
            (2 * (n : ℝ) + 1)) := by
        ring
    _ = (2 : ℝ) ^ (4 * n) * (n.factorial : ℝ) ^ 4 /
          (((2 * n).factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) := by
        rw [hmul, heven, mul_pow, hpow]

private theorem wallis_W_eq_doubleFactorial_div (n : ℕ) :
    Real.Wallis.W n =
      (((2 * n)‼ : ℝ) ^ 2) /
        ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) := by
  rw [Real.Wallis.W_eq_factorial_ratio, wallis_doubleFactorial_eq_pow_four_div]

/-- In double-factorial form, the Wallis partial ratio
`((2 * n)‼) ^ 2 / ((Int.doubleFactorial (2 * n - 1)) ^ 2 * (2 * n + 1))` converges to `π / 2`
as `n → ∞`. -/
theorem tendsto_wallis_doubleFactorial :
    Tendsto
      (fun n : ℕ ↦
        (((2 * n)‼ : ℝ) ^ 2) /
          ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ^ 2 * (2 * (n : ℝ) + 1)))
      atTop (𝓝 (Real.pi / 2)) :=
  Real.Wallis.tendsto_W_nhds_pi_div_two.congr wallis_W_eq_doubleFactorial_div

/-- The expanded factorial ratio `2 ^ (4 * n) * (n !) ^ 4 / (((2 * n)!) ^ 2 * (2 * n + 1))`
converges to `π / 2` as `n → ∞`. -/
theorem tendsto_two_pow_four_mul_factorial_pow_four_div :
    Tendsto
      (fun n : ℕ ↦
        (2 : ℝ) ^ (4 * n) * (n.factorial : ℝ) ^ 4 /
          (((2 * n).factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1)))
      atTop (𝓝 (Real.pi / 2)) :=
  tendsto_wallis_doubleFactorial.congr wallis_doubleFactorial_eq_pow_four_div

private theorem sqrt_wallis_factorial_ratio_eq (n : ℕ) :
    Real.sqrt
        ((2 : ℝ) ^ (4 * n) * (n.factorial : ℝ) ^ 4 /
          (((2 * n).factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1))) =
      (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 /
        (((2 * n).factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1)) := by
  have hnonneg :
      0 ≤ (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 /
        (((2 * n).factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1)) := by
    positivity
  have hsq :
      ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 /
          (((2 * n).factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1))) ^ 2 =
        (2 : ℝ) ^ (4 * n) * (n.factorial : ℝ) ^ 4 /
          (((2 * n).factorial : ℝ) ^ 2 * (2 * (n : ℝ) + 1)) := by
    have h4 : ((4 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (4 * n) := by
      rw [(by norm_num : (4 : ℝ) = 2 ^ 2), ← pow_mul, ← pow_mul]
      congr 1
      ring
    have h2n : (Real.sqrt (2 * (n : ℝ) + 1)) ^ 2 = 2 * (n : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    rw [div_pow, mul_pow, mul_pow, h4, h2n]
    ring
  rw [← hsq, Real.sqrt_sq hnonneg]

/-- Taking square roots of the Wallis factorial ratio shows that
`4 ^ n * (n !) ^ 2 / ((2 * n)! * √(2 * n + 1))` converges to `√(π / 2)` as `n → ∞`. -/
theorem tendsto_four_pow_mul_sq_factorial_div_sqrt_two_mul_add_one :
    Tendsto
      (fun n : ℕ ↦
        (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 /
          (((2 * n).factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1)))
      atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  have h :=
    (Real.continuous_sqrt.tendsto (Real.pi / 2)).comp
      tendsto_two_pow_four_mul_factorial_pow_four_div
  simpa only [Function.comp_def, sqrt_wallis_factorial_ratio_eq] using h

/-- As `n → ∞`, the central factorial ratio `4 ^ n * (n !) ^ 2 / (√n * (2 * n)!)` converges to
`√π`. -/
theorem tendsto_four_pow_mul_sq_factorial_div :
    Tendsto
      (fun n : ℕ ↦
        (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 / (Real.sqrt n * ((2 * n).factorial : ℝ)))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  have h_inv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_two_add : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 2) := by
    simpa only [add_zero] using tendsto_const_nhds.add h_inv
  have h_sqrt_factor :
      Tendsto (fun n : ℕ ↦ Real.sqrt ((2 : ℝ) + 1 / (n : ℝ))) atTop (𝓝 (Real.sqrt 2)) :=
    (Real.continuous_sqrt.tendsto 2).comp h_two_add
  have h_prod :
      Tendsto
        (fun n : ℕ ↦
          (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 /
              (((2 * n).factorial : ℝ) * Real.sqrt (2 * (n : ℝ) + 1)) *
            Real.sqrt ((2 : ℝ) + 1 / (n : ℝ)))
        atTop (𝓝 (Real.sqrt Real.pi)) := by
    have hlim : Real.sqrt (Real.pi / 2) * Real.sqrt 2 = Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Real.pi / 2) 2]
      congr 1
      ring
    simpa only [Function.comp_def, hlim] using
      tendsto_four_pow_mul_sq_factorial_div_sqrt_two_mul_add_one.mul h_sqrt_factor
  refine h_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h2n : 2 * (n : ℝ) + 1 = (n : ℝ) * ((2 : ℝ) + 1 / (n : ℝ)) := by
    field_simp
  have hsqrt :
      Real.sqrt (2 * (n : ℝ) + 1) =
        Real.sqrt (n : ℝ) * Real.sqrt ((2 : ℝ) + 1 / (n : ℝ)) := by
    rw [h2n, Real.sqrt_mul (Nat.cast_nonneg n)]
  have hfactor_ne : Real.sqrt ((2 : ℝ) + 1 / (n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hfac_ne : ((2 * n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  rw [hsqrt]
  field_simp

/-! ### Non-degenerate benchmark evaluation -/

/-- Explicit evaluation of the even and odd double factorials, their factorial product, and the
Wallis double-factorial ratio at `n = 3`. -/
theorem doubleFactorial_wallis_benchmark_witness :
    (2 * 3)‼ = 48 ∧
      (2 * 3 - 1)‼ = 15 ∧
      (2 * 3)‼ * (2 * 3 - 1)‼ = (2 * 3)! ∧
      (((2 * 3)‼ : ℝ) ^ 2) /
          ((Int.doubleFactorial (2 * (3 : ℤ) - 1) : ℝ) ^ 2 * (2 * (3 : ℝ) + 1)) =
        2304 / 1575 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h6 : (2 * 3)‼ = 48 := by decide
  have h5 : Int.doubleFactorial (2 * (3 : ℤ) - 1) = 15 := by decide
  rw [h6, h5]
  norm_num

end Papers.arxiv_2310_04872
