module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
T. M. A. Fink, "Number of ordered factorizations and recursive divisors", arXiv:2307.16691,
https://arxiv.org/abs/2307.16691. Original paper copyright (c) 2023 T. M. A. Fink, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2307_16691.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Closed-Form Formulas and Sequence Evaluations

Finite alternating binomial-sum formulas for the recursive divisor function $\kappa_0(n)$ and
Kalmár's ordered factorization function $K(n)$, MacMahon's alternating-sum formula for $K(n)$, and
verified numerical evaluations from `arXiv:2307.16691` ("Number of ordered factorizations and
recursive divisors" by T. M. A. Fink):

1. **Finite alternating binomial formula (`paper6.tex` Theorem 2 and Section 4)**:
   From the divisor-tree generation decomposition $\kappa_0(n) = \sum_{i=0}^{\Omega(n)}
   \upsilon_{i+1}(n)$ and inclusion-exclusion $\upsilon_{i+1} = \sum_{j=0}^i (-1)^{i-j}
   \binom{i}{j} \tau_{j+1}$, we obtain finite closed forms for $\kappa_0(n)$ ($n \ge 1$) and
   $2 K(n)$ ($n \ge 2$) over `ℤ` and `ℝ`, both intrinsically over `n.primeFactors` and in
   arbitrary `Fin ω`-indexed prime-power coordinates (in both $\binom{\alpha_k+j}{\alpha_k}$ and
   $\binom{\alpha_k+j}{j}$ variants), together with the $\omega = 4$ example specialization.
2. **MacMahon's formula (`paper6.tex` Section 5)**:
   From the Dirichlet-ring identity $(1 - (\zeta - 1)) K = 1$ in `ArithmeticFunction ℤ` and the
   vanishing of $((\zeta - 1)^m * g)(n)$ for $\Omega(n) < m$, we derive MacMahon's finite formula
   $K(n) = \sum_{i=1}^{\Omega(n)} \sum_{j=0}^{i-1} (-1)^j \binom{i}{j}
   \prod_{k=1}^\omega \binom{\alpha_k + i - j - 1}{\alpha_k}$ for all $n \ge 2$, together with
   the sharp $n = 1$ edge case.
3. **Table 1, Figure 1, and Section 5 sequence evaluations**:
   Algebraic and recursive checks for Table 1 ($n = 1 \dots 12$ for $K$, $\kappa_0$,
   $\tau_1 \dots \tau_4$, $\upsilon_1 \dots \upsilon_4$), Figure 1 ($n = 36$ for $\Omega$,
   $\upsilon_1 \dots \upsilon_5$, $\kappa_0$, $K$, and `Nat.divisorTree 36` statistics), and
   Open Question 4's ratio sequence $\kappa_0(n) / 2^{\alpha^*(n)}$ ($n = 1 \dots 30$, with
   $30$-th term $13$).

## Main declarations

* `ArithmeticFunction.intCast_kappaZero_eq_sum_piltzTau`,
  `ArithmeticFunction.intCast_kappaZero_eq_sum_choose_primeFactors`,
  `ArithmeticFunction.intCast_kappaZero_eq_sum_choose_primeFactors_symm`,
  `ArithmeticFunction.real_kappaZero_eq_sum_choose_primeFactors`,
  `ArithmeticFunction.two_mul_intCast_kalmarK_eq_sum_choose_primeFactors`,
  `ArithmeticFunction.two_mul_real_kalmarK_eq_sum_choose_primeFactors`.
* `ArithmeticFunction.cardFactors_prod_prime_pow`,
  `ArithmeticFunction.intCast_kappaZero_prod_prime_pow`,
  `ArithmeticFunction.intCast_kappaZero_prod_prime_pow_symm`,
  `ArithmeticFunction.real_kappaZero_prod_prime_pow`,
  `ArithmeticFunction.two_mul_intCast_kalmarK_prod_prime_pow`,
  `ArithmeticFunction.two_mul_intCast_kalmarK_prod_prime_pow_symm`,
  `ArithmeticFunction.two_mul_real_kalmarK_prod_prime_pow`,
  `ArithmeticFunction.intCast_kappaZero_four_prime_pow`.
* `ArithmeticFunction.intCast_kalmarK_eq_sum_macMahon`,
  `ArithmeticFunction.real_kalmarK_eq_sum_macMahon`,
  `ArithmeticFunction.intCast_kalmarK_prod_prime_pow_macMahon`,
  `ArithmeticFunction.real_kalmarK_prod_prime_pow_macMahon`,
  `ArithmeticFunction.macMahon_sum_one_ne_kalmarK`.
* `ArithmeticFunction.kalmarK_one_to_twelve`, `ArithmeticFunction.kappaZero_one_to_twelve`,
  `ArithmeticFunction.piltzTau_one_one_to_twelve`,
  `ArithmeticFunction.piltzTau_two_one_to_twelve`,
  `ArithmeticFunction.piltzTau_three_one_to_twelve`,
  `ArithmeticFunction.piltzTau_four_one_to_twelve`,
  `ArithmeticFunction.treeGenUpsilon_one_one_to_twelve`,
  `ArithmeticFunction.treeGenUpsilon_two_one_to_twelve`,
  `ArithmeticFunction.treeGenUpsilon_three_one_to_twelve`,
  `ArithmeticFunction.treeGenUpsilon_four_one_to_twelve`.
* `ArithmeticFunction.cardFactors_thirtySix`, `ArithmeticFunction.treeGenUpsilon_thirtySix`,
  `ArithmeticFunction.kappaZero_thirtySix`, `ArithmeticFunction.kalmarK_thirtySix`,
  `ArithmeticFunction.numSquares_divisorTree_thirtySix`,
  `ArithmeticFunction.numUnitSquares_divisorTree_thirtySix`,
  `ArithmeticFunction.treeDepth_divisorTree_thirtySix`,
  `ArithmeticFunction.generationCount_divisorTree_thirtySix`.
* `ArithmeticFunction.kappaZero_thirty`, `ArithmeticFunction.maxPrimeExponent_thirty`,
  `ArithmeticFunction.kappaZero_div_two_pow_maxPrimeExponent_thirty`,
  `ArithmeticFunction.kappaZero_div_two_pow_maxPrimeExponent_one_to_twelve`,
  `ArithmeticFunction.kappaZero_div_two_pow_maxPrimeExponent_one_to_thirty`.

## Source correspondence

* `paper6.tex`:
  - Theorem 2 (lines 216–221) and Section 4 (lines 357–396, Eq. (6), Eq. (7)):
    `intCast_kappaZero_eq_sum_piltzTau`, `intCast_kappaZero_eq_sum_choose_primeFactors`,
    `intCast_kappaZero_eq_sum_choose_primeFactors_symm`,
    `two_mul_intCast_kalmarK_eq_sum_choose_primeFactors`,
    `cardFactors_prod_prime_pow`, `intCast_kappaZero_prod_prime_pow`,
    `intCast_kappaZero_prod_prime_pow_symm`, `two_mul_intCast_kalmarK_prod_prime_pow`,
    `two_mul_intCast_kalmarK_prod_prime_pow_symm`.
  - Section 2 Example for $\omega = 4$ (lines 235–248): `intCast_kappaZero_four_prime_pow`.
  - Section 5 MacMahon's formula (lines 497–503): `intCast_kalmarK_eq_sum_macMahon`,
    `intCast_kalmarK_prod_prime_pow_macMahon`, `macMahon_sum_one_ne_kalmarK`.
  - Table 1 (lines 263–290): `kalmarK_one_to_twelve`, `kappaZero_one_to_twelve`,
    `piltzTau_one_one_to_twelve` .. `piltzTau_four_one_to_twelve`,
    `treeGenUpsilon_one_one_to_twelve` .. `treeGenUpsilon_four_one_to_twelve`.
  - Figure 1 ($n = 36$, lines 169–189): `cardFactors_thirtySix`, `treeGenUpsilon_thirtySix`,
    `kappaZero_thirtySix`, `kalmarK_thirtySix`, `numSquares_divisorTree_thirtySix`,
    `numUnitSquares_divisorTree_thirtySix`, `treeDepth_divisorTree_thirtySix`,
    `generationCount_divisorTree_thirtySix`.
  - Section 5 Open Question 4 (lines 545–547): `kappaZero_thirty`, `maxPrimeExponent_thirty`,
    `kappaZero_div_two_pow_maxPrimeExponent_thirty`,
    `kappaZero_div_two_pow_maxPrimeExponent_one_to_twelve`,
    `kappaZero_div_two_pow_maxPrimeExponent_one_to_thirty`.
-/

@[expose] public section

open Finset Nat
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Omega

namespace Papers.arxiv_2307_16691

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-! ### 1. Finite Alternating Binomial Formula for `κ₀` and `2K` -/

/-- For every `n ≠ 0`, `κ₀(n)` equals the finite alternating binomial sum of Piltz divisor
functions `τ_{j+1}(n)` over `0 ≤ j ≤ i ≤ Ω(n)`. -/
theorem intCast_kappaZero_eq_sum_piltzTau {n : ℕ} (hn : n ≠ 0) :
    (kappaZero n : ℤ) =
      ∑ i ∈ Finset.range (Ω n + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * (piltzTau (j + 1) n : ℤ) := by
  rw [kappaZero_eq_sum_treeGenUpsilon hn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ intCast_treeGenUpsilon_succ_apply i n

/-- Intrinsic finite alternating binomial-sum formula over `ℤ` for `κ₀(n)` (`n ≠ 0`) using
`(v_p(n) + j).choose (v_p(n))`. -/
theorem intCast_kappaZero_eq_sum_choose_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (kappaZero n : ℤ) =
      ∑ i ∈ Finset.range (Ω n + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ∏ p ∈ n.primeFactors, ((n.factorization p + j).choose (n.factorization p) : ℤ) := by
  rw [intCast_kappaZero_eq_sum_piltzTau hn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piltzTau_apply_eq_prod_primeFactors (j + 1) hn, Nat.cast_prod]
  refine congrArg _ (Finset.prod_congr rfl fun p _ ↦ ?_)
  rw [← Nat.add_assoc, Nat.add_sub_cancel]

/-- Symmetric intrinsic finite alternating binomial-sum formula over `ℤ` for `κ₀(n)` (`n ≠ 0`)
using `(v_p(n) + j).choose j`. -/
theorem intCast_kappaZero_eq_sum_choose_primeFactors_symm {n : ℕ} (hn : n ≠ 0) :
    (kappaZero n : ℤ) =
      ∑ i ∈ Finset.range (Ω n + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ∏ p ∈ n.primeFactors, ((n.factorization p + j).choose j : ℤ) := by
  rw [intCast_kappaZero_eq_sum_choose_primeFactors hn]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.choose_symm_add]

/-- Intrinsic finite alternating binomial-sum formula over `ℝ` for `κ₀(n)` (`n ≠ 0`). -/
theorem real_kappaZero_eq_sum_choose_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (kappaZero n : ℝ) =
      ∑ i ∈ Finset.range (Ω n + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) *
          ∏ p ∈ n.primeFactors, ((n.factorization p + j).choose (n.factorization p) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (intCast_kappaZero_eq_sum_choose_primeFactors hn)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_prod] using h

/-- Intrinsic finite alternating binomial-sum formula over `ℤ` for `2 * K(n)` when `2 ≤ n`. -/
theorem two_mul_intCast_kalmarK_eq_sum_choose_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    2 * (kalmarK n : ℤ) =
      ∑ i ∈ Finset.range (Ω n + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ∏ p ∈ n.primeFactors, ((n.factorization p + j).choose (n.factorization p) : ℤ) := by
  have h2 := congrArg (Int.cast : ℤ → ℤ) (congrArg (Nat.cast : ℕ → ℤ)
    (kappaZero_eq_two_mul_kalmarK hn))
  rw [Nat.cast_mul, Nat.cast_ofNat] at h2
  exact h2.symm.trans (intCast_kappaZero_eq_sum_choose_primeFactors (by omega))

/-- Intrinsic finite alternating binomial-sum formula over `ℝ` for `2 * K(n)` when `2 ≤ n`. -/
theorem two_mul_real_kalmarK_eq_sum_choose_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    2 * (kalmarK n : ℝ) =
      ∑ i ∈ Finset.range (Ω n + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) *
          ∏ p ∈ n.primeFactors, ((n.factorization p + j).choose (n.factorization p) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (two_mul_intCast_kalmarK_eq_sum_choose_primeFactors hn)
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_prod] using h

/-- Total number of prime factors with multiplicity for an arbitrary `Fin ω`-indexed product of
prime powers: `Ω (∏ k, p k ^ α k) = ∑ k, α k`. -/
theorem cardFactors_prod_prime_pow {ω : ℕ} {p α : Fin ω → ℕ} (hp : ∀ k, (p k).Prime) :
    Ω (∏ k : Fin ω, p k ^ α k) = ∑ k : Fin ω, α k := by
  have hprod : ∀ s : Finset (Fin ω), Ω (∏ k ∈ s, p k ^ α k) = ∑ k ∈ s, α k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      have ha0 : p a ^ α a ≠ 0 := pow_ne_zero _ (hp a).ne_zero
      have hs0 : ∏ k ∈ s, p k ^ α k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hp k).ne_zero
      rw [Finset.prod_cons, Finset.sum_cons, cardFactors_mul ha0 hs0,
        cardFactors_apply_prime_pow (hp a), ih]
  exact hprod Finset.univ

/-- Arbitrary `Fin ω`-indexed finite alternating binomial-sum formula for `κ₀` over `ℤ` in the
`(α k + j).choose (α k)` form, valid for all `ω` and all exponent tuples `α`. -/
theorem intCast_kappaZero_prod_prime_pow {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin ω, p k ^ α k) : ℤ) =
      ∑ i ∈ Finset.range (∑ k : Fin ω, α k + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ∏ k : Fin ω, ((α k + j).choose (α k) : ℤ) := by
  have hn0 : ∏ k : Fin ω, p k ^ α k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hp k).ne_zero
  rw [intCast_kappaZero_eq_sum_piltzTau hn0, cardFactors_prod_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piltzTau_apply_eq_prod_of_prime_pow (j + 1) hp_inj hp, Nat.cast_prod]
  refine congrArg _ (Finset.prod_congr rfl fun k _ ↦ ?_)
  rw [← Nat.add_assoc, Nat.add_sub_cancel]

/-- Arbitrary `Fin ω`-indexed finite alternating binomial-sum formula for `κ₀` over `ℤ` in the
symmetric `(α k + j).choose j` form, valid for all `ω` and all exponent tuples `α`. -/
theorem intCast_kappaZero_prod_prime_pow_symm {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin ω, p k ^ α k) : ℤ) =
      ∑ i ∈ Finset.range (∑ k : Fin ω, α k + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ∏ k : Fin ω, ((α k + j).choose j : ℤ) := by
  rw [intCast_kappaZero_prod_prime_pow hp_inj hp]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.choose_symm_add]

/-- Arbitrary `Fin ω`-indexed finite alternating binomial-sum formula for `κ₀` over `ℝ`. -/
theorem real_kappaZero_prod_prime_pow {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin ω, p k ^ α k) : ℝ) =
      ∑ i ∈ Finset.range (∑ k : Fin ω, α k + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) *
          ∏ k : Fin ω, ((α k + j).choose (α k) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (intCast_kappaZero_prod_prime_pow (α := α) hp_inj hp)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_prod] using h

/-- Arbitrary `Fin ω`-indexed finite alternating binomial-sum formula for `2 * K` over `ℤ` in the
`(α k + j).choose (α k)` form when `2 ≤ ∏ k, p k ^ α k`. -/
theorem two_mul_intCast_kalmarK_prod_prime_pow {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (h2 : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℤ) =
      ∑ i ∈ Finset.range (∑ k : Fin ω, α k + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ∏ k : Fin ω, ((α k + j).choose (α k) : ℤ) := by
  have hk := congrArg (Nat.cast : ℕ → ℤ) (kappaZero_eq_two_mul_kalmarK h2)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hk
  exact hk.symm.trans (intCast_kappaZero_prod_prime_pow hp_inj hp)

/-- Arbitrary `Fin ω`-indexed finite alternating binomial-sum formula for `2 * K` over `ℤ` in the
symmetric `(α k + j).choose j` form when `2 ≤ ∏ k, p k ^ α k`. -/
theorem two_mul_intCast_kalmarK_prod_prime_pow_symm {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (h2 : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℤ) =
      ∑ i ∈ Finset.range (∑ k : Fin ω, α k + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ∏ k : Fin ω, ((α k + j).choose j : ℤ) := by
  have hk := congrArg (Nat.cast : ℕ → ℤ) (kappaZero_eq_two_mul_kalmarK h2)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hk
  exact hk.symm.trans (intCast_kappaZero_prod_prime_pow_symm hp_inj hp)

/-- Arbitrary `Fin ω`-indexed finite alternating binomial-sum formula for `2 * K` over `ℝ` when
`2 ≤ ∏ k, p k ^ α k`. -/
theorem two_mul_real_kalmarK_prod_prime_pow {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (h2 : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    2 * (kalmarK (∏ k : Fin ω, p k ^ α k) : ℝ) =
      ∑ i ∈ Finset.range (∑ k : Fin ω, α k + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) *
          ∏ k : Fin ω, ((α k + j).choose (α k) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (two_mul_intCast_kalmarK_prod_prime_pow hp_inj hp h2)
  simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sum, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_prod] using h

/-- Explicit four-prime specialization (`ω = 4`) of the finite alternating binomial-sum formula for
`κ₀(p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄)`. -/
theorem intCast_kappaZero_four_prime_pow
    {p₁ p₂ p₃ p₄ α₁ α₂ α₃ α₄ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    (kappaZero (p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄) : ℤ) =
      ∑ i ∈ Finset.range (α₁ + α₂ + α₃ + α₄ + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ((α₁ + j).choose α₁ : ℤ) * ((α₂ + j).choose α₂ : ℤ) *
          ((α₃ + j).choose α₃ : ℤ) * ((α₄ + j).choose α₄ : ℤ) := by
  let p : Fin 4 → ℕ := fun k ↦ match k with
    | 0 => p₁
    | 1 => p₂
    | 2 => p₃
    | 3 => p₄
  let α : Fin 4 → ℕ := fun k ↦ match k with
    | 0 => α₁
    | 1 => α₂
    | 2 => α₃
    | 3 => α₄
  have hp_inj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first
      | rfl
      | exact absurd hab h₁₂
      | exact absurd hab h₁₃
      | exact absurd hab h₁₄
      | exact absurd hab h₂₃
      | exact absurd hab h₂₄
      | exact absurd hab h₃₄
      | exact absurd hab.symm h₁₂
      | exact absurd hab.symm h₁₃
      | exact absurd hab.symm h₁₄
      | exact absurd hab.symm h₂₃
      | exact absurd hab.symm h₂₄
      | exact absurd hab.symm h₃₄
  have hp : ∀ k, (p k).Prime := by
    intro k
    fin_cases k <;> assumption
  have hprod : ∏ k : Fin 4, p k ^ α k = p₁ ^ α₁ * p₂ ^ α₂ * p₃ ^ α₃ * p₄ ^ α₄ := by
    simp only [Fin.prod_univ_four, p, α]
  have hsum : ∑ k : Fin 4, α k = α₁ + α₂ + α₃ + α₄ := by
    simp only [Fin.sum_univ_four, α]
  have hmain := intCast_kappaZero_prod_prime_pow (α := α) hp_inj hp
  rw [hprod, hsum] at hmain
  refine hmain.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [Fin.prod_univ_four, α]
  ring

/-! ### 2. MacMahon's Formula for `K(n)` -/

private lemma one_sub_zeta_sub_one_mul_kalmarK :
    (1 - ((ζ : ArithmeticFunction ℤ) - 1)) * (kalmarK : ArithmeticFunction ℤ) = 1 := by
  have h2 : (2 : ArithmeticFunction ℤ) * (kalmarK : ArithmeticFunction ℤ) =
      1 + (ζ : ArithmeticFunction ℤ) * (kalmarK : ArithmeticFunction ℤ) := by
    ext n
    have h := congrArg (Nat.cast : ℕ → ℤ) (DFunLike.congr_fun two_smul_kalmarK n)
    rw [smul_apply, smul_eq_mul, two_mul, add_apply, Nat.cast_add, Nat.cast_add] at h
    rw [show (2 : ArithmeticFunction ℤ) = 1 + 1 by norm_num, add_mul, one_mul, add_apply,
      add_apply, ← natCoe_one, ← natCoe_mul]
    simpa only [natCoe_apply] using h
  calc
    (1 - ((ζ : ArithmeticFunction ℤ) - 1)) * (kalmarK : ArithmeticFunction ℤ)
      = (2 : ArithmeticFunction ℤ) * (kalmarK : ArithmeticFunction ℤ) -
          (ζ : ArithmeticFunction ℤ) * (kalmarK : ArithmeticFunction ℤ) := by ring
    _ = 1 := by rw [h2]; ring

private lemma zeta_sub_one_pow_mul_apply_eq_zero {m : ℕ} (g : ArithmeticFunction ℤ) {n : ℕ}
    (hn : n ≠ 0) (hOm : Ω n < m) :
    (((ζ : ArithmeticFunction ℤ) - 1) ^ m * g) n = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [_root_.pow_succ', mul_assoc, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨hmul, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : x.1 ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hn0)
    have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hn0)
    rcases eq_or_ne x.1 1 with hx1_one | hx1_ne
    · rw [hx1_one, sub_apply, natCoe_apply, zeta_apply_ne one_ne_zero, Nat.cast_one, one_one,
        sub_self, zero_mul]
    · have h1lt : 1 < x.1 := by omega
      have hOm1 : 0 < Ω x.1 := cardFactors_pos_iff_one_lt.mpr h1lt
      have hOm_eq : Ω n = Ω x.1 + Ω x.2 := by rw [← hmul, cardFactors_mul hx1 hx2]
      have hx2_lt : Ω x.2 < m := by omega
      rw [ih hx2 hx2_lt, mul_zero]

private lemma intCast_kalmarK_eq_sum_zeta_sub_one_pow {n : ℕ} (hn : 2 ≤ n) :
    (kalmarK n : ℤ) =
      ∑ i ∈ Finset.Icc 1 (Ω n), (((ζ : ArithmeticFunction ℤ) - 1) ^ i) n := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  set z1 : ArithmeticFunction ℤ := (ζ : ArithmeticFunction ℤ) - 1
  have hgeom : (∑ i ∈ Finset.range (Ω n + 1), z1 ^ i) * (1 - z1) = 1 - z1 ^ (Ω n + 1) := by
    have hg := geom_sum_mul z1 (Ω n + 1)
    linear_combination -hg
  have hconv :
      (1 - z1 ^ (Ω n + 1)) * (kalmarK : ArithmeticFunction ℤ) =
        ∑ i ∈ Finset.range (Ω n + 1), z1 ^ i := by
    calc
      (1 - z1 ^ (Ω n + 1)) * (kalmarK : ArithmeticFunction ℤ)
        = ((∑ i ∈ Finset.range (Ω n + 1), z1 ^ i) * (1 - z1)) *
            (kalmarK : ArithmeticFunction ℤ) := by rw [hgeom]
      _ = (∑ i ∈ Finset.range (Ω n + 1), z1 ^ i) *
            ((1 - z1) * (kalmarK : ArithmeticFunction ℤ)) := mul_assoc _ _ _
      _ = ∑ i ∈ Finset.range (Ω n + 1), z1 ^ i := by
          rw [one_sub_zeta_sub_one_mul_kalmarK, mul_one]
  have heval := DFunLike.congr_fun hconv n
  rw [sub_mul, one_mul, sub_apply, natCoe_apply,
    zeta_sub_one_pow_mul_apply_eq_zero _ hn0 (Nat.lt_succ_self (Ω n)), sub_zero, sum_apply,
    Finset.sum_range_succ', _root_.pow_zero, one_apply_ne hn1, add_zero] at heval
  have hIcc : Finset.Icc 1 (Ω n) = (Finset.range (Ω n)).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, ha, hax⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hIcc, Finset.sum_map]
  exact heval

private lemma zeta_sub_one_pow_apply_piltzTau {i n : ℕ} (hn : 2 ≤ n) :
    (((ζ : ArithmeticFunction ℤ) - 1) ^ i) n =
      ∑ j ∈ Finset.range i, (-1 : ℤ) ^ j * (i.choose j : ℤ) * (piltzTau (i - j) n : ℤ) := by
  have hn1 : n ≠ 1 := by omega
  rw [sub_eq_neg_add, add_pow, sum_apply, Finset.sum_range_succ]
  have hlast :
      ((-1 : ArithmeticFunction ℤ) ^ i * (ζ : ArithmeticFunction ℤ) ^ (i - i) *
        ((i.choose i : ℕ) : ArithmeticFunction ℤ)) n = 0 := by
    rw [Nat.sub_self, _root_.pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
    have hpow : (-1 : ArithmeticFunction ℤ) ^ i = ((-1 : ℤ) ^ i) • (1 : ArithmeticFunction ℤ) := by
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_one]
    rw [hpow, smul_apply, smul_eq_mul, one_apply_ne hn1, mul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm :
      (-1 : ArithmeticFunction ℤ) ^ j * (ζ : ArithmeticFunction ℤ) ^ (i - j) *
        ((i.choose j : ℕ) : ArithmeticFunction ℤ) =
      ((-1 : ℤ) ^ j * (i.choose j : ℤ)) • (piltzTau (i - j) : ArithmeticFunction ℤ) := by
    rw [coe_piltzTau_eq_divisorPow, divisorPow_natCast, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    ring
  rw [hterm, smul_apply, smul_eq_mul, natCoe_apply]

/-- MacMahon's alternating binomial-sum formula over `ℤ` for `K(n)` (`n ≥ 2`) over
`n.primeFactors`. -/
theorem intCast_kalmarK_eq_sum_macMahon {n : ℕ} (hn : 2 ≤ n) :
    (kalmarK n : ℤ) =
      ∑ i ∈ Finset.Icc 1 (Ω n), ∑ j ∈ Finset.range i,
        (-1 : ℤ) ^ j * (i.choose j : ℤ) *
          ∏ p ∈ n.primeFactors,
            ((n.factorization p + i - j - 1).choose (n.factorization p) : ℤ) := by
  have hn0 : n ≠ 0 := by omega
  rw [intCast_kalmarK_eq_sum_zeta_sub_one_pow hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zeta_sub_one_pow_apply_piltzTau hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j < i := Finset.mem_range.mp hj
  rw [piltzTau_apply_eq_prod_primeFactors (i - j) hn0, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  congr 2
  omega

/-- MacMahon's alternating binomial-sum formula over `ℝ` for `K(n)` (`n ≥ 2`) over
`n.primeFactors`. -/
theorem real_kalmarK_eq_sum_macMahon {n : ℕ} (hn : 2 ≤ n) :
    (kalmarK n : ℝ) =
      ∑ i ∈ Finset.Icc 1 (Ω n), ∑ j ∈ Finset.range i,
        (-1 : ℝ) ^ j * (i.choose j : ℝ) *
          ∏ p ∈ n.primeFactors,
            ((n.factorization p + i - j - 1).choose (n.factorization p) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (intCast_kalmarK_eq_sum_macMahon hn)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_prod] using h

/-- MacMahon's alternating binomial-sum formula over `ℤ` for `K(∏ k, p k ^ α k)` when
`2 ≤ ∏ k, p k ^ α k`. -/
theorem intCast_kalmarK_prod_prime_pow_macMahon {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (h2 : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    (kalmarK (∏ k : Fin ω, p k ^ α k) : ℤ) =
      ∑ i ∈ Finset.Icc 1 (∑ k : Fin ω, α k), ∑ j ∈ Finset.range i,
        (-1 : ℤ) ^ j * (i.choose j : ℤ) *
          ∏ k : Fin ω, ((α k + i - j - 1).choose (α k) : ℤ) := by
  rw [intCast_kalmarK_eq_sum_zeta_sub_one_pow h2, cardFactors_prod_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zeta_sub_one_pow_apply_piltzTau h2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j < i := Finset.mem_range.mp hj
  rw [piltzTau_apply_eq_prod_of_prime_pow (i - j) hp_inj hp, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 2
  omega

/-- MacMahon's alternating binomial-sum formula over `ℝ` for `K(∏ k, p k ^ α k)` when
`2 ≤ ∏ k, p k ^ α k`. -/
theorem real_kalmarK_prod_prime_pow_macMahon {ω : ℕ} {p α : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    (h2 : 2 ≤ ∏ k : Fin ω, p k ^ α k) :
    (kalmarK (∏ k : Fin ω, p k ^ α k) : ℝ) =
      ∑ i ∈ Finset.Icc 1 (∑ k : Fin ω, α k), ∑ j ∈ Finset.range i,
        (-1 : ℝ) ^ j * (i.choose j : ℝ) *
          ∏ k : Fin ω, ((α k + i - j - 1).choose (α k) : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (intCast_kalmarK_prod_prime_pow_macMahon hp_inj hp h2)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_prod] using h

/-- Edge case `n = 1` for MacMahon's formula: since `Ω 1 = 0`, the `i = 1..Ω(1)` sum is empty
(`0`), whereas `K(1) = 1`. -/
theorem macMahon_sum_one_ne_kalmarK :
    (∑ i ∈ Finset.Icc 1 (Ω 1), ∑ j ∈ Finset.range i,
      (-1 : ℤ) ^ j * (i.choose j : ℤ) *
        ∏ p ∈ (1 : ℕ).primeFactors,
          (((1 : ℕ).factorization p + i - j - 1).choose ((1 : ℕ).factorization p) : ℤ)) = 0 ∧
    (kalmarK 1 : ℤ) = 1 := by
  simp

/-! ### 3. Table 1, Figure 1 (`n = 36`), and Ratio Sequence (`n = 1..30`) Evaluations -/

private lemma piltzTau_apply_one (i : ℕ) : piltzTau i 1 = 1 := by
  rw [piltzTau_apply_eq_prod_primeFactors i one_ne_zero, Nat.primeFactors_one, Finset.prod_empty]

private lemma piltzTau_prime_pow {p k : ℕ} (hp : p.Prime) (i : ℕ) :
    piltzTau i (p ^ k) = (k + i - 1).choose k := by
  let pFun : Fin 1 → ℕ := fun _ ↦ p
  let αFun : Fin 1 → ℕ := fun _ ↦ k
  have hp_inj : Function.Injective pFun := Function.injective_of_subsingleton pFun
  have h := piltzTau_apply_eq_prod_of_prime_pow i (α := αFun) hp_inj (fun _ ↦ hp)
  simpa [pFun, αFun, Fin.prod_univ_one] using h

private lemma piltzTau_two_prime_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (i : ℕ) :
    piltzTau i (p ^ a * q ^ b) = (a + i - 1).choose a * (b + i - 1).choose b := by
  let pFun : Fin 2 → ℕ := fun k ↦ match k with
    | 0 => p
    | 1 => q
  let αFun : Fin 2 → ℕ := fun k ↦ match k with
    | 0 => a
    | 1 => b
  have hp_inj : Function.Injective pFun := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy hpq | exact absurd hxy.symm hpq
  have hp_all : ∀ k, (pFun k).Prime := by intro k; fin_cases k <;> assumption
  have h := piltzTau_apply_eq_prod_of_prime_pow i (α := αFun) hp_inj hp_all
  simpa [pFun, αFun, Fin.prod_univ_two] using h

private lemma treeGenUpsilon_two_apply (n : ℕ) :
    (treeGenUpsilon 2 n : ℤ) = (piltzTau 2 n : ℤ) - (piltzTau 1 n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h := intCast_treeGenUpsilon_succ_apply 1 n
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [piltzTau_one, zeta_apply_ne hn] at h ⊢
    norm_num at h ⊢
    linarith

private lemma treeGenUpsilon_three_apply (n : ℕ) :
    (treeGenUpsilon 3 n : ℤ) =
      (piltzTau 3 n : ℤ) - 2 * (piltzTau 2 n : ℤ) + (piltzTau 1 n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h := intCast_treeGenUpsilon_succ_apply 2 n
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [piltzTau_one, zeta_apply_ne hn] at h ⊢
    norm_num at h ⊢
    linarith

private lemma treeGenUpsilon_four_apply (n : ℕ) :
    (treeGenUpsilon 4 n : ℤ) =
      (piltzTau 4 n : ℤ) - 3 * (piltzTau 3 n : ℤ) + 3 * (piltzTau 2 n : ℤ) -
        (piltzTau 1 n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h := intCast_treeGenUpsilon_succ_apply 3 n
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [piltzTau_one, zeta_apply_ne hn] at h ⊢
    norm_num at h ⊢
    linarith

private lemma treeGenUpsilon_five_apply (n : ℕ) :
    (treeGenUpsilon 5 n : ℤ) =
      (piltzTau 5 n : ℤ) - 4 * (piltzTau 4 n : ℤ) + 6 * (piltzTau 3 n : ℤ) -
        4 * (piltzTau 2 n : ℤ) + (piltzTau 1 n : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h := intCast_treeGenUpsilon_succ_apply 4 n
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    rw [piltzTau_one, zeta_apply_ne hn] at h ⊢
    rw [show Nat.choose 4 2 = 6 by decide] at h
    norm_num at h ⊢
    linarith

private lemma kappaZero_two_prime_pow_eval {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (kappaZero (p ^ a * q ^ b) : ℤ) =
      ∑ i ∈ Finset.range (a + b + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) *
          ((a + j).choose a : ℤ) * ((b + j).choose b : ℤ) := by
  let pFun : Fin 2 → ℕ := fun k ↦ match k with
    | 0 => p
    | 1 => q
  let αFun : Fin 2 → ℕ := fun k ↦ match k with
    | 0 => a
    | 1 => b
  have hp_inj : Function.Injective pFun := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy hpq | exact absurd hxy.symm hpq
  have hp_all : ∀ k, (pFun k).Prime := by intro k; fin_cases k <;> assumption
  have h := intCast_kappaZero_prod_prime_pow (α := αFun) hp_inj hp_all
  simpa [pFun, αFun, Fin.prod_univ_two, Fin.sum_univ_two, mul_assoc] using h

private lemma kappaZero_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    kappaZero (p * q) = 6 := by
  have h := kappaZero_two_prime_pow_eval (a := 1) (b := 1) hp hq hpq
  simp only [pow_one] at h
  have hval :
      ∑ i ∈ Finset.range (1 + 1 + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((1 + j).choose 1 : ℤ) *
          ((1 + j).choose 1 : ℤ) = 6 := by
    decide
  rw [hval] at h
  exact Nat.cast_injective (R := ℤ) h

private lemma kappaZero_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    kappaZero (p ^ 2 * q) = 16 := by
  have h := kappaZero_two_prime_pow_eval (a := 2) (b := 1) hp hq hpq
  simp only [pow_one] at h
  have hval :
      ∑ i ∈ Finset.range (2 + 1 + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((2 + j).choose 2 : ℤ) *
          ((1 + j).choose 1 : ℤ) = 16 := by
    decide
  rw [hval] at h
  exact Nat.cast_injective (R := ℤ) h

private lemma kappaZero_prime_cube_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    kappaZero (p ^ 3 * q) = 40 := by
  have h := kappaZero_two_prime_pow_eval (a := 3) (b := 1) hp hq hpq
  simp only [pow_one] at h
  have hval :
      ∑ i ∈ Finset.range (3 + 1 + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((3 + j).choose 3 : ℤ) *
          ((1 + j).choose 1 : ℤ) = 40 := by
    decide
  rw [hval] at h
  exact Nat.cast_injective (R := ℤ) h

private lemma kappaZero_prime_sq_mul_prime_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    kappaZero (p ^ 2 * q ^ 2) = 52 := by
  have h := kappaZero_two_prime_pow_eval (a := 2) (b := 2) hp hq hpq
  have hval :
      ∑ i ∈ Finset.range (2 + 2 + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((2 + j).choose 2 : ℤ) *
          ((2 + j).choose 2 : ℤ) = 52 := by
    decide
  rw [hval] at h
  exact Nat.cast_injective (R := ℤ) h

private lemma kappaZero_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    kappaZero (p * q * r) = 26 := by
  let pFun : Fin 3 → ℕ := fun k ↦ match k with
    | 0 => p
    | 1 => q
    | 2 => r
  let αFun : Fin 3 → ℕ := fun _ ↦ 1
  have hp_inj : Function.Injective pFun := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      first
      | rfl
      | exact absurd hxy hpq
      | exact absurd hxy hpr
      | exact absurd hxy hqr
      | exact absurd hxy.symm hpq
      | exact absurd hxy.symm hpr
      | exact absurd hxy.symm hqr
  have hp_all : ∀ k, (pFun k).Prime := by intro k; fin_cases k <;> assumption
  have h := intCast_kappaZero_prod_prime_pow (α := αFun) hp_inj hp_all
  have hprod : ∏ k : Fin 3, pFun k ^ αFun k = p * q * r := by
    simp only [Fin.prod_univ_three, pFun, αFun, pow_one]
  have hsum : ∑ k : Fin 3, αFun k = 3 := by simp [αFun]
  rw [hprod, hsum] at h
  have hval :
      ∑ i ∈ Finset.range (3 + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ∏ k : Fin 3, ((αFun k + j).choose 1 : ℤ) = 26 := by
    decide
  simp only [αFun] at hval
  rw [hval] at h
  exact Nat.cast_injective (R := ℤ) h

private lemma maxPrimeExponent_prime_pow_mul_prime {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 1 ≤ a) :
    Nat.maxPrimeExponent (p ^ a * q) = a := by
  have hpa0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  have h2 : 2 ≤ p ^ a * q := by
    have hpa2 : 2 ≤ p ^ a := hp.two_le.trans (Nat.le_self_pow (by omega) p)
    have hq1 : 1 ≤ q := hq.pos
    nlinarith
  have hle : a ≤ Nat.maxPrimeExponent (p ^ a * q) := by
    have hfac : (p ^ a * q).factorization p = a := by
      rw [Nat.factorization_mul hpa0 hq.ne_zero, Finsupp.add_apply, hp.factorization_pow,
        hq.factorization, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, add_zero]
    calc
      a = (p ^ a * q).factorization p := hfac.symm
      _ ≤ Nat.maxPrimeExponent (p ^ a * q) := Nat.factorization_le_maxPrimeExponent (p ^ a * q) p
  have hge : Nat.maxPrimeExponent (p ^ a * q) ≤ a := by
    obtain ⟨r, _, hr_eq⟩ := Nat.exists_prime_factorization_eq_maxPrimeExponent h2
    rw [← hr_eq, Nat.factorization_mul hpa0 hq.ne_zero, Finsupp.add_apply, hp.factorization_pow,
      hq.factorization]
    by_cases hrp : r = p
    · subst hrp
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, add_zero]
    · by_cases hrq : r = q
      · subst hrq
        rw [Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_same, zero_add]
        exact ha
      · rw [Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq]
        omega
  exact le_antisymm hge hle

private lemma maxPrimeExponent_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Nat.maxPrimeExponent (p * q * r) = 1 := by
  have hpq0 : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have h2 : 2 ≤ p * q * r := by
    have hp2 : 2 ≤ p := hp.two_le
    have hqr1 : 1 ≤ q * r := Nat.mul_pos hq.pos hr.pos
    nlinarith
  have hle : 1 ≤ Nat.maxPrimeExponent (p * q * r) := Nat.one_le_maxPrimeExponent_iff.mpr h2
  have hge : Nat.maxPrimeExponent (p * q * r) ≤ 1 := by
    obtain ⟨s, _, hs_eq⟩ := Nat.exists_prime_factorization_eq_maxPrimeExponent h2
    rw [← hs_eq, Nat.factorization_mul hpq0 hr.ne_zero, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, hp.factorization, hq.factorization, hr.factorization]
    by_cases hsp : s = p
    · subst hsp
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpr]
      omega
    · by_cases hsq : s = q
      · subst hsq
        rw [Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hqr]
        omega
      · by_cases hsr : s = r
        · subst hsr
          rw [Finsupp.single_eq_of_ne hpr.symm, Finsupp.single_eq_of_ne hqr.symm,
            Finsupp.single_eq_same]
          omega
        · rw [Finsupp.single_eq_of_ne hsp, Finsupp.single_eq_of_ne hsq,
            Finsupp.single_eq_of_ne hsr]
          omega
  exact le_antisymm hge hle

private lemma piltzTau_one_to_twelve (i : ℕ) :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ piltzTau i n) =
      [1, i, i, (i + 1).choose 2, i, i * i, i, (i + 2).choose 3,
        (i + 1).choose 2, i * i, i, (i + 1).choose 2 * i] := by
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have h1 : piltzTau i 1 = 1 := piltzTau_apply_one i
  have h2 : piltzTau i 2 = i := by
    simpa [pow_one] using piltzTau_prime_pow Nat.prime_two (k := 1) i
  have h3 : piltzTau i 3 = i := by
    simpa [pow_one] using piltzTau_prime_pow Nat.prime_three (k := 1) i
  have h4 : piltzTau i 4 = (i + 1).choose 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, piltzTau_prime_pow Nat.prime_two,
      show 2 + i - 1 = i + 1 by omega]
  have h5 : piltzTau i 5 = i := by
    simpa [pow_one] using piltzTau_prime_pow hp5 (k := 1) i
  have h6 : piltzTau i 6 = i * i := by
    rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num,
      piltzTau_two_prime_pow Nat.prime_two Nat.prime_three (by decide)]
    simp
  have h7 : piltzTau i 7 = i := by
    simpa [pow_one] using piltzTau_prime_pow hp7 (k := 1) i
  have h8 : piltzTau i 8 = (i + 2).choose 3 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, piltzTau_prime_pow Nat.prime_two,
      show 3 + i - 1 = i + 2 by omega]
  have h9 : piltzTau i 9 = (i + 1).choose 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, piltzTau_prime_pow Nat.prime_three,
      show 2 + i - 1 = i + 1 by omega]
  have h10 : piltzTau i 10 = i * i := by
    rw [show (10 : ℕ) = 2 ^ 1 * 5 ^ 1 by norm_num,
      piltzTau_two_prime_pow Nat.prime_two hp5 (by decide)]
    simp
  have h11 : piltzTau i 11 = i := by
    simpa [pow_one] using piltzTau_prime_pow hp11 (k := 1) i
  have h12 : piltzTau i 12 = (i + 1).choose 2 * i := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 ^ 1 by norm_num,
      piltzTau_two_prime_pow Nat.prime_two Nat.prime_three (by decide)]
    simp [add_comm]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

/-- Values of `τ_1(n) = 1` for `n = 1..12`. -/
theorem piltzTau_one_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ piltzTau 1 n) =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  rw [piltzTau_one_to_twelve 1]
  decide

/-- Values of `τ_2(n)` for `n = 1..12`: `[1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6]`. -/
theorem piltzTau_two_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ piltzTau 2 n) =
      [1, 2, 2, 3, 2, 4, 2, 4, 3, 4, 2, 6] := by
  rw [piltzTau_one_to_twelve 2]
  decide

/-- Values of `τ_3(n)` for `n = 1..12`: `[1, 3, 3, 6, 3, 9, 3, 10, 6, 9, 3, 18]`. -/
theorem piltzTau_three_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ piltzTau 3 n) =
      [1, 3, 3, 6, 3, 9, 3, 10, 6, 9, 3, 18] := by
  rw [piltzTau_one_to_twelve 3]
  decide

/-- Values of `τ_4(n)` for `n = 1..12`: `[1, 4, 4, 10, 4, 16, 4, 20, 10, 16, 4, 40]`. -/
theorem piltzTau_four_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ piltzTau 4 n) =
      [1, 4, 4, 10, 4, 16, 4, 20, 10, 16, 4, 40] := by
  rw [piltzTau_one_to_twelve 4]
  decide

/-- Values of `υ_1(n) = 1` for `n = 1..12`. -/
theorem treeGenUpsilon_one_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ treeGenUpsilon 1 n) =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  simp [treeGenUpsilon_one]

private lemma treeGenUpsilon_two_of_piltzTau {n : ℕ} {a₁ a₂ : ℕ} (b : ℕ)
    (h1 : piltzTau 1 n = a₁) (h2 : piltzTau 2 n = a₂)
    (hb : (b : ℤ) = (a₂ : ℤ) - a₁) : treeGenUpsilon 2 n = b := by
  apply Nat.cast_injective (R := ℤ)
  rw [treeGenUpsilon_two_apply, h1, h2, hb]

private lemma treeGenUpsilon_three_of_piltzTau {n : ℕ} {a₁ a₂ a₃ : ℕ} (b : ℕ)
    (h1 : piltzTau 1 n = a₁) (h2 : piltzTau 2 n = a₂) (h3 : piltzTau 3 n = a₃)
    (hb : (b : ℤ) = (a₃ : ℤ) - 2 * a₂ + a₁) : treeGenUpsilon 3 n = b := by
  apply Nat.cast_injective (R := ℤ)
  rw [treeGenUpsilon_three_apply, h1, h2, h3, hb]

private lemma treeGenUpsilon_four_of_piltzTau {n : ℕ} {a₁ a₂ a₃ a₄ : ℕ} (b : ℕ)
    (h1 : piltzTau 1 n = a₁) (h2 : piltzTau 2 n = a₂) (h3 : piltzTau 3 n = a₃)
    (h4 : piltzTau 4 n = a₄)
    (hb : (b : ℤ) = (a₄ : ℤ) - 3 * a₃ + 3 * a₂ - a₁) :
    treeGenUpsilon 4 n = b := by
  apply Nat.cast_injective (R := ℤ)
  rw [treeGenUpsilon_four_apply, h1, h2, h3, h4, hb]

private lemma treeGenUpsilon_five_of_piltzTau {n : ℕ} {a₁ a₂ a₃ a₄ a₅ : ℕ} (b : ℕ)
    (h1 : piltzTau 1 n = a₁) (h2 : piltzTau 2 n = a₂) (h3 : piltzTau 3 n = a₃)
    (h4 : piltzTau 4 n = a₄) (h5 : piltzTau 5 n = a₅)
    (hb : (b : ℤ) = (a₅ : ℤ) - 4 * a₄ + 6 * a₃ - 4 * a₂ + a₁) :
    treeGenUpsilon 5 n = b := by
  apply Nat.cast_injective (R := ℤ)
  rw [treeGenUpsilon_five_apply, h1, h2, h3, h4, h5, hb]

private lemma list_eq_12_unpack {f : ℕ → ℕ} {v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ v₉ v₁₀ v₁₁ v₁₂ : ℕ}
    (h : [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map f =
      [v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, v₉, v₁₀, v₁₁, v₁₂]) :
    f 1 = v₁ ∧ f 2 = v₂ ∧ f 3 = v₃ ∧ f 4 = v₄ ∧ f 5 = v₅ ∧ f 6 = v₆ ∧
      f 7 = v₇ ∧ f 8 = v₈ ∧ f 9 = v₉ ∧ f 10 = v₁₀ ∧ f 11 = v₁₁ ∧ f 12 = v₁₂ := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Values of `υ_2(n)` for `n = 1..12`: `[0, 1, 1, 2, 1, 3, 1, 3, 2, 3, 1, 5]`. -/
theorem treeGenUpsilon_two_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ treeGenUpsilon 2 n) =
      [0, 1, 1, 2, 1, 3, 1, 3, 2, 3, 1, 5] := by
  obtain ⟨h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12⟩ :=
    list_eq_12_unpack piltzTau_one_one_to_twelve
  obtain ⟨h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12⟩ :=
    list_eq_12_unpack piltzTau_two_one_to_twelve
  simp only [List.map_cons, List.map_nil]
  rw [treeGenUpsilon_two_of_piltzTau 0 h1_1 h2_1 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 1 h1_2 h2_2 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 1 h1_3 h2_3 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 2 h1_4 h2_4 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 1 h1_5 h2_5 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 3 h1_6 h2_6 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 1 h1_7 h2_7 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 3 h1_8 h2_8 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 2 h1_9 h2_9 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 3 h1_10 h2_10 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 1 h1_11 h2_11 (by norm_num),
    treeGenUpsilon_two_of_piltzTau 5 h1_12 h2_12 (by norm_num)]

/-- Values of `υ_3(n)` for `n = 1..12`: `[0, 0, 0, 1, 0, 2, 0, 3, 1, 2, 0, 7]`. -/
theorem treeGenUpsilon_three_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ treeGenUpsilon 3 n) =
      [0, 0, 0, 1, 0, 2, 0, 3, 1, 2, 0, 7] := by
  obtain ⟨h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12⟩ :=
    list_eq_12_unpack piltzTau_one_one_to_twelve
  obtain ⟨h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12⟩ :=
    list_eq_12_unpack piltzTau_two_one_to_twelve
  obtain ⟨h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12⟩ :=
    list_eq_12_unpack piltzTau_three_one_to_twelve
  simp only [List.map_cons, List.map_nil]
  rw [treeGenUpsilon_three_of_piltzTau 0 h1_1 h2_1 h3_1 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 0 h1_2 h2_2 h3_2 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 0 h1_3 h2_3 h3_3 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 1 h1_4 h2_4 h3_4 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 0 h1_5 h2_5 h3_5 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 2 h1_6 h2_6 h3_6 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 0 h1_7 h2_7 h3_7 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 3 h1_8 h2_8 h3_8 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 1 h1_9 h2_9 h3_9 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 2 h1_10 h2_10 h3_10 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 0 h1_11 h2_11 h3_11 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 7 h1_12 h2_12 h3_12 (by norm_num)]

/-- Values of `υ_4(n)` for `n = 1..12`: `[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3]`. -/
theorem treeGenUpsilon_four_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ treeGenUpsilon 4 n) =
      [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3] := by
  obtain ⟨h1_1, h1_2, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, h1_11, h1_12⟩ :=
    list_eq_12_unpack piltzTau_one_one_to_twelve
  obtain ⟨h2_1, h2_2, h2_3, h2_4, h2_5, h2_6, h2_7, h2_8, h2_9, h2_10, h2_11, h2_12⟩ :=
    list_eq_12_unpack piltzTau_two_one_to_twelve
  obtain ⟨h3_1, h3_2, h3_3, h3_4, h3_5, h3_6, h3_7, h3_8, h3_9, h3_10, h3_11, h3_12⟩ :=
    list_eq_12_unpack piltzTau_three_one_to_twelve
  obtain ⟨h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7, h4_8, h4_9, h4_10, h4_11, h4_12⟩ :=
    list_eq_12_unpack piltzTau_four_one_to_twelve
  simp only [List.map_cons, List.map_nil]
  rw [treeGenUpsilon_four_of_piltzTau 0 h1_1 h2_1 h3_1 h4_1 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_2 h2_2 h3_2 h4_2 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_3 h2_3 h3_3 h4_3 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_4 h2_4 h3_4 h4_4 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_5 h2_5 h3_5 h4_5 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_6 h2_6 h3_6 h4_6 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_7 h2_7 h3_7 h4_7 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 1 h1_8 h2_8 h3_8 h4_8 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_9 h2_9 h3_9 h4_9 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_10 h2_10 h3_10 h4_10 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 0 h1_11 h2_11 h3_11 h4_11 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 3 h1_12 h2_12 h3_12 h4_12 (by norm_num)]

/-- Values of `κ₀(n)` for `n = 1..12`: `[1, 2, 2, 4, 2, 6, 2, 8, 4, 6, 2, 16]`. -/
theorem kappaZero_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ kappaZero n) =
      [1, 2, 2, 4, 2, 6, 2, 8, 4, 6, 2, 16] := by
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  simp only [List.map_cons, List.map_nil]
  rw [kappaZero_one,
    show kappaZero 2 = 2 from by simpa using kappaZero_prime_pow Nat.prime_two (k := 1),
    show kappaZero 3 = 2 from by simpa using kappaZero_prime_pow Nat.prime_three (k := 1),
    show kappaZero 4 = 4 from by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, kappaZero_prime_pow Nat.prime_two],
    show kappaZero 5 = 2 from by simpa using kappaZero_prime_pow hp5 (k := 1),
    show kappaZero 6 = 6 from by
      rw [show (6 : ℕ) = 2 * 3 by norm_num,
        kappaZero_prime_mul_prime Nat.prime_two Nat.prime_three (by decide)],
    show kappaZero 7 = 2 from by simpa using kappaZero_prime_pow hp7 (k := 1),
    kappaZero_eight,
    show kappaZero 9 = 4 from by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, kappaZero_prime_pow Nat.prime_three]
      norm_num,
    show kappaZero 10 = 6 from by
      rw [show (10 : ℕ) = 2 * 5 by norm_num,
        kappaZero_prime_mul_prime Nat.prime_two hp5 (by decide)],
    show kappaZero 11 = 2 from by simpa using kappaZero_prime_pow hp11 (k := 1),
    show kappaZero 12 = 16 from by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
        kappaZero_prime_sq_mul_prime Nat.prime_two Nat.prime_three (by decide)]]

/-- Values of `K(n)` for `n = 1..12`: `[1, 1, 1, 2, 1, 3, 1, 4, 2, 3, 1, 8]`. -/
theorem kalmarK_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (fun n ↦ kalmarK n) =
      [1, 1, 1, 2, 1, 3, 1, 4, 2, 3, 1, 8] := by
  obtain ⟨_, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ :=
    list_eq_12_unpack kappaZero_one_to_twelve
  have h2 := kappaZero_eq_two_mul_kalmarK (n := 2) (by decide)
  have h3 := kappaZero_eq_two_mul_kalmarK (n := 3) (by decide)
  have h4 := kappaZero_eq_two_mul_kalmarK (n := 4) (by decide)
  have h5 := kappaZero_eq_two_mul_kalmarK (n := 5) (by decide)
  have h6 := kappaZero_eq_two_mul_kalmarK (n := 6) (by decide)
  have h7 := kappaZero_eq_two_mul_kalmarK (n := 7) (by decide)
  have h8 := kappaZero_eq_two_mul_kalmarK (n := 8) (by decide)
  have h9 := kappaZero_eq_two_mul_kalmarK (n := 9) (by decide)
  have h10 := kappaZero_eq_two_mul_kalmarK (n := 10) (by decide)
  have h11 := kappaZero_eq_two_mul_kalmarK (n := 11) (by decide)
  have h12 := kappaZero_eq_two_mul_kalmarK (n := 12) (by decide)
  simp only [List.map_cons, List.map_nil, kalmarK_one, List.cons.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Number of prime factors with multiplicity for `36`: `Ω 36 = 4`. -/
theorem cardFactors_thirtySix : Ω 36 = 4 := by
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num,
    cardFactors_mul (by norm_num) (by norm_num),
    cardFactors_apply_prime_pow Nat.prime_two,
    cardFactors_apply_prime_pow Nat.prime_three]

/-- Divisor-tree generation counts `υ_1(36)..υ_5(36) = [1, 8, 19, 18, 6]`. -/
theorem treeGenUpsilon_thirtySix :
    [1, 2, 3, 4, 5].map (fun i ↦ treeGenUpsilon i 36) = [1, 8, 19, 18, 6] := by
  have htau (i : ℕ) : piltzTau i 36 = (i + 1).choose 2 ^ 2 := by
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num,
      piltzTau_two_prime_pow Nat.prime_two Nat.prime_three (by decide) i,
      show 2 + i - 1 = i + 1 by omega]
    ring
  have ht1 : piltzTau 1 36 = 1 := by rw [htau 1]; decide
  have ht2 : piltzTau 2 36 = 9 := by rw [htau 2]; decide
  have ht3 : piltzTau 3 36 = 36 := by rw [htau 3]; decide
  have ht4 : piltzTau 4 36 = 100 := by rw [htau 4]; decide
  have ht5 : piltzTau 5 36 = 225 := by rw [htau 5]; decide
  simp only [List.map_cons, List.map_nil, treeGenUpsilon_one, zeta_apply_ne (by decide : 36 ≠ 0)]
  rw [treeGenUpsilon_two_of_piltzTau 8 ht1 ht2 (by norm_num),
    treeGenUpsilon_three_of_piltzTau 19 ht1 ht2 ht3 (by norm_num),
    treeGenUpsilon_four_of_piltzTau 18 ht1 ht2 ht3 ht4 (by norm_num),
    treeGenUpsilon_five_of_piltzTau 6 ht1 ht2 ht3 ht4 ht5 (by norm_num)]

/-- Explicit evaluation `κ₀(36) = 52`. -/
theorem kappaZero_thirtySix : kappaZero 36 = 52 := by
  rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by norm_num]
  exact kappaZero_prime_sq_mul_prime_sq Nat.prime_two Nat.prime_three (by decide)

/-- Explicit evaluation `K(36) = 26`. -/
theorem kalmarK_thirtySix : kalmarK 36 = 26 := by
  have h := kappaZero_eq_two_mul_kalmarK (n := 36) (by decide)
  rw [kappaZero_thirtySix] at h
  omega

/-- Total square count of `Nat.divisorTree 36` is `52`. -/
theorem numSquares_divisorTree_thirtySix : (Nat.divisorTree 36).numSquares = 52 := by
  rw [Nat.DivisorTree.numSquares_divisorTree (by decide), kappaZero_thirtySix]

/-- Unit-square count of `Nat.divisorTree 36` is `26`. -/
theorem numUnitSquares_divisorTree_thirtySix : (Nat.divisorTree 36).numUnitSquares = 26 := by
  rw [Nat.DivisorTree.numUnitSquares_divisorTree (by decide), kalmarK_thirtySix]

/-- Tree depth of `Nat.divisorTree 36` is `4`. -/
theorem treeDepth_divisorTree_thirtySix : (Nat.divisorTree 36).treeDepth = 4 := by
  rw [Nat.DivisorTree.treeDepth_divisorTree (by decide), cardFactors_thirtySix]

/-- Generation counts of `Nat.divisorTree 36` at depths `0..4` equal `[1, 8, 19, 18, 6]`. -/
theorem generationCount_divisorTree_thirtySix :
    [0, 1, 2, 3, 4].map (fun i ↦ (Nat.divisorTree 36).generationCount i) = [1, 8, 19, 18, 6] := by
  have h :
      [0, 1, 2, 3, 4].map (fun i ↦ (Nat.divisorTree 36).generationCount i) =
        [1, 2, 3, 4, 5].map (fun i ↦ treeGenUpsilon i 36) := by
    simp only [List.map_cons, List.map_nil,
      Nat.DivisorTree.generationCount_divisorTree 0 (by decide : (36 : ℕ) ≠ 0),
      Nat.DivisorTree.generationCount_divisorTree 1 (by decide : (36 : ℕ) ≠ 0),
      Nat.DivisorTree.generationCount_divisorTree 2 (by decide : (36 : ℕ) ≠ 0),
      Nat.DivisorTree.generationCount_divisorTree 3 (by decide : (36 : ℕ) ≠ 0),
      Nat.DivisorTree.generationCount_divisorTree 4 (by decide : (36 : ℕ) ≠ 0)]
  exact h.trans treeGenUpsilon_thirtySix

/-- Explicit evaluation `κ₀(30) = 26`. -/
theorem kappaZero_thirty : kappaZero 30 = 26 := by
  have hp5 : Nat.Prime 5 := by decide
  rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num]
  exact kappaZero_three_primes Nat.prime_two Nat.prime_three hp5 (by decide) (by decide) (by decide)

/-- Explicit evaluation `α*(30) = 1`. -/
theorem maxPrimeExponent_thirty : Nat.maxPrimeExponent 30 = 1 := by
  have hp5 : Nat.Prime 5 := by decide
  rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num]
  exact maxPrimeExponent_three_primes Nat.prime_two Nat.prime_three hp5
    (by decide) (by decide) (by decide)

/-- Explicit evaluation `κ₀(30) / 2 ^ α*(30) = 13`. -/
theorem kappaZero_div_two_pow_maxPrimeExponent_thirty :
    kappaZero 30 / 2 ^ Nat.maxPrimeExponent 30 = 13 := by
  rw [kappaZero_thirty, maxPrimeExponent_thirty]
  norm_num

private lemma ratio_one : kappaZero 1 / 2 ^ Nat.maxPrimeExponent 1 = 1 := by
  simp [kappaZero_one]

private lemma ratio_prime {p : ℕ} (hp : p.Prime) :
    kappaZero p / 2 ^ Nat.maxPrimeExponent p = 1 := by
  have h1 : kappaZero p = 2 := by simpa using kappaZero_prime_pow hp (k := 1)
  have h2 : Nat.maxPrimeExponent p = 1 := by simpa using Nat.maxPrimeExponent_prime_pow hp (k := 1)
  rw [h1, h2]
  norm_num

private lemma ratio_prime_pow {p k : ℕ} (hp : p.Prime) :
    kappaZero (p ^ k) / 2 ^ Nat.maxPrimeExponent (p ^ k) = 1 := by
  rw [kappaZero_prime_pow hp, Nat.maxPrimeExponent_prime_pow hp, Nat.div_self (by positivity)]

private lemma ratio_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    kappaZero (p * q) / 2 ^ Nat.maxPrimeExponent (p * q) = 3 := by
  rw [kappaZero_prime_mul_prime hp hq hpq]
  have hmax : Nat.maxPrimeExponent (p * q) = 1 := by
    simpa [pow_one] using maxPrimeExponent_prime_pow_mul_prime hp hq hpq (a := 1) le_rfl
  rw [hmax]
  norm_num

private lemma ratio_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    kappaZero (p ^ 2 * q) / 2 ^ Nat.maxPrimeExponent (p ^ 2 * q) = 4 := by
  rw [kappaZero_prime_sq_mul_prime hp hq hpq,
    maxPrimeExponent_prime_pow_mul_prime hp hq hpq (a := 2) (by decide)]
  norm_num

private lemma ratio_prime_cube_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    kappaZero (p ^ 3 * q) / 2 ^ Nat.maxPrimeExponent (p ^ 3 * q) = 5 := by
  rw [kappaZero_prime_cube_mul_prime hp hq hpq,
    maxPrimeExponent_prime_pow_mul_prime hp hq hpq (a := 3) (by decide)]
  norm_num

/-- First 12 terms of `κ₀(n) / 2 ^ α*(n)`: `[1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 1, 4]`. -/
theorem kappaZero_div_two_pow_maxPrimeExponent_one_to_twelve :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map
      (fun n ↦ kappaZero n / 2 ^ Nat.maxPrimeExponent n) =
        [1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 1, 4] := by
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have h4 : kappaZero 4 / 2 ^ Nat.maxPrimeExponent 4 = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ratio_prime_pow Nat.prime_two]
  simp only [List.map_cons, List.map_nil]
  rw [ratio_one,
    ratio_prime Nat.prime_two,
    ratio_prime Nat.prime_three,
    h4,
    ratio_prime hp5,
    show (6 : ℕ) = 2 * 3 by norm_num,
    ratio_prime_mul_prime Nat.prime_two Nat.prime_three (by decide),
    ratio_prime hp7,
    show (8 : ℕ) = 2 ^ 3 by norm_num, ratio_prime_pow Nat.prime_two,
    show (9 : ℕ) = 3 ^ 2 by norm_num, ratio_prime_pow Nat.prime_three,
    show (10 : ℕ) = 2 * 5 by norm_num, ratio_prime_mul_prime Nat.prime_two hp5 (by decide),
    ratio_prime hp11,
    show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
    ratio_prime_sq_mul_prime Nat.prime_two Nat.prime_three (by decide)]

/-- First 30 terms of `κ₀(n) / 2 ^ α*(n)`, ending with `13` at `n = 30`. -/
theorem kappaZero_div_two_pow_maxPrimeExponent_one_to_thirty :
    (List.range' 1 30).map (fun n ↦ kappaZero n / 2 ^ Nat.maxPrimeExponent n) =
      [1, 1, 1, 1, 1, 3, 1, 1, 1, 3, 1, 4, 1, 3, 3, 1, 1, 4, 1, 4, 3, 3, 1, 5, 1, 3, 1, 4, 1,
        13] := by
  have h12 := kappaZero_div_two_pow_maxPrimeExponent_one_to_twelve
  have hp5 : Nat.Prime 5 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp29 : Nat.Prime 29 := by decide
  rw [show List.range' 1 30 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] ++
        [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] by decide,
    List.map_append, h12]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [ratio_prime hp13,
    show (14 : ℕ) = 2 * 7 by norm_num, ratio_prime_mul_prime Nat.prime_two hp7 (by decide),
    show (15 : ℕ) = 3 * 5 by norm_num, ratio_prime_mul_prime Nat.prime_three hp5 (by decide),
    show (16 : ℕ) = 2 ^ 4 by norm_num, ratio_prime_pow Nat.prime_two,
    ratio_prime hp17,
    show (18 : ℕ) = 3 ^ 2 * 2 by norm_num,
    ratio_prime_sq_mul_prime Nat.prime_three Nat.prime_two (by decide),
    ratio_prime hp19,
    show (20 : ℕ) = 2 ^ 2 * 5 by norm_num, ratio_prime_sq_mul_prime Nat.prime_two hp5 (by decide),
    show (21 : ℕ) = 3 * 7 by norm_num, ratio_prime_mul_prime Nat.prime_three hp7 (by decide),
    show (22 : ℕ) = 2 * 11 by norm_num, ratio_prime_mul_prime Nat.prime_two hp11 (by decide),
    ratio_prime hp23,
    show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
    ratio_prime_cube_mul_prime Nat.prime_two Nat.prime_three (by decide),
    show (25 : ℕ) = 5 ^ 2 by norm_num, ratio_prime_pow hp5,
    show (26 : ℕ) = 2 * 13 by norm_num, ratio_prime_mul_prime Nat.prime_two hp13 (by decide),
    show (27 : ℕ) = 3 ^ 3 by norm_num, ratio_prime_pow Nat.prime_three,
    show (28 : ℕ) = 2 ^ 2 * 7 by norm_num, ratio_prime_sq_mul_prime Nat.prime_two hp7 (by decide),
    ratio_prime hp29,
    kappaZero_div_two_pow_maxPrimeExponent_thirty]

end ArithmeticFunction

end Papers.arxiv_2307_16691
