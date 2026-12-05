module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kobayashi, "Applications of
   Ramanujan's work on Eisenstein series", arXiv:2304.13978 (v1),
   https://arxiv.org/abs/2304.13978. Original paper copyright (c) 2023 Masato Kobayashi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.QSeries.ThetaProduct
import Mathlib.Data.Finset.NatDivisors
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Real-Weight, Signed, and Normalized Divisor-Sum Functions

This module formalizes the divisor-sum functions and elementary/analytic identities from
Masato Kobayashi, *Applications of Ramanujan's work on Eisenstein series*
(`main.tex`, `arXiv:2304.13978v1`), strictly within
`namespace Papers.«arxiv-2304.13978»`:

1. **Real-weight divisor sums**: `realSigma` ($\sigma_s(n)$ for $s \in \mathbb{R}$),
   `realAltSigma` ($\widetilde{\sigma}_s(n)$), and `realOddSignSigma` ($\widehat{\sigma}_s(n)$),
   together with `_def` and `@[simp, grind =]` evaluation lemmas (`*_zero`, `*_one`, `*_natCast`),
   coprime multiplicativity of `realSigma`, and strict positivity for $n \neq 0$.
2. **Integer-valued and normalized divisor functions**: `altSigma`
   ($\widetilde{\sigma}_s(n) \in \mathbb{Z}$) and `oddSignSigma`
   ($\widehat{\sigma}_s(n) \in \mathbb{Z}$) for $s \in \mathbb{N}$, plus the rational-normalized
   variants `sigmaNorm`, `altSigmaNorm`, and `oddSignSigmaNorm` assigning a specified constant
   $c \in \mathbb{Q}$ at $n = 0$.
3. **Analytic Lambert series on $\lVert q \rVert < 1$**: both integer-weight identities over any
   complete normed field `𝕜` (`hasSum_lambert_sigma`, `tsum_lambert_sigma`,
   `hasSum_lambert_altSigma`, `tsum_lambert_altSigma`, `hasSum_lambert_oddSignSigma`,
   `tsum_lambert_oddSignSigma`) and real-weight ($s \in \mathbb{R}$, $q \in \mathbb{C}$) identities
   (`hasSum_lambert_realSigma`, `tsum_lambert_realSigma`, `hasSum_lambert_realAltSigma`,
   `tsum_lambert_realAltSigma`, `hasSum_lambert_realOddSignSigma`,
   `tsum_lambert_realOddSignSigma`), along with `Summable` bounds.
4. **Elementary divisor-sum identities, $2^m n$ multiplicativity, and source-discrepancy
   counterexamples**: differences with $n / 2$ (guarded by `2 ∣ n`), odd-minus-even decompositions
   of $\widetilde{\sigma}_s(n)$, the $s = 1$ odd-divisor sum formula for $\widehat{\sigma}_1(n)$,
   odd-$n$ coincidences, the weight-$1$ linear relation
   $\sigma_1(n) + \widetilde{\sigma}_1(n) = 2 \widehat{\sigma}_1(n)$, the $2^m n$ formulas
   $\sigma_s(2^m n) = \sigma_s(2^m)\sigma_s(n)$, $(2^s - 1)\sigma_s(2^m) = 2^{s(m+1)} - 1$, and
   $\sigma_1(2^m n) = (2^{m+1} - 1)\sigma_1(n)$ for odd $n$ (for both $s \in \mathbb{N}$ and
   $s \in \mathbb{R}$), plus compiling counterexamples for the $s \neq 1$ misstatements in
   Section 2.2 Remark 2 and Section 3.

## Main declarations

* `Papers.«arxiv-2304.13978».realSigma`, `Papers.«arxiv-2304.13978».realAltSigma`,
  `Papers.«arxiv-2304.13978».realOddSignSigma`, `Papers.«arxiv-2304.13978».altSigma`,
  `Papers.«arxiv-2304.13978».oddSignSigma`, `Papers.«arxiv-2304.13978».sigmaNorm`,
  `Papers.«arxiv-2304.13978».altSigmaNorm`, `Papers.«arxiv-2304.13978».oddSignSigmaNorm`.
* `Papers.«arxiv-2304.13978».hasSum_lambert_sigma`,
  `Papers.«arxiv-2304.13978».tsum_lambert_sigma`,
  `Papers.«arxiv-2304.13978».hasSum_lambert_altSigma`,
  `Papers.«arxiv-2304.13978».tsum_lambert_altSigma`,
  `Papers.«arxiv-2304.13978».hasSum_lambert_oddSignSigma`,
  `Papers.«arxiv-2304.13978».tsum_lambert_oddSignSigma`,
  `Papers.«arxiv-2304.13978».hasSum_lambert_realSigma`,
  `Papers.«arxiv-2304.13978».tsum_lambert_realSigma`,
  `Papers.«arxiv-2304.13978».hasSum_lambert_realAltSigma`,
  `Papers.«arxiv-2304.13978».tsum_lambert_realAltSigma`,
  `Papers.«arxiv-2304.13978».hasSum_lambert_realOddSignSigma`,
  `Papers.«arxiv-2304.13978».tsum_lambert_realOddSignSigma`.
* `Papers.«arxiv-2304.13978».altSigma_eq_sigma_sub`,
  `Papers.«arxiv-2304.13978».realAltSigma_eq_realSigma_sub`,
  `Papers.«arxiv-2304.13978».oddSignSigma_eq_sigma_sub`,
  `Papers.«arxiv-2304.13978».realOddSignSigma_eq_realSigma_sub`,
  `Papers.«arxiv-2304.13978».altSigma_eq_sum_odd_sub_sum_even`,
  `Papers.«arxiv-2304.13978».realAltSigma_eq_sum_odd_sub_sum_even`,
  `Papers.«arxiv-2304.13978».oddSignSigma_one_eq_sum_odd`,
  `Papers.«arxiv-2304.13978».realOddSignSigma_one_eq_sum_odd`,
  `Papers.«arxiv-2304.13978».altSigma_of_odd`, `Papers.«arxiv-2304.13978».oddSignSigma_of_odd`,
  `Papers.«arxiv-2304.13978».sigma_one_add_altSigma_one`,
  `Papers.«arxiv-2304.13978».sigmaNorm_one_add_altSigmaNorm_one`,
  `Papers.«arxiv-2304.13978».sigma_two_pow_mul`, `Papers.«arxiv-2304.13978».sigma_two_pow_geom`,
  `Papers.«arxiv-2304.13978».realSigma_two_pow_geom`,
  `Papers.«arxiv-2304.13978».sigma_one_two_pow_mul`,
  `Papers.«arxiv-2304.13978».oddSignSigma_ne_sum_odd_pow_counterexample`,
  `Papers.«arxiv-2304.13978».sigma_two_pow_mul_ne_two_pow_sub_one_counterexample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.13978v1`):

* Section 1.1 (lines 1159–1162): `realSigma`, `realSigma_def`, `realSigma_natCast`.
* Section 2.2 Definition (lines 1442–1456): `altSigma`, `oddSignSigma`, `realAltSigma`,
  `realOddSignSigma`.
* Section 2.2 Remark 1 (lines 1459–1467): `hasSum_lambert_sigma`, `tsum_lambert_sigma`,
  `hasSum_lambert_altSigma`, `tsum_lambert_altSigma`, `hasSum_lambert_oddSignSigma`,
  `tsum_lambert_oddSignSigma`, `hasSum_lambert_realSigma`, `tsum_lambert_realSigma`,
  `hasSum_lambert_realAltSigma`, `tsum_lambert_realAltSigma`,
  `hasSum_lambert_realOddSignSigma`, `tsum_lambert_realOddSignSigma`.
* Section 2.2 Remark 2 (lines 1468–1490): `altSigma_eq_sigma_sub`, `realAltSigma_eq_realSigma_sub`,
  `oddSignSigma_eq_sigma_sub`, `realOddSignSigma_eq_realSigma_sub`,
  `altSigma_eq_sum_odd_sub_sum_even`, `realAltSigma_eq_sum_odd_sub_sum_even`,
  `oddSignSigma_one_eq_sum_odd`, `realOddSignSigma_one_eq_sum_odd`, `altSigma_of_odd`,
  `oddSignSigma_of_odd`, `altSigma_eq_oddSignSigma_of_odd`, `realAltSigma_of_odd`,
  `realOddSignSigma_of_odd`, `realAltSigma_eq_realOddSignSigma_of_odd`,
  `oddSignSigma_ne_sum_odd_pow_counterexample`.
* Normalization at $n = 0$ (lines 1269, 1498, 2058, 2119, 2168, 2279): `sigmaNorm`, `altSigmaNorm`,
  `oddSignSigmaNorm`.
* Section 3 (line 2098): `sigma_one_add_altSigma_one`, `realSigma_one_add_realAltSigma_one`,
  `sigmaNorm_one_add_altSigmaNorm_one`.
* Section 3 (lines 2140–2146): `sigma_two_pow_mul`, `sigma_two_pow_geom`, `sigma_one_two_pow`,
  `sigma_one_two_pow_mul`, `realSigma_two_pow_mul`, `realSigma_two_pow_geom`,
  `realSigma_one_two_pow`, `realSigma_one_two_pow_mul`,
  `sigma_two_pow_mul_ne_two_pow_sub_one_counterexample`.

## Formalization notes

* Section 2.2 Remark 2 (`main.tex` lines 1484–1485): $\widehat{\sigma}(n)$ (defined as
  $\widehat{\sigma}_1(n)$) is equated to $\sum_{d \mid n,\, d\text{ odd}} d^s$; both the literal
  reading and $\widehat{\sigma}_s(n) = \sum_{d \mid n,\, d\text{ odd}} d^s$ fail for $s \neq 1$
  (`oddSignSigma_ne_sum_odd_pow_counterexample`), while $s = 1$ holds
  (`oddSignSigma_one_eq_sum_odd`, `realOddSignSigma_one_eq_sum_odd`).
* Section 3 (`main.tex` lines 2143–2145): $\sigma_s(2^m n) = (2^{m+1} - 1)\sigma_s(n)$ fails for
  $s \neq 1$ (`sigma_two_pow_mul_ne_two_pow_sub_one_counterexample`); we prove both the general-$s$
  coprime factorization (`sigma_two_pow_mul`, `sigma_two_pow_geom`, `realSigma_two_pow_mul`,
  `realSigma_two_pow_geom`) and the $s = 1$ formula (`sigma_one_two_pow_mul`,
  `realSigma_one_two_pow_mul`).
-/

public section

namespace Papers.arxiv_2304_13978

open ArithmeticFunction

/-! ### Integer-valued, real-weight, and normalized divisor functions -/

section Definitions

/-- The signed alternating divisor sum $\widetilde{\sigma}_s(n) = \sum_{d \mid n} (-1)^{d - 1} d^s$
in $\mathbb{Z}$ for $s, n \in \mathbb{N}$ (taking value $0$ at $n = 0$). -/
def altSigma (s n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) ^ s

/-- Defining sum formula for `altSigma`. -/
theorem altSigma_def (s n : ℕ) :
    altSigma s n = ∑ d ∈ n.divisors, (-1 : ℤ) ^ (d - 1) * (d : ℤ) ^ s := by rfl

@[simp, grind =]
theorem altSigma_zero (s : ℕ) : altSigma s 0 = 0 := by simp [altSigma_def]

@[simp, grind =]
theorem altSigma_one (s : ℕ) : altSigma s 1 = 1 := by simp [altSigma_def]

/-- Coercion of `altSigma s n` into an arbitrary ring `R`. -/
theorem cast_altSigma {R : Type*} [Ring R] (s n : ℕ) :
    (altSigma s n : R) = ∑ d ∈ n.divisors, (-1 : R) ^ (d - 1) * (d : R) ^ s := by
  rw [altSigma_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl

/-- The complementary signed divisor sum
$\widehat{\sigma}_s(n) = \sum_{d \mid n} (-1)^{n/d - 1} d^s$
in $\mathbb{Z}$ for $s, n \in \mathbb{N}$ (taking value $0$ at $n = 0$). -/
def oddSignSigma (s n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (-1 : ℤ) ^ (n / d - 1) * (d : ℤ) ^ s

/-- Defining sum formula for `oddSignSigma`. -/
theorem oddSignSigma_def (s n : ℕ) :
    oddSignSigma s n = ∑ d ∈ n.divisors, (-1 : ℤ) ^ (n / d - 1) * (d : ℤ) ^ s := by rfl

@[simp, grind =]
theorem oddSignSigma_zero (s : ℕ) : oddSignSigma s 0 = 0 := by simp [oddSignSigma_def]

@[simp, grind =]
theorem oddSignSigma_one (s : ℕ) : oddSignSigma s 1 = 1 := by simp [oddSignSigma_def]

/-- Coercion of `oddSignSigma s n` into an arbitrary ring `R`. -/
theorem cast_oddSignSigma {R : Type*} [Ring R] (s n : ℕ) :
    (oddSignSigma s n : R) = ∑ d ∈ n.divisors, (-1 : R) ^ (n / d - 1) * (d : R) ^ s := by
  rw [oddSignSigma_def, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl

/-- The real-weight divisor sum $\sigma_s(n) = \sum_{d \mid n} d^s$ for $s \in \mathbb{R}$ and
$n \in \mathbb{N}$ (vanishing at $n = 0$). -/
noncomputable def realSigma (s : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ) ^ s

/-- Defining sum formula for `realSigma`. -/
theorem realSigma_def (s : ℝ) (n : ℕ) :
    realSigma s n = ∑ d ∈ n.divisors, (d : ℝ) ^ s := by rfl

@[simp, grind =]
theorem realSigma_zero (s : ℝ) : realSigma s 0 = 0 := by simp [realSigma_def]

@[simp, grind =]
theorem realSigma_one (s : ℝ) : realSigma s 1 = 1 := by simp [realSigma_def]

@[simp, grind =]
theorem realSigma_natCast (k n : ℕ) :
    realSigma (k : ℝ) n = (ArithmeticFunction.sigma k n : ℝ) := by
  rw [realSigma_def, sigma_apply, Nat.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_pow, Real.rpow_natCast]

/-- Re-indexing `realSigma` by complementary divisors $d \mapsto n / d$. -/
theorem realSigma_eq_sum_div (s : ℝ) (n : ℕ) :
    realSigma s n = ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) ^ s := by
  rw [realSigma_def, ← Nat.sum_div_divisors]

/-- Nonnegativity of `realSigma` for all $s \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem realSigma_nonneg (s : ℝ) (n : ℕ) : 0 ≤ realSigma s n := by
  rw [realSigma_def]
  exact Finset.sum_nonneg fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) s

/-- Lower bound `1 ≤ realSigma s n` for $n \neq 0$. -/
theorem one_le_realSigma (s : ℝ) {n : ℕ} (hn : n ≠ 0) : 1 ≤ realSigma s n := by
  rw [realSigma_def]
  simpa using Finset.single_le_sum (f := fun d : ℕ ↦ (d : ℝ) ^ s)
    (fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) s) (Nat.one_mem_divisors.mpr hn)

/-- Strict positivity of `realSigma s n` for $n \neq 0$. -/
theorem realSigma_pos (s : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < realSigma s n :=
  lt_of_lt_of_le zero_lt_one (one_le_realSigma s hn)

/-- Coprime multiplicativity of `realSigma` for every $s \in \mathbb{R}$. -/
theorem realSigma_mul_of_coprime (s : ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    realSigma s (m * n) = realSigma s m * realSigma s n := by
  rw [realSigma_def, realSigma_def, realSigma_def, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    rw [Nat.divisors_mul]
    exact Finset.mem_mul.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ hpeq
    exact hmn.mul_injOn_divisors hp₁ hp₂ hpeq
  · intro d hd
    rw [Nat.divisors_mul] at hd
    rcases Finset.mem_mul.mp hd with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  · intro p _
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2)]

/-- The real-weight alternating divisor sum
$\widetilde{\sigma}_s(n) = \sum_{d \mid n} (-1)^{d - 1} d^s$ for $s \in \mathbb{R}$ and
$n \in \mathbb{N}$ (vanishing at $n = 0$). -/
noncomputable def realAltSigma (s : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (-1 : ℝ) ^ (d - 1) * (d : ℝ) ^ s

/-- Defining sum formula for `realAltSigma`. -/
theorem realAltSigma_def (s : ℝ) (n : ℕ) :
    realAltSigma s n = ∑ d ∈ n.divisors, (-1 : ℝ) ^ (d - 1) * (d : ℝ) ^ s := by rfl

@[simp, grind =]
theorem realAltSigma_zero (s : ℝ) : realAltSigma s 0 = 0 := by simp [realAltSigma_def]

@[simp, grind =]
theorem realAltSigma_one (s : ℝ) : realAltSigma s 1 = 1 := by simp [realAltSigma_def]

@[simp, grind =]
theorem realAltSigma_natCast (k n : ℕ) :
    realAltSigma (k : ℝ) n = (altSigma k n : ℝ) := by
  rw [realAltSigma_def, cast_altSigma]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Real.rpow_natCast]

/-- The real-weight complementary signed divisor sum
$\widehat{\sigma}_s(n) = \sum_{d \mid n} (-1)^{n/d - 1} d^s$ for $s \in \mathbb{R}$ and
$n \in \mathbb{N}$ (vanishing at $n = 0$). -/
noncomputable def realOddSignSigma (s : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (-1 : ℝ) ^ (n / d - 1) * (d : ℝ) ^ s

/-- Defining sum formula for `realOddSignSigma`. -/
theorem realOddSignSigma_def (s : ℝ) (n : ℕ) :
    realOddSignSigma s n = ∑ d ∈ n.divisors, (-1 : ℝ) ^ (n / d - 1) * (d : ℝ) ^ s := by rfl

@[simp, grind =]
theorem realOddSignSigma_zero (s : ℝ) : realOddSignSigma s 0 = 0 := by simp [realOddSignSigma_def]

@[simp, grind =]
theorem realOddSignSigma_one (s : ℝ) : realOddSignSigma s 1 = 1 := by simp [realOddSignSigma_def]

@[simp, grind =]
theorem realOddSignSigma_natCast (k n : ℕ) :
    realOddSignSigma (k : ℝ) n = (oddSignSigma k n : ℝ) := by
  rw [realOddSignSigma_def, cast_oddSignSigma]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Real.rpow_natCast]

/-- Rational-normalized $\sigma_s$ extending `ArithmeticFunction.sigma s` by assigning a specified
constant $c \in \mathbb{Q}$ at $n = 0$. -/
def sigmaNorm (c : ℚ) (s n : ℕ) : ℚ :=
  if n = 0 then c else (ArithmeticFunction.sigma s n : ℚ)

/-- Defining formula for `sigmaNorm`. -/
theorem sigmaNorm_def (c : ℚ) (s n : ℕ) :
    sigmaNorm c s n = if n = 0 then c else (ArithmeticFunction.sigma s n : ℚ) := by rfl

@[simp, grind =]
theorem sigmaNorm_zero (c : ℚ) (s : ℕ) : sigmaNorm c s 0 = c := by rfl

@[simp, grind =]
theorem sigmaNorm_of_ne_zero (c : ℚ) (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    sigmaNorm c s n = (ArithmeticFunction.sigma s n : ℚ) := by
  rw [sigmaNorm_def, ite_eq_right hn]

/-- Rational-normalized $\widetilde{\sigma}_s$ extending `altSigma s` by assigning a specified
constant $c \in \mathbb{Q}$ at $n = 0$. -/
def altSigmaNorm (c : ℚ) (s n : ℕ) : ℚ :=
  if n = 0 then c else (altSigma s n : ℚ)

/-- Defining formula for `altSigmaNorm`. -/
theorem altSigmaNorm_def (c : ℚ) (s n : ℕ) :
    altSigmaNorm c s n = if n = 0 then c else (altSigma s n : ℚ) := by rfl

@[simp, grind =]
theorem altSigmaNorm_zero (c : ℚ) (s : ℕ) : altSigmaNorm c s 0 = c := by rfl

@[simp, grind =]
theorem altSigmaNorm_of_ne_zero (c : ℚ) (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    altSigmaNorm c s n = (altSigma s n : ℚ) := by
  rw [altSigmaNorm_def, ite_eq_right hn]

/-- Rational-normalized $\widehat{\sigma}_s$ extending `oddSignSigma s` by assigning a specified
constant $c \in \mathbb{Q}$ at $n = 0$. -/
def oddSignSigmaNorm (c : ℚ) (s n : ℕ) : ℚ :=
  if n = 0 then c else (oddSignSigma s n : ℚ)

/-- Defining formula for `oddSignSigmaNorm`. -/
theorem oddSignSigmaNorm_def (c : ℚ) (s n : ℕ) :
    oddSignSigmaNorm c s n = if n = 0 then c else (oddSignSigma s n : ℚ) := by rfl

@[simp, grind =]
theorem oddSignSigmaNorm_zero (c : ℚ) (s : ℕ) : oddSignSigmaNorm c s 0 = c := by rfl

@[simp, grind =]
theorem oddSignSigmaNorm_of_ne_zero (c : ℚ) (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    oddSignSigmaNorm c s n = (oddSignSigma s n : ℚ) := by
  rw [oddSignSigmaNorm_def, ite_eq_right hn]

end Definitions

/-! ### Analytic Lambert series on $\lVert q \rVert < 1$ -/

section LambertSeries

private lemma norm_natCast_le_self {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) : ‖(k : 𝕜)‖ ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    refine (norm_add_le (k : 𝕜) 1).trans ?_
    rw [norm_one]; push_cast; linarith

private lemma norm_natCast_pow_le {𝕜 : Type*} [NormedField 𝕜] (k s : ℕ) :
    ‖(k : 𝕜) ^ s‖ ≤ (k : ℝ) ^ s := by
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_natCast_le_self k) s

private lemma summable_pow_succ_mul_norm_pow {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (s : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ (s + 1) * q ^ n := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq]
  exact (summable_norm_pow_mul_geometric_of_norm_lt_one (s + 1) hnorm).congr fun n ↦
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg hq n))

section CompleteNormedField

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Absolute summability of $\sum_{n = 0}^\infty \sigma_s(n) q^n$ over any complete normed field
`𝕜` whenever $\lVert q \rVert < 1$. -/
theorem summable_sigma_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    Summable fun n : ℕ ↦ (ArithmeticFunction.sigma s n : 𝕜) * q ^ n := by
  refine (summable_pow_succ_mul_norm_pow (norm_nonneg q) hq s).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  exact (norm_natCast_le_self _).trans (mod_cast ArithmeticFunction.sigma_le_pow_succ s n)

/-- Absolute summability of $\sum_{n = 0}^\infty \widetilde{\sigma}_s(n) q^n$ over any complete
normed field `𝕜` whenever $\lVert q \rVert < 1$. -/
theorem summable_altSigma_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    Summable fun n : ℕ ↦ (altSigma s n : 𝕜) * q ^ n := by
  refine (summable_pow_succ_mul_norm_pow (norm_nonneg q) hq s).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  rw [cast_altSigma]
  calc ‖∑ d ∈ n.divisors, (-1 : 𝕜) ^ (d - 1) * (d : 𝕜) ^ s‖
      ≤ ∑ d ∈ n.divisors, ‖(-1 : 𝕜) ^ (d - 1) * (d : 𝕜) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s := Finset.sum_le_sum fun d _ ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact norm_natCast_pow_le d s
    _ = (ArithmeticFunction.sigma s n : ℝ) := by
      rw [sigma_apply, Nat.cast_sum]; exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_pow]
    _ ≤ (n : ℝ) ^ (s + 1) := mod_cast ArithmeticFunction.sigma_le_pow_succ s n

/-- Absolute summability of $\sum_{n = 0}^\infty \widehat{\sigma}_s(n) q^n$ over any complete
normed field `𝕜` whenever $\lVert q \rVert < 1$. -/
theorem summable_oddSignSigma_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    Summable fun n : ℕ ↦ (oddSignSigma s n : 𝕜) * q ^ n := by
  refine (summable_pow_succ_mul_norm_pow (norm_nonneg q) hq s).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  rw [cast_oddSignSigma]
  calc ‖∑ d ∈ n.divisors, (-1 : 𝕜) ^ (n / d - 1) * (d : 𝕜) ^ s‖
      ≤ ∑ d ∈ n.divisors, ‖(-1 : 𝕜) ^ (n / d - 1) * (d : 𝕜) ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s := Finset.sum_le_sum fun d _ ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact norm_natCast_pow_le d s
    _ = (ArithmeticFunction.sigma s n : ℝ) := by
      rw [sigma_apply, Nat.cast_sum]; exact Finset.sum_congr rfl fun d _ ↦ by rw [Nat.cast_pow]
    _ ≤ (n : ℝ) ^ (s + 1) := mod_cast ArithmeticFunction.sigma_le_pow_succ s n

/-- Analytic Lambert series identity for `ArithmeticFunction.sigma` (`HasSum` form): for
$\lVert q \rVert < 1$ and $s \in \mathbb{N}$ over any complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{k^s q^k}{1 - q^k} = \sum_{n \ge 1} \sigma_s(n) q^n$. -/
theorem hasSum_lambert_sigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    HasSum (fun k : ℕ+ ↦ (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ)))
      (∑' n : ℕ+, (ArithmeticFunction.sigma s n : 𝕜) * q ^ (n : ℕ)) :=
  QSeries.hasSum_lambert_sigma hq s

/-- Analytic Lambert series identity for `ArithmeticFunction.sigma` (`tsum` form): for
$\lVert q \rVert < 1$ and $s \in \mathbb{N}$ over any complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{k^s q^k}{1 - q^k} = \sum_{n \ge 1} \sigma_s(n) q^n$. -/
theorem tsum_lambert_sigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    (∑' k : ℕ+, (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) =
      ∑' n : ℕ+, (ArithmeticFunction.sigma s n : 𝕜) * q ^ (n : ℕ) :=
  QSeries.tsum_lambert_sigma hq s

/-- Analytic Lambert series identity for `altSigma` (`HasSum` form): for $\lVert q \rVert < 1$ and
$s \in \mathbb{N}$ over any complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{(-1)^{k - 1} k^s q^k}{1 - q^k} = \sum_{n \ge 1} \widetilde{\sigma}_s(n) q^n$.
-/
theorem hasSum_lambert_altSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    HasSum
      (fun k : ℕ+ ↦ (-1 : 𝕜) ^ ((k : ℕ) - 1) * (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ)))
      (∑' n : ℕ+, (altSigma s n : 𝕜) * q ^ (n : ℕ)) := by
  simpa only [cast_altSigma] using QSeries.hasSum_lambert_altSigma hq s

/-- Analytic Lambert series identity for `altSigma` (`tsum` form): for $\lVert q \rVert < 1$ and
$s \in \mathbb{N}$ over any complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{(-1)^{k - 1} k^s q^k}{1 - q^k} = \sum_{n \ge 1} \widetilde{\sigma}_s(n) q^n$.
-/
theorem tsum_lambert_altSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    (∑' k : ℕ+, (-1 : 𝕜) ^ ((k : ℕ) - 1) * (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) =
      ∑' n : ℕ+, (altSigma s n : 𝕜) * q ^ (n : ℕ) :=
  (hasSum_lambert_altSigma hq s).tsum_eq

/-- Analytic Lambert series identity for `oddSignSigma` (`HasSum` form): for $\lVert q \rVert < 1$
and $s \in \mathbb{N}$ over any complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{k^s q^k}{1 + q^k} = \sum_{n \ge 1} \widehat{\sigma}_s(n) q^n$. -/
theorem hasSum_lambert_oddSignSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    HasSum (fun k : ℕ+ ↦ (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 + q ^ (k : ℕ)))
      (∑' n : ℕ+, (oddSignSigma s n : 𝕜) * q ^ (n : ℕ)) := by
  simpa only [cast_oddSignSigma] using QSeries.hasSum_lambert_oddSignSigma hq s

/-- Analytic Lambert series identity for `oddSignSigma` (`tsum` form): for $\lVert q \rVert < 1$
and $s \in \mathbb{N}$ over any complete normed field `𝕜`,
$\sum_{k \ge 1} \frac{k^s q^k}{1 + q^k} = \sum_{n \ge 1} \widehat{\sigma}_s(n) q^n$. -/
theorem tsum_lambert_oddSignSigma {q : 𝕜} (hq : ‖q‖ < 1) (s : ℕ) :
    (∑' k : ℕ+, (k : 𝕜) ^ s * q ^ (k : ℕ) / (1 + q ^ (k : ℕ))) =
      ∑' n : ℕ+, (oddSignSigma s n : 𝕜) * q ^ (n : ℕ) :=
  (hasSum_lambert_oddSignSigma hq s).tsum_eq

end CompleteNormedField

section RealLambertSeries

private lemma rpow_le_pow_ceil (s : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ s ≤ (d : ℝ) ^ (if s ≤ 0 then 0 else Nat.ceil s) := by
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
  split_ifs with hs
  · simpa using hs
  · exact Nat.le_ceil s

private lemma realSigma_le_sigma_ceil (s : ℝ) (n : ℕ) :
    realSigma s n ≤ (ArithmeticFunction.sigma (if s ≤ 0 then 0 else Nat.ceil s) n : ℝ) := by
  rw [realSigma_def, sigma_apply, Nat.cast_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [Nat.cast_pow]
  exact rpow_le_pow_ceil s (Nat.pos_of_mem_divisors hd)

private lemma realSigma_nonneg_of_abs (s : ℝ) (n : ℕ) :
    |realSigma s n| = realSigma s n :=
  abs_of_nonneg (realSigma_nonneg s n)

/-- Absolute summability of $\sum_{n = 0}^\infty \sigma_s(n) q^n$ for real weight
$s \in \mathbb{R}$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$. -/
theorem summable_realSigma_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    Summable fun n : ℕ ↦ (realSigma s n : ℂ) * q ^ n := by
  let N : ℕ := if s ≤ 0 then 0 else Nat.ceil s
  refine (summable_pow_succ_mul_norm_pow (norm_nonneg q) hq N).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, realSigma_nonneg_of_abs]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  exact (realSigma_le_sigma_ceil s n).trans (mod_cast ArithmeticFunction.sigma_le_pow_succ N n)

/-- Absolute summability of $\sum_{n = 0}^\infty \widetilde{\sigma}_s(n) q^n$ for real weight
$s \in \mathbb{R}$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$. -/
theorem summable_realAltSigma_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    Summable fun n : ℕ ↦ (realAltSigma s n : ℂ) * q ^ n := by
  let N : ℕ := if s ≤ 0 then 0 else Nat.ceil s
  refine (summable_pow_succ_mul_norm_pow (norm_nonneg q) hq N).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, realAltSigma_def]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  calc |∑ d ∈ n.divisors, (-1 : ℝ) ^ (d - 1) * (d : ℝ) ^ s|
      ≤ ∑ d ∈ n.divisors, |(-1 : ℝ) ^ (d - 1) * (d : ℝ) ^ s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s := Finset.sum_le_sum fun d _ ↦ by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) s)]
    _ = realSigma s n := (realSigma_def s n).symm
    _ ≤ (ArithmeticFunction.sigma N n : ℝ) := realSigma_le_sigma_ceil s n
    _ ≤ (n : ℝ) ^ (N + 1) := mod_cast ArithmeticFunction.sigma_le_pow_succ N n

/-- Absolute summability of $\sum_{n = 0}^\infty \widehat{\sigma}_s(n) q^n$ for real weight
$s \in \mathbb{R}$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$. -/
theorem summable_realOddSignSigma_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    Summable fun n : ℕ ↦ (realOddSignSigma s n : ℂ) * q ^ n := by
  let N : ℕ := if s ≤ 0 then 0 else Nat.ceil s
  refine (summable_pow_succ_mul_norm_pow (norm_nonneg q) hq N).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, realOddSignSigma_def]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  calc |∑ d ∈ n.divisors, (-1 : ℝ) ^ (n / d - 1) * (d : ℝ) ^ s|
      ≤ ∑ d ∈ n.divisors, |(-1 : ℝ) ^ (n / d - 1) * (d : ℝ) ^ s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) ^ s := Finset.sum_le_sum fun d _ ↦ by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg d) s)]
    _ = realSigma s n := (realSigma_def s n).symm
    _ ≤ (ArithmeticFunction.sigma N n : ℝ) := realSigma_le_sigma_ceil s n
    _ ≤ (n : ℝ) ^ (N + 1) := mod_cast ArithmeticFunction.sigma_le_pow_succ N n

private lemma norm_pow_lt_one_pos_complex {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

private lemma hasSum_pnat_geom_mul_complex {r : ℂ} (hr : ‖r‖ < 1) :
    HasSum (fun m : ℕ+ ↦ r ^ (m : ℕ)) (r / (1 - r)) := by
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left r
  rw [div_eq_mul_inv, hasSum_pnat_iff_hasSum_succ]
  exact hg.congr_fun fun m ↦ by rw [pow_succ']

private lemma hasSum_pnat_neg_geom_mul_complex {r : ℂ} (hr : ‖r‖ < 1) :
    HasSum (fun m : ℕ+ ↦ (-1 : ℂ) ^ ((m : ℕ) - 1) * r ^ (m : ℕ)) (r / (1 + r)) := by
  have hr' : ‖-r‖ < 1 := by simpa only [norm_neg] using hr
  have hg := (hasSum_geometric_of_norm_lt_one hr').mul_left r
  rw [sub_neg_eq_add] at hg
  rw [div_eq_mul_inv,
    hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ (-1 : ℂ) ^ (n - 1) * r ^ n)]
  exact hg.congr_fun fun m ↦ by rw [Nat.add_sub_cancel, neg_pow, pow_succ']; ring

private lemma summable_norm_lambert_prod_real {f : ℕ → ℕ → ℂ} (s : ℝ)
    (hf : ∀ k m : ℕ, 1 ≤ k → ‖f k m‖ ≤ (k : ℝ) ^ s) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun p : ℕ+ × ℕ+ ↦ ‖f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2)‖ := by
  let N : ℕ := if s ≤ 0 then 0 else Nat.ceil s
  have hsigma : Summable fun c : (n : ℕ+) × (n : ℕ).divisorsAntidiagonal ↦
      ‖f c.2.1.1 c.2.1.2 * q ^ (c.2.1.1 * c.2.1.2)‖ := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.univ_eq_attach]
    have hdom : Summable fun n : ℕ+ ↦ (n : ℝ) ^ (N + 1) * ‖q‖ ^ (n : ℕ) := by
      have hs : Summable fun n : ℕ ↦ ‖(n : ℝ) ^ (N + 1) * ‖q‖ ^ n‖ :=
        summable_norm_pow_mul_geometric_of_norm_lt_one (N + 1)
          (by simpa using hq : ‖‖q‖‖ < 1)
      refine (hs.comp_injective PNat.coe_injective).congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (norm_nonneg q) _))
    refine hdom.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [(n : ℕ).divisorsAntidiagonal.sum_attach
        fun x ↦ ‖f x.1 x.2 * q ^ (x.1 * x.2)‖,
      Nat.sum_divisorsAntidiagonal fun d m ↦ ‖f d m * q ^ (d * m)‖]
    have hle_sum : (∑ d ∈ (n : ℕ).divisors, ‖f d ((n : ℕ) / d) * q ^ (d * ((n : ℕ) / d))‖) ≤
        ∑ _ ∈ (n : ℕ).divisors, (n : ℝ) ^ N * ‖q‖ ^ (n : ℕ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
      refine (norm_mul_le _ _).trans ?_
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hd_le : (d : ℝ) ≤ n := Nat.cast_le.mpr (Nat.divisor_le hd)
      rw [norm_pow]
      exact mul_le_mul ((hf d _ hd1).trans ((rpow_le_pow_ceil s hd1).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le N)))
        le_rfl (pow_nonneg (norm_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)
    refine hle_sum.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.card_divisors_le_self n)) (by positivity)
  refine (sigmaAntidiagonalEquivProd.summable_iff.mp ?_).congr fun p ↦ rfl
  exact hsigma.congr fun c ↦ by
    dsimp only [Function.comp_def, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors]; rfl

private lemma hasSum_lambert_general_real {f : ℕ → ℕ → ℂ} (s : ℝ)
    (hf : ∀ k m : ℕ, 1 ≤ k → ‖f k m‖ ≤ (k : ℝ) ^ s) {q : ℂ} (hq : ‖q‖ < 1)
    {lhs : ℕ+ → ℂ}
    (hlhs : ∀ k : ℕ+, HasSum (fun m : ℕ+ ↦ f k m * q ^ ((k : ℕ) * (m : ℕ))) (lhs k)) :
    HasSum lhs (∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, f d ((n : ℕ) / d)) * q ^ (n : ℕ)) := by
  have hs : Summable fun p : ℕ+ × ℕ+ ↦ f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2) :=
    (summable_norm_lambert_prod_real s hf hq).of_norm
  have hrow : HasSum lhs (∑' p : ℕ+ × ℕ+, f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2)) :=
    hs.hasSum.prod_fiberwise hlhs
  have hdiag : HasSum (fun n : ℕ+ ↦ (∑ d ∈ (n : ℕ).divisors, f d ((n : ℕ) / d)) * q ^ (n : ℕ))
      (∑' p : ℕ+ × ℕ+, f p.1 p.2 * q ^ ((p.1 : ℕ) * p.2)) := by
    refine (hs.hasSum.sum_divisorsAntidiagonal
      (f := fun k m ↦ f k m * q ^ (k * m))).congr_fun fun n ↦ ?_
    rw [Nat.sum_divisorsAntidiagonal (f := fun k m ↦ f k m * q ^ (k * m)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [← hdiag.tsum_eq] at hrow
  exact hrow

/-- Analytic Lambert series identity for `realSigma` (`HasSum` form): for $\lVert q \rVert < 1$
and $s \in \mathbb{R}$,
$\sum_{k \ge 1} \frac{k^s q^k}{1 - q^k} = \sum_{n \ge 1} \sigma_s(n) q^n$. -/
theorem hasSum_lambert_realSigma {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    HasSum (fun k : ℕ+ ↦ (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) / (1 - q ^ (k : ℕ)))
      (∑' n : ℕ+, (realSigma s n : ℂ) * q ^ (n : ℕ)) := by
  have hf : ∀ k m : ℕ, 1 ≤ k → ‖(((k : ℝ) ^ s : ℝ) : ℂ)‖ ≤ (k : ℝ) ^ s := fun k _ _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) s)]
  have hlhs : ∀ k : ℕ+,
      HasSum (fun m : ℕ+ ↦ (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ ((k : ℕ) * (m : ℕ)))
        ((((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) := fun k ↦ by
    have hr := norm_pow_lt_one_pos_complex hq k.2
    rw [mul_div_assoc]
    exact ((hasSum_pnat_geom_mul_complex hr).mul_left _).congr_fun fun m ↦ by
      rw [← pow_mul]; congr 2
  have hmain := hasSum_lambert_general_real s hf hq hlhs
  rw [show (∑' n : ℕ+, (realSigma s n : ℂ) * q ^ (n : ℕ)) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (((d : ℝ) ^ s : ℝ) : ℂ)) * q ^ (n : ℕ) from
    tsum_congr fun n ↦ by rw [realSigma_def, Complex.ofReal_sum]]
  exact hmain

/-- Analytic Lambert series identity for `realSigma` (`tsum` form): for $\lVert q \rVert < 1$
and $s \in \mathbb{R}$,
$\sum_{k \ge 1} \frac{k^s q^k}{1 - q^k} = \sum_{n \ge 1} \sigma_s(n) q^n$. -/
theorem tsum_lambert_realSigma {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    (∑' k : ℕ+, (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) / (1 - q ^ (k : ℕ))) =
      ∑' n : ℕ+, (realSigma s n : ℂ) * q ^ (n : ℕ) :=
  (hasSum_lambert_realSigma hq s).tsum_eq

/-- Analytic Lambert series identity for `realAltSigma` (`HasSum` form): for $\lVert q \rVert < 1$
and $s \in \mathbb{R}$,
$\sum_{k \ge 1} \frac{(-1)^{k - 1} k^s q^k}{1 - q^k} =
\sum_{n \ge 1} \widetilde{\sigma}_s(n) q^n$. -/
theorem hasSum_lambert_realAltSigma {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    HasSum
      (fun k : ℕ+ ↦
        (-1 : ℂ) ^ ((k : ℕ) - 1) * (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) /
          (1 - q ^ (k : ℕ)))
      (∑' n : ℕ+, (realAltSigma s n : ℂ) * q ^ (n : ℕ)) := by
  have hf : ∀ k m : ℕ, 1 ≤ k →
      ‖(-1 : ℂ) ^ (k - 1) * (((k : ℝ) ^ s : ℝ) : ℂ)‖ ≤ (k : ℝ) ^ s :=
    fun k _ _ ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) s)]
  have hlhs : ∀ k : ℕ+, HasSum
      (fun m : ℕ+ ↦
        (-1 : ℂ) ^ ((k : ℕ) - 1) * (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ ((k : ℕ) * (m : ℕ)))
      ((-1 : ℂ) ^ ((k : ℕ) - 1) * (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) /
        (1 - q ^ (k : ℕ))) :=
    fun k ↦ by
      have hr := norm_pow_lt_one_pos_complex hq k.2
      rw [mul_div_assoc]
      exact ((hasSum_pnat_geom_mul_complex hr).mul_left _).congr_fun fun m ↦ by
        rw [← pow_mul]; congr 2
  have hmain := hasSum_lambert_general_real s hf hq hlhs
  rw [show (∑' n : ℕ+, (realAltSigma s n : ℂ) * q ^ (n : ℕ)) =
      ∑' n : ℕ+,
        (∑ d ∈ (n : ℕ).divisors, (-1 : ℂ) ^ (d - 1) * (((d : ℝ) ^ s : ℝ) : ℂ)) * q ^ (n : ℕ)
      from tsum_congr fun n ↦ by
        rw [realAltSigma_def, Complex.ofReal_sum]
        exact congrArg (· * q ^ (n : ℕ)) (Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl)]
  exact hmain

/-- Analytic Lambert series identity for `realAltSigma` (`tsum` form): for $\lVert q \rVert < 1$
and $s \in \mathbb{R}$,
$\sum_{k \ge 1} \frac{(-1)^{k - 1} k^s q^k}{1 - q^k} =
\sum_{n \ge 1} \widetilde{\sigma}_s(n) q^n$. -/
theorem tsum_lambert_realAltSigma {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    (∑' k : ℕ+,
        (-1 : ℂ) ^ ((k : ℕ) - 1) * (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) /
          (1 - q ^ (k : ℕ))) =
      ∑' n : ℕ+, (realAltSigma s n : ℂ) * q ^ (n : ℕ) :=
  (hasSum_lambert_realAltSigma hq s).tsum_eq

/-- Analytic Lambert series identity for `realOddSignSigma` (`HasSum` form): for
$\lVert q \rVert < 1$ and $s \in \mathbb{R}$,
$\sum_{k \ge 1} \frac{k^s q^k}{1 + q^k} = \sum_{n \ge 1} \widehat{\sigma}_s(n) q^n$. -/
theorem hasSum_lambert_realOddSignSigma {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    HasSum (fun k : ℕ+ ↦ (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) / (1 + q ^ (k : ℕ)))
      (∑' n : ℕ+, (realOddSignSigma s n : ℂ) * q ^ (n : ℕ)) := by
  have hf : ∀ k m : ℕ, 1 ≤ k →
      ‖(-1 : ℂ) ^ (m - 1) * (((k : ℝ) ^ s : ℝ) : ℂ)‖ ≤ (k : ℝ) ^ s :=
    fun k _ _ ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) s)]
  have hlhs : ∀ k : ℕ+, HasSum
      (fun m : ℕ+ ↦
        (-1 : ℂ) ^ ((m : ℕ) - 1) * (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ ((k : ℕ) * (m : ℕ)))
      ((((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) / (1 + q ^ (k : ℕ))) := fun k ↦ by
    have hr := norm_pow_lt_one_pos_complex hq k.2
    rw [mul_div_assoc]
    exact ((hasSum_pnat_neg_geom_mul_complex hr).mul_left _).congr_fun fun m ↦ by
      rw [← pow_mul, ← mul_assoc, mul_comm (((k : ℝ) ^ s : ℝ) : ℂ)]; congr 2
  have hmain := hasSum_lambert_general_real s hf hq hlhs
  rw [show (∑' n : ℕ+, (realOddSignSigma s n : ℂ) * q ^ (n : ℕ)) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors,
        (-1 : ℂ) ^ ((n : ℕ) / d - 1) * (((d : ℝ) ^ s : ℝ) : ℂ)) * q ^ (n : ℕ) from
    tsum_congr fun n ↦ by
      rw [realOddSignSigma_def, Complex.ofReal_sum]
      exact congrArg (· * q ^ (n : ℕ)) (Finset.sum_congr rfl fun d _ ↦ by push_cast; rfl)]
  exact hmain

/-- Analytic Lambert series identity for `realOddSignSigma` (`tsum` form): for
$\lVert q \rVert < 1$ and $s \in \mathbb{R}$,
$\sum_{k \ge 1} \frac{k^s q^k}{1 + q^k} = \sum_{n \ge 1} \widehat{\sigma}_s(n) q^n$. -/
theorem tsum_lambert_realOddSignSigma {q : ℂ} (hq : ‖q‖ < 1) (s : ℝ) :
    (∑' k : ℕ+, (((k : ℝ) ^ s : ℝ) : ℂ) * q ^ (k : ℕ) / (1 + q ^ (k : ℕ))) =
      ∑' n : ℕ+, (realOddSignSigma s n : ℂ) * q ^ (n : ℕ) :=
  (hasSum_lambert_realOddSignSigma hq s).tsum_eq

end RealLambertSeries

end LambertSeries

/-! ### Elementary divisor-sum identities and $2^m n$ multiplicativity -/

section Identities

private lemma sum_divisors_neg_one_pow_sub_one {R : Type*} [Ring R] (f : ℕ → R) (n : ℕ) :
    ∑ d ∈ n.divisors, (-1 : R) ^ (d - 1) * f d =
      (∑ d ∈ n.divisors with Odd d, f d) - ∑ d ∈ n.divisors with Even d, f d := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors Odd (fun d ↦ (-1 : R) ^ (d - 1) * f d),
    sub_eq_add_neg]
  have hodd : ∑ d ∈ n.divisors with Odd d, (-1 : R) ^ (d - 1) * f d =
      ∑ d ∈ n.divisors with Odd d, f d := Finset.sum_congr rfl fun d hd ↦ by
    rcases (Finset.mem_filter.mp hd).2 with ⟨k, rfl⟩
    rw [(show Even (2 * k + 1 - 1) from ⟨k, by omega⟩).neg_one_pow, one_mul]
  have heven : ∑ d ∈ n.divisors with ¬Odd d, (-1 : R) ^ (d - 1) * f d =
      -∑ d ∈ n.divisors with Even d, f d := by
    rw [Finset.filter_congr fun d _ ↦ Nat.not_odd_iff_even, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmem := Finset.mem_filter.mp hd
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hmem.1
    obtain ⟨k, hk⟩ := hmem.2
    rcases k with _ | k
    · omega
    · rw [(show Odd (d - 1) from ⟨k, by omega⟩).neg_one_pow, neg_one_mul]
  rw [hodd, heven]

private lemma sum_divisors_filter_even {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ d ∈ n.divisors with Even d, f d) =
      if 2 ∣ n then ∑ k ∈ (n / 2).divisors, f (2 * k) else 0 := by
  split_ifs with h2
  · refine Finset.sum_nbij' (fun d ↦ d / 2) (fun k ↦ 2 * k) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_even⟩
      have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd_mem
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
      have h2d : 2 ∣ d := even_iff_two_dvd.mp hd_even
      have hm0 : n / 2 ≠ 0 := fun hz ↦ hn0 (by rw [← Nat.mul_div_cancel' h2, hz, mul_zero])
      rw [Nat.mem_divisors]
      refine ⟨?_, hm0⟩
      rwa [← Nat.mul_dvd_mul_iff_left two_pos, Nat.mul_div_cancel' h2d, Nat.mul_div_cancel' h2]
    · intro k hk
      rw [Nat.mem_divisors] at hk
      rw [Finset.mem_filter, Nat.mem_divisors]
      have hn0 : n ≠ 0 := by rintro rfl; simp at hk
      exact ⟨⟨(Nat.mul_dvd_mul_left 2 hk.1).trans (by rw [Nat.mul_div_cancel' h2]), hn0⟩,
        even_two_mul k⟩
    · intro d hd
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Finset.mem_filter.mp hd).2)
    · intro k _
      exact Nat.mul_div_cancel_left k two_pos
    · intro d hd
      rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (Finset.mem_filter.mp hd).2)]
  · rw [Finset.filter_eq_empty_iff.mpr fun d hd hev ↦
      h2 ((even_iff_two_dvd.mp hev).trans (Nat.dvd_of_mem_divisors hd)), Finset.sum_empty]

private lemma sum_divisors_eq_sum_odd_add_even {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) :
    ∑ d ∈ n.divisors, f d =
      (∑ d ∈ n.divisors with Odd d, f d) +
        if 2 ∣ n then ∑ k ∈ (n / 2).divisors, f (2 * k) else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors Odd f,
    Finset.filter_congr fun d _ ↦ Nat.not_odd_iff_even, sum_divisors_filter_even]

private lemma sum_divisors_neg_one_pow_div_sub_one {R : Type*} [Ring R] (f : ℕ → R) (n : ℕ) :
    ∑ d ∈ n.divisors, (-1 : R) ^ (n / d - 1) * f d =
      (∑ d ∈ n.divisors, f d) - if 2 ∣ n then 2 * ∑ d ∈ (n / 2).divisors, f d else 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  by_cases h2 : 2 ∣ n
  · rw [ite_eq_left h2]
    have hm0 : n / 2 ≠ 0 := fun hz ↦ hn0 (by rw [← Nat.mul_div_cancel' h2, hz, mul_zero])
    have hsub : (n / 2).divisors ⊆ n.divisors :=
      Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd h2)
    have hterm : ∀ d ∈ n.divisors, (-1 : R) ^ (n / d - 1) * f d =
        f d - if d ∈ (n / 2).divisors then 2 * f d else 0 := fun d hd ↦ by
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.divisor_le hd) hd_pos
      by_cases hmem : d ∈ (n / 2).divisors
      · rw [ite_eq_left hmem]
        have h2d : 2 * d ∣ n :=
          (Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hmem)).trans
            (by rw [Nat.mul_div_cancel' h2])
        have hq_even : Even (n / d) := by
          rw [even_iff_two_dvd]; rcases h2d with ⟨k, hk⟩
          exact ⟨k, by rw [hk, mul_assoc, mul_comm d k, ← mul_assoc,
            Nat.mul_div_cancel _ hd_pos, mul_comm]⟩
        obtain ⟨k, hk⟩ := hq_even
        rcases k with _ | k
        · omega
        · rw [(show Odd (n / d - 1) from ⟨k, by omega⟩).neg_one_pow, neg_one_mul, two_mul]; abel
      · rw [ite_eq_right hmem]
        have hndm : ¬ (d ∣ n / 2) := fun h ↦ hmem (Nat.mem_divisors.mpr ⟨h, hm0⟩)
        have hq_odd : Odd (n / d) := by
          rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; rintro ⟨k, hk⟩; apply hndm
          rw [← Nat.mul_dvd_mul_iff_left two_pos, Nat.mul_div_cancel' h2]
          exact ⟨k, by rw [← Nat.mul_div_cancel' hd_dvd, hk]; ring⟩
        rcases hq_odd with ⟨k, hk⟩
        rw [(show Even (n / d - 1) from ⟨k, by omega⟩).neg_one_pow, one_mul, sub_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Finset.mul_sum]
  · rw [ite_eq_right h2, sub_zero]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_odd : Odd (n / d) := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact fun h2q ↦ h2 (h2q.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    rcases hq_odd with ⟨k, hk⟩
    rw [(show Even (n / d - 1) from ⟨k, by omega⟩).neg_one_pow, one_mul]

/-- Odd-minus-even divisor decomposition of `altSigma`:
$\widetilde{\sigma}_s(n) = \sum_{d \mid n,\, d\text{ odd}} d^s -
\sum_{d \mid n,\, d\text{ even}} d^s$ for $s, n \in \mathbb{N}$. -/
theorem altSigma_eq_sum_odd_sub_sum_even (s n : ℕ) :
    altSigma s n =
      (∑ d ∈ n.divisors with Odd d, (d : ℤ) ^ s) -
        ∑ d ∈ n.divisors with Even d, (d : ℤ) ^ s := by
  rw [altSigma_def]; exact sum_divisors_neg_one_pow_sub_one (fun d ↦ (d : ℤ) ^ s) n

/-- Odd-minus-even divisor decomposition of `realAltSigma`:
$\widetilde{\sigma}_s(n) = \sum_{d \mid n,\, d\text{ odd}} d^s -
\sum_{d \mid n,\, d\text{ even}} d^s$ for $s \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem realAltSigma_eq_sum_odd_sub_sum_even (s : ℝ) (n : ℕ) :
    realAltSigma s n =
      (∑ d ∈ n.divisors with Odd d, (d : ℝ) ^ s) -
        ∑ d ∈ n.divisors with Even d, (d : ℝ) ^ s := by
  rw [realAltSigma_def]; exact sum_divisors_neg_one_pow_sub_one (fun d ↦ (d : ℝ) ^ s) n

/-- Difference formula for `altSigma`:
$\widetilde{\sigma}_s(n) = \sigma_s(n) - 2^{s + 1} \sigma_s(n / 2)$ (with the second term equal to
$0$ when $2 \nmid n$) for $s, n \in \mathbb{N}$. -/
theorem altSigma_eq_sigma_sub (s n : ℕ) :
    altSigma s n =
      (ArithmeticFunction.sigma s n : ℤ) -
        if 2 ∣ n then 2 ^ (s + 1) * (ArithmeticFunction.sigma s (n / 2) : ℤ) else 0 := by
  rw [altSigma_eq_sum_odd_sub_sum_even]
  have hsum : (ArithmeticFunction.sigma s n : ℤ) =
      (∑ d ∈ n.divisors with Odd d, (d : ℤ) ^ s) +
        if 2 ∣ n then 2 ^ s * (ArithmeticFunction.sigma s (n / 2) : ℤ) else 0 := by
    rw [sigma_apply, Nat.cast_sum,
      show ∑ d ∈ n.divisors, ((d ^ s : ℕ) : ℤ) = ∑ d ∈ n.divisors, (d : ℤ) ^ s from
        Finset.sum_congr rfl fun d _ ↦ Nat.cast_pow d s,
      sum_divisors_eq_sum_odd_add_even]
    congr 1; split_ifs with h2
    · rw [sigma_apply, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    · rfl
  have hev : ∑ d ∈ n.divisors with Even d, (d : ℤ) ^ s =
      if 2 ∣ n then 2 ^ s * (ArithmeticFunction.sigma s (n / 2) : ℤ) else 0 := by
    rw [sum_divisors_filter_even]; split_ifs with h2
    · rw [sigma_apply, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    · rfl
  rw [hsum, hev]; split_ifs
  · rw [pow_succ']; ring
  · ring

/-- Difference formula for `realAltSigma`:
$\widetilde{\sigma}_s(n) = \sigma_s(n) - 2^{s + 1} \sigma_s(n / 2)$ (with the second term equal to
$0$ when $2 \nmid n$) for $s \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem realAltSigma_eq_realSigma_sub (s : ℝ) (n : ℕ) :
    realAltSigma s n =
      realSigma s n - if 2 ∣ n then (2 : ℝ) ^ (s + 1) * realSigma s (n / 2) else 0 := by
  rw [realAltSigma_eq_sum_odd_sub_sum_even]
  have hpow : ∀ k : ℕ, ((2 * k : ℕ) : ℝ) ^ s = (2 : ℝ) ^ s * (k : ℝ) ^ s := fun k ↦ by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hsum : realSigma s n =
      (∑ d ∈ n.divisors with Odd d, (d : ℝ) ^ s) +
        if 2 ∣ n then (2 : ℝ) ^ s * realSigma s (n / 2) else 0 := by
    rw [realSigma_def, sum_divisors_eq_sum_odd_add_even]; congr 1; split_ifs
    · rw [realSigma_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hpow k
    · rfl
  have hev : ∑ d ∈ n.divisors with Even d, (d : ℝ) ^ s =
      if 2 ∣ n then (2 : ℝ) ^ s * realSigma s (n / 2) else 0 := by
    rw [sum_divisors_filter_even]; split_ifs
    · rw [realSigma_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hpow k
    · rfl
  rw [hsum, hev]; split_ifs
  · rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
  · ring

/-- Difference formula for `oddSignSigma`:
$\widehat{\sigma}_s(n) = \sigma_s(n) - 2 \sigma_s(n / 2)$ (with the second term equal to $0$ when
$2 \nmid n$) for $s, n \in \mathbb{N}$. -/
theorem oddSignSigma_eq_sigma_sub (s n : ℕ) :
    oddSignSigma s n =
      (ArithmeticFunction.sigma s n : ℤ) -
        if 2 ∣ n then 2 * (ArithmeticFunction.sigma s (n / 2) : ℤ) else 0 := by
  rw [oddSignSigma_def, sum_divisors_neg_one_pow_div_sub_one, sigma_apply, sigma_apply,
    Nat.cast_sum, Nat.cast_sum]
  have hpow : ∀ m : ℕ, ∑ d ∈ m.divisors, ((d ^ s : ℕ) : ℤ) = ∑ d ∈ m.divisors, (d : ℤ) ^ s :=
    fun m ↦ Finset.sum_congr rfl fun d _ ↦ Nat.cast_pow d s
  rw [hpow n, hpow (n / 2)]

/-- Difference formula for `realOddSignSigma`:
$\widehat{\sigma}_s(n) = \sigma_s(n) - 2 \sigma_s(n / 2)$ (with the second term equal to $0$ when
$2 \nmid n$) for $s \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem realOddSignSigma_eq_realSigma_sub (s : ℝ) (n : ℕ) :
    realOddSignSigma s n =
      realSigma s n - if 2 ∣ n then 2 * realSigma s (n / 2) else 0 := by
  rw [realOddSignSigma_def, sum_divisors_neg_one_pow_div_sub_one, realSigma_def, realSigma_def]

/-- Weight-$1$ odd-divisor formula for `oddSignSigma`:
$\widehat{\sigma}_1(n) = \sum_{d \mid n,\, d\text{ odd}} d$ for all $n \in \mathbb{N}$. -/
theorem oddSignSigma_one_eq_sum_odd (n : ℕ) :
    oddSignSigma 1 n = ∑ d ∈ n.divisors with Odd d, (d : ℤ) := by
  rw [oddSignSigma_eq_sigma_sub 1 n]
  have hsig : (ArithmeticFunction.sigma 1 n : ℤ) =
      (∑ d ∈ n.divisors with Odd d, (d : ℤ)) +
        if 2 ∣ n then 2 * (ArithmeticFunction.sigma 1 (n / 2) : ℤ) else 0 := by
    rw [sigma_one_apply, Nat.cast_sum, sum_divisors_eq_sum_odd_add_even]; congr 1; split_ifs
    · rw [sigma_one_apply, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_mul, Nat.cast_ofNat]
    · rfl
  rw [hsig, add_sub_cancel_right]

/-- Weight-$1$ odd-divisor formula for `realOddSignSigma`:
$\widehat{\sigma}_1(n) = \sum_{d \mid n,\, d\text{ odd}} d$ for all $n \in \mathbb{N}$. -/
theorem realOddSignSigma_one_eq_sum_odd (n : ℕ) :
    realOddSignSigma 1 n = ∑ d ∈ n.divisors with Odd d, (d : ℝ) := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, realOddSignSigma_natCast,
    oddSignSigma_one_eq_sum_odd, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ Int.cast_natCast d

/-- Compiling counterexample for Section 2.2 Remark 2 (`main.tex` lines 1484–1485): for $s = 2$,
neither $\widehat{\sigma}_1(3)$ nor $\widehat{\sigma}_2(2)$ equals
$\sum_{d \mid n,\, d\text{ odd}} d^2$. -/
theorem oddSignSigma_ne_sum_odd_pow_counterexample :
    oddSignSigma 1 3 ≠ (∑ d ∈ (3 : ℕ).divisors with Odd d, (d : ℤ) ^ 2) ∧
      oddSignSigma 2 2 ≠ (∑ d ∈ (2 : ℕ).divisors with Odd d, (d : ℤ) ^ 2) := by
  rw [oddSignSigma_def, oddSignSigma_def]; decide

/-- For odd $n$, $\widetilde{\sigma}_s(n) = \sigma_s(n)$ for all $s \in \mathbb{N}$. -/
theorem altSigma_of_odd (s : ℕ) {n : ℕ} (hn : Odd n) :
    altSigma s n = (ArithmeticFunction.sigma s n : ℤ) := by
  rw [altSigma_eq_sigma_sub, ite_eq_right hn.not_two_dvd_nat, sub_zero]

/-- For odd $n$, $\widehat{\sigma}_s(n) = \sigma_s(n)$ for all $s \in \mathbb{N}$. -/
theorem oddSignSigma_of_odd (s : ℕ) {n : ℕ} (hn : Odd n) :
    oddSignSigma s n = (ArithmeticFunction.sigma s n : ℤ) := by
  rw [oddSignSigma_eq_sigma_sub, ite_eq_right hn.not_two_dvd_nat, sub_zero]

/-- For odd $n$, $\widetilde{\sigma}_s(n) = \widehat{\sigma}_s(n)$ for all $s \in \mathbb{N}$. -/
theorem altSigma_eq_oddSignSigma_of_odd (s : ℕ) {n : ℕ} (hn : Odd n) :
    altSigma s n = oddSignSigma s n := by
  rw [altSigma_of_odd s hn, oddSignSigma_of_odd s hn]

/-- For odd $n$, $\widetilde{\sigma}_s(n) = \sigma_s(n)$ for all $s \in \mathbb{R}$. -/
theorem realAltSigma_of_odd (s : ℝ) {n : ℕ} (hn : Odd n) :
    realAltSigma s n = realSigma s n := by
  rw [realAltSigma_eq_realSigma_sub, ite_eq_right hn.not_two_dvd_nat, sub_zero]

/-- For odd $n$, $\widehat{\sigma}_s(n) = \sigma_s(n)$ for all $s \in \mathbb{R}$. -/
theorem realOddSignSigma_of_odd (s : ℝ) {n : ℕ} (hn : Odd n) :
    realOddSignSigma s n = realSigma s n := by
  rw [realOddSignSigma_eq_realSigma_sub, ite_eq_right hn.not_two_dvd_nat, sub_zero]

/-- For odd $n$, $\widetilde{\sigma}_s(n) = \widehat{\sigma}_s(n)$ for all $s \in \mathbb{R}$. -/
theorem realAltSigma_eq_realOddSignSigma_of_odd (s : ℝ) {n : ℕ} (hn : Odd n) :
    realAltSigma s n = realOddSignSigma s n := by
  rw [realAltSigma_of_odd s hn, realOddSignSigma_of_odd s hn]

/-- Nonnegativity of $\widehat{\sigma}_1(n)$ in $\mathbb{Z}$ for every $n \in \mathbb{N}$. -/
theorem oddSignSigma_one_nonneg (n : ℕ) : 0 ≤ oddSignSigma 1 n := by
  rw [oddSignSigma_one_eq_sum_odd]; exact Finset.sum_nonneg fun d _ ↦ Int.natCast_nonneg d

/-- Nonnegativity of $\widehat{\sigma}_1(n)$ in $\mathbb{R}$ for every $n \in \mathbb{N}$. -/
theorem realOddSignSigma_one_nonneg (n : ℕ) : 0 ≤ realOddSignSigma 1 n := by
  rw [realOddSignSigma_one_eq_sum_odd]; exact Finset.sum_nonneg fun d _ ↦ Nat.cast_nonneg d

/-- Doubling invariance $\widehat{\sigma}_1(2k) = \widehat{\sigma}_1(k)$
for all $k \in \mathbb{N}$. -/
theorem oddSignSigma_one_two_mul (k : ℕ) : oddSignSigma 1 (2 * k) = oddSignSigma 1 k := by
  rw [oddSignSigma_one_eq_sum_odd, oddSignSigma_one_eq_sum_odd]
  congr 1; ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, mul_ne_zero_iff, OfNat.ofNat_ne_zero,
    ne_eq, not_false_eq_true, true_and]
  refine and_congr_left fun hodd ↦ and_congr_left fun _ ↦ ?_
  have hcop : d.Coprime 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd.not_two_dvd_nat).symm
  exact ⟨fun h ↦ hcop.dvd_of_dvd_mul_left h, fun h ↦ h.trans (dvd_mul_left k 2)⟩

/-- For odd $n$ and every $m \in \mathbb{N}$, $\widehat{\sigma}_1(2^m n) = \sigma_1(n)$. -/
theorem oddSignSigma_one_two_pow_mul (m : ℕ) {n : ℕ} (hn : Odd n) :
    oddSignSigma 1 (2 ^ m * n) = (ArithmeticFunction.sigma 1 n : ℤ) := by
  induction m with
  | zero => rw [pow_zero, one_mul, oddSignSigma_of_odd 1 hn]
  | succ m ih => rw [pow_succ', mul_assoc, oddSignSigma_one_two_mul, ih]

/-- Weight-$1$ linear identity $\sigma_1(n) + \widetilde{\sigma}_1(n) = 2\widehat{\sigma}_1(n)$ in
$\mathbb{Z}$ for every $n \in \mathbb{N}$. -/
theorem sigma_one_add_altSigma_one (n : ℕ) :
    (ArithmeticFunction.sigma 1 n : ℤ) + altSigma 1 n = 2 * oddSignSigma 1 n := by
  rw [altSigma_eq_sigma_sub 1 n, oddSignSigma_eq_sigma_sub 1 n]; split_ifs <;> ring

/-- Weight-$1$ linear identity $\sigma_1(n) + \widetilde{\sigma}_1(n) = 2\widehat{\sigma}_1(n)$ in
$\mathbb{R}$ for every $n \in \mathbb{N}$. -/
theorem realSigma_one_add_realAltSigma_one (n : ℕ) :
    realSigma 1 n + realAltSigma 1 n = 2 * realOddSignSigma 1 n := by
  rw [realAltSigma_eq_realSigma_sub 1 n, realOddSignSigma_eq_realSigma_sub 1 n]
  norm_num; split_ifs <;> ring

/-- Normalized weight-$1$ linear identity
$\sigma_1(n) + \widetilde{\sigma}_1(n) = 2\widehat{\sigma}_1(n)$ in $\mathbb{Q}$ for every
$n \in \mathbb{N}$, with $\sigma_1(0) = -\frac{1}{24}$, $\widetilde{\sigma}_1(0) = \frac{1}{8}$,
and $\widehat{\sigma}_1(0) = \frac{1}{24}$. -/
theorem sigmaNorm_one_add_altSigmaNorm_one (n : ℕ) :
    sigmaNorm (-1 / 24) 1 n + altSigmaNorm (1 / 8) 1 n = 2 * oddSignSigmaNorm (1 / 24) 1 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp; norm_num
  · simp only [sigmaNorm_of_ne_zero _ _ hn, altSigmaNorm_of_ne_zero _ _ hn,
      oddSignSigmaNorm_of_ne_zero _ _ hn]
    exact_mod_cast sigma_one_add_altSigma_one n

/-- Multiplicative splitting $\sigma_s(2^m n) = \sigma_s(2^m) \sigma_s(n)$ for odd $n$ and all
$s, m \in \mathbb{N}$. -/
theorem sigma_two_pow_mul (s m : ℕ) {n : ℕ} (hn : Odd n) :
    ArithmeticFunction.sigma s (2 ^ m * n) =
      ArithmeticFunction.sigma s (2 ^ m) * ArithmeticFunction.sigma s n :=
  isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn.not_two_dvd_nat).pow_left m)

/-- Geometric-sum evaluation $(2^s - 1)\sigma_s(2^m) = 2^{s(m + 1)} - 1$ for all
$s, m \in \mathbb{N}$. -/
theorem sigma_two_pow_geom (s m : ℕ) :
    (2 ^ s - 1) * ArithmeticFunction.sigma s (2 ^ m) = 2 ^ (s * (m + 1)) - 1 := by
  rw [sigma_apply_prime_pow Nat.prime_two]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ 2 ^ (s * (m + 1)) := Nat.one_le_pow _ _ two_pos
    have h2 : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ two_pos
    zify [h1, h2, show 1 ≤ 2 ^ (s * (m + 1 + 1)) from Nat.one_le_pow _ _ two_pos]
    rw [show s * (m + 1 + 1) = s * (m + 1) + s by ring,
      show (m + 1) * s = s * (m + 1) by ring, pow_add]
    ring

/-- Exact evaluation $\sigma_1(2^m) = 2^{m + 1} - 1$ for $m \in \mathbb{N}$. -/
theorem sigma_one_two_pow (m : ℕ) :
    ArithmeticFunction.sigma 1 (2 ^ m) = 2 ^ (m + 1) - 1 := by
  simpa using sigma_two_pow_geom 1 m

/-- Specialization $\sigma_1(2^m n) = (2^{m + 1} - 1)\sigma_1(n)$ for odd $n$ and
$m \in \mathbb{N}$. -/
theorem sigma_one_two_pow_mul (m : ℕ) {n : ℕ} (hn : Odd n) :
    ArithmeticFunction.sigma 1 (2 ^ m * n) =
      (2 ^ (m + 1) - 1) * ArithmeticFunction.sigma 1 n := by
  rw [sigma_two_pow_mul 1 m hn, sigma_one_two_pow]

/-- Compiling counterexample for Section 3 (`main.tex` lines 2143–2145): for $s = 3, m = 1,
n = 1$ ($n$ odd), $\sigma_3(2^1 \cdot 1) = 9 \neq 3 = (2^{1 + 1} - 1)\sigma_3(1)$. -/
theorem sigma_two_pow_mul_ne_two_pow_sub_one_counterexample :
    Odd (1 : ℕ) ∧
      ArithmeticFunction.sigma 3 (2 ^ 1 * 1) ≠
        (2 ^ (1 + 1) - 1) * ArithmeticFunction.sigma 3 1 := by
  refine ⟨odd_one, ?_⟩
  rw [sigma_apply, sigma_apply]; decide

/-- Multiplicative splitting $\sigma_s(2^m n) = \sigma_s(2^m) \sigma_s(n)$ for odd $n$,
$m \in \mathbb{N}$, and real weight $s \in \mathbb{R}$. -/
theorem realSigma_two_pow_mul (s : ℝ) (m : ℕ) {n : ℕ} (hn : Odd n) :
    realSigma s (2 ^ m * n) = realSigma s (2 ^ m) * realSigma s n :=
  realSigma_mul_of_coprime s
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn.not_two_dvd_nat).pow_left m)

private lemma realSigma_two_pow_succ (s : ℝ) (m : ℕ) :
    realSigma s (2 ^ (m + 1)) = realSigma s (2 ^ m) + (2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) := by
  rw [realSigma_def, realSigma_def, Nat.divisors_prime_pow Nat.prime_two,
    Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map, Finset.sum_map, Finset.sum_range_succ]
  congr 1
  dsimp only [Function.Embedding.coeFn_mk]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m + 1),
    ← Real.rpow_mul (by norm_num), mul_comm (((m + 1 : ℕ) : ℝ)) s]

/-- Geometric-sum evaluation $((2 : \mathbb{R})^s - 1)\,\sigma_s(2^m) = 2^{s(m + 1)} - 1$ for
all $s \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem realSigma_two_pow_geom (s : ℝ) (m : ℕ) :
    ((2 : ℝ) ^ s - 1) * realSigma s (2 ^ m) = (2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [realSigma_two_pow_succ, mul_add, ih]
    have hadd : (2 : ℝ) ^ (s * ((m + 1 + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ s * (2 : ℝ) ^ (s * ((m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    rw [hadd]
    ring

/-- Exact evaluation $\sigma_1(2^m) = 2^{m + 1} - 1$ in $\mathbb{R}$ for $m \in \mathbb{N}$. -/
theorem realSigma_one_two_pow (m : ℕ) :
    realSigma 1 (2 ^ m) = (2 : ℝ) ^ (m + 1) - 1 := by
  have hcast : realSigma 1 (2 ^ m) = (ArithmeticFunction.sigma 1 (2 ^ m) : ℝ) := by
    simpa only [Nat.cast_one] using realSigma_natCast 1 (2 ^ m)
  rw [hcast, sigma_one_two_pow, Nat.cast_sub (Nat.one_le_pow _ _ two_pos),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Specialization $\sigma_1(2^m n) = (2^{m + 1} - 1)\sigma_1(n)$ in $\mathbb{R}$ for odd $n$ and
$m \in \mathbb{N}$. -/
theorem realSigma_one_two_pow_mul (m : ℕ) {n : ℕ} (hn : Odd n) :
    realSigma 1 (2 ^ m * n) = ((2 : ℝ) ^ (m + 1) - 1) * realSigma 1 n := by
  rw [realSigma_two_pow_mul 1 m hn, realSigma_one_two_pow]

end Identities

end Papers.arxiv_2304_13978

end
