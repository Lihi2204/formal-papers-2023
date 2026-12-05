module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2304_02694.ZeroTransfer

import Mathlib.Algebra.Polynomial.Roots

/-!
# Parity-Halved Recurrence, Rothe Binomial Counterexample, and Polynomial Lehmer Conjecture

Parity-halved Volterra polynomials and their $5$-term linear recurrence, the Rothe binomial
closed-form product and odd-degree real-zero counterexample, Ramanujan's $\tau$-function via
D'Arcais polynomials at $-24$, the polynomial reformulation of Lehmer's nonvanishing conjecture,
and the tabulated values $Q_n^\sigma(-1)$ ($1 \le n \le 20$) from B. Heim, M. Neuhauser, and
R. Tröger, *Zeros Transfer For Recursively defined Polynomials* (`arXiv:2304.02694v1`,
`HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Parity-halved example: `parityHalvedArith`, `isNormalizedArith_parityHalvedArith`,
  `isPosArith_parityHalvedArith`, `isNonnegArith_parityHalvedArith`,
  `volterraPoly_parityHalvedArith_one` through `_four`,
  `volterraPoly_parityHalvedArith_of_five_le`, `not_eval_volterraPoly_parityHalvedArith_plus_two`,
  `eval_divX_volterraPoly_parityHalvedArith_three_pos`.
- Rothe binomial counterexample: `rotheBinomArith`, `isNormalizedArith_rotheBinomArith`,
  `hereditaryPoly_rotheBinomArith`, `rotheBinomArith_three_half_odd_degree_counterexample`.
- Polynomial Lehmer conjecture: `cast_ramanujanTau_succ_eq_eval_dArcaisPoly`,
  `sum_ramanujanTau_mul_eval_volterraPoly_sigma`, `sum_ramanujanTau_mul_divX_volterraPoly_sigma`,
  `forall_ramanujanTau_volterraPoly_sigma_sum_ne_zero_iff_lehmerTauConjecture`,
  `forall_ramanujanTau_divX_volterraPoly_sigma_sum_ne_zero_iff_lehmerTauConjecture`,
  `map_eval_volterraPoly_sigma_neg_one`.

## Source correspondence
Source file: `HNT_2023_Transfer_04042023.tex` (`arXiv:2304.02694v1`):
- Section 3.1 (lines 866–939): `parityHalvedArith`, `volterraPoly_parityHalvedArith_one`,
  `volterraPoly_parityHalvedArith_two`, `volterraPoly_parityHalvedArith_three`,
  `volterraPoly_parityHalvedArith_four`, `eval_volterraPoly_parityHalvedArith_of_five_le`,
  `volterraPoly_parityHalvedArith_of_five_le`, `not_eval_volterraPoly_parityHalvedArith_plus_two`,
  `eval_divX_volterraPoly_parityHalvedArith_three_pos`.
- Section 3.1, Rothe counterexample (lines 941–948): `rotheBinomArith`,
  `hereditaryPoly_rotheBinomArith`, `divX_hereditaryPoly_rotheBinomArith`,
  `rotheBinomArith_three_half_odd_degree_counterexample`.
- Section 3.3, `\label{HN Lehmer}` and `\label{Q}` (lines 971–1021):
  `coe_ramanujanTau_succ_eq_eval_dArcaisPoly`, `cast_ramanujanTau_succ_eq_eval_dArcaisPoly`,
  `sum_ramanujanTau_mul_eval_volterraPoly_sigma`, `sum_ramanujanTau_mul_divX_volterraPoly_sigma`,
  `forall_ramanujanTau_volterraPoly_sigma_sum_ne_zero_iff_lehmerTauConjecture`,
  `map_eval_volterraPoly_sigma_neg_one_field`, `map_eval_volterraPoly_sigma_neg_one`.

## Formalization Notes
In `arXiv:2304.02694v1`, Section 3.1 (line 878), the displayed $5$-term recurrence for
$Q_n^g(z)$ ($n \ge 5$, where $g(n) = n$ for odd $n$ and $g(n) = n / 2$ for even $n$) prints the
subscript $(z + 2)\, Q_{n+2}^g(z)$ in place of $(z + 2)\, Q_{n-2}^g(z)$. At $n = 5$ and $z = 1$
over $\mathbb{R}$, $Q_5^g(1) = 32$ whereas $Q_4^g(1) + 3\, Q_7^g(1) + Q_2^g(1) - Q_1^g(1) = 548$
(`not_eval_volterraPoly_parityHalvedArith_plus_two` and
`not_forall_eval_volterraPoly_parityHalvedArith_plus_two`; polynomial degrees also differ since
$\deg Q_5^g = 5$ while $\deg Q_7^g = 7$). Replacing $Q_{n+2}^g$ by $Q_{n-2}^g$ yields the exact
$5$-term recurrence valid for all $n \ge 5$ (`volterraPoly_parityHalvedArith_of_five_le` and
`eval_volterraPoly_parityHalvedArith_of_five_le`).
-/

public section

namespace Papers.arxiv_2304_02694

open Polynomial
open scoped Nat Polynomial PowerSeries

/-! ### Parity-halved arithmetic function and 5-term Volterra recurrence -/

/-- The parity-halved arithmetic function $g(n) = n$ for odd $n$ and $g(n) = n / 2$ for even $n$
over a field $K$. -/
noncomputable def parityHalvedArith (K : Type*) [Field K] (n : ℕ) : K :=
  if Odd n then (n : K) else (n : K) / 2

theorem parityHalvedArith_def (K : Type*) [Field K] (n : ℕ) :
    parityHalvedArith K n = if Odd n then (n : K) else (n : K) / 2 := by rfl

@[simp] theorem parityHalvedArith_of_odd {K : Type*} [Field K] {n : ℕ} (hn : Odd n) :
    parityHalvedArith K n = (n : K) := by rw [parityHalvedArith_def, ite_eq_left hn]

@[simp] theorem parityHalvedArith_of_even {K : Type*} [Field K] {n : ℕ} (hn : Even n) :
    parityHalvedArith K n = (n : K) / 2 := by
  rw [parityHalvedArith_def, ite_eq_right (Nat.not_odd_iff_even.mpr hn)]

/-- The parity-halved arithmetic function satisfies `g 1 = 1`. -/
theorem isNormalizedArith_parityHalvedArith {K : Type*} [Field K] :
    IsNormalizedArith (parityHalvedArith K) := by
  rw [isNormalizedArith_iff, parityHalvedArith_of_odd odd_one, Nat.cast_one]

/-- Over any strict ordered field (in particular `ℝ`), `parityHalvedArith K` is strictly positive
on positive integers. -/
theorem isPosArith_parityHalvedArith {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : IsPosArith (parityHalvedArith K) := by
  rw [isPosArith_iff]; intro n hn; rw [parityHalvedArith_def]
  have hn_pos : (0 : K) < (n : K) := Nat.cast_pos.mpr hn
  split_ifs
  · exact hn_pos
  · exact half_pos hn_pos

/-- Over any strict ordered field (in particular `ℝ`), `parityHalvedArith K` is non-negative on
positive integers. -/
theorem isNonnegArith_parityHalvedArith {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : IsNonnegArith (parityHalvedArith K) :=
  isPosArith_parityHalvedArith.isNonnegArith

private lemma parityHalvedArith_two {K : Type*} [Field K] [CharZero K] :
    parityHalvedArith K 2 = 1 := by
  rw [parityHalvedArith_of_even even_two, Nat.cast_ofNat, div_self two_ne_zero]

private lemma parityHalvedArith_three {K : Type*} [Field K] : parityHalvedArith K 3 = 3 := by
  rw [parityHalvedArith_of_odd (by decide), Nat.cast_ofNat]

private lemma parityHalvedArith_four {K : Type*} [Field K] [CharZero K] :
    parityHalvedArith K 4 = 2 := by
  rw [parityHalvedArith_of_even (by decide), Nat.cast_ofNat]; norm_num

/-- First Volterra polynomial for `parityHalvedArith K`: $Q_1^g(X) = X$. -/
theorem volterraPoly_parityHalvedArith_one (K : Type*) [Field K] :
    volterraPoly (parityHalvedArith K) 1 = X :=
  volterraPoly_one_of_isNormalizedArith isNormalizedArith_parityHalvedArith

/-- Second Volterra polynomial for `parityHalvedArith K` in characteristic zero:
$Q_2^g(X) = X^2 + X$. -/
theorem volterraPoly_parityHalvedArith_two (K : Type*) [Field K] [CharZero K] :
    volterraPoly (parityHalvedArith K) 2 = X ^ 2 + X := by
  rw [volterraPoly_two_of_isNormalizedArith isNormalizedArith_parityHalvedArith,
    parityHalvedArith_two, C_1]; ring

/-- Third Volterra polynomial for `parityHalvedArith K` in characteristic zero:
$Q_3^g(X) = X^3 + 2 X^2 + 3 X$. -/
theorem volterraPoly_parityHalvedArith_three (K : Type*) [Field K] [CharZero K] :
    volterraPoly (parityHalvedArith K) 3 = X ^ 3 + 2 * X ^ 2 + 3 * X := by
  rw [volterraPoly_three_of_isNormalizedArith isNormalizedArith_parityHalvedArith,
    parityHalvedArith_two, parityHalvedArith_three, mul_one, C_ofNat, C_ofNat]; ring

/-- Fourth Volterra polynomial for `parityHalvedArith K` in characteristic zero:
$Q_4^g(X) = X^4 + 3 X^3 + 7 X^2 + 2 X$. -/
theorem volterraPoly_parityHalvedArith_four (K : Type*) [Field K] [CharZero K] :
    volterraPoly (parityHalvedArith K) 4 = X ^ 4 + 3 * X ^ 3 + 7 * X ^ 2 + 2 * X := by
  rw [volterraPoly_succ (parityHalvedArith K) 3, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    isNormalizedArith_iff.mp isNormalizedArith_parityHalvedArith, parityHalvedArith_two,
    parityHalvedArith_three, parityHalvedArith_four, C_1, C_ofNat]
  rw [show 3 + 1 - 1 = 3 from rfl, show 3 + 1 - 2 = 2 from rfl, show 3 + 1 - 3 = 1 from rfl,
    show 3 + 1 - 4 = 0 from rfl, volterraPoly_parityHalvedArith_three,
    volterraPoly_parityHalvedArith_two, volterraPoly_parityHalvedArith_one, volterraPoly_zero]; ring

private lemma parityHalvedArith_four_step {K : Type*} [Field K] {m : ℕ} (hm : 5 ≤ m) :
    parityHalvedArith K m - 2 * parityHalvedArith K (m - 2) + parityHalvedArith K (m - 4) = 0 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [parityHalvedArith_of_even ⟨k, rfl⟩, parityHalvedArith_of_even ⟨k - 1, by omega⟩,
      parityHalvedArith_of_even ⟨k - 2, by omega⟩, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_ofNat]; ring
  · rw [parityHalvedArith_of_odd ⟨k, rfl⟩, parityHalvedArith_of_odd ⟨k - 1, by omega⟩,
      parityHalvedArith_of_odd ⟨k - 2, by omega⟩, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_ofNat]; ring

private lemma one_sub_X_sq_sq_mul_arithSeries_parityHalvedArith {K : Type*} [Field K] [CharZero K] :
    ((1 - PowerSeries.X ^ 2 : K⟦X⟧) ^ 2) * arithSeries (parityHalvedArith K) =
      PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  rw [show ((1 - PowerSeries.X ^ 2 : K⟦X⟧) ^ 2) =
    1 - PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 by rw [map_ofNat]; ring]
  ext m
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  match m with
  | 0 | 1 | 2 => simp
  | 3 =>
    simp only [coeff_arithSeries, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceLeDiff, Nat.reduceSub,
      one_ne_zero, Nat.reduceEqDiff, parityHalvedArith_three,
      isNormalizedArith_iff.mp isNormalizedArith_parityHalvedArith]; ring
  | 4 =>
    simp only [coeff_arithSeries, OfNat.ofNat_ne_zero, ↓reduceIte, le_refl, tsub_self,
      Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceEqDiff, parityHalvedArith_four,
      parityHalvedArith_two]; ring
  | m + 5 =>
    simp only [show 2 ≤ m + 5 by omega, show 4 ≤ m + 5 by omega, ↓reduceIte, coeff_arithSeries,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, show m + 5 - 2 ≠ 0 by omega,
      show m + 5 - 4 ≠ 0 by omega, show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega,
      show m + 5 ≠ 3 by omega, add_zero]
    exact parityHalvedArith_four_step (by omega)

/-- Pointwise $5$-term linear recurrence for the Volterra polynomials associated to
`parityHalvedArith K` over any characteristic-zero field (`5 ≤ n`):
$$Q_n^g(z) = z\, Q_{n-1}^g(z) + (z + 2)\, Q_{n-2}^g(z) + z\, Q_{n-3}^g(z) - Q_{n-4}^g(z).$$ -/
theorem eval_volterraPoly_parityHalvedArith_of_five_le (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 5 ≤ n) (z : K) :
    (volterraPoly (parityHalvedArith K) n).eval z =
      z * (volterraPoly (parityHalvedArith K) (n - 1)).eval z +
        (z + 2) * (volterraPoly (parityHalvedArith K) (n - 2)).eval z +
        z * (volterraPoly (parityHalvedArith K) (n - 3)).eval z -
        (volterraPoly (parityHalvedArith K) (n - 4)).eval z := by
  have hden : (1 - PowerSeries.C z * arithSeries (parityHalvedArith K)) *
      (1 - PowerSeries.X ^ 2) ^ 2 = 1 - PowerSeries.C z * PowerSeries.X -
        PowerSeries.C (z + 2) * PowerSeries.X ^ 2 - PowerSeries.C z * PowerSeries.X ^ 3 +
        PowerSeries.X ^ 4 := by
    rw [sub_mul, one_mul, mul_assoc, mul_comm (arithSeries (parityHalvedArith K)),
      one_sub_X_sq_sq_mul_arithSeries_parityHalvedArith, map_add, map_ofNat]; ring
  have hser : volterraSeries (parityHalvedArith K) z * (1 - PowerSeries.C z * PowerSeries.X -
      PowerSeries.C (z + 2) * PowerSeries.X ^ 2 - PowerSeries.C z * PowerSeries.X ^ 3 +
      PowerSeries.X ^ 4) = (1 - PowerSeries.X ^ 2) ^ 2 := by
    rw [← hden, ← mul_assoc, volterraSeries_mul_one_sub_C_mul_arithSeries, one_mul]
  have hid := congrArg (PowerSeries.coeff n) hser
  have hrhs : PowerSeries.coeff n ((1 - PowerSeries.X ^ 2 : K⟦X⟧) ^ 2) = 0 := by
    rw [show ((1 - PowerSeries.X ^ 2 : K⟦X⟧) ^ 2) =
      1 - PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 by rw [map_ofNat]; ring,
      map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_X_pow]
    simp [show n ≠ 0 by omega, show n ≠ 2 by omega, show n ≠ 4 by omega]
  rw [hrhs, mul_add, mul_sub, mul_sub, mul_sub, mul_one, map_add, map_sub, map_sub, map_sub] at hid
  have hpow (r : ℕ) (hr : r ≤ n) (c : K) :
      PowerSeries.coeff n (volterraSeries (parityHalvedArith K) z *
        (PowerSeries.C c * PowerSeries.X ^ r)) =
        c * (volterraPoly (parityHalvedArith K) (n - r)).eval z := by
    rw [← mul_assoc, mul_comm _ (PowerSeries.C c), mul_assoc, PowerSeries.coeff_C_mul,
      mul_comm _ (PowerSeries.X ^ r), PowerSeries.coeff_X_pow_mul', ite_eq_left hr,
      coeff_volterraSeries]
  have h1 := hpow 1 (by omega) z; rw [pow_one] at h1
  have h4 := hpow 4 (by omega) 1; rw [map_one, one_mul, one_mul] at h4
  rw [coeff_volterraSeries, h1, hpow 2 (by omega) (z + 2), hpow 3 (by omega) z, h4] at hid
  linear_combination hid

/-- Exact $5$-term polynomial recurrence for `volterraPoly (parityHalvedArith K) n` over any
characteristic-zero field (`5 ≤ n`):
$$Q_n^g(X) = X\, Q_{n-1}^g(X) + (X + 2)\, Q_{n-2}^g(X) + X\, Q_{n-3}^g(X) - Q_{n-4}^g(X).$$ -/
theorem volterraPoly_parityHalvedArith_of_five_le (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 5 ≤ n) :
    volterraPoly (parityHalvedArith K) n = X * volterraPoly (parityHalvedArith K) (n - 1) +
      (X + C 2) * volterraPoly (parityHalvedArith K) (n - 2) +
      X * volterraPoly (parityHalvedArith K) (n - 3) -
      volterraPoly (parityHalvedArith K) (n - 4) := by
  apply Polynomial.funext; intro z; simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C]
  exact eval_volterraPoly_parityHalvedArith_of_five_le K hn z

/-- Concrete disproof at `n = 5`, `z = 1` over `ℝ` of the shifted-index `(z + 2) Q_{n+2}^g(z)`
relation: `Q_5^g(1) = 32` whereas `Q_4^g(1) + 3 Q_7^g(1) + Q_2^g(1) - Q_1^g(1) = 548`. -/
theorem not_eval_volterraPoly_parityHalvedArith_plus_two :
    (volterraPoly (parityHalvedArith ℝ) 5).eval 1 ≠
      1 * (volterraPoly (parityHalvedArith ℝ) 4).eval 1 +
        (1 + 2) * (volterraPoly (parityHalvedArith ℝ) 7).eval 1 +
        1 * (volterraPoly (parityHalvedArith ℝ) 2).eval 1 -
        (volterraPoly (parityHalvedArith ℝ) 1).eval 1 := by
  have h1 : (volterraPoly (parityHalvedArith ℝ) 1).eval 1 = 1 := by
    rw [volterraPoly_parityHalvedArith_one]; norm_num
  have h2 : (volterraPoly (parityHalvedArith ℝ) 2).eval 1 = 2 := by
    rw [volterraPoly_parityHalvedArith_two]; norm_num
  have h3 : (volterraPoly (parityHalvedArith ℝ) 3).eval 1 = 6 := by
    rw [volterraPoly_parityHalvedArith_three]; norm_num
  have h4 : (volterraPoly (parityHalvedArith ℝ) 4).eval 1 = 13 := by
    rw [volterraPoly_parityHalvedArith_four]; norm_num
  have h5 : (volterraPoly (parityHalvedArith ℝ) 5).eval 1 = 32 := by
    rw [eval_volterraPoly_parityHalvedArith_of_five_le ℝ (by omega) 1]; simp only [Nat.reduceSub]
    rw [h1, h2, h3, h4]; norm_num
  have h6 : (volterraPoly (parityHalvedArith ℝ) 6).eval 1 = 75 := by
    rw [eval_volterraPoly_parityHalvedArith_of_five_le ℝ (by omega) 1]; simp only [Nat.reduceSub]
    rw [h2, h3, h4, h5]; norm_num
  have h7 : (volterraPoly (parityHalvedArith ℝ) 7).eval 1 = 178 := by
    rw [eval_volterraPoly_parityHalvedArith_of_five_le ℝ (by omega) 1]; simp only [Nat.reduceSub]
    rw [h3, h4, h5, h6]; norm_num
  rw [h1, h2, h4, h5, h7]; norm_num

/-- Negation of the universally quantified shifted-index `Q_{n+2}^g` relation over `ℝ`. -/
theorem not_forall_eval_volterraPoly_parityHalvedArith_plus_two :
    ¬ ∀ n : ℕ, 5 ≤ n → ∀ z : ℝ, (volterraPoly (parityHalvedArith ℝ) n).eval z =
      z * (volterraPoly (parityHalvedArith ℝ) (n - 1)).eval z +
        (z + 2) * (volterraPoly (parityHalvedArith ℝ) (n + 2)).eval z +
        z * (volterraPoly (parityHalvedArith ℝ) (n - 3)).eval z -
        (volterraPoly (parityHalvedArith ℝ) (n - 4)).eval z :=
  fun hall ↦ not_eval_volterraPoly_parityHalvedArith_plus_two (hall 5 le_rfl 1)

/-- Explicit quadratic quotient `(volterraPoly (parityHalvedArith K) 3).divX = X^2 + 2 X + 3`
in characteristic zero. -/
theorem divX_volterraPoly_parityHalvedArith_three (K : Type*) [Field K] [CharZero K] :
    (volterraPoly (parityHalvedArith K) 3).divX = X ^ 2 + 2 * X + 3 := by
  refine mul_left_cancel₀ X_ne_zero ?_
  rw [volterraPoly_def, X_mul_divX_recPoly _ _ (by omega : 1 ≤ 3), ← volterraPoly_def,
    volterraPoly_parityHalvedArith_three]; ring

/-- For `g = parityHalvedArith ℝ`, `(volterraPoly g 3).divX` is strictly positive on all of `ℝ`
(`x^2 + 2 x + 3 = (x + 1)^2 + 2 > 0`) and hence has no real roots. -/
theorem eval_divX_volterraPoly_parityHalvedArith_three_pos (x : ℝ) :
    0 < (volterraPoly (parityHalvedArith ℝ) 3).divX.eval x := by
  rw [divX_volterraPoly_parityHalvedArith_three]
  simp only [eval_add, eval_pow, eval_mul, eval_X, eval_ofNat]; nlinarith [sq_nonneg (x + 1)]

/-! ### Rothe binomial family and odd-degree real-zero counterexample -/

/-- The Rothe binomial arithmetic function $g(n) = \binom{\alpha n - 1}{n - 1}$ over a
characteristic-zero field $K$. -/
noncomputable def rotheBinomArith (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) : K :=
  Ring.choose (α * (n : K) - 1) (n - 1)

theorem rotheBinomArith_def (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) :
    rotheBinomArith K α n = Ring.choose (α * (n : K) - 1) (n - 1) := by rfl

/-- For every parameter `α : K`, `rotheBinomArith K α` is normalized (`g 1 = 1`). -/
theorem isNormalizedArith_rotheBinomArith {K : Type*} [Field K] [CharZero K] (α : K) :
    IsNormalizedArith (rotheBinomArith K α) := by
  rw [isNormalizedArith_iff, rotheBinomArith_def, Nat.sub_self, Ring.choose_zero_right]

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ k ∈ Finset.Icc 1 (m + 1), f k) = ∑ i ∈ Finset.range (m + 1), f (1 + i) := by
  rw [← Finset.Ico_succ_right_eq_Icc 1 (m + 1), Finset.sum_Ico_eq_sum_range,
    Order.succ_eq_add_one, Nat.add_sub_cancel]

private lemma eval_descPochhammer_eq_prod_Icc {R : Type*} [CommRing R] (α : R) (m : ℕ) :
    ∀ z : R, (descPochhammer R m).eval (z + α * ((m + 1 : ℕ) : R) - 1) =
      ∏ k ∈ Finset.Icc 1 m, (z + (α - 1) * ((m + 1 : ℕ) : R) + (k : R)) := by
  induction m with
  | zero => intro z; simp
  | succ r ih =>
    intro z
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), show (∏ k ∈ Finset.Icc 1 r,
          (z + (α - 1) * ((r + 2 : ℕ) : R) + (k : R))) =
        ∏ k ∈ Finset.Icc 1 r, ((z + α - 1) + (α - 1) * ((r + 1 : ℕ) : R) + (k : R)) from
      Finset.prod_congr rfl fun _ _ ↦ by push_cast; ring, ← ih (z + α - 1),
      show z + (α - 1) * ((r + 2 : ℕ) : R) + ((r + 1 : ℕ) : R) =
        z + α * ((r + 2 : ℕ) : R) - 1 by push_cast; ring,
      show (z + α - 1) + α * ((r + 1 : ℕ) : R) - 1 =
        z + α * ((r + 2 : ℕ) : R) - 1 - 1 by push_cast; ring,
      descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_one]

section RotheConvolution
variable {K : Type*} [Field K] [CharZero K]

private lemma choose_eq_inv_factorial_mul_eval_descPochhammer (a : K) (r : ℕ) :
    Ring.choose a r = (r ! : K)⁻¹ * (descPochhammer K r).eval a := by
  rw [Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval, ← descPochhammer_eval_eq_ascPochhammer]

private noncomputable def rotheTerm (α x : K) : ℕ → K
  | 0 => 1
  | j + 1 => (x / ((j + 1 : ℕ) : K)) * Ring.choose (x + α * ((j + 1 : ℕ) : K) - 1) j

private lemma rotheTerm_succ_eq_sub (α x : K) (j : ℕ) :
    rotheTerm α x (j + 1) = Ring.choose (x + α * ((j + 1 : ℕ) : K)) (j + 1) -
      α * Ring.choose (x + α - 1 + α * (j : K)) j := by
  rw [rotheTerm, choose_eq_inv_factorial_mul_eval_descPochhammer,
    choose_eq_inv_factorial_mul_eval_descPochhammer,
    choose_eq_inv_factorial_mul_eval_descPochhammer, descPochhammer_succ_left, eval_mul, eval_X,
    eval_comp, eval_sub, eval_X, eval_one, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    show x + α - 1 + α * (j : K) = x + α * ((j + 1 : ℕ) : K) - 1 by push_cast; ring]
  have : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  field_simp; ring

private noncomputable def symBinomConv (α x y : K) (m : ℕ) : K :=
  ∑ k ∈ Finset.range (m + 1),
    Ring.choose (x + α * (k : K)) k * Ring.choose (y + α * ((m - k : ℕ) : K)) (m - k)

private lemma symBinomConv_succ (α x y : K) (m : ℕ) :
    symBinomConv α x y (m + 1) = (∑ j ∈ Finset.range (m + 1),
      Ring.choose (x + α * ((j + 1 : ℕ) : K)) (j + 1) *
        Ring.choose (y + α * ((m - j : ℕ) : K)) (m - j)) +
      Ring.choose (y + α * ((m + 1 : ℕ) : K)) (m + 1) := by
  rw [symBinomConv, Finset.sum_range_succ']; simp

private lemma symBinomConv_add_one_sub (α x y : K) (m : ℕ) :
    symBinomConv α (x + 1) y (m + 1) - symBinomConv α x y (m + 1) = symBinomConv α (x + α) y m := by
  rw [symBinomConv_succ, symBinomConv_succ, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib,
    symBinomConv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_mul, show x + 1 + α * ((j + 1 : ℕ) : K) = (x + α * ((j + 1 : ℕ) : K)) + 1 by ring,
    Ring.choose_succ_succ, add_sub_cancel_right,
    show x + α * ((j + 1 : ℕ) : K) = (x + α) + α * (j : K) by push_cast; ring]

private noncomputable def rotheConv (α x y : K) (m : ℕ) : K :=
  ∑ k ∈ Finset.range (m + 1), rotheTerm α x k * Ring.choose (y + α * ((m - k : ℕ) : K)) (m - k)

private lemma rotheConv_eq_symBinomConv_sub (α x y : K) (m : ℕ) :
    rotheConv α x y (m + 1) =
      symBinomConv α x y (m + 1) - α * symBinomConv α (x + α - 1) y m := by
  have hL : rotheConv α x y (m + 1) = (∑ k ∈ Finset.range (m + 1),
      rotheTerm α x (k + 1) * Ring.choose (y + α * ((m - k : ℕ) : K)) (m - k)) +
      Ring.choose (y + α * ((m + 1 : ℕ) : K)) (m + 1) := by
    rw [rotheConv, Finset.sum_range_succ']; simp [rotheTerm]
  have hsplit : (∑ k ∈ Finset.range (m + 1),
      rotheTerm α x (k + 1) * Ring.choose (y + α * ((m - k : ℕ) : K)) (m - k)) =
      (∑ k ∈ Finset.range (m + 1), Ring.choose (x + α * ((k + 1 : ℕ) : K)) (k + 1) *
        Ring.choose (y + α * ((m - k : ℕ) : K)) (m - k)) -
      α * symBinomConv α (x + α - 1) y m := by
    rw [symBinomConv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [rotheTerm_succ_eq_sub, sub_mul, mul_assoc]
  rw [hL, symBinomConv_succ, hsplit]; ring

private lemma rotheConv_add_one_sub (α x y : K) (m : ℕ) :
    rotheConv α (x + 1) y (m + 1) - rotheConv α x y (m + 1) = rotheConv α (x + α) y m := by
  cases m with
  | zero =>
    have h0 : ∀ u : K, symBinomConv α u y 0 = 1 := fun _ ↦ by simp [symBinomConv]
    have hdiff := symBinomConv_add_one_sub α x y 0
    rw [rotheConv_eq_symBinomConv_sub, rotheConv_eq_symBinomConv_sub, h0, h0, rotheConv,
      Finset.sum_range_one]; rw [h0] at hdiff
    simp only [rotheTerm, Nat.sub_zero, Ring.choose_zero_right, mul_one]; linear_combination hdiff
  | succ r =>
    rw [rotheConv_eq_symBinomConv_sub, rotheConv_eq_symBinomConv_sub, rotheConv_eq_symBinomConv_sub]
    have h1 := symBinomConv_add_one_sub α x y (r + 1)
    have h2 := symBinomConv_add_one_sub α (x + α - 1) y r
    rw [show x + α - 1 + α = x + α + α - 1 by ring] at h2
    rw [show x + 1 + α - 1 = x + α - 1 + 1 by ring]; linear_combination h1 - α * h2

private noncomputable def rotheTermPoly (α : K) : ℕ → K[X]
  | 0 => 1
  | j + 1 => C ((j + 1 : ℕ) : K)⁻¹ * X *
      (C (j ! : K)⁻¹ * (descPochhammer K j).comp (X + C (α * ((j + 1 : ℕ) : K) - 1)))

private lemma eval_rotheTermPoly (α x : K) (k : ℕ) :
    (rotheTermPoly α k).eval x = rotheTerm α x k := by
  cases k with
  | zero => simp [rotheTermPoly, rotheTerm]
  | succ j =>
    rw [rotheTermPoly, rotheTerm, eval_mul, eval_mul, eval_mul, eval_C, eval_X, eval_C, eval_comp,
      eval_add, eval_X, eval_C, ← choose_eq_inv_factorial_mul_eval_descPochhammer, div_eq_inv_mul,
      add_sub_assoc]

private lemma rotheConv_eq_choose (α : K) :
    ∀ (m : ℕ) (x y : K), rotheConv α x y m = Ring.choose (x + y + α * (m : K)) m
  | 0, x, y => by simp [rotheConv, rotheTerm]
  | m + 1, x, y => by
    let P : K[X] := ∑ k ∈ Finset.range (m + 2),
      C (Ring.choose (y + α * ((m + 1 - k : ℕ) : K)) (m + 1 - k)) * rotheTermPoly α k
    let Q : K[X] := C ((m + 1)! : K)⁻¹ *
      (descPochhammer K (m + 1)).comp (X + C (y + α * ((m + 1 : ℕ) : K)))
    have hevalP : ∀ z : K, P.eval z = rotheConv α z y (m + 1) := fun z ↦ by
      rw [rotheConv, eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C, eval_rotheTermPoly, mul_comm]
    have hevalQ : ∀ z : K, Q.eval z = Ring.choose (z + y + α * ((m + 1 : ℕ) : K)) (m + 1) :=
      fun z ↦ by rw [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C,
        ← choose_eq_inv_factorial_mul_eval_descPochhammer, ← add_assoc]
    have h0 : P.eval 0 = Q.eval 0 := by
      rw [hevalP, hevalQ, zero_add, rotheConv, Finset.sum_range_succ']; simp [rotheTerm]
    have hstep : ∀ z : K, P.eval (z + 1) - Q.eval (z + 1) = P.eval z - Q.eval z := fun z ↦ by
      have hL := rotheConv_add_one_sub α z y m
      have hR : Q.eval (z + 1) - Q.eval z = Ring.choose (z + α + y + α * (m : K)) m := by
        rw [hevalQ, hevalQ,
          show z + 1 + y + α * ((m + 1 : ℕ) : K) = (z + y + α * ((m + 1 : ℕ) : K)) + 1 by ring,
          Ring.choose_succ_succ, add_sub_cancel_right,
          show z + y + α * ((m + 1 : ℕ) : K) = z + α + y + α * (m : K) by push_cast; ring]
      rw [hevalP, hevalP]; linear_combination hL - hR + rotheConv_eq_choose α m (z + α) y
    have hPQ : P = Q := by
      refine Polynomial.eq_of_infinite_eval_eq P Q
        ((Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_)
      rintro _ ⟨N, rfl⟩
      suffices hdiff : P.eval (N : K) - Q.eval (N : K) = 0 from sub_eq_zero.mp hdiff
      induction N with
      | zero => rw [Nat.cast_zero, h0, sub_self]
      | succ n ihn => rw [Nat.cast_succ, hstep, ihn]
    have hx := congrArg (eval x) hPQ; rwa [hevalP, hevalQ] at hx

private lemma eval_hereditaryPoly_rotheBinomArith_eq_rotheTerm (α z : K) (n : ℕ) :
    (hereditaryPoly (rotheBinomArith K α) n).eval z = rotheTerm α z n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [rotheTerm]
    | succ m =>
      rw [eval_hereditaryPoly_succ, rotheTerm]; congr 1
      have hbij : (∑ k ∈ Finset.Icc 1 (m + 1), rotheBinomArith K α k *
            (hereditaryPoly (rotheBinomArith K α) (m + 1 - k)).eval z) =
          rotheConv α z (α - 1) m := by
        rw [sum_Icc_one_succ, rotheConv, ← Finset.sum_range_reflect (fun k ↦ rotheTerm α z k *
          Ring.choose (α - 1 + α * ((m - k : ℕ) : K)) (m - k)) (m + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show m + 1 - (1 + j) = m + 1 - 1 - j by omega, ih _ (by omega),
          show m - (m + 1 - 1 - j) = j by omega, rotheBinomArith_def,
          show 1 + j - 1 = j by omega, mul_comm]; congr 2; push_cast; ring
      rw [hbij, rotheConv_eq_choose]; congr 1; push_cast; ring

end RotheConvolution

/-- Closed-form product formula for the hereditary polynomials associated to `rotheBinomArith K α`
over any characteristic-zero field (`1 ≤ n`, valid for all `α : K`):
$$P_n^g(X) = \frac{X}{n!} \prod_{k=1}^{n-1} \bigl(X + (\alpha - 1)\, n + k\bigr).$$ -/
theorem hereditaryPoly_rotheBinomArith (K : Type*) [Field K] [CharZero K] (α : K) {n : ℕ}
    (hn : 1 ≤ n) :
    hereditaryPoly (rotheBinomArith K α) n = C (1 / (n ! : K)) * X *
      ∏ k ∈ Finset.Icc 1 (n - 1), (X + C ((α - 1) * (n : K) + (k : K))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; apply Polynomial.funext; intro z
  rw [eval_hereditaryPoly_rotheBinomArith_eq_rotheTerm, rotheTerm,
    choose_eq_inv_factorial_mul_eval_descPochhammer, eval_descPochhammer_eq_prod_Icc,
    Nat.add_sub_cancel, eval_mul, eval_mul, eval_C, eval_X, eval_prod, Nat.factorial_succ,
    Nat.cast_mul, one_div, mul_inv, div_eq_mul_inv]
  have hprod : (∏ k ∈ Finset.Icc 1 m, (X + C ((α - 1) * ((m + 1 : ℕ) : K) + (k : K))).eval z) =
      ∏ k ∈ Finset.Icc 1 m, (z + (α - 1) * ((m + 1 : ℕ) : K) + (k : K)) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [eval_add, eval_X, eval_C, add_assoc]
  rw [hprod]; ring

/-- Quotient `(hereditaryPoly (rotheBinomArith K α) n).divX` for `1 ≤ n` in characteristic zero. -/
theorem divX_hereditaryPoly_rotheBinomArith (K : Type*) [Field K] [CharZero K] (α : K) {n : ℕ}
    (hn : 1 ≤ n) :
    (hereditaryPoly (rotheBinomArith K α) n).divX =
      C (1 / (n ! : K)) * ∏ k ∈ Finset.Icc 1 (n - 1), (X + C ((α - 1) * (n : K) + (k : K))) := by
  refine mul_left_cancel₀ X_ne_zero ?_
  rw [hereditaryPoly_def, X_mul_divX_recPoly _ _ hn, ← hereditaryPoly_def,
    hereditaryPoly_rotheBinomArith K α hn]; ring

/-- At `α = 3 / 2` and `n = 3`, `(volterraPoly (rotheBinomArith ℝ (3 / 2)) 3).divX` equals
`X^2 + 4 X + 35 / 8 = (X + 2)^2 + 3 / 8` and is strictly positive on all of `ℝ`. -/
theorem eval_divX_volterraPoly_rotheBinomArith_three_half_pos (x : ℝ) :
    0 < (volterraPoly (rotheBinomArith ℝ (3 / 2)) 3).divX.eval x := by
  have hg2 : rotheBinomArith ℝ (3 / 2) 2 = 2 := by
    simp only [rotheBinomArith_def, Nat.reduceSub, Ring.choose_one_right]; norm_num
  have hg3 : rotheBinomArith ℝ (3 / 2) 3 = 35 / 8 := by
    simp only [rotheBinomArith_def, Nat.reduceSub, choose_eq_inv_factorial_mul_eval_descPochhammer,
      descPochhammer_succ_eval, descPochhammer_one, eval_X]; norm_num
  have hdiv : (volterraPoly (rotheBinomArith ℝ (3 / 2)) 3).divX = X ^ 2 + C 4 * X + C (35 / 8) := by
    refine mul_left_cancel₀ X_ne_zero ?_
    rw [volterraPoly_def, X_mul_divX_recPoly _ _ (by omega : 1 ≤ 3), ← volterraPoly_def,
      volterraPoly_three_of_isNormalizedArith (isNormalizedArith_rotheBinomArith _), hg2, hg3]
    norm_num
  rw [hdiv]; simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C]; nlinarith [sq_nonneg (x + 2)]

/-- At `α = 3 / 2` and `n = 3`, `(volterraPoly (rotheBinomArith ℝ (3 / 2)) 3).divX` has no real
zeros. -/
theorem eval_divX_volterraPoly_rotheBinomArith_three_half_ne_zero (x : ℝ) :
    (volterraPoly (rotheBinomArith ℝ (3 / 2)) 3).divX.eval x ≠ 0 :=
  (eval_divX_volterraPoly_rotheBinomArith_three_half_pos x).ne'

/-- At `α = 3 / 2` and `n = 3`, `x = -5 / 2` is a real root of
`(hereditaryPoly (rotheBinomArith ℝ (3 / 2)) 3).divX`. -/
theorem eval_divX_hereditaryPoly_rotheBinomArith_three_half_neg_five_half :
    (hereditaryPoly (rotheBinomArith ℝ (3 / 2)) 3).divX.eval (-5 / 2) = 0 := by
  rw [divX_hereditaryPoly_rotheBinomArith ℝ (3 / 2) (by omega : 1 ≤ 3),
    show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.prod_pair (by decide)]
  simp only [eval_mul, eval_C, eval_add, eval_X]; norm_num

/-- At `α = 3 / 2` and `n = 3`, `x = -7 / 2` is a second distinct real root of
`(hereditaryPoly (rotheBinomArith ℝ (3 / 2)) 3).divX`. -/
theorem eval_divX_hereditaryPoly_rotheBinomArith_three_half_neg_seven_half :
    (hereditaryPoly (rotheBinomArith ℝ (3 / 2)) 3).divX.eval (-7 / 2) = 0 := by
  rw [divX_hereditaryPoly_rotheBinomArith ℝ (3 / 2) (by omega : 1 ≤ 3),
    show Finset.Icc 1 (3 - 1) = {1, 2} by decide, Finset.prod_pair (by decide)]
  simp only [eval_mul, eval_C, eval_add, eval_X]; norm_num

/-- Odd-degree real-zero transfer counterexample (`α = 3 / 2 ≥ 1`, `n = 3`):
`(volterraPoly g 3).divX` has no real zeros, whereas `(hereditaryPoly g 3).divX` has two distinct
real zeros `-5 / 2` and `-7 / 2`. -/
theorem rotheBinomArith_three_half_odd_degree_counterexample :
    (∀ x : ℝ, (volterraPoly (rotheBinomArith ℝ (3 / 2)) 3).divX.eval x ≠ 0) ∧
      (hereditaryPoly (rotheBinomArith ℝ (3 / 2)) 3).divX.eval (-5 / 2) = 0 ∧
      (hereditaryPoly (rotheBinomArith ℝ (3 / 2)) 3).divX.eval (-7 / 2) = 0 ∧
      ((-5 / 2 : ℝ) ≠ -7 / 2) :=
  ⟨eval_divX_volterraPoly_rotheBinomArith_three_half_ne_zero,
    eval_divX_hereditaryPoly_rotheBinomArith_three_half_neg_five_half,
    eval_divX_hereditaryPoly_rotheBinomArith_three_half_neg_seven_half, by norm_num⟩

/-! ### Ramanujan's tau function and polynomial version of Lehmer's conjecture -/

/-- Over `ℂ`, the `(n + 1)`-th Ramanujan $\tau$-coefficient equals the `n`-th D'Arcais polynomial
evaluated at `-24`. -/
theorem coe_ramanujanTau_succ_eq_eval_dArcaisPoly (n : ℕ) :
    (ModularForm.ramanujanTau (n + 1) : ℂ) = (dArcaisPoly ℂ n).eval (-24 : ℂ) := by
  let c : ℕ → ℂ := fun m ↦ if m = 0 then 0 else (dArcaisPoly ℂ (m - 1)).eval (-24 : ℂ)
  have hf : ∀ ω : UpperHalfPlane,
      HasSum (fun m : ℕ ↦ c m • Function.Periodic.qParam 1 (ω : ℂ) ^ m)
        (CuspForm.discriminant ω) := fun ω ↦ by
    let q : ℂ := Function.Periodic.qParam 1 (ω : ℂ)
    have hq24 : Function.Periodic.qParam 24 (ω : ℂ) ^ 24 = q := by
      simp only [q, Function.Periodic.qParam, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hq_ne : q ≠ 0 := by dsimp [q, Function.Periodic.qParam]; exact Complex.exp_ne_zero _
    have hmul := (hasSum_dArcaisPoly_qParam_eq_eta_pow 24 ω).mul_left q
    have hrhs : q * ((Function.Periodic.qParam 24 (ω : ℂ) ^ 24)⁻¹ * ModularForm.eta (ω : ℂ) ^ 24) =
        CuspForm.discriminant ω := by
      rw [hq24, mul_inv_cancel_left₀ hq_ne, CuspForm.coe_discriminant, ModularForm.discriminant]
    rw [hrhs, show (-(24 : ℕ) : ℂ) = (-24 : ℂ) by norm_num] at hmul
    have hshift : HasSum (fun k : ℕ ↦ c (k + 1) • q ^ (k + 1)) (CuspForm.discriminant ω) :=
      hmul.congr_fun fun k ↦ by dsimp [c, q]; rw [pow_succ]; ring
    have h0 : ∑ i ∈ Finset.range 1, c i • q ^ i = 0 := by simp [c]
    exact (hasSum_nat_add_iff' 1).mp (by rwa [h0, sub_zero])
  have huniq := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hf (n + 1)
  rw [CuspForm.coe_discriminant, ← ModularForm.coe_ramanujanTau] at huniq; exact huniq.symm

/-- Over any characteristic-zero field `K`, `(ModularForm.ramanujanTau (n + 1) : K)` equals the
`n`-th D'Arcais polynomial `dArcaisPoly K n` evaluated at `-24`. -/
theorem cast_ramanujanTau_succ_eq_eval_dArcaisPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (ModularForm.ramanujanTau (n + 1) : K) = (dArcaisPoly K n).eval (-24 : K) := by
  have hQ : (ModularForm.ramanujanTau (n + 1) : ℚ) = (dArcaisPoly ℚ n).eval (-24 : ℚ) := by
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_intCast, coe_ramanujanTau_succ_eq_eval_dArcaisPoly, ← eq_ratCast (Rat.castHom ℂ),
      map_eval_dArcaisPoly (Rat.castHom ℂ) n (-24 : ℚ)]; simp
  have hK := congrArg (Rat.castHom K) hQ
  rwa [map_eval_dArcaisPoly (Rat.castHom K) n (-24 : ℚ), eq_ratCast, Rat.cast_intCast,
    show Rat.castHom K (-24 : ℚ) = (-24 : K) by norm_num] at hK

private lemma sum_ramanujanTau_mul_volterraPoly_sigma_cleared (n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range n, (1 + z * (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) *
        (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)) (n - k)).eval z) =
      -(z * (n : ℂ) / 24) * (ModularForm.ramanujanTau (n + 1) : ℂ) := by
  let gσ : ℕ → ℂ := fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)
  have htr := eval_recPoly_eq_sum_range_field gσ z (by norm_num : (-24 : ℂ) ≠ 0)
    (fun k hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega) : ∀ k, 1 ≤ k → k ≤ n → (k : ℂ) ≠ 0)
  have hite : ∀ k : ℕ, (if k = 0 then (0 : ℂ) else (k : ℂ)) = (k : ℂ) := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk; · simp
    exact ite_eq_right hk
  simp only [gσ, hite, ← hereditaryPoly_def, ← dArcaisPoly_def,
    ← coe_ramanujanTau_succ_eq_eval_dArcaisPoly] at htr
  rw [Finset.sum_range_succ, Nat.sub_self, volterraPoly_zero, eval_one, mul_one,
    show (∑ k ∈ Finset.range n, (1 - z * (k : ℂ) / (-24 : ℂ)) *
        (ModularForm.ramanujanTau (k + 1) : ℂ) * (volterraPoly gσ (n - k)).eval z) =
      ∑ k ∈ Finset.range n, (1 + z * (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) *
        (volterraPoly gσ (n - k)).eval z from Finset.sum_congr rfl fun _ _ ↦ by ring] at htr
  linear_combination -htr

/-- Singularity-free `divX` form of the Ramanujan–Volterra transfer sum, valid for every `z : ℂ`
(including `z = 0`):
$$\sum_{k=0}^{n-1} \left(1 + \frac{z k}{24}\right) \tau(k + 1)\, (Q_{n-k}^\sigma / X)(z)
  = -\frac{n}{24}\, \tau(n + 1).$$ -/
theorem sum_ramanujanTau_mul_divX_volterraPoly_sigma (n : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range n, (1 + z * (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) *
        (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)) (n - k)).divX.eval z) =
      -((n : ℂ) / 24) * (ModularForm.ramanujanTau (n + 1) : ℂ) := by
  let gσ : ℕ → ℂ := fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)
  let P : ℂ[X] := ∑ k ∈ Finset.range n, (1 + C ((k : ℂ) / 24) * X) *
    C (ModularForm.ramanujanTau (k + 1) : ℂ) * (volterraPoly gσ (n - k)).divX
  have hPQ : P = C (-((n : ℂ) / 24) * (ModularForm.ramanujanTau (n + 1) : ℂ)) := by
    refine mul_left_cancel₀ X_ne_zero (Polynomial.funext fun w ↦ ?_)
    rw [eval_mul, eval_X, eval_mul, eval_X, eval_C, eval_finsetSum, Finset.mul_sum]
    have hlhs : (∑ k ∈ Finset.range n, w * ((1 + C ((k : ℂ) / 24) * X) *
          C (ModularForm.ramanujanTau (k + 1) : ℂ) * (volterraPoly gσ (n - k)).divX).eval w) =
        ∑ k ∈ Finset.range n, (1 + w * (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) *
          (volterraPoly gσ (n - k)).eval w := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hX := congrArg (eval w) (X_mul_divX_recPoly gσ (fun _ ↦ (1 : ℂ)) (n := n - k)
        (by have := Finset.mem_range.mp hk; omega))
      rw [eval_mul, eval_X, ← volterraPoly_def] at hX
      simp only [eval_mul, eval_add, eval_one, eval_C, eval_X]
      linear_combination (1 + w * (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) * hX
    rw [hlhs, sum_ramanujanTau_mul_volterraPoly_sigma_cleared]; ring
  have hz := congrArg (eval z) hPQ; rw [eval_finsetSum, eval_C] at hz; rw [← hz]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_X]; ring

/-- Closed-form identity for the Ramanujan–Volterra transfer sum over `ℂ` (`z ≠ 0`):
$$\sum_{k=0}^{n-1} \left(\frac{1}{z} + \frac{k}{24}\right) \tau(k + 1)\, Q_{n-k}^\sigma(z)
  = -\frac{n}{24}\, \tau(n + 1).$$ -/
theorem sum_ramanujanTau_mul_eval_volterraPoly_sigma (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (∑ k ∈ Finset.range n, (1 / z + (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) *
        (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)) (n - k)).eval z) =
      -((n : ℂ) / 24) * (ModularForm.ramanujanTau (n + 1) : ℂ) := by
  rw [← sum_ramanujanTau_mul_divX_volterraPoly_sigma n z]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [eval_divX_volterraPoly_eq_div _ (by have := Finset.mem_range.mp hk; omega) hz]; field_simp

private lemma forall_scaled_ramanujanTau_succ_ne_zero_iff :
    (∀ n : ℕ, 1 ≤ n → -((n : ℂ) / 24) * (ModularForm.ramanujanTau (n + 1) : ℂ) ≠ 0) ↔
      ModularForm.LehmerTauConjecture := by
  rw [ModularForm.lehmerTauConjecture_def]; refine ⟨fun h m hm ↦ ?_, fun hL n hn ↦ ?_⟩
  · rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [ModularForm.ramanujanTau_one]; exact one_ne_zero
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hgt
      exact fun h0 ↦ h (n + 1) (Nat.succ_pos n) (by rw [h0, Int.cast_zero, mul_zero])
  · exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (by norm_num))) (Int.cast_ne_zero.mpr (hL (n + 1) (by omega)))

/-- Equivalence between the polynomial Volterra-sum nonvanishing formulation (for `z ≠ 0`) and
`ModularForm.LehmerTauConjecture`. -/
theorem forall_ramanujanTau_volterraPoly_sigma_sum_ne_zero_iff_lehmerTauConjecture :
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, z ≠ 0 → ∑ k ∈ Finset.range n,
      (1 / z + (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) *
        (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)) (n - k)).eval z ≠ 0) ↔
      ModularForm.LehmerTauConjecture := by
  rw [← forall_scaled_ramanujanTau_succ_ne_zero_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn z hz ↦ ?_⟩
  · have h1 := h n hn (-1) (by norm_num)
    rwa [sum_ramanujanTau_mul_eval_volterraPoly_sigma n (by norm_num)] at h1
  · rw [sum_ramanujanTau_mul_eval_volterraPoly_sigma n hz]; exact h n hn

/-- Singularity-free `divX` equivalence with `ModularForm.LehmerTauConjecture` valid across all
`z : ℂ` (including `z = 0`). -/
theorem forall_ramanujanTau_divX_volterraPoly_sigma_sum_ne_zero_iff_lehmerTauConjecture :
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ∑ k ∈ Finset.range n,
      (1 + z * (k : ℂ) / 24) * (ModularForm.ramanujanTau (k + 1) : ℂ) *
        (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)) (n - k)).divX.eval z ≠ 0) ↔
      ModularForm.LehmerTauConjecture := by
  rw [← forall_scaled_ramanujanTau_succ_ne_zero_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn z ↦ ?_⟩
  · have h0 := h n hn 0; rwa [sum_ramanujanTau_mul_divX_volterraPoly_sigma n 0] at h0
  · rw [sum_ramanujanTau_mul_divX_volterraPoly_sigma n z]; exact h n hn

/-! ### Tabulated values of $Q_n^\sigma(-1)$ for $1 \le n \le 20$ -/

private def revVolterraSigmaNegOne : ℕ → List ℤ
  | 0 => [1]
  | m + 1 => (-∑ i ∈ Finset.range (m + 1), (ArithmeticFunction.sigma 1 (i + 1) : ℤ) *
      (revVolterraSigmaNegOne m).getD i 0) :: revVolterraSigmaNegOne m

private lemma cast_getD_revVolterraSigmaNegOne {K : Type*} [Field K] :
    ∀ (m j : ℕ), j ≤ m → (((revVolterraSigmaNegOne m).getD j 0 : ℤ) : K) =
      (volterraPoly (fun r ↦ (ArithmeticFunction.sigma 1 r : K)) (m - j)).eval (-1)
  | 0, j, hj => by obtain rfl : j = 0 := Nat.le_zero.mp hj; simp [revVolterraSigmaNegOne]
  | m + 1, 0, _ => by
    rw [revVolterraSigmaNegOne, List.getD_cons_zero, Nat.sub_zero, eval_volterraPoly_succ,
      Int.cast_neg, Int.cast_sum, neg_one_mul, sum_Icc_one_succ]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Int.cast_mul, Int.cast_natCast, cast_getD_revVolterraSigmaNegOne m i him, add_comm 1 i,
      Nat.succ_sub_succ_eq_sub]
  | m + 1, j + 1, hj => by
    rw [revVolterraSigmaNegOne, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub,
      cast_getD_revVolterraSigmaNegOne m j (Nat.le_of_succ_le_succ hj)]

private lemma revVolterraSigmaNegOne_twenty :
    (List.range 20).map (fun i ↦ (revVolterraSigmaNegOne 20).getD (19 - i) 0) =
      [-1, -2, 1, 2, 4, -6, -5, 4, 1, 18, -13, -26, 4, 22, 66, -76, -78, 66, 37, 122] := by decide

/-- Values of $Q_n^\sigma(-1)$ for $1 \le n \le 20$ over any field $K$:
`[-1, -2, 1, 2, 4, -6, -5, 4, 1, 18, -13, -26, 4, 22, 66, -76, -78, 66, 37, 122]`. -/
theorem map_eval_volterraPoly_sigma_neg_one_field (K : Type*) [Field K] :
    (List.range 20).map
        (fun i ↦ (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : K)) (i + 1)).eval (-1)) =
      ([-1, -2, 1, 2, 4, -6, -5, 4, 1, 18,
        -13, -26, 4, 22, 66, -76, -78, 66, 37, 122] : List ℤ).map Int.cast := by
  rw [← revVolterraSigmaNegOne_twenty, List.map_map]
  refine List.map_congr_left fun i hi ↦ ?_
  have : i < 20 := List.mem_range.mp hi
  simpa [Function.comp_apply, show 20 - (19 - i) = i + 1 by omega] using
    (cast_getD_revVolterraSigmaNegOne (K := K) 20 (19 - i) (by omega)).symm

/-- Values of $Q_n^\sigma(-1) \in \mathbb{C}$ for $1 \le n \le 20$:
`[-1, -2, 1, 2, 4, -6, -5, 4, 1, 18, -13, -26, 4, 22, 66, -76, -78, 66, 37, 122]`. -/
theorem map_eval_volterraPoly_sigma_neg_one :
    (List.range 20).map
        (fun i ↦ (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℂ)) (i + 1)).eval (-1)) =
      [-1, -2, 1, 2, 4, -6, -5, 4, 1, 18, -13, -26, 4, 22, 66, -76, -78, 66, 37, 122] := by
  simpa using map_eval_volterraPoly_sigma_neg_one_field ℂ

end Papers.arxiv_2304_02694
