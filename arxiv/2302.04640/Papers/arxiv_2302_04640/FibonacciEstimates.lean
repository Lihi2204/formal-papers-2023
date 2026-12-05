module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Prefixes of the Fibonacci
   word", arXiv:2302.04640, https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit,
"Prefixes of the Fibonacci word", arXiv:2302.04640 (v1),
https://arxiv.org/abs/2302.04640v1. Original paper copyright (c) 2023 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2302_04640/README.md.
-/

public import PaperLib.Data.Int.Lucas
public import Papers.arxiv_2302_04640.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefixes of the Fibonacci Word: Binet Formulas, Ratio Estimates, and Polynomial Bounds

This module formalizes the Binet formulas and negative-index reflection laws on the canonical
Fibonacci and Lucas sequences (`Nat.fib`, `Nat.lucas`, `Int.fib`, `Int.lucas`), bilateral
product-to-sum and determinant identities, golden-ratio Fibonacci quotient bounds, and polynomial
Fibonacci inequalities from Sections 2 and 3 of Jeffrey Shallit, *Prefixes of the Fibonacci word*
(`arXiv:2302.04640v1`), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_04640.coe_natLucas_eq_binet`,
  `Papers.arxiv_2302_04640.coe_intFib_eq_binet`,
  `Papers.arxiv_2302_04640.coe_intLucas_eq_binet`:
  real Binet formulas for `Nat.lucas`, `Int.fib`, and `Int.lucas`.
- `Papers.arxiv_2302_04640.coe_intFib_neg`,
  `Papers.arxiv_2302_04640.coe_intLucas_neg`,
  `Papers.arxiv_2302_04640.intLucas_zero_ne_neg`,
  `Papers.arxiv_2302_04640.coe_intLucas_neg_ne_neg_one_zpow_add_one`:
  bilateral negative-index reflection laws and counterexamples to the printed `(-1)^{n+1}` sign for
  negative-index Lucas numbers.
- `Papers.arxiv_2302_04640.intLucas_add_const`,
  `Papers.arxiv_2302_04640.five_mul_intFib_mul_intFib`,
  `Papers.arxiv_2302_04640.five_mul_intFib_mul_intFib_natCast`,
  `Papers.arxiv_2302_04640.intFib_mul_add_two_sub`,
  `Papers.arxiv_2302_04640.intFib_mul_add_two_sub_natCast`:
  bilateral Lucas shift expansion, product-to-sum formula, and two-step Fibonacci determinant
  identity.
- `Papers.arxiv_2302_04640.goldenRatio_sq_add_lt_fib_add_two_div`,
  `Papers.arxiv_2302_04640.fib_add_two_div_lt_goldenRatio_sq_add`,
  `Papers.arxiv_2302_04640.goldenRatio_sq_add_lt_fib_odd_add_one_div`,
  `Papers.arxiv_2302_04640.fib_odd_add_one_div_lt_goldenRatio_sq_add`:
  two-sided bounds comparing `F_{i+2} / F_i` and `(F_{2i+1} + 1) / F_{2i-1}` against `φ^2`.
- `Papers.arxiv_2302_04640.five_mul_three_mul_fib_sub_sq`,
  `Papers.arxiv_2302_04640.fib_add_one_add_one_sq_le`,
  `Papers.arxiv_2302_04640.hundred_mul_fib_le_fib_sq`,
  `Papers.arxiv_2302_04640.five_mul_six_mul_fib_sq_sub`,
  `Papers.arxiv_2302_04640.fib_two_mul_add_two_le`,
  `Papers.arxiv_2302_04640.eight_mul_fib_le_fib_sq`,
  `Papers.arxiv_2302_04640.ten_thousand_mul_fib_le_fib_sq`,
  `Papers.arxiv_2302_04640.fib_sq_mul_fib_le`,
  `Papers.arxiv_2302_04640.four_mul_fib_le_fib_sq`:
  quadratic Fibonacci inequalities and their linear Binet reduction identities.

## Source correspondence

Corresponds to Section 2 (lines 135–142) and Section 3 (lines 295–345) of `arXiv:2302.04640v1`
(`mprop6.tex`):
- Section 2, lines 135–142 — `Papers.arxiv_2302_04640.coe_natLucas_eq_binet`,
  `Papers.arxiv_2302_04640.coe_intFib_eq_binet`,
  `Papers.arxiv_2302_04640.coe_intLucas_eq_binet`,
  `Papers.arxiv_2302_04640.coe_intFib_neg`,
  `Papers.arxiv_2302_04640.coe_intLucas_neg`,
  `Papers.arxiv_2302_04640.intLucas_zero_ne_neg`,
  `Papers.arxiv_2302_04640.coe_intLucas_neg_ne_neg_one_zpow_add_one` (alongside upstream
  `Int.fib_neg_natCast` and `Int.lucas_neg_natCast`).
- Section 3, Equation (1) (, lines 300–303) —
  `Papers.arxiv_2302_04640.intLucas_add_const`,
  `Papers.arxiv_2302_04640.five_mul_intFib_mul_intFib`,
  `Papers.arxiv_2302_04640.five_mul_intFib_mul_intFib_natCast`,
  `Papers.arxiv_2302_04640.intFib_mul_add_two_sub`,
  `Papers.arxiv_2302_04640.intFib_mul_add_two_sub_natCast`.
- Section 3, Lemma 3 (, Equations (2)–(3), , ,
  lines 307–320) —
  `Papers.arxiv_2302_04640.goldenRatio_sq_add_lt_fib_add_two_div`,
  `Papers.arxiv_2302_04640.fib_add_two_div_lt_goldenRatio_sq_add`,
  `Papers.arxiv_2302_04640.goldenRatio_sq_add_lt_fib_odd_add_one_div`,
  `Papers.arxiv_2302_04640.fib_odd_add_one_div_lt_goldenRatio_sq_add`.
- Section 3, Lemma 4 (i)–(vii) (, lines 322–345) —
  `Papers.arxiv_2302_04640.five_mul_three_mul_fib_sub_sq`,
  `Papers.arxiv_2302_04640.fib_add_one_add_one_sq_le`,
  `Papers.arxiv_2302_04640.hundred_mul_fib_le_fib_sq`,
  `Papers.arxiv_2302_04640.five_mul_six_mul_fib_sq_sub`,
  `Papers.arxiv_2302_04640.fib_two_mul_add_two_le`,
  `Papers.arxiv_2302_04640.eight_mul_fib_le_fib_sq`,
  `Papers.arxiv_2302_04640.ten_thousand_mul_fib_le_fib_sq`,
  `Papers.arxiv_2302_04640.fib_sq_mul_fib_le`,
  `Papers.arxiv_2302_04640.four_mul_fib_le_fib_sq`.

## Formalization Notes

- Section 2, line 141 of `mprop6.tex` writes $L_{-n} = (-1)^{n+1} L_n$. Because $L_n = \alpha^n +
  \beta^n$ with $\alpha \beta = -1$, the true reflection law is $L_{-n} = (-1)^n L_n$
  (`Int.lucas_neg_natCast`, `coe_intLucas_neg`). Since $L_n \neq 0$ for every $n \in \mathbb{Z}$,
  the printed sign fails for all $n \in \mathbb{Z}$ (`intLucas_zero_ne_neg`,
  `coe_intLucas_neg_ne_neg_one_zpow_add_one`).
-/

public section

namespace Papers.arxiv_2302_04640

/-! ### Binet formulas and bilateral Fibonacci–Lucas identities -/

section BinetAndIdentities

/-- Binet formula `(Nat.lucas n : ℝ) = φ^n + ψ^n` for natural-indexed Lucas numbers. -/
theorem coe_natLucas_eq_binet (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [Nat.lucas_zero]; norm_num
    · rw [Nat.lucas_one]; simp [Real.goldenRatio_add_goldenConj]
    · rw [Nat.lucas_add_two, Nat.cast_add, ih m (by omega), ih (m + 1) (by omega)]
      have h1 : Real.goldenRatio ^ (m + 2) =
          Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
        rw [show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ, mul_assoc, ← sq,
          Real.goldenRatio_sq]; ring
      have h2 : Real.goldenConj ^ (m + 2) = Real.goldenConj ^ (m + 1) + Real.goldenConj ^ m := by
        rw [show m + 2 = m + 1 + 1 from rfl, pow_succ, pow_succ, mul_assoc, ← sq,
          Real.goldenConj_sq]; ring
      linarith

/-- Binet formula `(Int.fib n : ℝ) = (φ^n - ψ^n) / √5` for integer-indexed Fibonacci numbers. -/
theorem coe_intFib_eq_binet (n : ℤ) :
    (Int.fib n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 :=
  Real.coe_intFib_eq n

/-- Binet formula `(Int.lucas n : ℝ) = φ^n + ψ^n` for integer-indexed Lucas numbers. -/
theorem coe_intLucas_eq_binet (n : ℤ) :
    (Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using coe_natLucas_eq_binet m
  · rw [Int.lucas_neg_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, coe_natLucas_eq_binet, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      ← inv_pow, ← inv_pow, Real.inv_goldenRatio, Real.inv_goldenConj,
      ← neg_one_mul Real.goldenConj, ← neg_one_mul Real.goldenRatio, mul_pow, mul_pow]; ring

/-- Negative-index reflection law `(Int.fib (-n) : ℝ) = (-1)^{n+1} (Int.fib n : ℝ)` for all
integers `n : ℤ`. -/
theorem coe_intFib_neg (n : ℤ) : (Int.fib (-n) : ℝ) = (-1 : ℝ) ^ (n + 1) * (Int.fib n : ℝ) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast Int.fib_neg_natCast m
  · rw [neg_neg, Int.fib_neg_natCast]; push_cast
    rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_one, pow_add, pow_one]
    have h1 : ((-1 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ m = 1 :=
      inv_mul_cancel₀ (pow_ne_zero m (by norm_num))
    calc (Nat.fib m : ℝ)
        = ((-1 : ℝ) ^ m)⁻¹ * (-1 : ℝ) ^ m * (Nat.fib m : ℝ) := by rw [h1, one_mul]
      _ = ((-1 : ℝ) ^ m)⁻¹ * -1 * ((-1 : ℝ) ^ m * -1 * (Nat.fib m : ℝ)) := by ring

/-- Negative-index reflection law `(Int.lucas (-n) : ℝ) = (-1)^n (Int.lucas n : ℝ)` for all
integers `n : ℤ`. -/
theorem coe_intLucas_neg (n : ℤ) : (Int.lucas (-n) : ℝ) = (-1 : ℝ) ^ n * (Int.lucas n : ℝ) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using congrArg (Int.cast (R := ℝ)) (Int.lucas_neg_natCast m)
  · rw [neg_neg, Int.lucas_neg_natCast, Int.lucas_natCast]; push_cast
    rw [zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (by norm_num)),
      one_mul]

/-- At `n = 0`, `Int.lucas (-0) = 2` differs from `(-1)^{0+1} * Int.lucas 0 = -2`. -/
theorem intLucas_zero_ne_neg : Int.lucas (-0) ≠ (-1) ^ (0 + 1) * Int.lucas 0 := by
  norm_num [Int.lucas_zero]

/-- For every integer `n : ℤ`, `(Int.lucas (-n) : ℝ)` differs from
`(-1)^{n+1} * (Int.lucas n : ℝ)`. -/
theorem coe_intLucas_neg_ne_neg_one_zpow_add_one (n : ℤ) :
    (Int.lucas (-n) : ℝ) ≠ (-1 : ℝ) ^ (n + 1) * (Int.lucas n : ℝ) := by
  rw [coe_intLucas_neg, zpow_add₀ (by norm_num), zpow_one]; intro h
  rcases mul_eq_zero.mp (show (-1 : ℝ) ^ n * (Int.lucas n : ℝ) = 0 by linarith) with hpow | hluc
  · exact zpow_ne_zero n (by norm_num) hpow
  · exact Int.lucas_ne_zero n (by exact_mod_cast hluc)

/-- Expansion of `Int.lucas (m + c)` in the linear basis `(Int.fib (m - 1), Int.fib m)`. -/
theorem intLucas_add_const (m c : ℤ) :
    Int.lucas (m + c) =
      Int.fib (m - 1) * (Int.fib (c + 1) + Int.fib (c - 1)) +
        Int.fib m * (Int.fib (c + 2) + Int.fib c) := by
  rw [Int.lucas_eq_fib_sub_one_add_fib_add_one, show m + c - 1 = m + (c - 1) by ring,
    show m + c + 1 = m + (c + 1) by ring, Int.fib_add m (c - 1), Int.fib_add m (c + 1),
    show c - 1 + 1 = c by ring, show c + 1 + 1 = c + 2 by ring]; ring

/-- Bilateral product-to-sum formula `5 F_a F_b = L_{a+b} - (-1)^b L_{a-b}` over `ℝ` for all
`a, b : ℤ`. -/
theorem five_mul_intFib_mul_intFib (a b : ℤ) :
    5 * (Int.fib a : ℝ) * (Int.fib b : ℝ) =
      (Int.lucas (a + b) : ℝ) - (-1 : ℝ) ^ b * (Int.lucas (a - b) : ℝ) := by
  rw [coe_intFib_eq_binet, coe_intFib_eq_binet, coe_intLucas_eq_binet, coe_intLucas_eq_binet]
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hφ := zpow_add₀ Real.goldenRatio_ne_zero a b
  have hψ := zpow_add₀ Real.goldenConj_ne_zero a b
  have h1 : (-1 : ℝ) ^ b * Real.goldenRatio ^ (a - b) =
      Real.goldenRatio ^ a * Real.goldenConj ^ b := by
    rw [← Real.goldenRatio_mul_goldenConj, mul_zpow, zpow_sub₀ Real.goldenRatio_ne_zero]
    have hne : Real.goldenRatio ^ b ≠ 0 := zpow_ne_zero b Real.goldenRatio_ne_zero
    calc Real.goldenRatio ^ b * Real.goldenConj ^ b *
          (Real.goldenRatio ^ a / Real.goldenRatio ^ b)
        = (Real.goldenRatio ^ a / Real.goldenRatio ^ b * Real.goldenRatio ^ b) *
            Real.goldenConj ^ b := by ring
      _ = Real.goldenRatio ^ a * Real.goldenConj ^ b := by rw [div_mul_cancel₀ _ hne]
  have h2 : (-1 : ℝ) ^ b * Real.goldenConj ^ (a - b) =
      Real.goldenConj ^ a * Real.goldenRatio ^ b := by
    rw [← Real.goldenRatio_mul_goldenConj, mul_zpow, zpow_sub₀ Real.goldenConj_ne_zero]
    have hne : Real.goldenConj ^ b ≠ 0 := zpow_ne_zero b Real.goldenConj_ne_zero
    calc Real.goldenRatio ^ b * Real.goldenConj ^ b *
          (Real.goldenConj ^ a / Real.goldenConj ^ b)
        = (Real.goldenConj ^ a / Real.goldenConj ^ b * Real.goldenConj ^ b) *
            Real.goldenRatio ^ b := by ring
      _ = Real.goldenConj ^ a * Real.goldenRatio ^ b := by rw [div_mul_cancel₀ _ hne]
  calc 5 * ((Real.goldenRatio ^ a - Real.goldenConj ^ a) / Real.sqrt 5) *
        ((Real.goldenRatio ^ b - Real.goldenConj ^ b) / Real.sqrt 5)
      = 5 * ((Real.goldenRatio ^ a - Real.goldenConj ^ a) *
          (Real.goldenRatio ^ b - Real.goldenConj ^ b)) / (Real.sqrt 5 * Real.sqrt 5) := by ring
    _ = (Real.goldenRatio ^ a - Real.goldenConj ^ a) *
          (Real.goldenRatio ^ b - Real.goldenConj ^ b) := by
        rw [hsq, mul_div_cancel_left₀ _ (by norm_num)]
    _ = (Real.goldenRatio ^ a * Real.goldenRatio ^ b +
          Real.goldenConj ^ a * Real.goldenConj ^ b) -
        (Real.goldenRatio ^ a * Real.goldenConj ^ b +
          Real.goldenConj ^ a * Real.goldenRatio ^ b) := by ring
    _ = (Real.goldenRatio ^ (a + b) + Real.goldenConj ^ (a + b)) -
        (-1 : ℝ) ^ b * (Real.goldenRatio ^ (a - b) + Real.goldenConj ^ (a - b)) := by
        rw [hφ, hψ, mul_add, h1, h2]

/-- Integer product-to-sum formula `5 F_a F_b = L_{a+b} - (-1)^b L_{a-b}` for `a : ℤ` and
`b : ℕ`. -/
theorem five_mul_intFib_mul_intFib_natCast (a : ℤ) (b : ℕ) :
    5 * Int.fib a * Int.fib b = Int.lucas (a + b) - (-1) ^ b * Int.lucas (a - b) := by
  exact_mod_cast five_mul_intFib_mul_intFib a b

/-- Two-step Fibonacci determinant identity `F_a F_{b+2} - F_{a+2} F_b = (-1)^b F_{a-b}` over `ℝ`
for all `a, b : ℤ`. -/
theorem intFib_mul_add_two_sub (a b : ℤ) :
    (Int.fib a : ℝ) * (Int.fib (b + 2) : ℝ) - (Int.fib (a + 2) : ℝ) * (Int.fib b : ℝ) =
      (-1 : ℝ) ^ b * (Int.fib (a - b) : ℝ) := by
  have h1 := five_mul_intFib_mul_intFib a (b + 2)
  have h2 := five_mul_intFib_mul_intFib (a + 2) b
  have hpow : (-1 : ℝ) ^ (b + 2) = (-1 : ℝ) ^ b := by
    rw [zpow_add₀ (by norm_num), show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; norm_num
  have hsub : (Int.lucas (a + 2 - b) : ℝ) - (Int.lucas (a - (b + 2)) : ℝ) =
      5 * (Int.fib (a - b) : ℝ) := by
    have hrec : Int.lucas (a + 2 - b) - Int.lucas (a - (b + 2)) = 5 * Int.fib (a - b) := by
      rw [show a + 2 - b = (a - b) + 2 by ring, show a - (b + 2) = (a - b) + (-2) by ring,
        intLucas_add_const (a - b) 2, intLucas_add_const (a - b) (-2)]
      change (Int.fib (a - b - 1) * (2 + 1) + Int.fib (a - b) * (3 + 1)) -
        (Int.fib (a - b - 1) * (1 + 2) + Int.fib (a - b) * (0 + -1)) = 5 * Int.fib (a - b); ring
    exact_mod_cast hrec
  have h5 : 5 * ((Int.fib a : ℝ) * (Int.fib (b + 2) : ℝ) -
        (Int.fib (a + 2) : ℝ) * (Int.fib b : ℝ)) =
      5 * ((-1 : ℝ) ^ b * (Int.fib (a - b) : ℝ)) := by
    calc 5 * ((Int.fib a : ℝ) * (Int.fib (b + 2) : ℝ) -
          (Int.fib (a + 2) : ℝ) * (Int.fib b : ℝ))
        = 5 * (Int.fib a : ℝ) * (Int.fib (b + 2) : ℝ) -
            5 * (Int.fib (a + 2) : ℝ) * (Int.fib b : ℝ) := by ring
      _ = (-1 : ℝ) ^ b * ((Int.lucas (a + 2 - b) : ℝ) - (Int.lucas (a - (b + 2)) : ℝ)) := by
          rw [h1, h2, show a + (b + 2) = a + 2 + b by omega, hpow]; ring
      _ = 5 * ((-1 : ℝ) ^ b * (Int.fib (a - b) : ℝ)) := by rw [hsub]; ring
  linarith

/-- Integer two-step Fibonacci determinant identity
`F_a F_{b+2} - F_{a+2} F_b = (-1)^b F_{a-b}` for `a : ℤ` and `b : ℕ`. -/
theorem intFib_mul_add_two_sub_natCast (a : ℤ) (b : ℕ) :
    Int.fib a * Int.fib (b + 2) - Int.fib (a + 2) * Int.fib b = (-1) ^ b * Int.fib (a - b) := by
  exact_mod_cast intFib_mul_add_two_sub a b

end BinetAndIdentities

/-! ### Golden-ratio Fibonacci quotient estimates -/

section RatioEstimates

private lemma sqrt_lt_of_lt_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x < y ^ 2) :
    Real.sqrt x < y := by
  rw [← Real.sqrt_sq hy]; exact Real.sqrt_lt_sqrt hx h

private lemma fib_add_two_sub_goldenRatio_sq_mul_fib (i : ℕ) :
    (Nat.fib (i + 2) : ℝ) - Real.goldenRatio ^ 2 * (Nat.fib i : ℝ) = Real.goldenConj ^ i := by
  rw [Nat.fib_add_two, Nat.cast_add, Real.goldenRatio_sq, ← Real.fib_succ_sub_goldenRatio_mul_fib]
  ring

private lemma coe_fib_two_mul_eq (i : ℕ) :
    (Nat.fib (2 * i) : ℝ) = (Real.goldenRatio ^ i + Real.goldenConj ^ i) * (Nat.fib i : ℝ) := by
  rw [Real.coe_fib_eq, Real.coe_fib_eq, mul_div_assoc', ← sq_sub_sq,
    ← pow_mul, ← pow_mul, mul_comm i 2]

private lemma goldenConj_pow_mul_fib_two_mul (i : ℕ) :
    Real.goldenConj ^ i * (Nat.fib (2 * i) : ℝ) - (-1 : ℝ) ^ i * (Nat.fib i : ℝ) =
      (Real.goldenConj ^ 2) ^ i * (Nat.fib i : ℝ) := by
  rw [coe_fib_two_mul_eq, ← Real.goldenRatio_mul_goldenConj, mul_pow, ← pow_mul, mul_comm 2 i,
    pow_mul]; ring

private lemma coe_fib_lt_goldenRatio_pow {i : ℕ} (hi : 1 ≤ i) :
    (Nat.fib i : ℝ) < Real.goldenRatio ^ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show 1 + m = m + 1 by omega, ← Real.goldenRatio_mul_fib_succ_add_fib]
  have hpos : (0 : ℝ) < (Nat.fib (m + 1) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.fib m), Real.one_lt_goldenRatio]

private lemma goldenConj_sq_pos : 0 < Real.goldenConj ^ 2 :=
  sq_pos_of_ne_zero Real.goldenConj_ne_zero

private lemma goldenConj_sq_lt_one : Real.goldenConj ^ 2 < 1 := by
  nlinarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]

/-- For every `i ≥ 1`, `φ^2 + (-1)^i / F_{2i} < F_{i+2} / F_i`. -/
theorem goldenRatio_sq_add_lt_fib_add_two_div {i : ℕ} (hi : 1 ≤ i) :
    Real.goldenRatio ^ 2 + (-1 : ℝ) ^ i / (Nat.fib (2 * i) : ℝ) <
      (Nat.fib (i + 2) : ℝ) / (Nat.fib i : ℝ) := by
  have hfi : (0 : ℝ) < (Nat.fib i : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hi)
  have hf2i : (0 : ℝ) < (Nat.fib (2 * i) : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hdiv : (Nat.fib (i + 2) : ℝ) / (Nat.fib i : ℝ) =
      Real.goldenRatio ^ 2 + Real.goldenConj ^ i / (Nat.fib i : ℝ) := by
    rw [div_eq_iff hfi.ne', add_mul, div_mul_cancel₀ _ hfi.ne',
      ← sub_eq_iff_eq_add', fib_add_two_sub_goldenRatio_sq_mul_fib]
  rw [hdiv, add_lt_add_iff_left, div_lt_div_iff₀ hf2i hfi, ← sub_pos,
    goldenConj_pow_mul_fib_two_mul]
  exact mul_pos (pow_pos goldenConj_sq_pos i) hfi

/-- For every `i ≥ 1`, `F_{i+2} / F_i < φ^2 + (-1)^i / (F_{2i} - (-1)^i)`. -/
theorem fib_add_two_div_lt_goldenRatio_sq_add {i : ℕ} (hi : 1 ≤ i) :
    (Nat.fib (i + 2) : ℝ) / (Nat.fib i : ℝ) <
      Real.goldenRatio ^ 2 + (-1 : ℝ) ^ i / ((Nat.fib (2 * i) : ℝ) - (-1 : ℝ) ^ i) := by
  have hfi : (0 : ℝ) < (Nat.fib i : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hi)
  have hden : (0 : ℝ) < (Nat.fib (2 * i) : ℝ) - (-1 : ℝ) ^ i := by
    rcases eq_or_lt_of_le hi with rfl | hi2
    · norm_num
    · have h2 : (2 : ℝ) ≤ (Nat.fib (2 * i) : ℝ) := by
        exact_mod_cast (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono (by omega))
      rcases neg_one_pow_eq_or ℝ i with h | h <;> linarith
  have hdiv : (Nat.fib (i + 2) : ℝ) / (Nat.fib i : ℝ) =
      Real.goldenRatio ^ 2 + Real.goldenConj ^ i / (Nat.fib i : ℝ) := by
    rw [div_eq_iff hfi.ne', add_mul, div_mul_cancel₀ _ hfi.ne',
      ← sub_eq_iff_eq_add', fib_add_two_sub_goldenRatio_sq_mul_fib]
  rw [hdiv, add_lt_add_iff_left, div_lt_div_iff₀ hfi hden, ← sub_pos]
  have hid : (-1 : ℝ) ^ i * (Nat.fib i : ℝ) -
      Real.goldenConj ^ i * ((Nat.fib (2 * i) : ℝ) - (-1 : ℝ) ^ i) =
      (Real.goldenConj ^ 2) ^ i * (Real.goldenRatio ^ i - (Nat.fib i : ℝ)) := by
    have h1 := goldenConj_pow_mul_fib_two_mul i
    have h2 : Real.goldenConj ^ i * (-1 : ℝ) ^ i =
        (Real.goldenConj ^ 2) ^ i * Real.goldenRatio ^ i := by
      rw [← Real.goldenRatio_mul_goldenConj, mul_pow, ← pow_mul]; ring
    linarith
  rw [hid]
  exact mul_pos (pow_pos goldenConj_sq_pos i) (sub_pos.mpr (coe_fib_lt_goldenRatio_pow hi))

/-- For every `i ≥ 1`, `(F_{2i+1} + 1) / F_{2i-1} < φ^2 + 1 / F_{2i-1}`. -/
theorem fib_odd_add_one_div_lt_goldenRatio_sq_add {i : ℕ} (hi : 1 ≤ i) :
    ((Nat.fib (2 * i + 1) : ℝ) + 1) / (Nat.fib (2 * i - 1) : ℝ) <
      Real.goldenRatio ^ 2 + 1 / (Nat.fib (2 * i - 1) : ℝ) := by
  have hfm : (0 : ℝ) < (Nat.fib (2 * i - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hdiv : ((Nat.fib (2 * i + 1) : ℝ) + 1) / (Nat.fib (2 * i - 1) : ℝ) =
      Real.goldenRatio ^ 2 + (1 + Real.goldenConj ^ (2 * i - 1)) / (Nat.fib (2 * i - 1) : ℝ) := by
    rw [div_eq_iff hfm.ne', add_mul, div_mul_cancel₀ _ hfm.ne',
      show 2 * i + 1 = (2 * i - 1) + 2 by omega, ← fib_add_two_sub_goldenRatio_sq_mul_fib]; ring
  rw [hdiv, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hfm]
  have hneg : Real.goldenConj ^ (2 * i - 1) < 0 := by
    rw [show 2 * i - 1 = 2 * (i - 1) + 1 by omega, pow_add, pow_one, pow_mul]
    exact mul_neg_of_pos_of_neg (pow_pos goldenConj_sq_pos (i - 1)) Real.goldenConj_neg
  linarith

/-- For every `i ≥ 1`, `φ^2 + 1 / (F_{2i-1} + 2) < (F_{2i+1} + 1) / F_{2i-1}`. -/
theorem goldenRatio_sq_add_lt_fib_odd_add_one_div {i : ℕ} (hi : 1 ≤ i) :
    Real.goldenRatio ^ 2 + 1 / ((Nat.fib (2 * i - 1) : ℝ) + 2) <
      ((Nat.fib (2 * i + 1) : ℝ) + 1) / (Nat.fib (2 * i - 1) : ℝ) := by
  set m := 2 * i - 1
  have hfm : (0 : ℝ) < (Nat.fib m : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have hfm2 : (0 : ℝ) < (Nat.fib m : ℝ) + 2 := by linarith
  have hdiv : ((Nat.fib (2 * i + 1) : ℝ) + 1) / (Nat.fib m : ℝ) =
      Real.goldenRatio ^ 2 + (1 + Real.goldenConj ^ m) / (Nat.fib m : ℝ) := by
    rw [div_eq_iff hfm.ne', add_mul, div_mul_cancel₀ _ hfm.ne',
      show 2 * i + 1 = m + 2 by omega, ← fib_add_two_sub_goldenRatio_sq_mul_fib]; ring
  rw [hdiv, add_lt_add_iff_left, div_lt_div_iff₀ hfm2 hfm, ← sub_pos]
  have hodd : m = 2 * (i - 1) + 1 := by omega
  have hψm_ge : Real.goldenConj ≤ Real.goldenConj ^ m := by
    rw [hodd, pow_add, pow_one, pow_mul]
    have := pow_le_one₀ goldenConj_sq_pos.le goldenConj_sq_lt_one.le (n := i - 1)
    nlinarith [Real.goldenConj_neg]
  have hψ2m_le : Real.goldenConj ^ (2 * m) ≤ Real.goldenConj ^ 2 := by
    rw [show 2 * m = 2 + 2 * (m - 1) by omega, pow_add, pow_mul]
    have := pow_le_one₀ goldenConj_sq_pos.le goldenConj_sq_lt_one.le (n := m - 1)
    nlinarith [goldenConj_sq_pos]
  have hψfm_ge : Real.goldenConj ≤ Real.goldenConj ^ m * (Nat.fib m : ℝ) := by
    rw [Real.coe_fib_eq, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hprod : Real.goldenConj ^ m * Real.goldenRatio ^ m = -1 := by
      rw [← mul_pow, Real.goldenConj_mul_goldenRatio, hodd, pow_add, pow_mul]; norm_num
    have hsq5 : Real.goldenConj * Real.sqrt 5 = -1 - Real.goldenConj ^ 2 := by
      have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
      rw [Real.goldenConj_sq, Real.goldenConj]; nlinarith
    have hexp : Real.goldenConj ^ m * (Real.goldenRatio ^ m - Real.goldenConj ^ m) =
        -1 - Real.goldenConj ^ (2 * m) := by rw [mul_sub, hprod, ← pow_add, ← two_mul]
    linarith
  have h3ψ : 0 < 2 + 3 * Real.goldenConj := by
    rw [Real.goldenConj]
    linarith [sqrt_lt_of_lt_sq (x := 5) (y := 7 / 3) (by norm_num) (by norm_num) (by norm_num)]
  linarith

end RatioEstimates

/-! ### Quadratic Fibonacci inequalities -/

section TechnicalBounds

private lemma five_mul_fib_mul_nat {a b : ℕ} {s d : ℤ}
    (hs : (a : ℤ) + (b : ℤ) = s) (hd : (a : ℤ) - (b : ℤ) = d) :
    5 * (Nat.fib a : ℤ) * (Nat.fib b : ℤ) = Int.lucas s - (-1 : ℤ) ^ b * Int.lucas d := by
  subst hs; subst hd
  simpa using five_mul_intFib_mul_intFib_natCast a b

private lemma fib_mul_fib_le_fib_add (a b : ℕ) :
    Nat.fib (a + 1) * Nat.fib (b + 1) ≤ Nat.fib (a + b + 1) := by
  rw [Nat.fib_add]; omega

private lemma fib_add_le_two_mul_fib_mul_fib (a b : ℕ) :
    Nat.fib (a + b + 1) ≤ 2 * Nat.fib (a + 1) * Nat.fib (b + 1) := by
  rw [Nat.fib_add]
  have := Nat.mul_le_mul (Nat.fib_le_fib_succ (n := a)) (Nat.fib_le_fib_succ (n := b))
  linarith

/-- Linear reduction `5 (3 F_{2k-1} - (F_{k+1} + 1)^2) = 8 F_{2k-3} + 4 F_{2k-2} - 10 F_{k+1} -
5 - 2 (-1)^k` for `k ≥ 2`. -/
theorem five_mul_three_mul_fib_sub_sq {k : ℕ} (hk : 2 ≤ k) :
    5 * (3 * (Nat.fib (2 * k - 1) : ℤ) - ((Nat.fib (k + 1) : ℤ) + 1) ^ 2) =
      8 * (Nat.fib (2 * k - 3) : ℤ) + 4 * (Nat.fib (2 * k - 2) : ℤ) -
        10 * (Nat.fib (k + 1) : ℤ) - 5 - 2 * (-1 : ℤ) ^ k := by
  have e1 : (Nat.fib (2 * k - 1) : ℤ) = Int.fib (2 * (k : ℤ) + (-1)) := by
    rw [← Int.fib_natCast]; congr 1; omega
  have e2 : (Nat.fib (2 * k - 3) : ℤ) = Int.fib (2 * (k : ℤ) + (-3)) := by
    rw [← Int.fib_natCast]; congr 1; omega
  have e3 : (Nat.fib (2 * k - 2) : ℤ) = Int.fib (2 * (k : ℤ) + (-2)) := by
    rw [← Int.fib_natCast]; congr 1; omega
  have hsq : 5 * (Nat.fib (k + 1) : ℤ) ^ 2 =
      Int.lucas (2 * (k : ℤ) + 2) + 2 * (-1 : ℤ) ^ k := by
    have h := five_mul_fib_mul_nat (a := k + 1) (b := k + 1)
      (s := 2 * (k : ℤ) + 2) (d := 0) (by omega) (by omega)
    rw [Int.lucas_zero, pow_succ] at h; linarith
  have hlin : 15 * Int.fib (2 * (k : ℤ) + -1) - Int.lucas (2 * (k : ℤ) + 2) =
      8 * Int.fib (2 * (k : ℤ) + -3) + 4 * Int.fib (2 * (k : ℤ) + -2) := by
    rw [Int.fib_add (2 * (k : ℤ)) (-1), intLucas_add_const (2 * (k : ℤ)) 2,
      Int.fib_add (2 * (k : ℤ)) (-3), Int.fib_add (2 * (k : ℤ)) (-2)]
    change 15 * (Int.fib (2 * (k : ℤ) - 1) * 1 + Int.fib (2 * (k : ℤ)) * 0) -
        (Int.fib (2 * (k : ℤ) - 1) * (2 + 1) + Int.fib (2 * (k : ℤ)) * (3 + 1)) =
      8 * (Int.fib (2 * (k : ℤ) - 1) * 2 + Int.fib (2 * (k : ℤ)) * -1) +
        4 * (Int.fib (2 * (k : ℤ) - 1) * -1 + Int.fib (2 * (k : ℤ)) * 1); ring
  rw [e1, e2, e3]; linarith

/-- For every `k ≥ 4`, `(F_{k+1} + 1)^2 ≤ 3 F_{2k-1}`. -/
theorem fib_add_one_add_one_sq_le {k : ℕ} (hk : 4 ≤ k) :
    (Nat.fib (k + 1) + 1) ^ 2 ≤ 3 * Nat.fib (2 * k - 1) := by
  zify
  suffices h : 0 ≤ 5 * (3 * (Nat.fib (2 * k - 1) : ℤ) - ((Nat.fib (k + 1) : ℤ) + 1) ^ 2) by
    linarith
  rw [five_mul_three_mul_fib_sub_sq (by omega)]
  have hpow : -1 ≤ (-1 : ℤ) ^ k ∧ (-1 : ℤ) ^ k ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ k with h | h <;> omega
  have hf1 : Nat.fib (k + 1) ≤ Nat.fib (2 * k - 3) := Nat.fib_mono (by omega)
  have hf2 : Nat.fib (k + 2) ≤ Nat.fib (2 * k - 2) := Nat.fib_mono (by omega)
  have hf5 : 5 ≤ Nat.fib (k + 1) :=
    (show 5 ≤ Nat.fib 5 by decide).trans (Nat.fib_mono (by omega))
  have hf3 : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_le_fib_succ
  omega

/-- For every `k ≥ 3`, `100 F_{2k+1} ≤ F_{4k-2}^2`. -/
theorem hundred_mul_fib_le_fib_sq {k : ℕ} (hk : 3 ≤ k) :
    100 * Nat.fib (2 * k + 1) ≤ Nat.fib (4 * k - 2) ^ 2 := by
  have h1 : Nat.fib (2 * k + 1) * Nat.fib (2 * k - 2) ≤ Nat.fib (4 * k - 2) := by
    simpa [show 2 * k + (2 * k - 3) + 1 = 4 * k - 2 by omega,
      show 2 * k - 3 + 1 = 2 * k - 2 by omega] using fib_mul_fib_le_fib_add (2 * k) (2 * k - 3)
  have hf7 : 13 ≤ Nat.fib (2 * k + 1) :=
    (show 13 ≤ Nat.fib 7 by decide).trans (Nat.fib_mono (by omega))
  have hf4 : 3 ≤ Nat.fib (2 * k - 2) :=
    (show 3 ≤ Nat.fib 4 by decide).trans (Nat.fib_mono (by omega))
  have hsq : 9 ≤ Nat.fib (2 * k - 2) ^ 2 := by nlinarith
  have hprod : 100 ≤ Nat.fib (2 * k + 1) * Nat.fib (2 * k - 2) ^ 2 := by nlinarith
  have h2 : 100 * Nat.fib (2 * k + 1) ≤ (Nat.fib (2 * k + 1) * Nat.fib (2 * k - 2)) ^ 2 := by
    calc 100 * Nat.fib (2 * k + 1)
        ≤ (Nat.fib (2 * k + 1) * Nat.fib (2 * k - 2) ^ 2) * Nat.fib (2 * k + 1) :=
          Nat.mul_le_mul_right _ hprod
      _ = (Nat.fib (2 * k + 1) * Nat.fib (2 * k - 2)) ^ 2 := by ring
  exact h2.trans (Nat.pow_le_pow_left h1 2)

/-- Linear reduction `5 (6 F_k^2 - F_{2k+2}) = 3 F_{2k-1} - 4 F_{2k-2} - 12 (-1)^k` for
`k ≥ 1`. -/
theorem five_mul_six_mul_fib_sq_sub {k : ℕ} (hk : 1 ≤ k) :
    5 * (6 * (Nat.fib k : ℤ) ^ 2 - (Nat.fib (2 * k + 2) : ℤ)) =
      3 * (Nat.fib (2 * k - 1) : ℤ) - 4 * (Nat.fib (2 * k - 2) : ℤ) - 12 * (-1 : ℤ) ^ k := by
  have e1 : (Nat.fib (2 * k + 2) : ℤ) = Int.fib (2 * (k : ℤ) + 2) := by
    rw [← Int.fib_natCast]; congr 1
  have e2 : (Nat.fib (2 * k - 1) : ℤ) = Int.fib (2 * (k : ℤ) + (-1)) := by
    rw [← Int.fib_natCast]; congr 1; omega
  have e3 : (Nat.fib (2 * k - 2) : ℤ) = Int.fib (2 * (k : ℤ) + (-2)) := by
    rw [← Int.fib_natCast]; congr 1; omega
  have hsq : 5 * (Nat.fib k : ℤ) ^ 2 = Int.lucas (2 * (k : ℤ) + 0) - 2 * (-1 : ℤ) ^ k := by
    have h := five_mul_fib_mul_nat (a := k) (b := k)
      (s := 2 * (k : ℤ) + 0) (d := 0) (by ring) (by ring)
    rw [Int.lucas_zero] at h; linarith
  have hlin : 6 * Int.lucas (2 * (k : ℤ) + 0) - 5 * Int.fib (2 * (k : ℤ) + 2) =
      3 * Int.fib (2 * (k : ℤ) + -1) - 4 * Int.fib (2 * (k : ℤ) + -2) := by
    rw [intLucas_add_const (2 * (k : ℤ)) 0, Int.fib_add (2 * (k : ℤ)) 2,
      Int.fib_add (2 * (k : ℤ)) (-1), Int.fib_add (2 * (k : ℤ)) (-2)]
    change 6 * (Int.fib (2 * (k : ℤ) - 1) * (1 + 1) + Int.fib (2 * (k : ℤ)) * (1 + 0)) -
        5 * (Int.fib (2 * (k : ℤ) - 1) * 1 + Int.fib (2 * (k : ℤ)) * 2) =
      3 * (Int.fib (2 * (k : ℤ) - 1) * 1 + Int.fib (2 * (k : ℤ)) * 0) -
        4 * (Int.fib (2 * (k : ℤ) - 1) * -1 + Int.fib (2 * (k : ℤ)) * 1); ring
  rw [e1, e2, e3]; linarith

/-- For every `k ≥ 5`, `F_{2k+2} ≤ 6 F_k^2`. -/
theorem fib_two_mul_add_two_le {k : ℕ} (hk : 5 ≤ k) :
    Nat.fib (2 * k + 2) ≤ 6 * Nat.fib k ^ 2 := by
  zify
  suffices h : 0 ≤ 5 * (6 * (Nat.fib k : ℤ) ^ 2 - (Nat.fib (2 * k + 2) : ℤ)) by linarith
  rw [five_mul_six_mul_fib_sq_sub (by omega)]
  have hpow : -1 ≤ (-1 : ℤ) ^ k ∧ (-1 : ℤ) ^ k ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ k with h | h <;> omega
  have hr1 : Nat.fib (2 * k - 1) = Nat.fib (2 * k - 3) + Nat.fib (2 * k - 2) := by
    simpa [show 2 * k - 3 + 2 = 2 * k - 1 by omega,
      show 2 * k - 3 + 1 = 2 * k - 2 by omega] using Nat.fib_add_two (n := 2 * k - 3)
  have hr2 : Nat.fib (2 * k - 2) = Nat.fib (2 * k - 4) + Nat.fib (2 * k - 3) := by
    simpa [show 2 * k - 4 + 2 = 2 * k - 2 by omega,
      show 2 * k - 4 + 1 = 2 * k - 3 by omega] using Nat.fib_add_two (n := 2 * k - 4)
  have := Nat.fib_mono (show 2 * k - 4 ≤ 2 * k - 3 by omega)
  have := (show 13 ≤ Nat.fib 7 by decide).trans (Nat.fib_mono (show 7 ≤ 2 * k - 3 by omega))
  omega

/-- For every `k ≥ 4`, `8 F_{2k+2} ≤ F_{2k}^2`. -/
theorem eight_mul_fib_le_fib_sq {k : ℕ} (hk : 4 ≤ k) :
    8 * Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k) ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk5
  · decide
  · have hr1 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
    have hr2 : Nat.fib (2 * k + 1) = Nat.fib (2 * k - 1) + Nat.fib (2 * k) := by
      simpa [show 2 * k - 1 + 2 = 2 * k + 1 by omega,
        show 2 * k - 1 + 1 = 2 * k by omega] using Nat.fib_add_two (n := 2 * k - 1)
    have := Nat.fib_mono (show 2 * k - 1 ≤ 2 * k by omega)
    have := (show 55 ≤ Nat.fib 10 by decide).trans (Nat.fib_mono (show 10 ≤ 2 * k by omega))
    nlinarith

/-- For every `k ≥ 2`, `10000 F_{6k+3} ≤ F_{12k-4}^2`. -/
theorem ten_thousand_mul_fib_le_fib_sq {k : ℕ} (hk : 2 ≤ k) :
    10000 * Nat.fib (6 * k + 3) ≤ Nat.fib (12 * k - 4) ^ 2 := by
  have h1 : Nat.fib (6 * k + 3) * Nat.fib (6 * k - 6) ≤ Nat.fib (12 * k - 4) := by
    simpa [show 6 * k + 2 + (6 * k - 7) + 1 = 12 * k - 4 by omega,
      show 6 * k - 7 + 1 = 6 * k - 6 by omega] using
      fib_mul_fib_le_fib_add (6 * k + 2) (6 * k - 7)
  have hf15 : 610 ≤ Nat.fib (6 * k + 3) :=
    (show 610 ≤ Nat.fib 15 by decide).trans (Nat.fib_mono (by omega))
  have hf6 : 8 ≤ Nat.fib (6 * k - 6) :=
    (show 8 ≤ Nat.fib 6 by decide).trans (Nat.fib_mono (by omega))
  have hsq : 64 ≤ Nat.fib (6 * k - 6) ^ 2 := by nlinarith
  have hprod : 10000 ≤ Nat.fib (6 * k + 3) * Nat.fib (6 * k - 6) ^ 2 := by nlinarith
  have h2 : 10000 * Nat.fib (6 * k + 3) ≤ (Nat.fib (6 * k + 3) * Nat.fib (6 * k - 6)) ^ 2 := by
    calc 10000 * Nat.fib (6 * k + 3)
        ≤ (Nat.fib (6 * k + 3) * Nat.fib (6 * k - 6) ^ 2) * Nat.fib (6 * k + 3) :=
          Nat.mul_le_mul_right _ hprod
      _ = (Nat.fib (6 * k + 3) * Nat.fib (6 * k - 6)) ^ 2 := by ring
  exact h2.trans (Nat.pow_le_pow_left h1 2)

/-- For every `k ≥ 2`, `F_{2k+1}^2 F_{6k+3} ≤ 6 F_{6k-2}^2`. -/
theorem fib_sq_mul_fib_le {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib (2 * k + 1) ^ 2 * Nat.fib (6 * k + 3) ≤ 6 * Nat.fib (6 * k - 2) ^ 2 := by
  rcases lt_or_ge k 4 with hk4 | hk4
  · interval_cases k <;> decide
  · have h1 : Nat.fib (2 * k + 1) * Nat.fib (4 * k - 2) ≤ Nat.fib (6 * k - 2) := by
      simpa [show 2 * k + (4 * k - 3) + 1 = 6 * k - 2 by omega,
        show 4 * k - 3 + 1 = 4 * k - 2 by omega] using
        fib_mul_fib_le_fib_add (2 * k) (4 * k - 3)
    have h2 : Nat.fib (6 * k + 3) ≤ 2 * Nat.fib (4 * k - 2) * Nat.fib (2 * k + 6) := by
      simpa [show 4 * k - 3 + (2 * k + 5) + 1 = 6 * k + 3 by omega,
        show 4 * k - 3 + 1 = 4 * k - 2 by omega] using
        fib_add_le_two_mul_fib_mul_fib (4 * k - 3) (2 * k + 5)
    have h3 : Nat.fib (2 * k + 6) ≤ Nat.fib (4 * k - 2) := Nat.fib_mono (by omega)
    have h4 : Nat.fib (6 * k + 3) ≤ 6 * Nat.fib (4 * k - 2) ^ 2 := by nlinarith
    calc Nat.fib (2 * k + 1) ^ 2 * Nat.fib (6 * k + 3)
        ≤ Nat.fib (2 * k + 1) ^ 2 * (6 * Nat.fib (4 * k - 2) ^ 2) := Nat.mul_le_mul_left _ h4
      _ = 6 * (Nat.fib (2 * k + 1) * Nat.fib (4 * k - 2)) ^ 2 := by ring
      _ ≤ 6 * Nat.fib (6 * k - 2) ^ 2 := Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h1 2)

/-- For every `k ≥ 3`, `4 F_{6k+5} ≤ F_{4k+2}^2`. -/
theorem four_mul_fib_le_fib_sq {k : ℕ} (hk : 3 ≤ k) :
    4 * Nat.fib (6 * k + 5) ≤ Nat.fib (4 * k + 2) ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · decide
  · have h1 : Nat.fib (6 * k + 5) ≤ 2 * Nat.fib (4 * k + 2) * Nat.fib (2 * k + 4) := by
      simpa [show 4 * k + 1 + (2 * k + 3) + 1 = 6 * k + 5 by omega] using
        fib_add_le_two_mul_fib_mul_fib (4 * k + 1) (2 * k + 3)
    have h2 : Nat.fib (2 * k + 4) * Nat.fib (2 * k - 1) ≤ Nat.fib (4 * k + 2) := by
      simpa [show 2 * k + 3 + (2 * k - 2) + 1 = 4 * k + 2 by omega,
        show 2 * k - 2 + 1 = 2 * k - 1 by omega] using
        fib_mul_fib_le_fib_add (2 * k + 3) (2 * k - 2)
    have := (show 13 ≤ Nat.fib 7 by decide).trans (Nat.fib_mono (show 7 ≤ 2 * k - 1 by omega))
    nlinarith

end TechnicalBounds

end Papers.arxiv_2302_04640
