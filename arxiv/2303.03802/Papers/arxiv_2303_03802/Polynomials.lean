module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiha Saba, Ali Boussayoud, "Gaussian
   Mersenne Lucas numbers and polynomials", arXiv:2303.03802, https://arxiv.org/abs/2303.03802v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2303_03802.MersenneLucasPoly
public import Papers.arxiv_2303_03802.Numbers
public import Papers.arxiv_2303_03802.SymmetricFunctions

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gaussian Mersenne Lucas Polynomials and Symmetric-Function Identities

This module formalizes the Gaussian Mersenne Lucas polynomial theory and symmetric-function
identities of Section 3 of Saba and Boussayoud (*Gaussian Mersenne Lucas numbers and polynomials*),
building on the Mersenne Lucas polynomials `m_n(x)` formalized in
`Papers/arxiv_2303_03802/MersenneLucasPoly.lean`. It introduces the Gaussian Mersenne Lucas
polynomials `Gm_n(x)`, proves `Gm_n(x) = m_n(x) + i m_{n - 1}(x)`, tabulated values for
`0 ≤ n ≤ 5`, Binet formulas (both integer-exponent and natural-exponent forms), two-sided
`ℤ`-indexed extensions (recurrence, negative-index formula, and two-sided Binet formula),
rational generating functions, symmetric-function representations for both `m_n(x)` and `Gm_n(x)`
(with counterexamples and universally quantified refutations of the literal `S_n(λ₁ + [-λ₂])`
statements plus repaired formulations), explicit Girard--Waring and binomial formulas, and
specialization at `x = 1` back to `gaussianMersenneLucas`. All proofs use only standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPolyZ`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ`: Gaussian Mersenne Lucas polynomials
  `Gm_n(x)` on `ℕ` in `ℂ[X]`, their `ℤ`-indexed extension in `RatFunc ℂ`, and scalar evaluation
  `gaussianMersenneLucasEvalZ`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eq_add_I_mul`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_table_two`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_one`: relation
  `Gm_n(x) = m_n(x) + i m_{n - 1}(x)`, tabulated values for `0 ≤ n ≤ 5`, and specialization at
  `x = 1`.
* `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_binet_of_sq`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_binet_of_sq_of_pos`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_real_eval_binet`: Binet formulas for any
  root `w` of `w ^ 2 = 9 * x ^ 2 - 8` (including `9 * x ^ 2 = 8`) and real square-root form.
* `Papers.arxiv_2303_03802.gaussianMersenneLucasPolyZ_add_two`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPolyZ_neg`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ_add_two`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ_neg`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ_binet_of_sq`: two-sided recurrence,
  negative-index extensions, and two-sided Binet formula.
* `Papers.arxiv_2303_03802.denom_mul_mk_gaussianMersenneLucasPoly_eq`,
  `Papers.arxiv_2303_03802.mk_gaussianMersenneLucasPoly_eq`,
  `Papers.arxiv_2303_03802.mk_eval_gaussianMersenneLucasPoly_eq`: rational generating functions
  (with auxiliary unit `Papers.arxiv_2303_03802.twoUnitPoly`).
* `Papers.arxiv_2303_03802.not_thm10_literal_mersenneLucasPoly_at_one`,
  `Papers.arxiv_2303_03802.not_thm10_literal_gaussianMersenneLucasPoly_at_one`,
  `Papers.arxiv_2303_03802.not_thm10_literal_mersenneLucasPoly_real`,
  `Papers.arxiv_2303_03802.not_thm10_literal_gaussianMersenneLucasPoly_real`,
  `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_mersenne`,
  `Papers.arxiv_2303_03802.mersenneLucasPoly_eval_eq_symmSumTwo_neg`,
  `Papers.arxiv_2303_03802.mersenneLucasPoly_eval_eq_symmSumTwo`,
  `Papers.arxiv_2303_03802.mersenneLucasPoly_real_eval_eq_symmSumTwo`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_eq_symmSumTwo_neg`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_eq_symmSumTwo`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_real_eval_eq_symmSumTwo`:
  symmetric-function counterexamples, refutations, and repaired formulations.
* `Papers.arxiv_2303_03802.symmSumTwo_neg_mersenne_eq_sum_choose`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eq_sum_waringCoeff`,
  `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eq_sum_div`: explicit Girard--Waring and
  binomial expansions.

## Source correspondence

* `main.tex` (`arXiv:2303.03802v1`) (see also
  `Papers/arxiv_2303_03802/MersenneLucasPoly.lean` for `Definition 4`, `Equation 3.1`, and the
  `m_n(x)` halves of `Table 2` and `Theorems 7, 8, 9, 11`):
  * Section 3, `Definition 5` (`Equation 3.2`):
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly`.
  * `Equation 3.3`: `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eq_add_I_mul`.
  * `Table 2`: `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_table_two`.
  * `Theorem 7` (`Equation 3.5`):
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_binet_of_sq`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_binet_of_sq_of_pos`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_real_eval_binet`.
  * `Theorem 8` (`Equation 3.7`):
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPolyZ`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPolyZ_add_two`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPolyZ_neg`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ_add_two`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ_neg`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasEvalZ_binet_of_sq`.
  * `Theorem 9` (`Equation 3.9`):
    `Papers.arxiv_2303_03802.denom_mul_mk_gaussianMersenneLucasPoly_eq`,
    `Papers.arxiv_2303_03802.mk_gaussianMersenneLucasPoly_eq`,
    `Papers.arxiv_2303_03802.mk_eval_gaussianMersenneLucasPoly_eq`.
  * `Theorem 10` (`Equations 3.10--3.13`):
    `Papers.arxiv_2303_03802.not_thm10_literal_mersenneLucasPoly_at_one`,
    `Papers.arxiv_2303_03802.not_thm10_literal_gaussianMersenneLucasPoly_at_one`,
    `Papers.arxiv_2303_03802.not_thm10_literal_mersenneLucasPoly_real`,
    `Papers.arxiv_2303_03802.not_thm10_literal_gaussianMersenneLucasPoly_real`,
    `Papers.arxiv_2303_03802.mk_symmSumTwo_neg_mersenne`,
    `Papers.arxiv_2303_03802.mersenneLucasPoly_eval_eq_symmSumTwo_neg`,
    `Papers.arxiv_2303_03802.mersenneLucasPoly_eval_eq_symmSumTwo`,
    `Papers.arxiv_2303_03802.mersenneLucasPoly_real_eval_eq_symmSumTwo`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_eq_symmSumTwo_neg`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eval_eq_symmSumTwo`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_real_eval_eq_symmSumTwo`.
  * `Theorem 11` (`Equations 3.15, 3.19`):
    `Papers.arxiv_2303_03802.symmSumTwo_neg_mersenne_eq_sum_choose`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eq_sum_waringCoeff`,
    `Papers.arxiv_2303_03802.gaussianMersenneLucasPoly_eq_sum_div`.

## Formalization Notes

* `Theorem 10` (`Equations 3.10, 3.11`, `main.tex` lines 759–825) writes
  `S_n(λ₁ + [-λ₂])` and `S_{n - 1}(λ₁ + [-λ₂])` with `λ₁, λ₂ = (3x ± √(9x^2 - 8)) / 2`
  while the proof substitutes `λ₁ - λ₂ = 3x` and `λ₁ λ₂ = -2`. At `x = 1, n = 1` the literal
  right-hand sides evaluate to `-1 ≠ 3 = m_1(1)` and `-1 - i ≠ 3 + 2i = Gm_1(1)`
  (`not_thm10_literal_mersenneLucasPoly_at_one`,
  `not_thm10_literal_gaussianMersenneLucasPoly_at_one`,
  `not_thm10_literal_mersenneLucasPoly_real`,
  `not_thm10_literal_gaussianMersenneLucasPoly_real`); see `README.md#formalization-notes`
  and repaired formulations `mersenneLucasPoly_eval_eq_symmSumTwo_neg`,
  `mersenneLucasPoly_eval_eq_symmSumTwo`, `gaussianMersenneLucasPoly_eval_eq_symmSumTwo_neg`, and
  `gaussianMersenneLucasPoly_eval_eq_symmSumTwo`.
-/

public section

namespace Papers.arxiv_2303_03802

open Finset Polynomial

section GaussianMersenneLucasPolynomials

/-- The Gaussian Mersenne Lucas polynomials `{Gm_n(x)}_{n ≥ 0}` in `ℂ[X]`, defined by
`Gm_0(x) = 2 + (3i/2) x`, `Gm_1(x) = 3x + 2i`, and
`Gm_n(x) = 3x Gm_{n - 1}(x) - 2 Gm_{n - 2}(x)` for `n ≥ 2`. -/
noncomputable def gaussianMersenneLucasPoly : ℕ → ℂ[X]
  | 0 => 2 + Polynomial.C (3 * Complex.I / 2) * Polynomial.X
  | 1 => 3 * Polynomial.X + Polynomial.C (2 * Complex.I)
  | n + 2 =>
      3 * Polynomial.X * gaussianMersenneLucasPoly (n + 1) - 2 * gaussianMersenneLucasPoly n

/-- Recursive unfolding equation for `gaussianMersenneLucasPoly`. -/
theorem gaussianMersenneLucasPoly_def (n : ℕ) :
    gaussianMersenneLucasPoly n = match n with
      | 0 => 2 + Polynomial.C (3 * Complex.I / 2) * Polynomial.X
      | 1 => 3 * Polynomial.X + Polynomial.C (2 * Complex.I)
      | n + 2 =>
          3 * Polynomial.X * gaussianMersenneLucasPoly (n + 1) -
            2 * gaussianMersenneLucasPoly n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem gaussianMersenneLucasPoly_zero :
    gaussianMersenneLucasPoly 0 = 2 + Polynomial.C (3 * Complex.I / 2) * Polynomial.X := by
  rfl

@[simp, grind =]
theorem gaussianMersenneLucasPoly_one :
    gaussianMersenneLucasPoly 1 = 3 * Polynomial.X + Polynomial.C (2 * Complex.I) := by
  rfl

@[simp, grind =]
theorem gaussianMersenneLucasPoly_add_two (n : ℕ) :
    gaussianMersenneLucasPoly (n + 2) =
      3 * Polynomial.X * gaussianMersenneLucasPoly (n + 1) - 2 * gaussianMersenneLucasPoly n := by
  rfl

/-- `gaussianMersenneLucasPoly` solves `LinearRecurrence.orderTwo (3 * X) 2`. -/
theorem isSolution_orderTwo_gaussianMersenneLucasPoly :
    (LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2).IsSolution gaussianMersenneLucasPoly :=
  (LinearRecurrence.isSolution_orderTwo_iff (3 * Polynomial.X : ℂ[X]) 2).mpr
    gaussianMersenneLucasPoly_add_two

/-- Evaluating `gaussianMersenneLucasPoly` at `x = 1` recovers `gaussianMersenneLucas`. -/
@[simp]
theorem gaussianMersenneLucasPoly_eval_one (n : ℕ) :
    (gaussianMersenneLucasPoly n).eval 1 = gaussianMersenneLucas n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [gaussianMersenneLucasPoly_zero, eval_add, eval_ofNat, eval_mul, eval_C, eval_X,
      mul_one, gaussianMersenneLucas_zero]
  | one =>
    simp only [gaussianMersenneLucasPoly_one, eval_add, eval_mul, eval_ofNat, eval_X, eval_C,
      mul_one, gaussianMersenneLucas_one]
  | more k ih0 ih1 =>
    rw [gaussianMersenneLucasPoly_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
      eval_mul, eval_ofNat, ih0, ih1, gaussianMersenneLucas_add_two]
    ring

/-- Relation `Gm_n(x) = m_n(x) + i m_{n - 1}(x)` for all `n ≥ 1`. -/
theorem gaussianMersenneLucasPoly_eq_add_I_mul {n : ℕ} (hn : 1 ≤ n) :
    gaussianMersenneLucasPoly n =
      mersenneLucasPoly n + Polynomial.C Complex.I * mersenneLucasPoly (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  clear hn
  rw [Nat.add_sub_cancel]
  induction m using Nat.twoStepInduction with
  | zero =>
    simp only [zero_add, gaussianMersenneLucasPoly_one, mersenneLucasPoly_one,
      mersenneLucasPoly_zero]
    rw [← map_ofNat Polynomial.C 2, ← map_mul, mul_comm Complex.I 2]
  | one =>
    rw [show 1 + 1 = 2 by rfl, gaussianMersenneLucasPoly_add_two, gaussianMersenneLucasPoly_one,
      gaussianMersenneLucasPoly_zero, mersenneLucasPoly_add_two, mersenneLucasPoly_one,
      mersenneLucasPoly_zero]
    have hC3 : Polynomial.C Complex.I * 3 * Polynomial.X =
        2 * (Polynomial.C (3 * Complex.I / 2) * Polynomial.X) := by
      have h32 : Complex.I * 3 = 2 * (3 * Complex.I / 2) := by ring
      rw [← map_ofNat Polynomial.C 3, ← map_ofNat Polynomial.C 2, ← mul_assoc, ← map_mul, h32,
        map_mul, mul_assoc]
    have hC2 : 3 * Polynomial.X * Polynomial.C (2 * Complex.I) =
        Polynomial.C Complex.I * (3 * Polynomial.X) +
          Polynomial.C Complex.I * (3 * Polynomial.X) := by
      have h2i : (2 : ℂ) * Complex.I = Complex.I + Complex.I := by ring
      rw [h2i, map_add]
      ring
    calc
      3 * Polynomial.X * (3 * Polynomial.X + Polynomial.C (2 * Complex.I)) -
          2 * (2 + Polynomial.C (3 * Complex.I / 2) * Polynomial.X)
        = (3 * Polynomial.X * (3 * Polynomial.X) - 2 * 2) +
            (3 * Polynomial.X * Polynomial.C (2 * Complex.I) -
              2 * (Polynomial.C (3 * Complex.I / 2) * Polynomial.X)) := by ring
      _ = (3 * Polynomial.X * (3 * Polynomial.X) - 2 * 2) +
            (Polynomial.C Complex.I * (3 * Polynomial.X) +
              Polynomial.C Complex.I * (3 * Polynomial.X) -
              Polynomial.C Complex.I * 3 * Polynomial.X) := by rw [hC2, ← hC3]
      _ = 3 * Polynomial.X * (3 * Polynomial.X) - 2 * 2 +
            Polynomial.C Complex.I * (3 * Polynomial.X) := by
            rw [← map_ofNat Polynomial.C 3]
            ring
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, gaussianMersenneLucasPoly_add_two, ih1, ih0,
      mersenneLucasPoly_add_two (k + 1), mersenneLucasPoly_add_two k]
    ring

/-- Explicit tabulated values of `Gm_n(x)` for `0 ≤ n ≤ 5`. -/
theorem gaussianMersenneLucasPoly_table_two :
    gaussianMersenneLucasPoly 0 = 2 + Polynomial.C (3 * Complex.I / 2) * Polynomial.X ∧
      gaussianMersenneLucasPoly 1 = 3 * Polynomial.X + Polynomial.C (2 * Complex.I) ∧
      gaussianMersenneLucasPoly 2 =
        9 * Polynomial.X ^ 2 - 4 + Polynomial.C (3 * Complex.I) * Polynomial.X ∧
      gaussianMersenneLucasPoly 3 =
        27 * Polynomial.X ^ 3 - 18 * Polynomial.X +
          Polynomial.C Complex.I * (9 * Polynomial.X ^ 2 - 4) ∧
      gaussianMersenneLucasPoly 4 =
        81 * Polynomial.X ^ 4 - 72 * Polynomial.X ^ 2 + 8 +
          Polynomial.C Complex.I * (27 * Polynomial.X ^ 3 - 18 * Polynomial.X) ∧
      gaussianMersenneLucasPoly 5 =
        243 * Polynomial.X ^ 5 - 270 * Polynomial.X ^ 3 + 60 * Polynomial.X +
          Polynomial.C Complex.I * (81 * Polynomial.X ^ 4 - 72 * Polynomial.X ^ 2 + 8) := by
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩ := mersenneLucasPoly_table_two (R := ℂ)
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [gaussianMersenneLucasPoly_eq_add_I_mul (by decide), hm2, hm1, ← map_ofNat Polynomial.C 3,
      ← mul_assoc, ← map_mul, mul_comm Complex.I 3]
  · rw [gaussianMersenneLucasPoly_eq_add_I_mul (by decide), hm3, hm2]
  · rw [gaussianMersenneLucasPoly_eq_add_I_mul (by decide), hm4, hm3]
  · rw [gaussianMersenneLucasPoly_eq_add_I_mul (by decide), hm5, hm4]

/-- Algebraic Binet formula for Gaussian Mersenne Lucas polynomials: for any `x, w : ℂ` with
`w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3 * x + w) / 2` and `λ₂ = (3 * x - w) / 2`, we have
`Gm_n(x) = λ₁ ^ n + λ₂ ^ n + i (λ₁ ^ (n - 1) + λ₂ ^ (n - 1))` for all `n : ℕ` (with `ℤ`
exponent `(n : ℤ) - 1`, valid both for distinct roots and for repeated roots `9 * x ^ 2 = 8`). -/
theorem gaussianMersenneLucasPoly_eval_binet_of_sq {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8)
    (n : ℕ) :
    (gaussianMersenneLucasPoly n).eval x =
      ((3 * x + w) / 2) ^ n + ((3 * x - w) / 2) ^ n +
        Complex.I * (((3 * x + w) / 2) ^ ((n : ℤ) - 1) + ((3 * x - w) / 2) ^ ((n : ℤ) - 1)) := by
  have hlam1_ne : (3 * x + w) / 2 ≠ 0 := by
    intro h0
    have hadd : ((3 * x + w) / 2) * ((3 * x - w) / 2) = 2 := by
      calc
        ((3 * x + w) / 2) * ((3 * x - w) / 2) = (9 * x ^ 2 - w ^ 2) / 4 := by ring
        _ = (9 * x ^ 2 - (9 * x ^ 2 - 8)) / 4 := by rw [hw]
        _ = 2 := by ring
    rw [h0, zero_mul] at hadd
    norm_num at hadd
  have hlam2_ne : (3 * x - w) / 2 ≠ 0 := by
    intro h0
    have hadd : ((3 * x + w) / 2) * ((3 * x - w) / 2) = 2 := by
      calc
        ((3 * x + w) / 2) * ((3 * x - w) / 2) = (9 * x ^ 2 - w ^ 2) / 4 := by ring
        _ = (9 * x ^ 2 - (9 * x ^ 2 - 8)) / 4 := by rw [hw]
        _ = 2 := by ring
    rw [h0, mul_zero] at hadd
    norm_num at hadd
  have hprod : ((3 * x + w) / 2) * ((3 * x - w) / 2) = 2 := by
    calc
      ((3 * x + w) / 2) * ((3 * x - w) / 2) = (9 * x ^ 2 - w ^ 2) / 4 := by ring
      _ = (9 * x ^ 2 - (9 * x ^ 2 - 8)) / 4 := by rw [hw]
      _ = 2 := by ring
  cases n with
  | zero =>
    simp only [gaussianMersenneLucasPoly_zero, eval_add, eval_ofNat, eval_mul, eval_C, eval_X,
      pow_zero, Nat.cast_zero, zero_sub, zpow_neg, zpow_one]
    have hinv : ((3 * x + w) / 2)⁻¹ + ((3 * x - w) / 2)⁻¹ = 3 * x / 2 := by
      have hne1 : 3 * x + w ≠ 0 := fun h ↦ hlam1_ne (by rw [h]; ring)
      have hne2 : 3 * x - w ≠ 0 := fun h ↦ hlam2_ne (by rw [h]; ring)
      have hp : (3 * x + w) * (3 * x - w) = 8 := by
        linear_combination 4 * hprod
      have hl : ((3 * x + w) / 2)⁻¹ + ((3 * x - w) / 2)⁻¹ =
          (2 * (3 * x - w) + 2 * (3 * x + w)) / ((3 * x + w) * (3 * x - w)) := by
        field_simp [hne1, hne2]
      rw [hl, hp]
      ring
    rw [hinv]
    ring
  | succ m =>
    rw [gaussianMersenneLucasPoly_eq_add_I_mul (Nat.succ_pos m), Nat.succ_sub_one,
      eval_add, eval_mul, eval_C,
      mersenneLucasPoly_eval_binet_of_sq hw (m + 1),
      mersenneLucasPoly_eval_binet_of_sq hw m]
    simp only [Nat.cast_succ, add_sub_cancel_right, zpow_natCast]

/-- Natural-exponent algebraic Binet formula for Gaussian Mersenne Lucas polynomials (`1 ≤ n`):
for any `x, w : ℂ` with `w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3 * x + w) / 2` and
`λ₂ = (3 * x - w) / 2`, we have
`Gm_n(x) = λ₁ ^ n + λ₂ ^ n + i (λ₁ ^ (n - 1) + λ₂ ^ (n - 1))`. -/
theorem gaussianMersenneLucasPoly_eval_binet_of_sq_of_pos {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8)
    {n : ℕ} (hn : 1 ≤ n) :
    (gaussianMersenneLucasPoly n).eval x =
      ((3 * x + w) / 2) ^ n + ((3 * x - w) / 2) ^ n +
        Complex.I * (((3 * x + w) / 2) ^ (n - 1) + ((3 * x - w) / 2) ^ (n - 1)) := by
  rw [gaussianMersenneLucasPoly_eq_add_I_mul hn, eval_add, eval_mul, eval_C,
    mersenneLucasPoly_eval_binet_of_sq hw n, mersenneLucasPoly_eval_binet_of_sq hw (n - 1)]

/-- Real square-root Binet formula for Gaussian Mersenne Lucas polynomials when `8 ≤ 9 * x ^ 2`:
`Gm_n(x) = λ₁^n + λ₂^n + i (λ₁^{n - 1} + λ₂^{n - 1})` in `ℂ` for real `x` with `8 ≤ 9x^2`. -/
theorem gaussianMersenneLucasPoly_real_eval_binet {x : ℝ} (hx : 8 ≤ 9 * x ^ 2) (n : ℕ) :
    (gaussianMersenneLucasPoly n).eval (x : ℂ) =
      ((3 * (x : ℂ) + (Real.sqrt (9 * x ^ 2 - 8) : ℂ)) / 2) ^ n +
        ((3 * (x : ℂ) - (Real.sqrt (9 * x ^ 2 - 8) : ℂ)) / 2) ^ n +
        Complex.I *
          (((3 * (x : ℂ) + (Real.sqrt (9 * x ^ 2 - 8) : ℂ)) / 2) ^ ((n : ℤ) - 1) +
            ((3 * (x : ℂ) - (Real.sqrt (9 * x ^ 2 - 8) : ℂ)) / 2) ^ ((n : ℤ) - 1)) := by
  refine gaussianMersenneLucasPoly_eval_binet_of_sq ?_ n
  have hw : Real.sqrt (9 * x ^ 2 - 8) ^ 2 = 9 * x ^ 2 - 8 := Real.sq_sqrt (by linarith)
  exact_mod_cast hw

/-- Two-sided integer-indexed Gaussian Mersenne Lucas polynomials `{Gm_k(x)}_{k ∈ ℤ}` in
`RatFunc ℂ`, defined by `Gm_k(x) = m_k(x) + i m_{k - 1}(x)`. -/
noncomputable def gaussianMersenneLucasPolyZ (k : ℤ) : RatFunc ℂ :=
  mersenneLucasPolyZ k +
    algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C Complex.I) * mersenneLucasPolyZ (k - 1)

/-- Unfolding equation for `gaussianMersenneLucasPolyZ`. -/
theorem gaussianMersenneLucasPolyZ_def (k : ℤ) :
    gaussianMersenneLucasPolyZ k =
      mersenneLucasPolyZ k +
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C Complex.I) * mersenneLucasPolyZ (k - 1) := by
  rfl

/-- `gaussianMersenneLucasPolyZ` agrees with `gaussianMersenneLucasPoly` on all `n : ℕ`. -/
@[simp, grind =]
theorem gaussianMersenneLucasPolyZ_natCast (n : ℕ) :
    gaussianMersenneLucasPolyZ n =
      algebraMap ℂ[X] (RatFunc ℂ) (gaussianMersenneLucasPoly n) := by
  cases n with
  | zero =>
    rw [gaussianMersenneLucasPolyZ_def, Nat.cast_zero, zero_sub,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, mersenneLucasPolyZ_natCast, mersenneLucasPoly_zero,
      mersenneLucasPolyZ_neg_one, gaussianMersenneLucasPoly_zero, map_add, map_mul, map_ofNat]
    have h2 : (2 : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) 2 := by rw [map_ofNat]
    have hI : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C Complex.I) *
        (algebraMap ℂ[X] (RatFunc ℂ) (3 * Polynomial.X) / 2) =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (3 * Complex.I / 2)) *
          algebraMap ℂ[X] (RatFunc ℂ) Polynomial.X := by
      have hnum : (Polynomial.C Complex.I * (3 * Polynomial.X) : ℂ[X]) =
          2 * (Polynomial.C (3 * Complex.I / 2) * Polynomial.X) := by
        rw [← map_ofNat Polynomial.C 2, ← map_ofNat Polynomial.C 3, ← mul_assoc, ← map_mul,
          ← mul_assoc, ← map_mul]
        congr 2
        ring
      rw [mul_div_assoc', ← map_mul, hnum, map_mul, ← h2, mul_div_cancel_left₀ _ (by norm_num),
        map_mul]
    rw [← map_mul (algebraMap ℂ[X] (RatFunc ℂ)) 3 Polynomial.X, hI, map_mul]
  | succ m =>
    rw [gaussianMersenneLucasPolyZ_def, Nat.cast_succ, add_sub_cancel_right,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      mersenneLucasPolyZ_natCast, mersenneLucasPolyZ_natCast,
      gaussianMersenneLucasPoly_eq_add_I_mul (Nat.succ_pos m), Nat.succ_sub_one,
      map_add, map_mul]

/-- Two-sided recurrence `Gm_{k + 2}(x) = 3 x Gm_{k + 1}(x) - 2 Gm_k(x)` in `RatFunc ℂ` for all
`k : ℤ`. -/
theorem gaussianMersenneLucasPolyZ_add_two (k : ℤ) :
    gaussianMersenneLucasPolyZ (k + 2) =
      (3 * (Polynomial.X : ℂ[X]) : RatFunc ℂ) * gaussianMersenneLucasPolyZ (k + 1) -
        2 * gaussianMersenneLucasPolyZ k := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have h1 := mersenneLucasPolyZ_add_two (K := ℂ) h2 k
  have h0 := mersenneLucasPolyZ_add_two (K := ℂ) h2 (k - 1)
  have hk1 : k - 1 + 2 = k + 1 := by omega
  have hk0 : k - 1 + 1 = k := by omega
  have hk2 : k + 2 - 1 = k + 1 := by omega
  have hk3 : k + 1 - 1 = k := by omega
  rw [hk1, hk0] at h0
  rw [gaussianMersenneLucasPolyZ_def, gaussianMersenneLucasPolyZ_def,
    gaussianMersenneLucasPolyZ_def, hk2, hk3, h1, h0]
  ring

/-- Negative-index extension of Gaussian Mersenne Lucas polynomials in `RatFunc ℂ`:
`Gm_{-n}(x) = (1 / 2 ^ n) * (m_n(x) + (i / 2) * m_{n + 1}(x))` for all `n : ℕ`. -/
theorem gaussianMersenneLucasPolyZ_neg (n : ℕ) :
    gaussianMersenneLucasPolyZ (-(n : ℤ)) =
      (1 / (2 : RatFunc ℂ) ^ n) *
        (algebraMap ℂ[X] (RatFunc ℂ) (mersenneLucasPoly n) +
          (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (Complex.I / 2))) *
            algebraMap ℂ[X] (RatFunc ℂ) (mersenneLucasPoly (n + 1))) := by
  rw [gaussianMersenneLucasPolyZ_def, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
    mersenneLucasPolyZ_neg n, mersenneLucasPolyZ_neg (n + 1)]
  have hpow : (2 : RatFunc ℂ) ^ (n + 1) = (2 : RatFunc ℂ) ^ n * 2 := pow_succ (2 : RatFunc ℂ) n
  have h2ne : (2 : RatFunc ℂ) ≠ 0 := by norm_num
  have hIdiv : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C Complex.I) / 2 =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (Complex.I / 2)) := by
    have h2 : (2 : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (2 : ℂ)) := by
      rw [map_ofNat Polynomial.C 2, map_ofNat]
    have hCeq : (Polynomial.C Complex.I : ℂ[X]) =
        Polynomial.C (2 : ℂ) * Polynomial.C (Complex.I / 2) := by
      rw [← map_mul, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    rw [hCeq, map_mul, ← h2, mul_div_cancel_left₀ _ h2ne]
  rw [hpow, ← div_div, ← mul_div_assoc, ← hIdiv]
  field_simp [pow_ne_zero n h2ne, h2ne]

/-- Two-sided evaluated Gaussian Mersenne Lucas sequence `{Gm_k(x)}_{k ∈ ℤ}` at `x : ℂ`,
defined by `Gm_k(x) = m_k(x) + i m_{k - 1}(x)`. -/
noncomputable def gaussianMersenneLucasEvalZ (x : ℂ) (k : ℤ) : ℂ :=
  mersenneLucasEvalZ x k + Complex.I * mersenneLucasEvalZ x (k - 1)

/-- Unfolding equation for `gaussianMersenneLucasEvalZ`. -/
theorem gaussianMersenneLucasEvalZ_def (x : ℂ) (k : ℤ) :
    gaussianMersenneLucasEvalZ x k =
      mersenneLucasEvalZ x k + Complex.I * mersenneLucasEvalZ x (k - 1) := by
  rfl

@[simp, grind =]
theorem gaussianMersenneLucasEvalZ_natCast (x : ℂ) (n : ℕ) :
    gaussianMersenneLucasEvalZ x n = (gaussianMersenneLucasPoly n).eval x := by
  cases n with
  | zero =>
    rw [gaussianMersenneLucasEvalZ_def, mersenneLucasEvalZ_natCast, eval_mersenneLucasPoly_zero,
      Nat.cast_zero, zero_sub,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) by rfl, mersenneLucasEvalZ_neg, eval_mersenneLucasPoly_one,
      pow_one, gaussianMersenneLucasPoly_zero]
    simp
    ring
  | succ m =>
    rw [gaussianMersenneLucasEvalZ_def, Nat.cast_succ, add_sub_cancel_right,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      mersenneLucasEvalZ_natCast, mersenneLucasEvalZ_natCast,
      gaussianMersenneLucasPoly_eq_add_I_mul (Nat.succ_pos m), Nat.succ_sub_one,
      eval_add, eval_mul, eval_C]

/-- Two-sided recurrence `Gm_{k + 2}(x) = 3 x Gm_{k + 1}(x) - 2 Gm_k(x)` at `x : ℂ` for all
`k : ℤ`. -/
theorem gaussianMersenneLucasEvalZ_add_two (x : ℂ) (k : ℤ) :
    gaussianMersenneLucasEvalZ x (k + 2) =
      3 * x * gaussianMersenneLucasEvalZ x (k + 1) - 2 * gaussianMersenneLucasEvalZ x k := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have h1 := mersenneLucasEvalZ_add_two h2 x k
  have h0 := mersenneLucasEvalZ_add_two h2 x (k - 1)
  have hk1 : k - 1 + 2 = k + 1 := by omega
  have hk0 : k - 1 + 1 = k := by omega
  have hk2 : k + 2 - 1 = k + 1 := by omega
  have hk3 : k + 1 - 1 = k := by omega
  rw [hk1, hk0] at h0
  rw [gaussianMersenneLucasEvalZ_def, gaussianMersenneLucasEvalZ_def,
    gaussianMersenneLucasEvalZ_def, hk2, hk3, h1, h0]
  ring

/-- Negative-index formula for scalar-evaluated Gaussian Mersenne Lucas polynomials:
`Gm_{-n}(x) = (1 / 2^n) * (m_n(x) + (i / 2) * m_{n + 1}(x))` for `x : ℂ`. -/
theorem gaussianMersenneLucasEvalZ_neg (x : ℂ) (n : ℕ) :
    gaussianMersenneLucasEvalZ x (-(n : ℤ)) =
      (1 / (2 : ℂ) ^ n) *
        ((mersenneLucasPoly n : ℂ[X]).eval x +
          (Complex.I / 2) * (mersenneLucasPoly (n + 1) : ℂ[X]).eval x) := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  rw [gaussianMersenneLucasEvalZ_def, show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
    mersenneLucasEvalZ_neg x n, mersenneLucasEvalZ_neg x (n + 1)]
  have hpow : (2 : ℂ) ^ (n + 1) = (2 : ℂ) ^ n * 2 := pow_succ (2 : ℂ) n
  rw [hpow]
  field_simp [pow_ne_zero n h2, h2]

/-- Two-sided algebraic Binet formula for evaluated Gaussian Mersenne Lucas polynomials: for any
`x, w : ℂ` with `w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3 * x + w) / 2` and
`λ₂ = (3 * x - w) / 2`, we have
`Gm_k(x) = λ₁ ^ k + λ₂ ^ k + i (λ₁ ^ (k - 1) + λ₂ ^ (k - 1))` for all `k : ℤ`. -/
theorem gaussianMersenneLucasEvalZ_binet_of_sq {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8) (k : ℤ) :
    gaussianMersenneLucasEvalZ x k =
      ((3 * x + w) / 2) ^ k + ((3 * x - w) / 2) ^ k +
        Complex.I * (((3 * x + w) / 2) ^ (k - 1) + ((3 * x - w) / 2) ^ (k - 1)) := by
  rw [gaussianMersenneLucasEvalZ_def, mersenneLucasEvalZ_binet_of_sq hw k,
    mersenneLucasEvalZ_binet_of_sq hw (k - 1)]

/-- Denominator-cleared generating identity for Gaussian Mersenne Lucas polynomials in
`PowerSeries (ℂ[X])`:
`(2 - 6x z + 4 z^2) * ∑_{n ≥ 0} Gm_n(x) z^n = 4 + 3ix + (i(4 - 9x^2) - 6x) z`. -/
theorem denom_mul_mk_gaussianMersenneLucasPoly_eq :
    (2 - PowerSeries.C (6 * Polynomial.X : ℂ[X]) * PowerSeries.X + 4 * PowerSeries.X ^ 2) *
        PowerSeries.mk gaussianMersenneLucasPoly =
      PowerSeries.C (4 + Polynomial.C (3 * Complex.I) * Polynomial.X) +
        PowerSeries.C (Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) -
          6 * Polynomial.X) * PowerSeries.X := by
  have hsol := (LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2) gaussianMersenneLucasPoly).mp
    isSolution_orderTwo_gaussianMersenneLucasPoly
  have hdenom : ((LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2).denomPoly :
      PowerSeries (ℂ[X])) =
      1 - PowerSeries.C (3 * Polynomial.X : ℂ[X]) * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
    rw [denomPoly_orderTwo]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    rw [map_ofNat PowerSeries.C 2]
  set c0 : ℂ[X] := 2 + Polynomial.C (3 * Complex.I / 2) * Polynomial.X
  set c1 : ℂ[X] := Polynomial.C (2 * Complex.I) -
    3 * Polynomial.X - Polynomial.C (9 * Complex.I / 2) * Polynomial.X ^ 2
  have hnum : ((LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2).numeratorPoly
      gaussianMersenneLucasPoly : PowerSeries (ℂ[X])) =
      PowerSeries.C c0 + PowerSeries.C c1 * PowerSeries.X := by
    have hcoeff0 : ((LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2).numeratorPoly
        gaussianMersenneLucasPoly).coeff 0 = c0 := by
      rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), hdenom]
      simp [PowerSeries.coeff_zero_eq_constantCoeff, c0]
    have hcoeff1 : ((LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2).numeratorPoly
        gaussianMersenneLucasPoly).coeff 1 = c1 := by
      rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), hdenom]
      rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 0,
        PowerSeries.coeff_mk]
      have hX2' :
          PowerSeries.coeff 1
            (2 * PowerSeries.X ^ 2 * PowerSeries.mk gaussianMersenneLucasPoly) = 0 := by
        rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul']
        simp
      rw [hX2', add_zero, gaussianMersenneLucasPoly_one, gaussianMersenneLucasPoly_zero]
      have hcI : 3 * Polynomial.X * (Polynomial.C (3 * Complex.I / 2) * Polynomial.X) =
          Polynomial.C (9 * Complex.I / 2) * Polynomial.X ^ 2 := by
        rw [← map_ofNat Polynomial.C 3]
        have h92 : (3 : ℂ) * (3 * Complex.I / 2) = 9 * Complex.I / 2 := by ring
        calc
          Polynomial.C 3 * Polynomial.X * (Polynomial.C (3 * Complex.I / 2) * Polynomial.X)
            = (Polynomial.C 3 * Polynomial.C (3 * Complex.I / 2)) * Polynomial.X ^ 2 := by ring
          _ = Polynomial.C ((3 : ℂ) * (3 * Complex.I / 2)) * Polynomial.X ^ 2 := by rw [← map_mul]
          _ = Polynomial.C (9 * Complex.I / 2) * Polynomial.X ^ 2 := by rw [h92]
      dsimp only [c1]
      linear_combination -hcI
    ext m
    rcases m with _ | _ | m
    · have hlhs : PowerSeries.coeff 0 ((LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2
          ).numeratorPoly gaussianMersenneLucasPoly : PowerSeries (ℂ[X])) = c0 := by
        rw [Polynomial.coeff_coe, hcoeff0]
      have hrhs : PowerSeries.coeff 0
          (PowerSeries.C c0 + PowerSeries.C c1 * PowerSeries.X) = c0 := by
        rw [map_add, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
          map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero]
      rw [hlhs, hrhs]
    · have hlhs : PowerSeries.coeff 1 ((LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2
          ).numeratorPoly gaussianMersenneLucasPoly : PowerSeries (ℂ[X])) = c1 := by
        rw [Polynomial.coeff_coe, hcoeff1]
      have hrhs : PowerSeries.coeff 1
          (PowerSeries.C c0 + PowerSeries.C c1 * PowerSeries.X) = c1 := by
        rw [map_add, PowerSeries.coeff_C, ite_eq_right (by omega : 1 ≠ 0), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
      rw [hlhs, hrhs]
    · have hlhs : PowerSeries.coeff (m + 2) ((LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X])
          2).numeratorPoly gaussianMersenneLucasPoly : PowerSeries (ℂ[X])) = 0 := by
        rw [Polynomial.coeff_coe, LinearRecurrence.coeff_numeratorPoly_of_le _ _ (by simp)]
      have hrhs : PowerSeries.coeff (m + 2)
          (PowerSeries.C c0 + PowerSeries.C c1 * PowerSeries.X) = 0 := by
        rw [map_add, PowerSeries.coeff_C, ite_eq_right (by omega : m + 2 ≠ 0), zero_add,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right (by omega : m + 2 ≠ 1),
          mul_zero]
      rw [hlhs, hrhs]
  rw [hdenom, hnum] at hsol
  have hc0_mul : 2 * PowerSeries.C c0 =
      PowerSeries.C (4 + Polynomial.C (3 * Complex.I) * Polynomial.X) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    dsimp only [c0]
    have h3 : (2 : ℂ[X]) * Polynomial.C (3 * Complex.I / 2) = Polynomial.C (3 * Complex.I) := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]
      congr 1
      ring
    calc
      2 * (2 + Polynomial.C (3 * Complex.I / 2) * Polynomial.X)
        = 4 + (2 * Polynomial.C (3 * Complex.I / 2)) * Polynomial.X := by ring
      _ = 4 + Polynomial.C (3 * Complex.I) * Polynomial.X := by rw [h3]
  have hc1_mul : 2 * PowerSeries.C c1 =
      PowerSeries.C (Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) - 6 * Polynomial.X) := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul]
    congr 1
    dsimp only [c1]
    have h4i : (2 : ℂ[X]) * Polynomial.C (2 * Complex.I) = 4 * Polynomial.C Complex.I := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_ofNat Polynomial.C 4, ← map_mul]
      congr 1
      ring
    have h9i : (2 : ℂ[X]) * Polynomial.C (9 * Complex.I / 2) = 9 * Polynomial.C Complex.I := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_ofNat Polynomial.C 9, ← map_mul]
      congr 1
      ring
    calc
      2 * (Polynomial.C (2 * Complex.I) - 3 * Polynomial.X -
            Polynomial.C (9 * Complex.I / 2) * Polynomial.X ^ 2)
        = 2 * Polynomial.C (2 * Complex.I) - 6 * Polynomial.X -
            (2 * Polynomial.C (9 * Complex.I / 2)) * Polynomial.X ^ 2 := by ring
      _ = 4 * Polynomial.C Complex.I - 6 * Polynomial.X -
            9 * Polynomial.C Complex.I * Polynomial.X ^ 2 := by rw [h4i, h9i]
      _ = Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) - 6 * Polynomial.X := by ring
  have hden2 : (2 - PowerSeries.C (6 * Polynomial.X : ℂ[X]) * PowerSeries.X +
      4 * PowerSeries.X ^ 2 : PowerSeries (ℂ[X])) =
      2 * (1 - PowerSeries.C (3 * Polynomial.X : ℂ[X]) * PowerSeries.X +
        2 * PowerSeries.X ^ 2) := by
    have h6 : PowerSeries.C (6 * Polynomial.X : ℂ[X]) =
        2 * PowerSeries.C (3 * Polynomial.X : ℂ[X]) := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]
      congr 1
      ring
    rw [h6]
    ring
  calc
    (2 - PowerSeries.C (6 * Polynomial.X : ℂ[X]) * PowerSeries.X + 4 * PowerSeries.X ^ 2) *
        PowerSeries.mk gaussianMersenneLucasPoly
      = 2 * ((1 - PowerSeries.C (3 * Polynomial.X : ℂ[X]) * PowerSeries.X +
          2 * PowerSeries.X ^ 2) * PowerSeries.mk gaussianMersenneLucasPoly) := by
          rw [hden2, mul_assoc]
    _ = 2 * (PowerSeries.C c0 + PowerSeries.C c1 * PowerSeries.X) := by rw [hsol]
    _ = 2 * PowerSeries.C c0 + (2 * PowerSeries.C c1) * PowerSeries.X := by ring
    _ = PowerSeries.C (4 + Polynomial.C (3 * Complex.I) * Polynomial.X) +
          PowerSeries.C (Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) -
            6 * Polynomial.X) * PowerSeries.X := by rw [hc0_mul, hc1_mul]

/-- The element `2` as a unit in `ℂ[X]`. -/
noncomputable def twoUnitPoly : ℂ[X]ˣ :=
  ⟨2, Polynomial.C (1 / 2 : ℂ),
    by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]
      simp,
    by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]
      simp⟩

/-- Generating function of Gaussian Mersenne Lucas polynomials in `PowerSeries (ℂ[X])`:
`∑_{n ≥ 0} Gm_n(x) z^n =
  (4 + 3ix + (i(4 - 9x^2) - 6x) z) * invOfUnit (2 - 6x z + 4 z^2) twoUnitPoly`. -/
theorem mk_gaussianMersenneLucasPoly_eq :
    PowerSeries.mk gaussianMersenneLucasPoly =
      (PowerSeries.C (4 + Polynomial.C (3 * Complex.I) * Polynomial.X) +
          PowerSeries.C (Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) -
            6 * Polynomial.X) * PowerSeries.X) *
        PowerSeries.invOfUnit
          (2 - PowerSeries.C (6 * Polynomial.X : ℂ[X]) * PowerSeries.X +
            4 * PowerSeries.X ^ 2) twoUnitPoly := by
  set D : PowerSeries (ℂ[X]) :=
    2 - PowerSeries.C (6 * Polynomial.X : ℂ[X]) * PowerSeries.X + 4 * PowerSeries.X ^ 2
  have hD : PowerSeries.constantCoeff D = (twoUnitPoly : ℂ[X]) := by
    dsimp [D, twoUnitPoly]
    rw [map_add, map_sub, ← map_ofNat PowerSeries.C 2, PowerSeries.constantCoeff_C,
      map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero, ← map_ofNat PowerSeries.C 4,
      map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow two_ne_zero, mul_zero, add_zero]
  calc
    PowerSeries.mk gaussianMersenneLucasPoly
      = (PowerSeries.invOfUnit D twoUnitPoly * D) *
          PowerSeries.mk gaussianMersenneLucasPoly := by
          rw [PowerSeries.invOfUnit_mul D twoUnitPoly hD, one_mul]
    _ = (D * PowerSeries.mk gaussianMersenneLucasPoly) *
          PowerSeries.invOfUnit D twoUnitPoly := by ring
    _ = (PowerSeries.C (4 + Polynomial.C (3 * Complex.I) * Polynomial.X) +
          PowerSeries.C (Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) -
            6 * Polynomial.X) * PowerSeries.X) * PowerSeries.invOfUnit D twoUnitPoly := by
          rw [denom_mul_mk_gaussianMersenneLucasPoly_eq]

/-- Field-evaluated rational generating function of Gaussian Mersenne Lucas polynomials: for any
`x : ℂ`, `∑_{n ≥ 0} Gm_n(x) z^n = (4 + 3ix + (i(4 - 9x^2) - 6x) z) * (2 - 6x z + 4 z^2)⁻¹`. -/
theorem mk_eval_gaussianMersenneLucasPoly_eq (x : ℂ) :
    PowerSeries.mk (fun n : ℕ ↦ (gaussianMersenneLucasPoly n).eval x) =
      (PowerSeries.C (4 + 3 * Complex.I * x) +
          PowerSeries.C (Complex.I * (4 - 9 * x ^ 2) - 6 * x) * PowerSeries.X) *
        (2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠
      0 := by
    have hc : PowerSeries.constantCoeff
        (2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) =
        2 := by
      simp [map_ofNat]
    rw [hc]
    norm_num
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
    denom_mul_mk_gaussianMersenneLucasPoly_eq
  have hmap_simp :
      PowerSeries.map (Polynomial.evalRingHom x)
          ((2 - PowerSeries.C (6 * Polynomial.X : ℂ[X]) * PowerSeries.X +
              4 * PowerSeries.X ^ 2) * PowerSeries.mk gaussianMersenneLucasPoly) =
        PowerSeries.map (Polynomial.evalRingHom x)
          (PowerSeries.C (4 + Polynomial.C (3 * Complex.I) * Polynomial.X) +
            PowerSeries.C (Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) -
              6 * Polynomial.X) * PowerSeries.X) := hmap
  rw [map_mul] at hmap_simp
  have hm : (PowerSeries.map (Polynomial.evalRingHom x))
        (PowerSeries.mk gaussianMersenneLucasPoly) =
      PowerSeries.mk (fun n : ℕ ↦ (gaussianMersenneLucasPoly n).eval x) := by
    ext n
    simp
  have hden :
      PowerSeries.map (Polynomial.evalRingHom x)
          (2 - PowerSeries.C (6 * Polynomial.X : ℂ[X]) * PowerSeries.X +
            4 * PowerSeries.X ^ 2) =
        2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2 := by
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, PowerSeries.map_X,
      PowerSeries.map_C, coe_evalRingHom, eval_X]
  have hnum :
      PowerSeries.map (Polynomial.evalRingHom x)
          (PowerSeries.C (4 + Polynomial.C (3 * Complex.I) * Polynomial.X) +
            PowerSeries.C (Polynomial.C Complex.I * (4 - 9 * Polynomial.X ^ 2) -
              6 * Polynomial.X) * PowerSeries.X) =
        PowerSeries.C (4 + 3 * Complex.I * x) +
          PowerSeries.C (Complex.I * (4 - 9 * x ^ 2) - 6 * x) * PowerSeries.X := by
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, PowerSeries.map_X,
      PowerSeries.map_C, coe_evalRingHom, eval_C, eval_X, mul_assoc]
  rw [hm, hden, hnum] at hmap_simp
  exact hmap_simp

/-- Counterexample showing that at `x = 1` (`λ₁ = 2, λ₂ = 1`) and `n = 1`, the unadjusted
expression `2 S_1(λ₁ + [-λ₂]) - 3x S_0(λ₁ + [-λ₂])` evaluates to `-1 ≠ 3 = m_1(1)`
(see `README.md#formalization-notes` for `arXiv:2303.03802v1`). -/
theorem not_thm10_literal_mersenneLucasPoly_at_one :
    (mersenneLucasPoly 1 : ℂ[X]).eval (1 : ℂ) ≠
      2 * symmSumTwo (2 : ℂ) (-(1 : ℂ)) 1 -
        3 * (1 : ℂ) * symmSumTwo (2 : ℂ) (-(1 : ℂ)) ((1 : ℤ) - 1) := by
  have hs1 : symmSumTwo (2 : ℂ) (-(1 : ℂ)) 1 = 1 := by
    rw [symmSumTwo_one]
    norm_num
  have hs0 : symmSumTwo (2 : ℂ) (-(1 : ℂ)) ((1 : ℤ) - 1) = 1 := by
    rw [sub_self, symmSumTwo_zero]
  rw [mersenneLucasPoly_eval_one, mersenneLucas_one, hs1, hs0]
  norm_num

/-- Counterexample showing that at `x = 1` (`λ₁ = 2, λ₂ = 1`) and `n = 1`, the unadjusted
expression `(2 + 3ix/2) S_1(λ₁ + [-λ₂]) + (i(2 - 9 x^2 / 2) - 3x) S_0(λ₁ + [-λ₂])` evaluates
to `-1 - i ≠ 3 + 2i = Gm_1(1)` (see `README.md#formalization-notes` for `arXiv:2303.03802v1`).
-/
theorem not_thm10_literal_gaussianMersenneLucasPoly_at_one :
    (gaussianMersenneLucasPoly 1).eval (1 : ℂ) ≠
      (2 + 3 * Complex.I * (1 : ℂ) / 2) * symmSumTwo (2 : ℂ) (-(1 : ℂ)) 1 +
        (Complex.I * (2 - 9 / 2 * (1 : ℂ) ^ 2) - 3 * (1 : ℂ)) *
          symmSumTwo (2 : ℂ) (-(1 : ℂ)) ((1 : ℤ) - 1) := by
  have hs1 : symmSumTwo (2 : ℂ) (-(1 : ℂ)) 1 = 1 := by
    rw [symmSumTwo_one]
    norm_num
  have hs0 : symmSumTwo (2 : ℂ) (-(1 : ℂ)) ((1 : ℤ) - 1) = 1 := by
    rw [sub_self, symmSumTwo_zero]
  rw [gaussianMersenneLucasPoly_eval_one, gaussianMersenneLucas_one, hs1, hs0]
  intro heq
  have hre := congrArg Complex.re heq
  norm_num at hre

/-- Universally quantified refutation of the literal real symmetric-function identity for
`m_n(x)`: instantiating at `x = 1` (`8 ≤ 9 * 1^2`) and `n = 1` yields `3 = -1`
(see `README.md#formalization-notes` for `arXiv:2303.03802v1`). -/
theorem not_thm10_literal_mersenneLucasPoly_real :
    ¬ ∀ x : ℝ, 8 ≤ 9 * x ^ 2 → ∀ n : ℕ,
      (mersenneLucasPoly n : ℝ[X]).eval x =
        2 * symmSumTwo ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2)
            (-((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2)) n -
          3 * x * symmSumTwo ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2)
            (-((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2)) ((n : ℤ) - 1) := by
  intro h
  have h1 := h 1 (by norm_num) 1
  have hsqrt : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rw [hsqrt] at h1
  have hlam1 : (3 * (1 : ℝ) + 1) / 2 = 2 := by norm_num
  have hlam2 : (3 * (1 : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hlam1, hlam2, mersenneLucasPoly_eval_one, mersenneLucas_one, Nat.cast_one, symmSumTwo_one,
    sub_self, symmSumTwo_zero] at h1
  norm_num at h1

/-- Universally quantified refutation of the literal real symmetric-function identity for
`Gm_n(x)`: instantiating at `x = 1` (`8 ≤ 9 * 1^2`) and `n = 1` yields `3 + 2i = -1 - i`
(see `README.md#formalization-notes` for `arXiv:2303.03802v1`). -/
theorem not_thm10_literal_gaussianMersenneLucasPoly_real :
    ¬ ∀ x : ℝ, 8 ≤ 9 * x ^ 2 → ∀ n : ℕ,
      (gaussianMersenneLucasPoly n).eval (x : ℂ) =
        (2 + 3 * Complex.I * (x : ℂ) / 2) *
            symmSumTwo (((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ)
              (-(((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ)) n +
          (Complex.I * (2 - 9 / 2 * (x : ℂ) ^ 2) - 3 * (x : ℂ)) *
            symmSumTwo (((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ)
              (-(((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ)) ((n : ℤ) - 1) := by
  intro h
  have h1 := h 1 (by norm_num) 1
  have hsqrt : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rw [hsqrt] at h1
  have hlam1 : (((3 * (1 : ℝ) + 1) / 2 : ℝ) : ℂ) = 2 := by norm_num
  have hlam2 : (((3 * (1 : ℝ) - 1) / 2 : ℝ) : ℂ) = 1 := by norm_num
  rw [hlam1, hlam2, Complex.ofReal_one, Nat.cast_one] at h1
  exact not_thm10_literal_gaussianMersenneLucasPoly_at_one h1

/-- Generating functions of `S_n(a + [-b])` and `S_{n - 1}(a + [-b])` under `a - b = 3x` and
`a * b = -2`:
`∑_{n ≥ 0} S_n(a + [-b]) z^n = invOfUnit (1 - 3x z + 2 z^2) 1` and
`∑_{n ≥ 0} S_{n - 1}(a + [-b]) z^n = z * invOfUnit (1 - 3x z + 2 z^2) 1`. -/
theorem mk_symmSumTwo_neg_mersenne {R : Type*} [CommRing R] {a b x : R}
    (hdiff : a - b = 3 * x) (hprod : a * b = -2) :
    PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) n) =
        PowerSeries.invOfUnit (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2)
          1 ∧
      PowerSeries.mk (fun n : ℕ ↦ symmSumTwo a (-b) ((n : ℤ) - 1)) =
        PowerSeries.X *
          PowerSeries.invOfUnit
            (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2) 1 := by
  have hden :
      (1 - PowerSeries.C (a - b) * PowerSeries.X - PowerSeries.C (a * b) * PowerSeries.X ^ 2 :
          PowerSeries R) =
        1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
    rw [hdiff, hprod, map_neg, map_ofNat]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [hden] using mk_symmSumTwo_neg_eq_invOfUnit a b
  · simpa only [hden] using mk_symmSumTwo_neg_sub_one_eq_X_mul_invOfUnit a b

/-- Explicit binomial sums for `S_n(a + [-b])` and `S_{n - 1}(a + [-b])` under `a - b = 3x` and
`a * b = -2`:
`S_n(a + [-b]) = ∑_{j = 0}^{⌊n/2⌋} (-1)^j \binom{n - j}{j} (3x)^{n - 2j} 2^j` and, for `1 ≤ n`,
`S_{n - 1}(a + [-b]) = ∑_{j = 0}^{⌊(n-1)/2⌋} (-1)^j \binom{n - j - 1}{j} (3x)^{n - 2j - 1} 2^j`.
-/
theorem symmSumTwo_neg_mersenne_eq_sum_choose {R : Type*} [CommRing R] {a b x : R}
    (hdiff : a - b = 3 * x) (hprod : a * b = -2) (n : ℕ) :
    symmSumTwo a (-b) n =
        ∑ j ∈ Finset.range (n / 2 + 1),
          (-1 : R) ^ j * ((n - j).choose j : R) * (3 * x) ^ (n - 2 * j) * (2 : R) ^ j ∧
      (1 ≤ n →
        symmSumTwo a (-b) ((n : ℤ) - 1) =
          ∑ j ∈ Finset.range ((n - 1) / 2 + 1),
            (-1 : R) ^ j * ((n - j - 1).choose j : R) * (3 * x) ^ (n - 2 * j - 1) *
              (2 : R) ^ j) := by
  refine ⟨?_, fun hn ↦ ?_⟩
  · rw [symmSumTwo_neg_eq_sum_choose a b n, hdiff, hprod]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow (2 : R) j]
    ring
  · rw [symmSumTwo_neg_sub_one_eq_sum_choose a b hn, hdiff, hprod]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_pow (2 : R) j]
    ring

/-- Generating-function identity `m_n(x) = 2 S_n(a + [-b]) - 3x S_{n - 1}(a + [-b])` over a
field `K` given `a - b = 3x` and `a * b = -2`. -/
private theorem eval_mersenneLucasPoly_eq_symmSumTwo_neg_of_params {K : Type*} [Field K]
    {a b x : K} (hdiff : a - b = 3 * x) (hprod : a * b = -2) (n : ℕ) :
    (mersenneLucasPoly n : K[X]).eval x =
      2 * symmSumTwo a (-b) n - 3 * x * symmSumTwo a (-b) ((n : ℤ) - 1) := by
  obtain ⟨hs1, hs2⟩ := mk_symmSumTwo_neg_mersenne hdiff hprod
  have hinv_eq :
      PowerSeries.invOfUnit
          (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries K) 1 =
        (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹ :=
    PowerSeries.invOfUnit_eq' _ 1 (by simp)
  have hdecomp :
      PowerSeries.mk (fun k : ℕ ↦
          2 * symmSumTwo a (-b) k - 3 * x * symmSumTwo a (-b) ((k : ℤ) - 1)) =
        2 * PowerSeries.mk (fun k : ℕ ↦ symmSumTwo a (-b) k) -
          PowerSeries.C (3 * x) *
            PowerSeries.mk (fun k : ℕ ↦ symmSumTwo a (-b) ((k : ℤ) - 1)) := by
    ext k
    rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    change 2 * symmSumTwo a (-b) k - 3 * x * symmSumTwo a (-b) ((k : ℤ) - 1) =
      PowerSeries.coeff k ((2 : PowerSeries K) * PowerSeries.mk (fun k ↦ symmSumTwo a (-b) k)) -
        3 * x * symmSumTwo a (-b) ((k : ℤ) - 1)
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hps :
      PowerSeries.mk (fun k : ℕ ↦
          2 * symmSumTwo a (-b) k - 3 * x * symmSumTwo a (-b) ((k : ℤ) - 1)) =
        PowerSeries.mk (fun k : ℕ ↦ (mersenneLucasPoly k : K[X]).eval x) := by
    rw [hdecomp, hs1, hs2, hinv_eq, mk_eval_mersenneLucasPoly_eq x]
    ring
  simpa [PowerSeries.coeff_mk] using (congrArg (PowerSeries.coeff n) hps).symm

/-- Symmetric-function representation of `m_n(x)` using negated second root: for any `x, w : ℂ`
with `w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3x + w) / 2` and `λ₂ = -((3x - w) / 2)` so that
`λ₁ - λ₂ = 3x` and `λ₁ λ₂ = -2`, we have
`m_n(x) = 2 S_n(λ₁ + [-λ₂]) - 3x S_{n - 1}(λ₁ + [-λ₂])` for all `n : ℕ`. -/
theorem mersenneLucasPoly_eval_eq_symmSumTwo_neg {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8)
    (n : ℕ) :
    (mersenneLucasPoly n : ℂ[X]).eval x =
      2 * symmSumTwo ((3 * x + w) / 2) (-(-((3 * x - w) / 2))) n -
        3 * x * symmSumTwo ((3 * x + w) / 2) (-(-((3 * x - w) / 2))) ((n : ℤ) - 1) := by
  have hdiff : (3 * x + w) / 2 - (-((3 * x - w) / 2)) = 3 * x := by ring
  have hprod : ((3 * x + w) / 2) * (-((3 * x - w) / 2)) = -2 := by
    linear_combination hw / 4
  exact eval_mersenneLucasPoly_eq_symmSumTwo_neg_of_params hdiff hprod n

/-- Symmetric-function representation of `m_n(x)` via `S_n(λ₁ + λ₂)` with `λ₁ + λ₂ = 3x` and
`λ₁ λ₂ = 2`: for any `x, w : ℂ` with `w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3x + w) / 2` and
`λ₂ = (3x - w) / 2`, we have `m_n(x) = 2 S_n(λ₁ + λ₂) - 3x S_{n - 1}(λ₁ + λ₂)` for `n : ℕ`. -/
theorem mersenneLucasPoly_eval_eq_symmSumTwo {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8) (n : ℕ) :
    (mersenneLucasPoly n : ℂ[X]).eval x =
      2 * symmSumTwo ((3 * x + w) / 2) ((3 * x - w) / 2) n -
        3 * x * symmSumTwo ((3 * x + w) / 2) ((3 * x - w) / 2) ((n : ℤ) - 1) := by
  simpa only [neg_neg] using mersenneLucasPoly_eval_eq_symmSumTwo_neg hw n

/-- Real square-root symmetric-function representation of `m_n(x)` for `8 ≤ 9 * x ^ 2`:
`m_n(x) = 2 S_n(λ₁ + λ₂) - 3x S_{n - 1}(λ₁ + λ₂)` over `ℝ` with
`λ₁, λ₂ = (3x ± √(9x^2 - 8)) / 2`. -/
theorem mersenneLucasPoly_real_eval_eq_symmSumTwo {x : ℝ} (hx : 8 ≤ 9 * x ^ 2) (n : ℕ) :
    (mersenneLucasPoly n : ℝ[X]).eval x =
      2 * symmSumTwo ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2)
          ((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2) n -
        3 * x * symmSumTwo ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2)
          ((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2) ((n : ℤ) - 1) := by
  have hw : Real.sqrt (9 * x ^ 2 - 8) ^ 2 = 9 * x ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hdiff :
      (3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2 - (-((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2)) =
        3 * x := by ring
  have hprod :
      ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2) *
          (-((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2)) = -2 := by
    linear_combination hw / 4
  simpa only [neg_neg] using eval_mersenneLucasPoly_eq_symmSumTwo_neg_of_params hdiff hprod n

/-- Symmetric-function representation of `Gm_n(x)` using negated second root: for any `x, w : ℂ`
with `w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3x + w) / 2` and `λ₂ = -((3x - w) / 2)`, we have
`Gm_n(x) = (2 + 3ix / 2) S_n(λ₁ + [-λ₂]) + (i(2 - 9 x^2 / 2) - 3x) S_{n - 1}(λ₁ + [-λ₂])`. -/
theorem gaussianMersenneLucasPoly_eval_eq_symmSumTwo_neg {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8)
    (n : ℕ) :
    (gaussianMersenneLucasPoly n).eval x =
      (2 + 3 * Complex.I * x / 2) *
          symmSumTwo ((3 * x + w) / 2) (-(-((3 * x - w) / 2))) n +
        (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) *
          symmSumTwo ((3 * x + w) / 2) (-(-((3 * x - w) / 2))) ((n : ℤ) - 1) := by
  set a : ℂ := (3 * x + w) / 2
  set b : ℂ := -((3 * x - w) / 2)
  have hdiff : a - b = 3 * x := by dsimp [a, b]; ring
  have hprod : a * b = -2 := by
    dsimp [a, b]
    linear_combination hw / 4
  obtain ⟨hs1, hs2⟩ := mk_symmSumTwo_neg_mersenne hdiff hprod
  have hinv_eq :
      PowerSeries.invOfUnit
          (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℂ) 1 =
        (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹ := by
    refine PowerSeries.invOfUnit_eq' _ 1 ?_
    simp
  have hdecomp :
      PowerSeries.mk (fun k : ℕ ↦
          (2 + 3 * Complex.I * x / 2) * symmSumTwo a (-b) k +
            (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) * symmSumTwo a (-b) ((k : ℤ) - 1)) =
        PowerSeries.C (2 + 3 * Complex.I * x / 2) *
            PowerSeries.mk (fun k : ℕ ↦ symmSumTwo a (-b) k) +
          PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) *
            PowerSeries.mk (fun k : ℕ ↦ symmSumTwo a (-b) ((k : ℤ) - 1)) := by
    ext k
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hconst2 : PowerSeries.constantCoeff
      (2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠
      0 := by
    have hc : PowerSeries.constantCoeff
        (2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) =
        2 := by
      simp [map_ofNat]
    rw [hc]
    norm_num
  have hconst1 : PowerSeries.constantCoeff
      (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℂ) ≠
      0 := by
    simp
  have hden2 :
      (2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2 : PowerSeries ℂ) =
        2 * (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2) := by
    have h6 : PowerSeries.C (6 * x) = 2 * PowerSeries.C (3 * x) := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]
      congr 1
      ring
    rw [h6]
    ring
  have hnum2 :
      2 * (PowerSeries.C (2 + 3 * Complex.I * x / 2) +
          PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) * PowerSeries.X) =
        PowerSeries.C (4 + 3 * Complex.I * x) +
          PowerSeries.C (Complex.I * (4 - 9 * x ^ 2) - 6 * x) * PowerSeries.X := by
    have hc0 : (2 : PowerSeries ℂ) * PowerSeries.C (2 + 3 * Complex.I * x / 2) =
        PowerSeries.C (4 + 3 * Complex.I * x) := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]
      congr 1
      ring
    have hc1 : (2 : PowerSeries ℂ) * PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) =
        PowerSeries.C (Complex.I * (4 - 9 * x ^ 2) - 6 * x) := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]
      congr 1
      ring
    calc
      2 * (PowerSeries.C (2 + 3 * Complex.I * x / 2) +
          PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) * PowerSeries.X)
        = 2 * PowerSeries.C (2 + 3 * Complex.I * x / 2) +
            (2 * PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x)) * PowerSeries.X := by
            ring
      _ = PowerSeries.C (4 + 3 * Complex.I * x) +
            PowerSeries.C (Complex.I * (4 - 9 * x ^ 2) - 6 * x) * PowerSeries.X := by
            rw [hc0, hc1]
  have hps :
      PowerSeries.mk (fun k : ℕ ↦
          (2 + 3 * Complex.I * x / 2) * symmSumTwo a (-b) k +
            (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) * symmSumTwo a (-b) ((k : ℤ) - 1)) =
        PowerSeries.mk (fun k : ℕ ↦ (gaussianMersenneLucasPoly k).eval x) := by
    rw [hdecomp, hs1, hs2, hinv_eq, mk_eval_gaussianMersenneLucasPoly_eq x]
    rw [← mul_assoc (PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x)) PowerSeries.X,
      ← add_mul]
    symm
    rw [eq_comm]
    refine (PowerSeries.eq_mul_inv_iff_mul_eq hconst2).mpr ?_
    set D₁ : PowerSeries ℂ := 1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2
    calc
      ((PowerSeries.C (2 + 3 * Complex.I * x / 2) +
          PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) * PowerSeries.X) * D₁⁻¹) *
            (2 - PowerSeries.C (6 * x) * PowerSeries.X + 4 * PowerSeries.X ^ 2)
        = (2 * (PowerSeries.C (2 + 3 * Complex.I * x / 2) +
            PowerSeries.C (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) * PowerSeries.X)) *
              (D₁⁻¹ * D₁) := by
            rw [hden2]; ring
      _ = PowerSeries.C (4 + 3 * Complex.I * x) +
            PowerSeries.C (Complex.I * (4 - 9 * x ^ 2) - 6 * x) * PowerSeries.X := by
            rw [PowerSeries.inv_mul_cancel D₁ hconst1, mul_one, hnum2]
  simpa [PowerSeries.coeff_mk] using (congrArg (PowerSeries.coeff n) hps).symm

/-- Symmetric-function representation of `Gm_n(x)` via `S_n(λ₁ + λ₂)` with `λ₁ + λ₂ = 3x` and
`λ₁ λ₂ = 2`: for any `x, w : ℂ` with `w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3x + w) / 2` and
`λ₂ = (3x - w) / 2`, we have
`Gm_n(x) = (2 + 3ix / 2) S_n(λ₁ + λ₂) + (i(2 - 9 x^2 / 2) - 3x) S_{n - 1}(λ₁ + λ₂)`. -/
theorem gaussianMersenneLucasPoly_eval_eq_symmSumTwo {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8)
    (n : ℕ) :
    (gaussianMersenneLucasPoly n).eval x =
      (2 + 3 * Complex.I * x / 2) * symmSumTwo ((3 * x + w) / 2) ((3 * x - w) / 2) n +
        (Complex.I * (2 - 9 / 2 * x ^ 2) - 3 * x) *
          symmSumTwo ((3 * x + w) / 2) ((3 * x - w) / 2) ((n : ℤ) - 1) := by
  simpa only [neg_neg] using gaussianMersenneLucasPoly_eval_eq_symmSumTwo_neg hw n

/-- Real square-root specialization of the symmetric-function formula for `Gm_n(x)` when
`8 ≤ 9 * x ^ 2`. -/
theorem gaussianMersenneLucasPoly_real_eval_eq_symmSumTwo {x : ℝ} (hx : 8 ≤ 9 * x ^ 2) (n : ℕ) :
    (gaussianMersenneLucasPoly n).eval (x : ℂ) =
      (2 + 3 * Complex.I * (x : ℂ) / 2) *
          symmSumTwo (((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ)
            (((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ) n +
        (Complex.I * (2 - 9 / 2 * (x : ℂ) ^ 2) - 3 * (x : ℂ)) *
          symmSumTwo (((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ)
            (((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2 : ℝ) : ℂ) ((n : ℤ) - 1) := by
  have hw : ((Real.sqrt (9 * x ^ 2 - 8) : ℝ) : ℂ) ^ 2 = 9 * (x : ℂ) ^ 2 - 8 := by
    have hr : Real.sqrt (9 * x ^ 2 - 8) ^ 2 = 9 * x ^ 2 - 8 := Real.sq_sqrt (by linarith)
    exact_mod_cast hr
  simpa only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using
    gaussianMersenneLucasPoly_eval_eq_symmSumTwo (x := (x : ℂ)) hw n

/-- Division-free Girard--Waring formula for `gaussianMersenneLucasPoly n` (`2 ≤ n`) in `ℂ[X]`. -/
theorem gaussianMersenneLucasPoly_eq_sum_waringCoeff {n : ℕ} (hn : 2 ≤ n) :
    gaussianMersenneLucasPoly n =
      (∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℂ[X]) ^ j * (Nat.waringCoeff n j : ℂ[X]) *
          (3 * Polynomial.X) ^ (n - 2 * j) * (2 : ℂ[X]) ^ j) +
      Polynomial.C Complex.I *
        (∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          (-1 : ℂ[X]) ^ j * (Nat.waringCoeff (n - 1) j : ℂ[X]) *
            (3 * Polynomial.X) ^ (n - 1 - 2 * j) * (2 : ℂ[X]) ^ j) := by
  rw [gaussianMersenneLucasPoly_eq_add_I_mul (by omega),
    mersenneLucasPoly_eq_sum_waringCoeff (by omega : 1 ≤ n),
    mersenneLucasPoly_eq_sum_waringCoeff (by omega : 1 ≤ n - 1)]

/-- Explicit Girard--Waring formula for Gaussian Mersenne Lucas polynomials (`2 ≤ n`) in `ℂ[X]`. -/
theorem gaussianMersenneLucasPoly_eq_sum_div {n : ℕ} (hn : 2 ≤ n) :
    gaussianMersenneLucasPoly n =
      (∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℂ[X]) ^ j *
          Polynomial.C ((n : ℂ) / ((n : ℂ) - j) * ((n - j).choose j : ℂ)) *
          (3 * Polynomial.X) ^ (n - 2 * j) * (2 : ℂ[X]) ^ j) +
      Polynomial.C Complex.I *
        (∑ j ∈ Finset.range ((n - 1) / 2 + 1),
          (-1 : ℂ[X]) ^ j *
            Polynomial.C ((((n - 1 : ℕ) : ℂ) / (((n - 1 : ℕ) : ℂ) - j)) *
              ((n - 1 - j).choose j : ℂ)) *
            (3 * Polynomial.X) ^ (n - 1 - 2 * j) * (2 : ℂ[X]) ^ j) := by
  rw [gaussianMersenneLucasPoly_eq_add_I_mul (by omega),
    mersenneLucasPoly_eq_sum_div (by omega : 1 ≤ n),
    mersenneLucasPoly_eq_sum_div (by omega : 1 ≤ n - 1)]

end GaussianMersenneLucasPolynomials

end Papers.arxiv_2303_03802
