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
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_2303_03802.Numbers

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mersenne Lucas Polynomials

This module formalizes the Mersenne Lucas polynomial portion of Section 3 of Saba and Boussayoud
(*Gaussian Mersenne Lucas numbers and polynomials*), introducing the Mersenne Lucas polynomials
`m_n(x)` over any commutative ring `R`, establishing their recurrence relation, specialization at
`x = 1` back to `mersenneLucas`, tabulated values for `0 ≤ n ≤ 5`, Binet formulas, two-sided
`ℤ`-indexed extensions (recurrence, negative-index identity, and two-sided Binet formula),
rational generating functions, and explicit Girard--Waring formulas. All proofs use only standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_03802.mersenneLucasPoly`: Mersenne Lucas polynomials `m_n(x)` on `ℕ` over
  any commutative ring `R`.
* `Papers.arxiv_2303_03802.mersenneLucasPoly_eq_lucasV`,
  `Papers.arxiv_2303_03802.isSolution_orderTwo_mersenneLucasPoly`,
  `Papers.arxiv_2303_03802.eval_mersenneLucasPoly_eq_lucasV`,
  `Papers.arxiv_2303_03802.mersenneLucasPoly_eval_one`,
  `Papers.arxiv_2303_03802.map_mersenneLucasPoly`: structural properties, evaluation at `x = 1`,
  and ring-homomorphism functoriality.
* `Papers.arxiv_2303_03802.mersenneLucasPoly_table_two`: tabulated values for `0 ≤ n ≤ 5`.
* `Papers.arxiv_2303_03802.mersenneLucasPoly_eval_binet_of_sq`,
  `Papers.arxiv_2303_03802.mersenneLucasPoly_real_eval_binet`: Binet formulas for any root `w`
  of `w ^ 2 = 9 * x ^ 2 - 8` (including `9 * x ^ 2 = 8`) and real square-root form.
* `Papers.arxiv_2303_03802.mersenneLucasPolyZ`,
  `Papers.arxiv_2303_03802.mersenneLucasPolyZ_add_two`,
  `Papers.arxiv_2303_03802.mersenneLucasPolyZ_neg`,
  `Papers.arxiv_2303_03802.mersenneLucasEvalZ`,
  `Papers.arxiv_2303_03802.mersenneLucasEvalZ_add_two`,
  `Papers.arxiv_2303_03802.mersenneLucasEvalZ_neg`,
  `Papers.arxiv_2303_03802.mersenneLucasEvalZ_binet_of_sq`: two-sided `ℤ`-indexed Mersenne
  Lucas polynomials in `RatFunc K` and scalar evaluations, their two-sided recurrence,
  negative-index formulas, and two-sided Binet formula.
* `Papers.arxiv_2303_03802.denom_mul_mk_mersenneLucasPoly_eq`,
  `Papers.arxiv_2303_03802.mk_mersenneLucasPoly_eq`,
  `Papers.arxiv_2303_03802.mk_eval_mersenneLucasPoly_eq`: rational generating functions.
* `Papers.arxiv_2303_03802.mersenneLucasPoly_eq_sum_waringCoeff`,
  `Papers.arxiv_2303_03802.mersenneLucasPoly_eq_sum_div`: explicit Girard--Waring expansions.

## Source correspondence

* `main.tex` (`arXiv:2303.03802v1`):
  * Section 3, `Definition 4` (`Equation 3.1`): `Papers.arxiv_2303_03802.mersenneLucasPoly`.
  * `Table 2`: `Papers.arxiv_2303_03802.mersenneLucasPoly_table_two`.
  * `Theorem 7` (`Equation 3.4`):
    `Papers.arxiv_2303_03802.mersenneLucasPoly_eval_binet_of_sq`,
    `Papers.arxiv_2303_03802.mersenneLucasPoly_real_eval_binet`.
  * `Theorem 8` (`Equation 3.6`):
    `Papers.arxiv_2303_03802.mersenneLucasPolyZ`,
    `Papers.arxiv_2303_03802.mersenneLucasPolyZ_add_two`,
    `Papers.arxiv_2303_03802.mersenneLucasPolyZ_neg`,
    `Papers.arxiv_2303_03802.mersenneLucasEvalZ`,
    `Papers.arxiv_2303_03802.mersenneLucasEvalZ_add_two`,
    `Papers.arxiv_2303_03802.mersenneLucasEvalZ_neg`,
    `Papers.arxiv_2303_03802.mersenneLucasEvalZ_binet_of_sq`.
  * `Theorem 9` (`Equation 3.8`):
    `Papers.arxiv_2303_03802.denom_mul_mk_mersenneLucasPoly_eq`,
    `Papers.arxiv_2303_03802.mk_mersenneLucasPoly_eq`,
    `Papers.arxiv_2303_03802.mk_eval_mersenneLucasPoly_eq`.
  * `Theorem 11` (`Equations 3.14, 3.18`):
    `Papers.arxiv_2303_03802.mersenneLucasPoly_eq_sum_waringCoeff`,
    `Papers.arxiv_2303_03802.mersenneLucasPoly_eq_sum_div`.
-/

public section

namespace Papers.arxiv_2303_03802

open Finset Polynomial

section MersenneLucasPolynomials

variable {R : Type*} [CommRing R]

/-- The Mersenne Lucas polynomials `{m_n(x)}_{n ≥ 0}` in `R[X]`, defined by `m_0(x) = 2`,
`m_1(x) = 3x`, and `m_n(x) = 3x m_{n - 1}(x) - 2 m_{n - 2}(x)` for `n ≥ 2`. -/
noncomputable def mersenneLucasPoly : ℕ → R[X]
  | 0 => 2
  | 1 => 3 * Polynomial.X
  | n + 2 => 3 * Polynomial.X * mersenneLucasPoly (n + 1) - 2 * mersenneLucasPoly n

/-- Recursive unfolding equation for `mersenneLucasPoly`. -/
theorem mersenneLucasPoly_def (n : ℕ) :
    (mersenneLucasPoly n : R[X]) = match n with
      | 0 => 2
      | 1 => 3 * Polynomial.X
      | n + 2 => 3 * Polynomial.X * mersenneLucasPoly (n + 1) - 2 * mersenneLucasPoly n := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

@[simp, grind =]
theorem mersenneLucasPoly_zero : (mersenneLucasPoly 0 : R[X]) = 2 := by
  rfl

@[simp, grind =]
theorem mersenneLucasPoly_one : (mersenneLucasPoly 1 : R[X]) = 3 * Polynomial.X := by
  rfl

@[simp, grind =]
theorem mersenneLucasPoly_add_two (n : ℕ) :
    (mersenneLucasPoly (n + 2) : R[X]) =
      3 * Polynomial.X * mersenneLucasPoly (n + 1) - 2 * mersenneLucasPoly n := by
  rfl

/-- `mersenneLucasPoly` coincides with `LinearRecurrence.lucasV (3 * X) 2`. -/
theorem mersenneLucasPoly_eq_lucasV (n : ℕ) :
    (mersenneLucasPoly n : R[X]) = LinearRecurrence.lucasV (3 * Polynomial.X) 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [mersenneLucasPoly_add_two, LinearRecurrence.lucasV_add_two, ih0, ih1]

/-- `mersenneLucasPoly` solves `LinearRecurrence.orderTwo (3 * X) 2`. -/
theorem isSolution_orderTwo_mersenneLucasPoly :
    (LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2).IsSolution mersenneLucasPoly :=
  (LinearRecurrence.isSolution_orderTwo_iff (3 * Polynomial.X : R[X]) 2).mpr
    mersenneLucasPoly_add_two

/-- Evaluating `mersenneLucasPoly n` at `x : R` satisfies the scalar recurrence
`u (n + 2) = 3 * x * u (n + 1) - 2 * u n`. -/
theorem eval_mersenneLucasPoly_add_two (x : R) (n : ℕ) :
    (mersenneLucasPoly (n + 2) : R[X]).eval x =
      3 * x * (mersenneLucasPoly (n + 1) : R[X]).eval x -
        2 * (mersenneLucasPoly n : R[X]).eval x := by
  rw [mersenneLucasPoly_add_two]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X]

/-- Evaluating `mersenneLucasPoly 0` at `x : R` gives `2`. -/
@[grind =]
theorem eval_mersenneLucasPoly_zero (x : R) :
    (mersenneLucasPoly 0 : R[X]).eval x = 2 := by
  simp

/-- Evaluating `mersenneLucasPoly 1` at `x : R` gives `3 * x`. -/
@[grind =]
theorem eval_mersenneLucasPoly_one (x : R) :
    (mersenneLucasPoly 1 : R[X]).eval x = 3 * x := by
  simp

/-- Evaluated `mersenneLucasPoly` at `x : R` coincides with `LinearRecurrence.lucasV (3 * x) 2`. -/
theorem eval_mersenneLucasPoly_eq_lucasV (x : R) (n : ℕ) :
    (mersenneLucasPoly n : R[X]).eval x = LinearRecurrence.lucasV (3 * x) 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [eval_mersenneLucasPoly_add_two, LinearRecurrence.lucasV_add_two, ih0, ih1]

/-- Evaluating `mersenneLucasPoly n` at `x = 1` recovers `mersenneLucas n`. -/
@[simp]
theorem mersenneLucasPoly_eval_one (n : ℕ) :
    (mersenneLucasPoly n : R[X]).eval 1 = mersenneLucas n := by
  rw [eval_mersenneLucasPoly_eq_lucasV, mul_one, mersenneLucas_eq_lucasV]

/-- `Polynomial.map` along a ring homomorphism `f : R →+* S` preserves `mersenneLucasPoly`. -/
@[simp]
theorem map_mersenneLucasPoly {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (mersenneLucasPoly n : R[X]).map f = (mersenneLucasPoly n : S[X]) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [mersenneLucasPoly_zero, mersenneLucasPoly_zero, Polynomial.map_ofNat]
  | one => rw [mersenneLucasPoly_one, mersenneLucasPoly_one, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_X]
  | more k ih0 ih1 =>
    rw [mersenneLucasPoly_add_two, mersenneLucasPoly_add_two, Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_ofNat, Polynomial.map_X, ih0, ih1]

/-- Explicit tabulated values of `m_n(x)` for `0 ≤ n ≤ 5`. -/
theorem mersenneLucasPoly_table_two :
    (mersenneLucasPoly 0 : R[X]) = 2 ∧
      (mersenneLucasPoly 1 : R[X]) = 3 * Polynomial.X ∧
      (mersenneLucasPoly 2 : R[X]) = 9 * Polynomial.X ^ 2 - 4 ∧
      (mersenneLucasPoly 3 : R[X]) = 27 * Polynomial.X ^ 3 - 18 * Polynomial.X ∧
      (mersenneLucasPoly 4 : R[X]) = 81 * Polynomial.X ^ 4 - 72 * Polynomial.X ^ 2 + 8 ∧
      (mersenneLucasPoly 5 : R[X]) =
        243 * Polynomial.X ^ 5 - 270 * Polynomial.X ^ 3 + 60 * Polynomial.X := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [mersenneLucasPoly_add_two, mersenneLucasPoly_one, mersenneLucasPoly_zero]
    ring
  · rw [mersenneLucasPoly_add_two, mersenneLucasPoly_add_two, mersenneLucasPoly_one,
      mersenneLucasPoly_zero]
    ring
  · rw [mersenneLucasPoly_add_two, mersenneLucasPoly_add_two, mersenneLucasPoly_add_two,
      mersenneLucasPoly_one, mersenneLucasPoly_zero]
    ring
  · rw [mersenneLucasPoly_add_two, mersenneLucasPoly_add_two, mersenneLucasPoly_add_two,
      mersenneLucasPoly_add_two, mersenneLucasPoly_one, mersenneLucasPoly_zero]
    ring

/-- Algebraic Binet formula for Mersenne Lucas polynomials: for any `x, w : ℂ` with
`w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3 * x + w) / 2` and `λ₂ = (3 * x - w) / 2`, we have
`m_n(x) = λ₁ ^ n + λ₂ ^ n` for all `n : ℕ` (including the repeated-root case `9 * x ^ 2 = 8`). -/
theorem mersenneLucasPoly_eval_binet_of_sq {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8) (n : ℕ) :
    (mersenneLucasPoly n : ℂ[X]).eval x =
      ((3 * x + w) / 2) ^ n + ((3 * x - w) / 2) ^ n := by
  have hsum : (3 * x + w) / 2 + (3 * x - w) / 2 = 3 * x := by ring
  have hprod : ((3 * x + w) / 2) * ((3 * x - w) / 2) = 2 := by
    calc
      ((3 * x + w) / 2) * ((3 * x - w) / 2) = (9 * x ^ 2 - w ^ 2) / 4 := by ring
      _ = (9 * x ^ 2 - (9 * x ^ 2 - 8)) / 4 := by rw [hw]
      _ = 2 := by ring
  have hb := LinearRecurrence.lucasV_eq_add_pow ((3 * x + w) / 2) ((3 * x - w) / 2) n
  rw [hsum, hprod] at hb
  rw [eval_mersenneLucasPoly_eq_lucasV, hb]

/-- Real square-root Binet formula for Mersenne Lucas polynomials when `8 ≤ 9 * x ^ 2`:
`m_n(x) = ((3x + √(9x^2 - 8))/2)^n + ((3x - √(9x^2 - 8))/2)^n` in `ℝ`. -/
theorem mersenneLucasPoly_real_eval_binet {x : ℝ} (hx : 8 ≤ 9 * x ^ 2) (n : ℕ) :
    (mersenneLucasPoly n : ℝ[X]).eval x =
      ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2) ^ n +
        ((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2) ^ n := by
  have hw : Real.sqrt (9 * x ^ 2 - 8) ^ 2 = 9 * x ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hsum :
      (3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2 + (3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2 =
        3 * x := by ring
  have hprod :
      ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2) *
          ((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2) = 2 := by
    calc
      ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2) *
          ((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2)
        = (9 * x ^ 2 - Real.sqrt (9 * x ^ 2 - 8) ^ 2) / 4 := by ring
      _ = (9 * x ^ 2 - (9 * x ^ 2 - 8)) / 4 := by rw [hw]
      _ = 2 := by ring
  have hb := LinearRecurrence.lucasV_eq_add_pow
    ((3 * x + Real.sqrt (9 * x ^ 2 - 8)) / 2) ((3 * x - Real.sqrt (9 * x ^ 2 - 8)) / 2) n
  rw [hsum, hprod] at hb
  rw [eval_mersenneLucasPoly_eq_lucasV, hb]

/-- Two-sided Mersenne Lucas polynomials `{m_k(x)}_{k ∈ ℤ}` in `RatFunc K` for a field `K`. -/
noncomputable def mersenneLucasPolyZ {K : Type*} [Field K] (k : ℤ) : RatFunc K :=
  LinearRecurrence.lucasVZ (3 * (Polynomial.X : K[X]) : RatFunc K) 2 k

/-- Unfolding equation for `mersenneLucasPolyZ`. -/
theorem mersenneLucasPolyZ_def {K : Type*} [Field K] (k : ℤ) :
    (mersenneLucasPolyZ k : RatFunc K) =
      LinearRecurrence.lucasVZ (3 * (Polynomial.X : K[X]) : RatFunc K) 2 k := by
  rfl

/-- On natural indices `n : ℕ`, `mersenneLucasPolyZ n` coincides with the rational-function
embedding `algebraMap K[X] (RatFunc K) (mersenneLucasPoly n)`. -/
@[simp, grind =]
theorem mersenneLucasPolyZ_natCast {K : Type*} [Field K] (n : ℕ) :
    (mersenneLucasPolyZ (n : ℤ) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (mersenneLucasPoly n) := by
  rw [mersenneLucasPolyZ_def, LinearRecurrence.lucasVZ_natCast, mersenneLucasPoly_eq_lucasV]
  induction n using Nat.twoStepInduction with
  | zero => rw [LinearRecurrence.lucasV_zero, LinearRecurrence.lucasV_zero, map_ofNat]
  | one =>
    rw [LinearRecurrence.lucasV_one, LinearRecurrence.lucasV_one, map_mul, map_ofNat]
    rfl
  | more k ih0 ih1 =>
    have hX : ((Polynomial.X : K[X]) : RatFunc K) = algebraMap K[X] (RatFunc K) Polynomial.X := rfl
    have h2 : (2 : RatFunc K) = algebraMap K[X] (RatFunc K) 2 := by rw [map_ofNat]
    have h3 : (3 : RatFunc K) = algebraMap K[X] (RatFunc K) 3 := by rw [map_ofNat]
    rw [LinearRecurrence.lucasV_add_two, LinearRecurrence.lucasV_add_two,
      map_sub, map_mul, map_mul, map_mul, ← hX, ← h2, ← h3, ih0, ih1]

/-- Two-sided recurrence `m_{k + 2}(x) = 3 x m_{k + 1}(x) - 2 m_k(x)` in `RatFunc K` for all
`k : ℤ` when `(2 : K) ≠ 0`. -/
theorem mersenneLucasPolyZ_add_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℤ) :
    (mersenneLucasPolyZ (k + 2) : RatFunc K) =
      (3 * (Polynomial.X : K[X]) : RatFunc K) * mersenneLucasPolyZ (k + 1) -
        2 * mersenneLucasPolyZ k := by
  have h2' : (2 : RatFunc K) ≠ 0 := by
    have hpoly : (2 : K[X]) ≠ 0 := by
      rw [← map_ofNat Polynomial.C 2]
      exact Polynomial.C_ne_zero.mpr h2
    intro h
    apply hpoly
    apply IsFractionRing.injective K[X] (RatFunc K)
    rwa [map_ofNat, map_zero]
  rw [mersenneLucasPolyZ_def, mersenneLucasPolyZ_def, mersenneLucasPolyZ_def]
  exact LinearRecurrence.lucasVZ_add_two h2' k

/-- Negative-index extension of Mersenne Lucas polynomials in `RatFunc K`:
`m_{-n}(x) = m_n(x) / 2 ^ n` for all `n : ℕ`. -/
theorem mersenneLucasPolyZ_neg {K : Type*} [Field K] (n : ℕ) :
    (mersenneLucasPolyZ (-(n : ℤ)) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (mersenneLucasPoly n) / (2 : RatFunc K) ^ n := by
  rw [mersenneLucasPolyZ_def, LinearRecurrence.lucasVZ_neg_natCast,
    ← LinearRecurrence.lucasVZ_natCast]
  simpa only [mersenneLucasPolyZ_def] using
    congrArg (fun z : RatFunc K ↦ z / (2 : RatFunc K) ^ n) (mersenneLucasPolyZ_natCast (K := K) n)

/-- Value `m_{-1}(x) = 3x / 2` in `RatFunc K`. -/
@[simp]
theorem mersenneLucasPolyZ_neg_one {K : Type*} [Field K] :
    (mersenneLucasPolyZ (-1) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (3 * Polynomial.X) / 2 := by
  simpa using mersenneLucasPolyZ_neg (K := K) 1

/-- Two-sided evaluated Mersenne Lucas sequence `{m_k(x)}_{k ∈ ℤ}` at `x : K`. -/
def mersenneLucasEvalZ {K : Type*} [Field K] (x : K) (k : ℤ) : K :=
  LinearRecurrence.lucasVZ (3 * x) 2 k

/-- Unfolding equation for `mersenneLucasEvalZ`. -/
theorem mersenneLucasEvalZ_def {K : Type*} [Field K] (x : K) (k : ℤ) :
    mersenneLucasEvalZ x k = LinearRecurrence.lucasVZ (3 * x) 2 k := by
  rfl

@[simp, grind =]
theorem mersenneLucasEvalZ_natCast {K : Type*} [Field K] (x : K) (n : ℕ) :
    mersenneLucasEvalZ x n = (mersenneLucasPoly n : K[X]).eval x := by
  rw [mersenneLucasEvalZ_def, LinearRecurrence.lucasVZ_natCast, eval_mersenneLucasPoly_eq_lucasV]

/-- Two-sided recurrence `m_{k + 2}(x) = 3 x m_{k + 1}(x) - 2 m_k(x)` at `x : K` for all
`k : ℤ` when `(2 : K) ≠ 0`. -/
theorem mersenneLucasEvalZ_add_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x : K) (k : ℤ) :
    mersenneLucasEvalZ x (k + 2) =
      3 * x * mersenneLucasEvalZ x (k + 1) - 2 * mersenneLucasEvalZ x k := by
  rw [mersenneLucasEvalZ_def, mersenneLucasEvalZ_def, mersenneLucasEvalZ_def]
  exact LinearRecurrence.lucasVZ_add_two h2 k

/-- Negative-index formula for scalar-evaluated Mersenne Lucas polynomials:
`m_{-n}(x) = m_n(x) / 2 ^ n` for `x : K`. -/
theorem mersenneLucasEvalZ_neg {K : Type*} [Field K] (x : K) (n : ℕ) :
    mersenneLucasEvalZ x (-(n : ℤ)) = (mersenneLucasPoly n : K[X]).eval x / (2 : K) ^ n := by
  rw [mersenneLucasEvalZ_def, LinearRecurrence.lucasVZ_neg_natCast,
    eval_mersenneLucasPoly_eq_lucasV]

/-- Two-sided algebraic Binet formula for evaluated Mersenne Lucas polynomials: for any
`x, w : ℂ` with `w ^ 2 = 9 * x ^ 2 - 8`, setting `λ₁ = (3 * x + w) / 2` and
`λ₂ = (3 * x - w) / 2`, we have `m_k(x) = λ₁ ^ k + λ₂ ^ k` for all `k : ℤ`. -/
theorem mersenneLucasEvalZ_binet_of_sq {x w : ℂ} (hw : w ^ 2 = 9 * x ^ 2 - 8) (k : ℤ) :
    mersenneLucasEvalZ x k = ((3 * x + w) / 2) ^ k + ((3 * x - w) / 2) ^ k := by
  have hsum : (3 * x + w) / 2 + (3 * x - w) / 2 = 3 * x := by ring
  have hprod : ((3 * x + w) / 2) * ((3 * x - w) / 2) = 2 := by
    calc
      ((3 * x + w) / 2) * ((3 * x - w) / 2) = (9 * x ^ 2 - w ^ 2) / 4 := by ring
      _ = (9 * x ^ 2 - (9 * x ^ 2 - 8)) / 4 := by rw [hw]
      _ = 2 := by ring
  have hne : ((3 * x + w) / 2) * ((3 * x - w) / 2) ≠ 0 := by
    rw [hprod]
    norm_num
  have h1 : (3 * x + w) / 2 ≠ 0 := left_ne_zero_of_mul hne
  have h2 : (3 * x - w) / 2 ≠ 0 := right_ne_zero_of_mul hne
  have hb := LinearRecurrence.lucasVZ_eq_add_zpow h1 h2 k
  rw [hsum, hprod] at hb
  rw [mersenneLucasEvalZ_def, hb]

/-- Denominator-cleared generating identity for Mersenne Lucas polynomials:
`(1 - 3x z + 2 z^2) * ∑_{n ≥ 0} m_n(x) z^n = 2 - 3x z` in `PowerSeries (R[X])`. -/
theorem denom_mul_mk_mersenneLucasPoly_eq :
    (1 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X +
        2 * PowerSeries.X ^ 2) * PowerSeries.mk mersenneLucasPoly =
      2 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X := by
  have hsol := (LinearRecurrence.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2) mersenneLucasPoly).mp
    isSolution_orderTwo_mersenneLucasPoly
  have hdenom : ((LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2).denomPoly :
      PowerSeries (R[X])) =
      1 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
    rw [denomPoly_orderTwo]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
    rw [map_ofNat PowerSeries.C 2]
  have hnum : ((LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2).numeratorPoly
      mersenneLucasPoly : PowerSeries (R[X])) =
      2 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X := by
    have hcoeff0 : ((LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2).numeratorPoly
        mersenneLucasPoly).coeff 0 = 2 := by
      rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), hdenom]
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    have hcoeff1 : ((LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2).numeratorPoly
        mersenneLucasPoly).coeff 1 = -(3 * Polynomial.X) := by
      rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ _ (by simp), hdenom]
      rw [add_mul, sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_mk,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul 0,
        PowerSeries.coeff_mk]
      have hX2' :
          PowerSeries.coeff 1
            ((2 : PowerSeries (R[X])) * PowerSeries.X ^ 2 * PowerSeries.mk mersenneLucasPoly) =
            0 := by
        rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X_pow_mul']
        simp
      rw [hX2', add_zero, mersenneLucasPoly_one, mersenneLucasPoly_zero]
      ring
    ext m
    rcases m with _ | _ | m
    · have hc0' : PowerSeries.coeff 0
          ((2 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X : PowerSeries (R[X]))) =
          2 := by
        rw [map_sub, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.constantCoeff_C, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero]
      have hlhs : PowerSeries.coeff 0 ((LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2
          ).numeratorPoly mersenneLucasPoly : PowerSeries (R[X])) = 2 := by
        rw [Polynomial.coeff_coe, hcoeff0]
      rw [hlhs, hc0']
    · have hlhs : PowerSeries.coeff 1 ((LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2
          ).numeratorPoly mersenneLucasPoly : PowerSeries (R[X])) = -(3 * Polynomial.X) := by
        rw [Polynomial.coeff_coe, hcoeff1]
      have hrhs : PowerSeries.coeff 1
          ((2 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X : PowerSeries (R[X]))) =
          -(3 * Polynomial.X) := by
        rw [map_sub, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C,
          ite_eq_right (by omega : 1 ≠ 0), PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X,
          mul_one, zero_sub]
      rw [hlhs, hrhs]
    · have hlhs : PowerSeries.coeff (m + 2) ((LinearRecurrence.orderTwo (3 * Polynomial.X : R[X])
          2).numeratorPoly mersenneLucasPoly : PowerSeries (R[X])) = 0 := by
        rw [Polynomial.coeff_coe, LinearRecurrence.coeff_numeratorPoly_of_le _ _ (by simp)]
      have hrhs : PowerSeries.coeff (m + 2)
          ((2 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X : PowerSeries (R[X]))) =
          0 := by
        rw [map_sub, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C,
          ite_eq_right (by omega : m + 2 ≠ 0), PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          ite_eq_right (by omega : m + 2 ≠ 1), mul_zero, sub_zero]
      rw [hlhs, hrhs]
  rw [hdenom, hnum] at hsol
  exact hsol

/-- Generating function of Mersenne Lucas polynomials in `PowerSeries (R[X])`:
`∑_{n ≥ 0} m_n(x) z^n = (2 - 3x z) * invOfUnit (1 - 3x z + 2 z^2) 1`. -/
theorem mk_mersenneLucasPoly_eq :
    PowerSeries.mk (mersenneLucasPoly : ℕ → R[X]) =
      (2 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X + 2 * PowerSeries.X ^ 2)
          1 := by
  set D : PowerSeries (R[X]) :=
    1 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X + 2 * PowerSeries.X ^ 2
  have hD : PowerSeries.constantCoeff D = 1 := by
    simp [D]
  calc
    PowerSeries.mk (mersenneLucasPoly : ℕ → R[X])
      = (PowerSeries.invOfUnit D 1 * D) * PowerSeries.mk (mersenneLucasPoly : ℕ → R[X]) := by
          rw [PowerSeries.invOfUnit_mul D 1 hD, one_mul]
    _ = (D * PowerSeries.mk (mersenneLucasPoly : ℕ → R[X])) * PowerSeries.invOfUnit D 1 := by ring
    _ = (2 - PowerSeries.C (3 * Polynomial.X : R[X]) * PowerSeries.X) *
          PowerSeries.invOfUnit D 1 := by
          rw [denom_mul_mk_mersenneLucasPoly_eq]

/-- Field-evaluated rational generating function of Mersenne Lucas polynomials:
for `x : K` over a field `K`, `∑_{n ≥ 0} m_n(x) z^n = (2 - 3x z) * (1 - 3x z + 2 z^2)⁻¹`. -/
theorem mk_eval_mersenneLucasPoly_eq {K : Type*} [Field K] (x : K) :
    PowerSeries.mk (fun n : ℕ ↦ (mersenneLucasPoly n : K[X]).eval x) =
      (2 - PowerSeries.C (3 * x) * PowerSeries.X) *
        (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      (1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries K) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hconst, mul_comm]
  have hmap := congrArg (PowerSeries.map (Polynomial.evalRingHom x))
    (denom_mul_mk_mersenneLucasPoly_eq (R := K))
  have hmap_simp :
      PowerSeries.map (Polynomial.evalRingHom x)
          ((1 - PowerSeries.C (3 * Polynomial.X : K[X]) * PowerSeries.X +
              2 * PowerSeries.X ^ 2) * PowerSeries.mk mersenneLucasPoly) =
        PowerSeries.map (Polynomial.evalRingHom x)
          (2 - PowerSeries.C (3 * Polynomial.X : K[X]) * PowerSeries.X) := hmap
  rw [map_mul] at hmap_simp
  have hm : (PowerSeries.map (Polynomial.evalRingHom x)) (PowerSeries.mk mersenneLucasPoly) =
      PowerSeries.mk (fun n : ℕ ↦ (mersenneLucasPoly n : K[X]).eval x) := by
    ext n
    simp
  have hden :
      PowerSeries.map (Polynomial.evalRingHom x)
          (1 - PowerSeries.C (3 * Polynomial.X : K[X]) * PowerSeries.X + 2 * PowerSeries.X ^ 2) =
        1 - PowerSeries.C (3 * x) * PowerSeries.X + 2 * PowerSeries.X ^ 2 := by
    simp only [map_add, map_sub, map_one, map_mul, map_ofNat, map_pow, PowerSeries.map_X,
      PowerSeries.map_C, coe_evalRingHom, eval_X]
  have hnum :
      PowerSeries.map (Polynomial.evalRingHom x)
          (2 - PowerSeries.C (3 * Polynomial.X : K[X]) * PowerSeries.X) =
        2 - PowerSeries.C (3 * x) * PowerSeries.X := by
    simp only [map_sub, map_ofNat, map_mul, PowerSeries.map_X, PowerSeries.map_C,
      coe_evalRingHom, eval_X]
  rw [hm, hden, hnum] at hmap_simp
  exact hmap_simp

/-- Division-free Girard--Waring formula for `mersenneLucasPoly n` (`1 ≤ n`). -/
theorem mersenneLucasPoly_eq_sum_waringCoeff {n : ℕ} (hn : 1 ≤ n) :
    (mersenneLucasPoly n : R[X]) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : R[X]) ^ j * (Nat.waringCoeff n j : R[X]) * (3 * Polynomial.X) ^ (n - 2 * j) *
          (2 : R[X]) ^ j := by
  rw [mersenneLucasPoly_eq_lucasV, LinearRecurrence.lucasV_eq_sum_waringCoeff _ _ hn]

/-- Explicit Girard--Waring formula for Mersenne Lucas polynomials (`1 ≤ n`) over a
characteristic-zero field `K`:
`m_n(x) = ∑_{j = 0}^{⌊n/2⌋} (-1)^j (n / (n - j)) \binom{n - j}{j} (3x)^{n - 2j} 2^j`. -/
theorem mersenneLucasPoly_eq_sum_div {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (mersenneLucasPoly n : K[X]) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : K[X]) ^ j *
          Polynomial.C ((n : K) / ((n : K) - j) * ((n - j).choose j : K)) *
          (3 * Polynomial.X) ^ (n - 2 * j) * (2 : K[X]) ^ j := by
  rw [mersenneLucasPoly_eq_sum_waringCoeff hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : 2 * j ≤ n := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    omega
  have hdiv : ((Nat.waringCoeff n j : ℕ) : K) =
      (n : K) / ((n : K) - j) * ((n - j).choose j : K) :=
    Nat.waringCoeff_cast_eq_div hn hj_le
  have hC : (Nat.waringCoeff n j : K[X]) =
      Polynomial.C ((Nat.waringCoeff n j : ℕ) : K) := by
    simp
  rw [hC, hdiv]

end MersenneLucasPolynomials

end Papers.arxiv_2303_03802
