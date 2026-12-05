module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. S. O. Poloi, T. O. Quinelato,
   "Algoritmos para Multiplicação Matricial", arXiv:2309.00628,
   https://arxiv.org/abs/2309.00628. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.00628/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_00628.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen's Matrix Multiplication Algorithm and Arithmetic Complexity

This module formalizes Section 2.2 (`Método de Strassen`, `Algoritmo 2`, `\label{alg2}`) and
the Strassen exponent entry of Table 1 (`\label{tabela1}`) from M. S. O. Poloi and
T. O. Quinelato, *Algoritmos para Multiplicação Matricial* (`arXiv:2309.00628`).

## Main definitions

* `Papers.arxiv_2309_00628.strassenStep`: one `2 × 2` block Strassen step computing the
  seven products `P₁, …, P₇` and combining them into `C₁₁, C₁₂, C₂₁, C₂₂` (`main.tex:124-168`).
* `Papers.arxiv_2309_00628.strassen2x2`: Strassen's `2 × 2` matrix multiplication.
* `Papers.arxiv_2309_00628.strassenMul`: recursive Algorithm 2 (`\label{alg2}`,
  `main.tex:179-200`) for matrices of order `2 ^ k`.
* `Papers.arxiv_2309_00628.strassenScalarMuls`,
  `Papers.arxiv_2309_00628.strassenScalarAdds`,
  `Papers.arxiv_2309_00628.strassenTotalOps`: exact scalar operation-count recurrences.

## Main results

* `Papers.arxiv_2309_00628.strassen2x2_eq_scheme`, `strassen2x2_addCost`: exact equality with
  `Matrix.BilinearMulScheme.strassen.eval` and its 18-addition cost.
* `Papers.arxiv_2309_00628.strassenMul_eq_mul`: correctness of Algorithm 2 for all `k : ℕ`
  over arbitrary (possibly noncommutative) rings `R`.
* `Papers.arxiv_2309_00628.strassenTotalOps_real`: closed-form arithmetic count
  `7 * n ^ (log₂ 7) - 6 * n ^ 2` for `n = 2 ^ k` (`main.tex:175`).
* `Papers.arxiv_2309_00628.strassenTotalOps_isBigO`: asymptotic `O(n ^ (log₂ 7))` bound.
* `Papers.arxiv_2309_00628.strassen_exponent_le`: Strassen's exponent satisfies
  `log₂ 7 ≤ 2.8074` (Table 1, `main.tex:59`).
-/

public section

namespace Papers.arxiv_2309_00628

section StrassenAlgorithm

/-- Single `2 × 2` block step of Strassen's method (`main.tex:124-168`) using `mul` for the
seven products `P₁, …, P₇` and 18 additions/subtractions. -/
@[expose] def strassenStep {α : Type*} [Ring α] (mul : α → α → α)
    (A B : Quadrants α) : Quadrants α :=
  let p1 := mul (A.q11 + A.q22) (B.q11 + B.q22)
  let p2 := mul (A.q21 + A.q22) B.q11
  let p3 := mul A.q11 (B.q12 - B.q22)
  let p4 := mul A.q22 (-B.q11 + B.q21)
  let p5 := mul (A.q11 + A.q12) B.q22
  let p6 := mul (-A.q11 + A.q21) (B.q11 + B.q12)
  let p7 := mul (A.q12 - A.q22) (B.q21 + B.q22)
  { q11 := p1 + p4 - p5 + p7
    q12 := p3 + p5
    q21 := p2 + p4
    q22 := p1 + p3 - p2 + p6 }

/-- Algebraic correctness of Strassen's `2 × 2` block step over any associative (possibly
noncommutative) ring `α` whenever `mul` agrees with ring multiplication. -/
theorem strassenStep_eq_mul {α : Type*} [Ring α] {mul : α → α → α}
    (hmul : ∀ x y : α, mul x y = x * y) (A B : Quadrants α) :
    strassenStep mul A B = A.mul B := by
  ext <;>
    simp only [strassenStep, Quadrants.mul_q11, Quadrants.mul_q12, Quadrants.mul_q21,
      Quadrants.mul_q22, hmul, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
      neg_add_rev] <;>
    abel

/-- Strassen's `2 × 2` matrix multiplication (`main.tex:119-168`). -/
@[expose] def strassen2x2 {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  ofQuadrants2x2 (strassenStep (· * ·) (toQuadrants2x2 A) (toQuadrants2x2 B))

/-- Correctness of Strassen's `2 × 2` multiplication over any ring `R` (`main.tex:161-168`). -/
theorem strassen2x2_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    strassen2x2 A B = A * B := by
  rw [strassen2x2, strassenStep_eq_mul (fun _ _ ↦ rfl), ofQuadrants2x2_mul]

/-- `strassen2x2` coincides entrywise with `Matrix.BilinearMulScheme.strassen.eval` from
`PaperLib.LinearAlgebra.Matrix.BilinearScheme`. -/
theorem strassen2x2_eq_scheme {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    strassen2x2 A B = Matrix.BilinearMulScheme.strassen.eval A B := by
  rw [strassen2x2_eq_mul, Matrix.BilinearMulScheme.isExact_strassen R A B]

/-- Recall from `PaperLib`: Strassen's `2 × 2` scheme uses 18 additions (`main.tex:175`). -/
theorem strassen2x2_addCost : Matrix.BilinearMulScheme.strassen.naiveAddCost = 18 :=
  Matrix.BilinearMulScheme.naiveAddCost_strassen

/-- Algorithm 2 (`\label{alg2}`, `main.tex:179-200`): recursive Strassen matrix multiplication
for `2 ^ k × 2 ^ k` matrices over an arbitrary ring `R`. -/
@[expose] def strassenMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => A * B
  | k + 1, A, B =>
      joinQuadrants (strassenStep (strassenMul k) (splitQuadrants A) (splitQuadrants B))

/-- Correctness of Algorithm 2 (`\label{alg2}`, `main.tex:179-200`): `strassenMul k A B = A * B`
for every `k : ℕ` and every associative (possibly noncommutative) ring `R`. -/
theorem strassenMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      strassenMul k A B = A * B
  | 0, _, _ => rfl
  | k + 1, A, B => by
      simp only [strassenMul]
      rw [strassenStep_eq_mul (strassenMul_eq_mul k), ← splitQuadrants_mul,
        joinQuadrants_splitQuadrants]

end StrassenAlgorithm

section StrassenComplexity

/-- Exact scalar multiplication count of recursive Strassen on `2 ^ k × 2 ^ k` matrices:
`M(0) = 1`, `M(k + 1) = 7 * M(k)`. -/
@[expose] def strassenScalarMuls : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * strassenScalarMuls k

/-- Exact scalar addition/subtraction count of recursive Strassen on `2 ^ k × 2 ^ k` matrices:
`A(0) = 0`, `A(k + 1) = 7 * A(k) + 18 * 4 ^ k`. -/
@[expose] def strassenScalarAdds : ℕ → ℕ
  | 0 => 0
  | k + 1 => 7 * strassenScalarAdds k + 18 * 4 ^ k

/-- Exact total scalar arithmetic operation count of recursive Strassen on `2 ^ k × 2 ^ k`
matrices: `T(0) = 1`, `T(k + 1) = 7 * T(k) + 18 * 4 ^ k`. -/
@[expose] def strassenTotalOps : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * strassenTotalOps k + 18 * 4 ^ k

/-- Base-case equation for `strassenTotalOps`. -/
@[simp]
theorem strassenTotalOps_zero : strassenTotalOps 0 = 1 :=
  rfl

/-- Step recurrence equation for `strassenTotalOps`. -/
@[simp]
theorem strassenTotalOps_succ (k : ℕ) :
    strassenTotalOps (k + 1) = 7 * strassenTotalOps k + 18 * 4 ^ k :=
  rfl

/-- For `2 × 2` matrices (`k = 1`), Strassen uses 7 multiplications and 18 additions
(`main.tex:175`). -/
theorem strassen_2x2_counts :
    strassenScalarMuls 1 = 7 ∧ strassenScalarAdds 1 = 18 ∧ strassenTotalOps 1 = 25 := by
  decide

/-- Closed form for Strassen scalar multiplications: `strassenScalarMuls k = 7 ^ k`. -/
theorem strassenScalarMuls_eq (k : ℕ) : strassenScalarMuls k = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [strassenScalarMuls, ih, pow_succ]
      ring

/-- Total operations equal scalar multiplications plus scalar additions. -/
theorem strassenTotalOps_eq_add (k : ℕ) :
    strassenTotalOps k = strassenScalarMuls k + strassenScalarAdds k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [strassenTotalOps, strassenScalarMuls, strassenScalarAdds, ih]
      ring

/-- Exact closed form for Strassen scalar additions: `A(k) + 6 * 4 ^ k = 6 * 7 ^ k`. -/
theorem strassenScalarAdds_add_eq (k : ℕ) :
    strassenScalarAdds k + 6 * 4 ^ k = 6 * 7 ^ k := by
  induction k with
  | zero => simp [strassenScalarAdds]
  | succ k ih =>
      simp only [strassenScalarAdds, pow_succ]
      omega

/-- Exact closed form for Strassen scalar additions: `A(k) = 6 * (7 ^ k - 4 ^ k)`. -/
theorem strassenScalarAdds_eq (k : ℕ) :
    strassenScalarAdds k = 6 * (7 ^ k - 4 ^ k) := by
  have hle : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
  have h := strassenScalarAdds_add_eq k
  omega

/-- Exact closed form for Strassen total arithmetic operations:
`strassenTotalOps k = 7 * 7 ^ k - 6 * 4 ^ k`. -/
theorem strassenTotalOps_eq (k : ℕ) :
    strassenTotalOps k = 7 * 7 ^ k - 6 * 4 ^ k := by
  rw [strassenTotalOps_eq_add, strassenScalarMuls_eq, strassenScalarAdds_eq]
  have hle : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
  omega

/-- Identity `(2 ^ k : ℝ) ^ (Real.logb 2 7) = 7 ^ k` converting `7 ^ k` into `n ^ (log₂ 7)`
for `n = 2 ^ k`. -/
theorem powTwo_rpow_logb_seven (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ) ^ (Real.logb 2 7) = (7 : ℝ) ^ k := by
  push_cast
  rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (by norm_num : (0 : ℝ) < 7),
    Real.rpow_natCast]

/-- Exact arithmetic complexity of Strassen's algorithm for `n = 2 ^ k` (`main.tex:175`):
`strassenTotalOps k = 7 * n ^ (log₂ 7) - 6 * n ^ 2`. -/
theorem strassenTotalOps_real (k : ℕ) :
    (strassenTotalOps k : ℝ) =
      7 * ((2 ^ k : ℕ) : ℝ) ^ (Real.logb 2 7) - 6 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
  have hadd : (strassenTotalOps k + 6 * 4 ^ k : ℕ) = 7 * 7 ^ k := by
    have h := strassenTotalOps_eq k
    have hle : 6 * 4 ^ k ≤ 7 * 7 ^ k := by
      have hp : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    omega
  have hreal : (strassenTotalOps k : ℝ) + 6 * (4 : ℝ) ^ k = 7 * (7 : ℝ) ^ k := by
    exact_mod_cast hadd
  have h4 : ((2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [powTwo_rpow_logb_seven k, h4]
  linarith

/-- Asymptotic complexity of Strassen's algorithm (`main.tex:175`):
`strassenTotalOps k = O((2 ^ k) ^ (log₂ 7))`. -/
theorem strassenTotalOps_isBigO :
    (fun k : ℕ ↦ (strassenTotalOps k : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ) ^ (Real.logb 2 7)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), strassenTotalOps_real k]
  have hsq : (0 : ℝ) ≤ 6 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by positivity
  linarith

/-- Table 1 (`\label{tabela1}`, `main.tex:59`) Strassen exponent upper bound:
`log₂ 7 < 2.8074` (hence `ω_Strassen ≤ 2.8074`). -/
theorem strassen_exponent_lt : Real.logb 2 7 < 2.8074 := by
  have h1 : (1000 : ℝ) * 7 ^ 61 < 1189 * 2 ^ 171 := by norm_num
  have h2 : (1189 : ℝ) ^ 4 < 2 * 1000 ^ 4 := by norm_num
  have hpow : (7 : ℝ) ^ 244 < (2 : ℝ) ^ 685 := by
    have h1pow : ((1000 : ℝ) * 7 ^ 61) ^ 4 < (1189 * 2 ^ 171) ^ 4 :=
      pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    have hmul : (1189 : ℝ) ^ 4 * ((2 : ℝ) ^ 171) ^ 4 < 2 * 1000 ^ 4 * ((2 : ℝ) ^ 171) ^ 4 :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    rw [mul_pow, mul_pow] at h1pow
    have hcomb : (1000 : ℝ) ^ 4 * ((7 : ℝ) ^ 61) ^ 4 <
        (1000 : ℝ) ^ 4 * (2 * ((2 : ℝ) ^ 171) ^ 4) := by
      have hr : 2 * (1000 : ℝ) ^ 4 * ((2 : ℝ) ^ 171) ^ 4 =
          (1000 : ℝ) ^ 4 * (2 * ((2 : ℝ) ^ 171) ^ 4) := by
        ring
      linarith [hr]
    have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
    have h7 : ((7 : ℝ) ^ 61) ^ 4 = (7 : ℝ) ^ 244 := by rw [← pow_mul]
    have h2' : 2 * ((2 : ℝ) ^ 171) ^ 4 = (2 : ℝ) ^ 685 := by
      rw [← pow_mul, mul_comm, ← pow_succ]
    rwa [h7, h2'] at hlt
  have hlog : Real.logb 2 ((7 : ℝ) ^ 244) < Real.logb 2 ((2 : ℝ) ^ 685) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  push_cast at hlog
  linarith

/-- Table 1 (`\label{tabela1}`, `main.tex:59`) Strassen exponent bound in weak inequality form:
`log₂ 7 ≤ 2.8074`. -/
theorem strassen_exponent_le : Real.logb 2 7 ≤ 2.8074 :=
  le_of_lt strassen_exponent_lt

end StrassenComplexity

end Papers.arxiv_2309_00628
