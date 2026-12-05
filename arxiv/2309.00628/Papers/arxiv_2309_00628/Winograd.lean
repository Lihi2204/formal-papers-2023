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

public import Papers.arxiv_2309_00628.Strassen

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strassen-Winograd Matrix Multiplication Algorithms and Complexity

This module formalizes Section 2.3 (`Método de Strassen-Winograd`, `Algoritmo 3`,
`\label{alg3}`) and the recursive-call comparison (`main.tex:361`) from M. S. O. Poloi and
T. O. Quinelato, *Algoritmos para Multiplicação Matricial* (`arXiv:2309.00628`).

## Main definitions

* `Papers.arxiv_2309_00628.knuthWinogradStep`,
  `Papers.arxiv_2309_00628.winogradKnuthMul`: Knuth's (1997) formulation of
  Strassen-Winograd (`main.tex:207-222`) and recursive Algorithm 3 (`\label{alg3}`,
  `main.tex:311-333`).
* `Papers.arxiv_2309_00628.winogradBDPZStep`,
  `Papers.arxiv_2309_00628.winogradBDPZ2x2`,
  `Papers.arxiv_2309_00628.winogradMul`: the 22-operation Boyer–Dumas–Pernet–Zhou (2009)
  block formulation (`main.tex:224-306`: 8 additions, 7 multiplications, 7 additions).
* `Papers.arxiv_2309_00628.winogradScheme`: canonical `Matrix.BilinearMulScheme` encoding
  of the 7-product Winograd formulation in `PaperLib.LinearAlgebra.Matrix.BilinearScheme`.
* `Papers.arxiv_2309_00628.winogradScalarMuls`,
  `Papers.arxiv_2309_00628.winogradScalarAdds`,
  `Papers.arxiv_2309_00628.winogradTotalOps`: exact scalar operation counts for the
  15-addition / 7-multiplication Strassen-Winograd method.

## Main results

* `Papers.arxiv_2309_00628.knuthWinogradStep_eq_mul`,
  `Papers.arxiv_2309_00628.winogradKnuthMul_eq_mul`: correctness of Knuth's formulation
  and Algorithm 3 over arbitrary (possibly noncommutative) rings.
* `Papers.arxiv_2309_00628.winogradBDPZStep_eq_mul`,
  `Papers.arxiv_2309_00628.winogradMul_eq_mul`: correctness of the 22-operation
  Boyer–Dumas–Pernet–Zhou formulation over arbitrary rings.
* `Papers.arxiv_2309_00628.isExact_winogradScheme`,
  `Papers.arxiv_2309_00628.satisfiesBrent_winogradScheme`: exactness and Brent tensor
  verification of `winogradScheme`.
* `Papers.arxiv_2309_00628.winogradTotalOps_real`,
  `Papers.arxiv_2309_00628.winogradTotalOps_lt_strassenTotalOps`,
  `Papers.arxiv_2309_00628.winogradTotalOps_isTheta_strassenTotalOps`: exact closed form
  `6 * n ^ (log₂ 7) - 5 * n ^ 2`, strict savings over Strassen for `k ≥ 1`, and asymptotic
  equivalence (`main.tex:510`).
-/

public section

namespace Papers.arxiv_2309_00628

section KnuthWinograd

/-- Single `2 × 2` block step of Knuth's (1997) Strassen-Winograd identity
(`main.tex:207-222`): with left blocks `(a, b; c, d)` and right blocks `(A, C; B, D)`,
`u = (c - a)(C - D)`, `v = (c + d)(C - A)`, and `w = aA + (c + d - a)(A + D - C)`. -/
@[expose] def knuthWinogradStep {α : Type*} [Ring α] (mul : α → α → α)
    (L R : Quadrants α) : Quadrants α :=
  let a := L.q11
  let b := L.q12
  let c := L.q21
  let d := L.q22
  let A := R.q11
  let C := R.q12
  let B := R.q21
  let D := R.q22
  let u := mul (c - a) (C - D)
  let v := mul (c + d) (C - A)
  let w := mul a A + mul (c + d - a) (A + D - C)
  { q11 := mul a A + mul b B
    q12 := w + v + mul (a + b - c - d) D
    q21 := w + u + mul d (B + C - A - D)
    q22 := w + u + v }

/-- Exactness of Knuth's (1997) `2 × 2` block identity (`main.tex:209-222`) over any
associative (possibly noncommutative) ring `α`. -/
theorem knuthWinogradStep_eq_mul {α : Type*} [Ring α] {mul : α → α → α}
    (hmul : ∀ x y : α, mul x y = x * y) (L R : Quadrants α) :
    knuthWinogradStep mul L R = L.mul R := by
  ext <;>
    simp only [knuthWinogradStep, Quadrants.mul_q11, Quadrants.mul_q12, Quadrants.mul_q21,
      Quadrants.mul_q22, hmul, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
      neg_add_rev, neg_neg] <;>
    abel

/-- Knuth's `2 × 2` Strassen-Winograd matrix multiplication (`main.tex:209-222`). -/
@[expose] def knuthWinograd2x2 {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  ofQuadrants2x2 (knuthWinogradStep (· * ·) (toQuadrants2x2 A) (toQuadrants2x2 B))

/-- Correctness of Knuth's `2 × 2` Strassen-Winograd identity on `Matrix (Fin 2) (Fin 2) R`. -/
theorem knuthWinograd2x2_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    knuthWinograd2x2 A B = A * B := by
  rw [knuthWinograd2x2, knuthWinogradStep_eq_mul (fun _ _ ↦ rfl), ofQuadrants2x2_mul]

/-- Algorithm 3 (`\label{alg3}`, `main.tex:311-333`): recursive Strassen-Winograd matrix
multiplication via Knuth's formulation for `2 ^ k × 2 ^ k` matrices. -/
@[expose] def winogradKnuthMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => A * B
  | k + 1, A, B =>
      joinQuadrants (knuthWinogradStep (winogradKnuthMul k)
        (splitQuadrants A) (splitQuadrants B))

/-- Correctness of Algorithm 3 (`\label{alg3}`, `main.tex:311-333`):
`winogradKnuthMul k A B = A * B` for every `k : ℕ` and every ring `R`. -/
theorem winogradKnuthMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      winogradKnuthMul k A B = A * B
  | 0, _, _ => rfl
  | k + 1, A, B => by
      simp only [winogradKnuthMul]
      rw [knuthWinogradStep_eq_mul (winogradKnuthMul_eq_mul k), ← splitQuadrants_mul,
        joinQuadrants_splitQuadrants]

/-- Leaf recursive-call count of unshared Algorithm 3 (`main.tex:361`), where `aA` is computed
in both `W` and `C₁₁` (8 recursive calls per level instead of 7). -/
@[expose] def winogradKnuthUnsharedCalls : ℕ → ℕ
  | 0 => 1
  | k + 1 => 8 * winogradKnuthUnsharedCalls k

/-- Exact leaf count `8 ^ k` for unshared Algorithm 3. -/
theorem winogradKnuthUnsharedCalls_eq (k : ℕ) : winogradKnuthUnsharedCalls k = 8 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [winogradKnuthUnsharedCalls, ih, pow_succ]
      ring

/-- Formalization of the observation at `main.tex:361`: unshared Algorithm 3 makes strictly
more recursive calls (`8 ^ k`) than Strassen (`7 ^ k`) for every `k ≥ 1`. -/
theorem strassenCalls_lt_winogradKnuthUnsharedCalls {k : ℕ} (hk : 1 ≤ k) :
    strassenScalarMuls k < winogradKnuthUnsharedCalls k := by
  rw [strassenScalarMuls_eq, winogradKnuthUnsharedCalls_eq]
  exact Nat.pow_lt_pow_left (by omega) (by omega)

end KnuthWinograd

section BoyerDumasPernetZhou

/-- Single `2 × 2` block step of the 22-operation Boyer–Dumas–Pernet–Zhou (2009)
Strassen-Winograd formulation (`main.tex:224-306`): 8 pre-additions (`S₁..S₄, T₁..T₄`),
7 multiplications (`P₁..P₇`), and 7 post-additions (`U₁..U₇`). -/
@[expose] def winogradBDPZStep {α : Type*} [Ring α] (mul : α → α → α)
    (A B : Quadrants α) : Quadrants α :=
  let s1 := A.q21 + A.q22
  let s2 := s1 - A.q11
  let s3 := A.q11 - A.q21
  let t1 := B.q12 - B.q11
  let t2 := B.q22 - t1
  let t3 := B.q22 - B.q12
  let s4 := A.q12 - s2
  let t4 := t2 - B.q21
  let p1 := mul A.q11 B.q11
  let p2 := mul A.q12 B.q21
  let p3 := mul s4 B.q22
  let p4 := mul A.q22 t4
  let p5 := mul s1 t1
  let p6 := mul s2 t2
  let p7 := mul s3 t3
  let u1 := p1 + p2
  let u2 := p1 + p6
  let u3 := u2 + p7
  let u4 := u2 + p5
  let u5 := u4 + p3
  let u6 := u3 - p4
  let u7 := u3 + p5
  { q11 := u1
    q12 := u5
    q21 := u6
    q22 := u7 }

/-- Exactness of the 22-operation Boyer–Dumas–Pernet–Zhou Strassen-Winograd step
(`main.tex:224-306`) over any associative (possibly noncommutative) ring `α`. -/
theorem winogradBDPZStep_eq_mul {α : Type*} [Ring α] {mul : α → α → α}
    (hmul : ∀ x y : α, mul x y = x * y) (A B : Quadrants α) :
    winogradBDPZStep mul A B = A.mul B := by
  ext <;>
    simp only [winogradBDPZStep, Quadrants.mul_q11, Quadrants.mul_q12, Quadrants.mul_q21,
      Quadrants.mul_q22, hmul, sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul,
      neg_add_rev, neg_neg] <;>
    abel

/-- `2 × 2` Boyer–Dumas–Pernet–Zhou Strassen-Winograd matrix multiplication. -/
@[expose] def winogradBDPZ2x2 {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  ofQuadrants2x2 (winogradBDPZStep (· * ·) (toQuadrants2x2 A) (toQuadrants2x2 B))

/-- Correctness of `winogradBDPZ2x2` over any ring `R`. -/
theorem winogradBDPZ2x2_eq_mul {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    winogradBDPZ2x2 A B = A * B := by
  rw [winogradBDPZ2x2, winogradBDPZStep_eq_mul (fun _ _ ↦ rfl), ofQuadrants2x2_mul]

/-- Recursive Strassen-Winograd matrix multiplication using the 22-operation
Boyer–Dumas–Pernet–Zhou block step (`main.tex:224-306`) for `2 ^ k × 2 ^ k` matrices. -/
@[expose] def winogradMul {R : Type*} [Ring R] :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R →
      Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, A, B => A * B
  | k + 1, A, B =>
      joinQuadrants (winogradBDPZStep (winogradMul k) (splitQuadrants A) (splitQuadrants B))

/-- Correctness of recursive 22-operation Strassen-Winograd multiplication for every `k : ℕ`
and every ring `R`. -/
theorem winogradMul_eq_mul {R : Type*} [Ring R] :
    ∀ (k : ℕ) (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R),
      winogradMul k A B = A * B
  | 0, _, _ => rfl
  | k + 1, A, B => by
      simp only [winogradMul]
      rw [winogradBDPZStep_eq_mul (winogradMul_eq_mul k), ← splitQuadrants_mul,
        joinQuadrants_splitQuadrants]

/-- Left-factor weight matrices for the 7 bilinear products `P₁..P₇` of Strassen-Winograd
(`main.tex:255-275`). -/
@[expose] def winogradLeft : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else 0
  | 1 => Matrix.of fun i j ↦ if (i, j) = (0, 1) then 1 else 0
  | 2 => Matrix.of fun i j ↦
      if (i, j) = (0, 0) ∨ (i, j) = (0, 1) then 1 else -1
  | 3 => Matrix.of fun i j ↦ if (i, j) = (1, 1) then 1 else 0
  | 4 => Matrix.of fun i j ↦ if (i, j) = (1, 0) ∨ (i, j) = (1, 1) then 1 else 0
  | 5 => Matrix.of fun i j ↦
      if (i, j) = (1, 0) ∨ (i, j) = (1, 1) then 1 else if (i, j) = (0, 0) then -1 else 0
  | 6 => Matrix.of fun i j ↦
      if (i, j) = (0, 0) then 1 else if (i, j) = (1, 0) then -1 else 0

/-- Right-factor weight matrices for the 7 bilinear products `P₁..P₇` of Strassen-Winograd
(`main.tex:255-275`). -/
@[expose] def winogradRight : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else 0
  | 1 => Matrix.of fun i j ↦ if (i, j) = (1, 0) then 1 else 0
  | 2 => Matrix.of fun i j ↦ if (i, j) = (1, 1) then 1 else 0
  | 3 => Matrix.of fun i j ↦
      if (i, j) = (0, 0) ∨ (i, j) = (1, 1) then 1 else -1
  | 4 => Matrix.of fun i j ↦
      if (i, j) = (0, 1) then 1 else if (i, j) = (0, 0) then -1 else 0
  | 5 => Matrix.of fun i j ↦
      if (i, j) = (0, 0) ∨ (i, j) = (1, 1) then 1 else if (i, j) = (0, 1) then -1 else 0
  | 6 => Matrix.of fun i j ↦
      if (i, j) = (1, 1) then 1 else if (i, j) = (0, 1) then -1 else 0

/-- Output recombination weight matrices for `C₁₁ = U₁`, `C₁₂ = U₅`, `C₂₁ = U₆`, `C₂₂ = U₇`
(`main.tex:278-305`). -/
@[expose] def winogradOut : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => Matrix.of fun _ _ ↦ 1
  | 1 => Matrix.of fun i j ↦ if (i, j) = (0, 0) then 1 else 0
  | 2 => Matrix.of fun i j ↦ if (i, j) = (0, 1) then 1 else 0
  | 3 => Matrix.of fun i j ↦ if (i, j) = (1, 0) then -1 else 0
  | 4 => Matrix.of fun i j ↦ if (i, j) = (0, 1) ∨ (i, j) = (1, 1) then 1 else 0
  | 5 => Matrix.of fun i j ↦ if (i, j) = (0, 0) then 0 else 1
  | 6 => Matrix.of fun i j ↦ if (i, j) = (1, 0) ∨ (i, j) = (1, 1) then 1 else 0

/-- Canonical `Matrix.BilinearMulScheme` representing the rank-7 Strassen-Winograd
multiplication scheme (`main.tex:224-306`). -/
@[expose] def winogradScheme : Matrix.BilinearMulScheme (Fin 2) (Fin 2) (Fin 2) 7 where
  leftWeight := winogradLeft
  rightWeight := winogradRight
  outWeight := winogradOut

/-- `winogradScheme` is exact over every associative (possibly noncommutative) ring. -/
theorem isExact_winogradScheme : winogradScheme.IsExact := by
  intro R _ A B
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.BilinearMulScheme.eval_apply, Matrix.BilinearMulScheme.evalLeft_def,
      Matrix.BilinearMulScheme.evalRight_def, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.mul_apply] <;>
    dsimp [winogradScheme, winogradLeft, winogradRight, winogradOut] <;>
    simp only [one_smul, neg_smul, zero_smul, add_zero, zero_add, neg_add_rev,
      mul_add, add_mul, mul_neg, neg_mul] <;>
    abel

/-- The 22-operation Boyer–Dumas–Pernet–Zhou `2 × 2` multiplication agrees entrywise with
`winogradScheme.eval`. -/
theorem winogradBDPZ2x2_eq_scheme {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    winogradBDPZ2x2 A B = winogradScheme.eval A B := by
  rw [winogradBDPZ2x2_eq_mul, isExact_winogradScheme R A B]

/-- `winogradScheme` satisfies the Brent trilinear tensor equations. -/
theorem satisfiesBrent_winogradScheme : winogradScheme.SatisfiesBrent :=
  (Matrix.BilinearMulScheme.satisfiesBrent_iff_isExact.{0, 0, 0, 0} winogradScheme).mpr
    isExact_winogradScheme.{0}

/-- `winogradScheme` uses only ternary weights `{-1, 0, 1}`. -/
theorem isTernary_winogradScheme : winogradScheme.IsTernary := by
  refine ⟨?_, ?_, ?_⟩ <;> intro l x y <;> fin_cases l <;> fin_cases x <;> fin_cases y <;>
    decide

end BoyerDumasPernetZhou

section WinogradComplexity

/-- Exact scalar multiplication count of 15-addition / 7-multiplication Strassen-Winograd on
`2 ^ k × 2 ^ k` matrices: `M(0) = 1`, `M(k + 1) = 7 * M(k)`. -/
@[expose] def winogradScalarMuls : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * winogradScalarMuls k

/-- Exact scalar addition/subtraction count of 15-addition Strassen-Winograd on
`2 ^ k × 2 ^ k` matrices (`main.tex:204`): `A(0) = 0`, `A(k + 1) = 7 * A(k) + 15 * 4 ^ k`. -/
@[expose] def winogradScalarAdds : ℕ → ℕ
  | 0 => 0
  | k + 1 => 7 * winogradScalarAdds k + 15 * 4 ^ k

/-- Exact total scalar arithmetic operation count of Strassen-Winograd on `2 ^ k × 2 ^ k`
matrices: `T(0) = 1`, `T(k + 1) = 7 * T(k) + 15 * 4 ^ k`. -/
@[expose] def winogradTotalOps : ℕ → ℕ
  | 0 => 1
  | k + 1 => 7 * winogradTotalOps k + 15 * 4 ^ k

/-- Base-case equation for `winogradTotalOps`. -/
@[simp]
theorem winogradTotalOps_zero : winogradTotalOps 0 = 1 :=
  rfl

/-- Step recurrence equation for `winogradTotalOps`. -/
@[simp]
theorem winogradTotalOps_succ (k : ℕ) :
    winogradTotalOps (k + 1) = 7 * winogradTotalOps k + 15 * 4 ^ k :=
  rfl

/-- For `2 × 2` matrices (`k = 1`), Strassen-Winograd performs 7 multiplications and 15
additions, totaling 22 block/scalar operations (`main.tex:204`, `main.tex:224`). -/
theorem winograd_2x2_counts :
    winogradScalarMuls 1 = 7 ∧ winogradScalarAdds 1 = 15 ∧ winogradTotalOps 1 = 22 := by
  decide

/-- Closed form for Winograd scalar multiplications: `winogradScalarMuls k = 7 ^ k`. -/
theorem winogradScalarMuls_eq (k : ℕ) : winogradScalarMuls k = 7 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [winogradScalarMuls, ih, pow_succ]
      ring

/-- Total Winograd operations equal scalar multiplications plus scalar additions. -/
theorem winogradTotalOps_eq_add (k : ℕ) :
    winogradTotalOps k = winogradScalarMuls k + winogradScalarAdds k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [winogradTotalOps, winogradScalarMuls, winogradScalarAdds, ih]
      ring

/-- Closed form for Winograd scalar additions: `A(k) + 5 * 4 ^ k = 5 * 7 ^ k`. -/
theorem winogradScalarAdds_add_eq (k : ℕ) :
    winogradScalarAdds k + 5 * 4 ^ k = 5 * 7 ^ k := by
  induction k with
  | zero => simp [winogradScalarAdds]
  | succ k ih =>
      simp only [winogradScalarAdds, pow_succ]
      omega

/-- Closed form for Winograd scalar additions: `A(k) = 5 * (7 ^ k - 4 ^ k)`. -/
theorem winogradScalarAdds_eq (k : ℕ) :
    winogradScalarAdds k = 5 * (7 ^ k - 4 ^ k) := by
  have hle : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
  have h := winogradScalarAdds_add_eq k
  omega

/-- Closed form for total Strassen-Winograd operations:
`winogradTotalOps k = 6 * 7 ^ k - 5 * 4 ^ k`. -/
theorem winogradTotalOps_eq (k : ℕ) :
    winogradTotalOps k = 6 * 7 ^ k - 5 * 4 ^ k := by
  rw [winogradTotalOps_eq_add, winogradScalarMuls_eq, winogradScalarAdds_eq]
  have hle : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
  omega

/-- Exact arithmetic complexity of Strassen-Winograd for `n = 2 ^ k`:
`winogradTotalOps k = 6 * n ^ (log₂ 7) - 5 * n ^ 2`. -/
theorem winogradTotalOps_real (k : ℕ) :
    (winogradTotalOps k : ℝ) =
      6 * ((2 ^ k : ℕ) : ℝ) ^ (Real.logb 2 7) - 5 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
  have hadd : (winogradTotalOps k + 5 * 4 ^ k : ℕ) = 6 * 7 ^ k := by
    have h := winogradTotalOps_eq k
    have hle : 5 * 4 ^ k ≤ 6 * 7 ^ k := by
      have hp : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    omega
  have hreal : (winogradTotalOps k : ℝ) + 5 * (4 : ℝ) ^ k = 6 * (7 : ℝ) ^ k := by
    exact_mod_cast hadd
  have h4 : ((2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [powTwo_rpow_logb_seven k, h4]
  linarith

/-- Exact operation savings of Strassen-Winograd over Strassen:
`strassenTotalOps k - winogradTotalOps k = 7 ^ k - 4 ^ k`. -/
theorem strassenTotalOps_sub_winogradTotalOps (k : ℕ) :
    strassenTotalOps k - winogradTotalOps k = 7 ^ k - 4 ^ k := by
  rw [strassenTotalOps_eq, winogradTotalOps_eq]
  have hle : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
  omega

/-- Strassen-Winograd uses strictly fewer scalar operations than Strassen for every `k ≥ 1`. -/
theorem winogradTotalOps_lt_strassenTotalOps {k : ℕ} (hk : 1 ≤ k) :
    winogradTotalOps k < strassenTotalOps k := by
  have hlt : 4 ^ k < 7 ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  rw [winogradTotalOps_eq, strassenTotalOps_eq]
  omega

/-- Asymptotic complexity of Strassen-Winograd: `O((2 ^ k) ^ (log₂ 7))`. -/
theorem winogradTotalOps_isBigO :
    (fun k : ℕ ↦ (winogradTotalOps k : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ) ^ (Real.logb 2 7)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, Filter.Eventually.of_forall fun k ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), winogradTotalOps_real k]
  have hsq : (0 : ℝ) ≤ 5 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by positivity
  linarith

/-- Strassen-Winograd and Strassen have the same asymptotic arithmetic complexity
(`main.tex:510`): `winogradTotalOps =Θ[atTop] strassenTotalOps`. -/
theorem winogradTotalOps_isTheta_strassenTotalOps :
    (fun k : ℕ ↦ (winogradTotalOps k : ℝ)) =Θ[Filter.atTop]
      (fun k : ℕ ↦ (strassenTotalOps k : ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun k ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hle : winogradTotalOps k ≤ strassenTotalOps k := by
      rw [winogradTotalOps_eq, strassenTotalOps_eq]
      have hp : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    exact_mod_cast hle
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2, Filter.Eventually.of_forall fun k ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hle : strassenTotalOps k ≤ 2 * winogradTotalOps k := by
      rw [strassenTotalOps_eq, winogradTotalOps_eq]
      have hp : 4 ^ k ≤ 7 ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    exact_mod_cast hle

end WinogradComplexity

end Papers.arxiv_2309_00628
