module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholamzadeh, Behrooz Khadem, "A
   Hybrid Image Encryption Scheme based on Chaos and a DPA-Resistant Sbox", arXiv:2312.15280,
   https://arxiv.org/abs/2312.15280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fibonacci $Q$-Matrix and Modular Diffusion Operators

This module formalizes the Fibonacci $Q$-matrix $Q = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$,
its $n$-th power identity (Eq. (1), `paper.md:58-63`), Cassini's determinant identity, and the
tenth power $Q^{10} = \begin{pmatrix} 89 & 55 \\ 55 & 34 \end{pmatrix}$ over
$\mathbb{Z}/256\mathbb{Z}$ used in Hosny et al.'s IEAHF scheme (Algorithm 1, Step 8,
`paper.md:131`) and the proposed GH401 scheme (§5-2-2, `paper.md:311-314`).

## Main definitions

* `Papers.arxiv_2312_15280.fibQMatrix`: the $2 \times 2$ Fibonacci $Q$-matrix over any semiring.
* `Papers.arxiv_2312_15280.fibQ10`: $Q^{10}$ over `ZMod 256`.
* `Papers.arxiv_2312_15280.fibQ10Inv`: the exact inverse of `fibQ10` over `ZMod 256`.
* `Papers.arxiv_2312_15280.fibQ10MulEquiv`: right multiplication by `fibQ10` as a permutation of
  `Matrix (Fin 2) (Fin 2) (ZMod 256)`.
* `Papers.arxiv_2312_15280.constBlock`: constant $2 \times 2$ pixel block over `ZMod 256`.

## Main results

* `Papers.arxiv_2312_15280.fibQMatrix_pow_eq`: Eq. (1),
  $Q^n = \begin{pmatrix} F_{n+1} & F_n \\ F_n & F_{n-1} \end{pmatrix}$ for $n \ge 1$.
* `Papers.arxiv_2312_15280.fibQMatrix_pow_det`: $\det(Q^n) = (-1)^n$.
* `Papers.arxiv_2312_15280.fibQ10_entries`:
  $Q^{10} = \begin{pmatrix} 89 & 55 \\ 55 & 34 \end{pmatrix}$.
* `Papers.arxiv_2312_15280.fibQ10_mul_fibQ10Inv`,
  `Papers.arxiv_2312_15280.fibQ10Inv_mul_fibQ10`: invertibility of $Q^{10}$ modulo $256$.
* `Papers.arxiv_2312_15280.constBlock_mul_fibQ10`: action of $Q^{10}$ on constant
  $2 \times 2$ blocks.
-/

public section

namespace Papers.arxiv_2312_15280

/-- The $2 \times 2$ Fibonacci $Q$-matrix $Q = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ over a
semiring `R` (`paper.md:57`). -/
def fibQMatrix (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- The $(0, 0)$ entry of the Fibonacci $Q$-matrix is `1`. -/
@[simp] theorem fibQMatrix_00 (R : Type*) [Semiring R] : fibQMatrix R 0 0 = 1 := by rfl

/-- The $(0, 1)$ entry of the Fibonacci $Q$-matrix is `1`. -/
@[simp] theorem fibQMatrix_01 (R : Type*) [Semiring R] : fibQMatrix R 0 1 = 1 := by rfl

/-- The $(1, 0)$ entry of the Fibonacci $Q$-matrix is `1`. -/
@[simp] theorem fibQMatrix_10 (R : Type*) [Semiring R] : fibQMatrix R 1 0 = 1 := by rfl

/-- The $(1, 1)$ entry of the Fibonacci $Q$-matrix is `0`. -/
@[simp] theorem fibQMatrix_11 (R : Type*) [Semiring R] : fibQMatrix R 1 1 = 0 := by rfl

/-- Equation (1) (`paper.md:58-63`): for every $n \ge 1$, the $n$-th power of the Fibonacci
$Q$-matrix has entries $(F_{n+1}, F_n; F_n, F_{n-1})$. -/
theorem fibQMatrix_pow_eq (R : Type*) [Semiring R] (n : ℕ) (hn : 1 ≤ n) :
    fibQMatrix R ^ n = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (Nat.fib (n + 1) : R)
      | 0, 1 => (Nat.fib n : R)
      | 1, 0 => (Nat.fib n : R)
      | 1, 1 => (Nat.fib (n - 1) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibQMatrix]
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [pow_succ, ih hk]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta,
        fibQMatrix_00, fibQMatrix_10, mul_one, Nat.fib_add_two, Nat.cast_add]
      rw [add_comm]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_one,
        fibQMatrix_01, fibQMatrix_11, mul_one, mul_zero, add_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta,
        fibQMatrix_00, fibQMatrix_10, mul_one, Nat.add_sub_cancel, Nat.fib_add_two, Nat.cast_add]
      rw [add_comm]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.mk_one,
        fibQMatrix_01, fibQMatrix_11, mul_one, mul_zero, add_zero, Nat.add_sub_cancel]

/-- The determinant of the Fibonacci $Q$-matrix over any commutative ring is `-1`. -/
@[simp] theorem fibQMatrix_det (R : Type*) [CommRing R] : (fibQMatrix R).det = -1 := by
  simp [Matrix.det_fin_two]

/-- Cassini's determinant identity: $\det(Q^n) = (-1)^n$ over any commutative ring. -/
theorem fibQMatrix_pow_det (R : Type*) [CommRing R] (n : ℕ) :
    (fibQMatrix R ^ n).det = (-1 : R) ^ n := by
  rw [Matrix.det_pow, fibQMatrix_det]

/-- The tenth power $Q^{10}$ over `ZMod 256`, used as the $2 \times 2$ block diffusion matrix in
Algorithm 1 Step 8 (`paper.md:131`) and GH401 §5-2-2 (`paper.md:311-314`). -/
def fibQ10 : Matrix (Fin 2) (Fin 2) (ZMod 256) :=
  fibQMatrix (ZMod 256) ^ 10

/-- Explicit entries of $Q^{10}$ over `ZMod 256`:
$Q^{10} = \begin{pmatrix} 89 & 55 \\ 55 & 34 \end{pmatrix}$ (`paper.md:131, 311-314`). -/
theorem fibQ10_entries :
    fibQ10 = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => (89 : ZMod 256)
      | 0, 1 => (55 : ZMod 256)
      | 1, 0 => (55 : ZMod 256)
      | 1, 1 => (34 : ZMod 256) := by
  rw [fibQ10, fibQMatrix_pow_eq (ZMod 256) 10 (by omega)]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The $(0, 0)$ entry of `fibQ10` is `89`. -/
@[simp] theorem fibQ10_00 : fibQ10 0 0 = 89 := by rw [fibQ10_entries]; rfl

/-- The $(0, 1)$ entry of `fibQ10` is `55`. -/
@[simp] theorem fibQ10_01 : fibQ10 0 1 = 55 := by rw [fibQ10_entries]; rfl

/-- The $(1, 0)$ entry of `fibQ10` is `55`. -/
@[simp] theorem fibQ10_10 : fibQ10 1 0 = 55 := by rw [fibQ10_entries]; rfl

/-- The $(1, 1)$ entry of `fibQ10` is `34`. -/
@[simp] theorem fibQ10_11 : fibQ10 1 1 = 34 := by rw [fibQ10_entries]; rfl

/-- The determinant of $Q^{10}$ over `ZMod 256` is `1`. -/
@[simp] theorem fibQ10_det : fibQ10.det = 1 := by
  rw [fibQ10, fibQMatrix_pow_det]
  norm_num

/-- Explicit inverse $(Q^{10})^{-1} = \begin{pmatrix} 34 & -55 \\ -55 & 89 \end{pmatrix}
\equiv \begin{pmatrix} 34 & 201 \\ 201 & 89 \end{pmatrix} \pmod{256}$. -/
def fibQ10Inv : Matrix (Fin 2) (Fin 2) (ZMod 256) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (34 : ZMod 256)
    | 0, 1 => (201 : ZMod 256)
    | 1, 0 => (201 : ZMod 256)
    | 1, 1 => (89 : ZMod 256)

/-- The $(0, 0)$ entry of `fibQ10Inv` is `34`. -/
@[simp] theorem fibQ10Inv_00 : fibQ10Inv 0 0 = 34 := by rfl

/-- The $(0, 1)$ entry of `fibQ10Inv` is `201`. -/
@[simp] theorem fibQ10Inv_01 : fibQ10Inv 0 1 = 201 := by rfl

/-- The $(1, 0)$ entry of `fibQ10Inv` is `201`. -/
@[simp] theorem fibQ10Inv_10 : fibQ10Inv 1 0 = 201 := by rfl

/-- The $(1, 1)$ entry of `fibQ10Inv` is `89`. -/
@[simp] theorem fibQ10Inv_11 : fibQ10Inv 1 1 = 89 := by rfl

/-- Right-inverse law: `fibQ10 * fibQ10Inv = 1` over `ZMod 256`. -/
@[simp] theorem fibQ10_mul_fibQ10Inv : fibQ10 * fibQ10Inv = 1 := by
  rw [fibQ10_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Left-inverse law: `fibQ10Inv * fibQ10 = 1` over `ZMod 256`. -/
@[simp] theorem fibQ10Inv_mul_fibQ10 : fibQ10Inv * fibQ10 = 1 := by
  rw [fibQ10_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `fibQ10` is a unit in `Matrix (Fin 2) (Fin 2) (ZMod 256)`. -/
theorem isUnit_fibQ10 : IsUnit fibQ10 :=
  ⟨⟨fibQ10, fibQ10Inv, fibQ10_mul_fibQ10Inv, fibQ10Inv_mul_fibQ10⟩, rfl⟩

/-- Right multiplication by $Q^{10}$ on $2 \times 2$ blocks over `ZMod 256`, packaged as a
bijection with inverse right multiplication by `fibQ10Inv`. -/
def fibQ10MulEquiv : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod 256)) where
  toFun B := B * fibQ10
  invFun C := C * fibQ10Inv
  left_inv B := by simp [Matrix.mul_assoc]
  right_inv C := by simp [Matrix.mul_assoc]

/-- Forward action of `fibQ10MulEquiv`. -/
@[simp] theorem fibQ10MulEquiv_apply (B : Matrix (Fin 2) (Fin 2) (ZMod 256)) :
    fibQ10MulEquiv B = B * fibQ10 := by rfl

/-- Inverse action of `fibQ10MulEquiv`. -/
@[simp] theorem fibQ10MulEquiv_symm_apply (C : Matrix (Fin 2) (Fin 2) (ZMod 256)) :
    fibQ10MulEquiv.symm C = C * fibQ10Inv := by rfl

/-- Entry formula for right multiplication by `fibQ10`: row `i` only depends on row `i` of `B`. -/
theorem mul_fibQ10_apply (B : Matrix (Fin 2) (Fin 2) (ZMod 256)) (i j : Fin 2) :
    (B * fibQ10) i j = match j with
      | 0 => B i 0 * 89 + B i 1 * 55
      | 1 => B i 0 * 55 + B i 1 * 34 := by
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The constant $2 \times 2$ block whose every entry equals `c : ZMod 256`. -/
def constBlock (c : ZMod 256) : Matrix (Fin 2) (Fin 2) (ZMod 256) :=
  Matrix.of fun _ _ ↦ c

/-- Entry evaluation of `constBlock`. -/
@[simp] theorem constBlock_apply (c : ZMod 256) (i j : Fin 2) : constBlock c i j = c := by rfl

/-- `constBlock 0` is the zero $2 \times 2$ matrix. -/
@[simp] theorem constBlock_zero : constBlock 0 = 0 := by
  ext i j; rfl

/-- Action of $Q^{10}$ on a constant block `constBlock c`: column 0 equals `144 * c` and column 1
equals `89 * c` modulo $256$. -/
theorem constBlock_mul_fibQ10 (c : ZMod 256) (i j : Fin 2) :
    (constBlock c * fibQ10) i j = match j with
      | 0 => 144 * c
      | 1 => 89 * c := by
  rw [mul_fibQ10_apply]
  fin_cases j
  · simp only [constBlock_apply]; ring
  · simp only [constBlock_apply]; ring

/-- On the constant white block (`c = 255 = -1`), right multiplication by $Q^{10}$ produces
$\begin{pmatrix} 112 & 167 \\ 112 & 167 \end{pmatrix} \pmod{256}$. -/
theorem constBlock_255_mul_fibQ10 (i j : Fin 2) :
    (constBlock 255 * fibQ10) i j = match j with
      | 0 => (112 : ZMod 256)
      | 1 => (167 : ZMod 256) := by
  rw [constBlock_mul_fibQ10]
  fin_cases j <;> decide

/-- On the constant mid-gray block (`c = 128`), right multiplication by $Q^{10}$ produces
$\begin{pmatrix} 0 & 128 \\ 0 & 128 \end{pmatrix} \pmod{256}$. -/
theorem constBlock_128_mul_fibQ10 (i j : Fin 2) :
    (constBlock 128 * fibQ10) i j = match j with
      | 0 => (0 : ZMod 256)
      | 1 => (128 : ZMod 256) := by
  rw [constBlock_mul_fibQ10]
  fin_cases j <;> decide

end Papers.arxiv_2312_15280
