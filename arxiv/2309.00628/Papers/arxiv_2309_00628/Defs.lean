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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.Block
public import PaperLib.LinearAlgebra.Matrix.BilinearScheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations: Naive Matrix Multiplication and Quadrant Block Decomposition

This module provides the shared matrix infrastructure and the naive matrix multiplication
algorithm (`Algoritmo 1`, `\label{alg1}`) from Section 2.1 of M. S. O. Poloi and
T. O. Quinelato, *Algoritmos para Multiplicação Matricial* (`arXiv:2309.00628`).

## Main definitions

* `Papers.arxiv_2309_00628.naiveInnerLoop`, `Papers.arxiv_2309_00628.naiveMul`:
  explicit accumulator-loop formulation of Algorithm 1 (`\label{alg1}`) for multiplying
  `m × n` and `n × k` matrices over an arbitrary semiring `R`.
* `Papers.arxiv_2309_00628.naiveMulCount`, `Papers.arxiv_2309_00628.naiveAddCount`,
  `Papers.arxiv_2309_00628.naiveTotalOps`: exact arithmetic operation counts for naive
  matrix multiplication.
* `Papers.arxiv_2309_00628.Quadrants`, `Papers.arxiv_2309_00628.powTwoSuccEquiv`,
  `Papers.arxiv_2309_00628.splitQuadrants`, `Papers.arxiv_2309_00628.joinQuadrants`:
  canonical decomposition of `2 ^ (k + 1) × 2 ^ (k + 1)` matrices into four `2 ^ k × 2 ^ k`
  quadrants.
* `Papers.arxiv_2309_00628.TwoTempState`, `Papers.arxiv_2309_00628.InPlaceResult`,
  `Papers.arxiv_2309_00628.InPlaceState`: register-state structures for the Table 2 and
  Table 3 memory-optimized Winograd schedules.

## Main results

* `Papers.arxiv_2309_00628.naiveMul_eq_mul`: Algorithm 1 computes the exact matrix product
  `A * B` over any semiring `R`.
* `Papers.arxiv_2309_00628.naiveMul_eq_standardScheme`: exact correspondence with
  `Matrix.BilinearMulScheme.standard`.
* `Papers.arxiv_2309_00628.naiveTotalOps_isBigO_cube`: square naive multiplication has
  `O(n ^ 3)` arithmetic complexity.
* `Papers.arxiv_2309_00628.joinQuadrants_mul`: block-matrix multiplication identity for
  quadrant decompositions over arbitrary (possibly noncommutative) rings.
-/

public section

namespace Papers.arxiv_2309_00628

section NaiveMethod

variable {R : Type*}

/-- Inner accumulation loop of Algorithm 1 (`\label{alg1}`), computing the partial dot product
`∑ p < t, A i p * B p j` starting from accumulator `0`. -/
@[expose] def naiveInnerLoop [Semiring R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R)
    (i : Fin m) (j : Fin k) : ∀ t : ℕ, t ≤ n → R
  | 0, _ => 0
  | t + 1, ht =>
      naiveInnerLoop A B i j t (Nat.le_of_succ_le ht) + A i ⟨t, ht⟩ * B ⟨t, ht⟩ j

/-- Algorithm 1 (`\label{alg1}`, `main.tex:93-112`): naive matrix multiplication of an `m × n`
matrix `A` and an `n × k` matrix `B` via the triple loop with inner accumulator `soma`. -/
@[expose] def naiveMul [Semiring R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) : Matrix (Fin m) (Fin k) R :=
  Matrix.of fun i j ↦ naiveInnerLoop A B i j n le_rfl

private lemma naiveInnerLoop_eq_sum_filter [Semiring R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R)
    (i : Fin m) (j : Fin k) :
    ∀ (t : ℕ) (ht : t ≤ n),
      naiveInnerLoop A B i j t ht =
        ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ p.val < t), A i p * B p j
  | 0, _ => by
      simp [naiveInnerLoop]
  | t + 1, ht => by
      rw [naiveInnerLoop, naiveInnerLoop_eq_sum_filter A B i j t (Nat.le_of_succ_le ht)]
      have hset :
          Finset.univ.filter (fun p : Fin n ↦ p.val < t + 1) =
            insert ⟨t, ht⟩ (Finset.univ.filter (fun p : Fin n ↦ p.val < t)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnotmem :
          (⟨t, ht⟩ : Fin n) ∉ Finset.univ.filter (fun p : Fin n ↦ p.val < t) := by
        simp
      rw [hset, Finset.sum_insert hnotmem, add_comm]

/-- Correctness of Algorithm 1 (`\label{alg1}`, `main.tex:87-112`): `naiveMul A B` equals the
standard matrix product `A * B` over any semiring `R`. -/
theorem naiveMul_eq_mul [Semiring R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    naiveMul A B = A * B := by
  ext i j
  simp only [naiveMul, Matrix.of_apply, Matrix.mul_apply]
  rw [naiveInnerLoop_eq_sum_filter A B i j n le_rfl]
  have huniv : Finset.univ.filter (fun p : Fin n ↦ p.val < n) = Finset.univ := by
    ext p
    simp
  rw [huniv]

/-- Algorithm 1 agrees with the canonical schoolbook bilinear scheme
`Matrix.BilinearMulScheme.standard` from `PaperLib.LinearAlgebra.Matrix.BilinearScheme`. -/
theorem naiveMul_eq_standardScheme [Ring R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    naiveMul A B = (Matrix.BilinearMulScheme.standard m n k).eval A B := by
  rw [naiveMul_eq_mul, Matrix.BilinearMulScheme.isExact_standard m n k R A B]

/-- Exact scalar multiplication count of naive multiplication of `m × n` by `n × k` matrices:
`m * n * k`. -/
@[expose] def naiveMulCount (m n k : ℕ) : ℕ :=
  m * n * k

/-- Exact scalar addition count for forming `m * k` inner products of length `n`:
`m * k * (n - 1)`. -/
@[expose] def naiveAddCount (m n k : ℕ) : ℕ :=
  m * k * (n - 1)

/-- Exact total scalar arithmetic operation count (`multiplications + additions`) of naive
multiplication of `m × n` by `n × k` matrices. -/
@[expose] def naiveTotalOps (m n k : ℕ) : ℕ :=
  naiveMulCount m n k + naiveAddCount m n k

/-- For `n ≥ 1`, naive multiplication of `m × n` by `n × k` matrices uses exactly
`2 * m * n * k - m * k` scalar arithmetic operations. -/
theorem naiveTotalOps_eq_two_mul_sub {m n k : ℕ} (hn : 1 ≤ n) :
    naiveTotalOps m n k = 2 * m * n * k - m * k := by
  unfold naiveTotalOps naiveMulCount naiveAddCount
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub : m * k * (r + 1 - 1) = m * k * r := by simp
  rw [hsub]
  have hadd : m * (r + 1) * k + m * k * r + m * k = 2 * m * (r + 1) * k := by ring
  omega

/-- Upper bound `naiveTotalOps m n k ≤ 2 * (m * n * k)` establishing `O(m * n * k)` complexity
(`main.tex:114`). -/
theorem naiveTotalOps_le_two_mul (m n k : ℕ) :
    naiveTotalOps m n k ≤ 2 * (m * n * k) := by
  unfold naiveTotalOps naiveMulCount naiveAddCount
  have h1 : m * k * (n - 1) ≤ m * k * n := Nat.mul_le_mul_left (m * k) (Nat.sub_le n 1)
  have h2 : m * k * n = m * n * k := by ring
  omega

/-- For square `n × n` matrices with `n ≥ 1`, naive multiplication uses `2 * n ^ 3 - n ^ 2`
scalar arithmetic operations. -/
theorem naiveTotalOps_square {n : ℕ} (hn : 1 ≤ n) :
    naiveTotalOps n n n = 2 * n ^ 3 - n ^ 2 := by
  rw [naiveTotalOps_eq_two_mul_sub hn]
  have h1 : 2 * n * n * n = 2 * n ^ 3 := by ring
  have h2 : n * n = n ^ 2 := by ring
  rw [h1, h2]

/-- Asymptotic complexity of rectangular naive matrix multiplication (`main.tex:114`):
`naiveTotalOps m n k = O(m * n * k)` uniformly over all triples `(m, n, k) : ℕ × ℕ × ℕ`. -/
theorem naiveTotalOps_isBigO_rect :
    (fun p : ℕ × ℕ × ℕ ↦ (naiveTotalOps p.1 p.2.1 p.2.2 : ℝ)) =O[⊤]
      (fun p : ℕ × ℕ × ℕ ↦ ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun p ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast naiveTotalOps_le_two_mul p.1 p.2.1 p.2.2

/-- Asymptotic complexity of square naive matrix multiplication (`main.tex:114`):
`naiveTotalOps n n n = O(n ^ 3)`. -/
theorem naiveTotalOps_isBigO_cube :
    (fun n : ℕ ↦ (naiveTotalOps n n n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)]
  have hle : (naiveTotalOps n n n : ℝ) ≤ (2 * (n * n * n) : ℕ) := by
    exact_mod_cast naiveTotalOps_le_two_mul n n n
  push_cast at hle
  linarith [show (n : ℝ) * n * n = (n : ℝ) ^ 3 by ring]

end NaiveMethod

section QuadrantDecomposition

/-- The four quadrant blocks `M₁₁, M₁₂, M₂₁, M₂₂` of a `2 × 2` block matrix over carrier `α`. -/
@[ext]
structure Quadrants (α : Type*) where
  /-- Upper-left quadrant `M₁₁`. -/
  q11 : α
  /-- Upper-right quadrant `M₁₂`. -/
  q12 : α
  /-- Lower-left quadrant `M₂₁`. -/
  q21 : α
  /-- Lower-right quadrant `M₂₂`. -/
  q22 : α

/-- Block multiplication of two `2 × 2` quadrant tuples over an arbitrary ring `α`. -/
@[expose, simps] def Quadrants.mul {α : Type*} [Mul α] [Add α] (A B : Quadrants α) :
    Quadrants α where
  q11 := A.q11 * B.q11 + A.q12 * B.q21
  q12 := A.q11 * B.q12 + A.q12 * B.q22
  q21 := A.q21 * B.q11 + A.q22 * B.q21
  q22 := A.q21 * B.q12 + A.q22 * B.q22

/-- Equivalence between `Fin (2 ^ k) ⊕ Fin (2 ^ k)` and `Fin (2 ^ (k + 1))` splitting rows
and columns into first half (`Sum.inl`) and second half (`Sum.inr`). -/
@[expose] def powTwoSuccEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring : 2 ^ k + 2 ^ k = 2 ^ (k + 1)))

/-- Split a `2 ^ (k + 1) × 2 ^ (k + 1)` matrix into its four `2 ^ k × 2 ^ k` quadrants. -/
@[expose] def splitQuadrants {R : Type*} {k : ℕ}
    (A : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :
    Quadrants (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R) :=
  let B := A.reindex (powTwoSuccEquiv k).symm (powTwoSuccEquiv k).symm
  { q11 := B.toBlocks₁₁
    q12 := B.toBlocks₁₂
    q21 := B.toBlocks₂₁
    q22 := B.toBlocks₂₂ }

/-- Reassemble four `2 ^ k × 2 ^ k` quadrants into a `2 ^ (k + 1) × 2 ^ (k + 1)` matrix. -/
@[expose] def joinQuadrants {R : Type*} {k : ℕ}
    (Q : Quadrants (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)) :
    Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R :=
  (Matrix.fromBlocks Q.q11 Q.q12 Q.q21 Q.q22).reindex (powTwoSuccEquiv k) (powTwoSuccEquiv k)

/-- Splitting and reassembling quadrants recovers the original matrix. -/
@[simp]
theorem joinQuadrants_splitQuadrants {R : Type*} {k : ℕ}
    (A : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :
    joinQuadrants (splitQuadrants A) = A := by
  simp only [joinQuadrants, splitQuadrants, Matrix.fromBlocks_toBlocks]
  ext i j
  simp [Matrix.reindex_apply]

/-- Reassembling and splitting quadrants recovers the original quadrant tuple. -/
@[simp]
theorem splitQuadrants_joinQuadrants {R : Type*} {k : ℕ}
    (Q : Quadrants (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)) :
    splitQuadrants (joinQuadrants Q) = Q := by
  have hre :
      (joinQuadrants Q).reindex (powTwoSuccEquiv k).symm (powTwoSuccEquiv k).symm =
        Matrix.fromBlocks Q.q11 Q.q12 Q.q21 Q.q22 := by
    ext i j
    simp [joinQuadrants, Matrix.reindex_apply]
  ext i j <;> simp [splitQuadrants, hre]

/-- Block matrix multiplication law for quadrant decompositions over any semiring `R`. -/
theorem joinQuadrants_mul {R : Type*} [Semiring R] {k : ℕ}
    (A B : Quadrants (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)) :
    joinQuadrants A * joinQuadrants B = joinQuadrants (A.mul B) := by
  simp only [joinQuadrants, Quadrants.mul]
  have hmul :
      ∀ M N : Matrix (Fin (2 ^ k) ⊕ Fin (2 ^ k)) (Fin (2 ^ k) ⊕ Fin (2 ^ k)) R,
        M.reindex (powTwoSuccEquiv k) (powTwoSuccEquiv k) *
            N.reindex (powTwoSuccEquiv k) (powTwoSuccEquiv k) =
          (M * N).reindex (powTwoSuccEquiv k) (powTwoSuccEquiv k) := by
    intro M N
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Equiv.sum_comp (powTwoSuccEquiv k).symm
      (fun x ↦ M ((powTwoSuccEquiv k).symm i) x * N x ((powTwoSuccEquiv k).symm j))
  rw [hmul, Matrix.fromBlocks_multiply]

/-- Quadrant multiplication of split matrices equals splitting their matrix product. -/
theorem splitQuadrants_mul {R : Type*} [Semiring R] {k : ℕ}
    (A B : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :
    splitQuadrants (A * B) = (splitQuadrants A).mul (splitQuadrants B) := by
  conv_lhs => rw [← joinQuadrants_splitQuadrants A, ← joinQuadrants_splitQuadrants B]
  rw [joinQuadrants_mul, splitQuadrants_joinQuadrants]

/-- View a `2 × 2` matrix `Matrix (Fin 2) (Fin 2) R` as four scalar quadrants. -/
@[expose, simps] def toQuadrants2x2 {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) : Quadrants R where
  q11 := A 0 0
  q12 := A 0 1
  q21 := A 1 0
  q22 := A 1 1

/-- Reassemble four scalars into a `2 × 2` matrix `Matrix (Fin 2) (Fin 2) R`. -/
@[expose] def ofQuadrants2x2 {R : Type*} (Q : Quadrants R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Q.q11
    | 0, 1 => Q.q12
    | 1, 0 => Q.q21
    | 1, 1 => Q.q22

/-- Entry `(0, 0)` of `ofQuadrants2x2 Q`. -/
@[simp]
theorem ofQuadrants2x2_apply_00 {R : Type*} (Q : Quadrants R) :
    ofQuadrants2x2 Q 0 0 = Q.q11 :=
  rfl

/-- Entry `(0, 1)` of `ofQuadrants2x2 Q`. -/
@[simp]
theorem ofQuadrants2x2_apply_01 {R : Type*} (Q : Quadrants R) :
    ofQuadrants2x2 Q 0 1 = Q.q12 :=
  rfl

/-- Entry `(1, 0)` of `ofQuadrants2x2 Q`. -/
@[simp]
theorem ofQuadrants2x2_apply_10 {R : Type*} (Q : Quadrants R) :
    ofQuadrants2x2 Q 1 0 = Q.q21 :=
  rfl

/-- Entry `(1, 1)` of `ofQuadrants2x2 Q`. -/
@[simp]
theorem ofQuadrants2x2_apply_11 {R : Type*} (Q : Quadrants R) :
    ofQuadrants2x2 Q 1 1 = Q.q22 :=
  rfl

/-- `2 × 2` matrix multiplication agrees with `Quadrants.mul` over any semiring `R`. -/
theorem ofQuadrants2x2_mul {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    ofQuadrants2x2 ((toQuadrants2x2 A).mul (toQuadrants2x2 B)) = A * B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

end QuadrantDecomposition

section MemoryStateTypes

/-- Register state for Table 2 (`\label{tabela2}`, `main.tex:432-451`, *Two Temp Winograd*):
read-only input quadrants `a, b`, writable output quadrants `c`, and two temporary buffers
`x, y`. -/
@[ext]
structure TwoTempState (α : Type*) where
  /-- Left input quadrants `A₁₁, A₁₂, A₂₁, A₂₂` (read-only). -/
  a : Quadrants α
  /-- Right input quadrants `B₁₁, B₁₂, B₂₁, B₂₂` (read-only). -/
  b : Quadrants α
  /-- Output quadrants `C₁₁, C₁₂, C₂₁, C₂₂`. -/
  c : Quadrants α
  /-- First temporary quadrant buffer `X`. -/
  x : α
  /-- Second temporary quadrant buffer `Y`. -/
  y : α

/-- Output of a possibly destructive in-place multiplication routine `mulInPlace x y`:
`leftBuf` and `rightBuf` are the post-call contents written back into the two operand slots
(arbitrary, modeling destructive in-place recursion), and `prod` is the computed product. -/
@[ext]
structure InPlaceResult (α : Type*) where
  /-- Post-call contents left in the first operand buffer. -/
  leftBuf : α
  /-- Post-call contents left in the second operand buffer. -/
  rightBuf : α
  /-- Computed product written to the destination buffer. -/
  prod : α

/-- Register state for Table 3 (`\label{tabela3}`, `main.tex:455-474`, *In-Place Winograd*):
only the three quadrant tuples `a`, `b`, `c` with zero auxiliary temporary buffers. -/
@[ext]
structure InPlaceState (α : Type*) where
  /-- Quadrants of `A` (overwritten in-place during execution). -/
  a : Quadrants α
  /-- Quadrants of `B` (overwritten in-place during execution). -/
  b : Quadrants α
  /-- Quadrants of `C` (receive intermediate values and final product `A * B`). -/
  c : Quadrants α

end MemoryStateTypes

end Papers.arxiv_2309_00628
