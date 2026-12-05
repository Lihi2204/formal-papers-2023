module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Minh Nguyen, Iain Weissburg, Haewon
   Jeong, "Coded Computing for Fault-Tolerant Parallel QR Decomposition", arXiv:2311.11943 (v1),
   https://arxiv.org/abs/2311.11943. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StreamingCode.Superregular
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Two-Way Checksum Encoding, Systematic MDS Equivalence, and Block Erasure Recovery

This module formalizes the two-way matrix checksum encoding, Kronecker block checksum generators,
the systematic Maximum Distance Separable (`TauCeti.IsMDS`) submatrix-rank characterization, and
out-of-node multiple-failure block erasure recovery from Quang Minh Nguyen, Iain Weissburg, and
Haewon Jeong, *"Coded Computing for Fault-Tolerant Parallel QR Decomposition"*
(`arXiv:2311.11943v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_11943.topRows`, `botRows`, `leftCols`, `rightCols`,
  `twoWayEncodedBlocks`, `encodedMatrix`, `vertEncodedMatrix`: block slicing and two-way checksum
  matrix encoding.
* `Papers.arxiv_2311_11943.kroneckerVertGen`, `kroneckerHorizGen`, `block2D`,
  `block2D_kroneckerVertGen_mul`, `block2D_mul_kroneckerHorizGen`: Kronecker block checksum
  generators and 2D processor-grid block linear combinations.
* `Papers.arxiv_2311_11943.isTotallyNonsingular_iff_forall_submatrix_rank_eq`,
  `verticalSystematicGen`, `verticalSystematicCode`, `horizontalSystematicGen`,
  `horizontalSystematicCode`, `isMDS_verticalSystematicCode_iff`,
  `isMDS_horizontalSystematicCode_iff`: systematic MDS equivalence with full-rank square
  submatrices.
* `Papers.arxiv_2311_11943.outOfNode_recovery_eq1`, `exists_surviving_checksum_subset`,
  `erasureSubmatrix`, `isUnit_det_erasureSubmatrix`, `outOfNode_block_recovery`,
  `outOfNode_kronecker_block_recovery`, `exists_outOfNode_column_recovery`,
  `outOfNode_recov_index_counterexample`: out-of-node multiple-failure block erasure decoding.

## Source correspondence

* Section 2 (`sysmod.tex:25-42`, `\eqref{eq:encoding}`, `\eqref{tildeG_eq}`):
  `twoWayEncodedBlocks`, `encodedMatrix`, `vertEncodedMatrix`, `kroneckerVertGen`,
  `kroneckerHorizGen`, `block2D`.
* Section 3.2 (`sysmod.tex:121-123`): `isMDS_verticalSystematicCode_iff`,
  `isMDS_horizontalSystematicCode_iff`.
* Section 5.2 (`q_factor_protection.tex:201-204`, `\eqref{checksum_overhead1}`):
  `block2D_kroneckerVertGen_mul`, `block2D_mul_kroneckerHorizGen`.
* Appendix D.5 (`app_in_node.tex:347-358`, `\eqref{recovery_eq1}`, `\eqref{eq:A_recov}`):
  `outOfNode_recovery_eq1`, `erasureSubmatrix`, `outOfNode_block_recovery`,
  `outOfNode_kronecker_block_recovery`, `exists_outOfNode_column_recovery`.

## Formalization Notes

In Appendix D.5 (`app_in_node.tex:356-357`, `\eqref{eq:A_recov}`), the displayed recovery sum
writes $\widetilde{g}_{t, l}$ instead of $\widetilde{g}_{i, l}$ when substituting
`\eqref{recovery_eq1}` ($C_{i, j} - \sum_{l \in \mathcal{A}_{\mathrm{succ}}} \widetilde{g}_{i, l}
A_{l, j}$). `outOfNode_block_recovery` proves the exact recovery identity with
$\widetilde{g}_{i, l}$ (`GvTilde (e i).1 l`), and `outOfNode_recov_index_counterexample` exhibits
a concrete in-bounds counterexample on $(n, p_r, p_c, f) = (16, 4, 4, 2)$ where using
$\widetilde{g}_{t, l}$ fails to recover $A_{t, j}$.
-/

public section

namespace Papers.arxiv_2311_11943

open PaperLib.Matrix
open scoped Matrix Kronecker

/-! ### Block Slicing and Two-Way Checksum Encoding -/

section BlockSlicing

variable {R S : Type*} {n c m d k : ℕ}

/-- Top `n` rows of an `(n + c) × m` matrix, corresponding to the systematic row block. -/
def topRows (M : Matrix (Fin (n + c)) (Fin m) R) : Matrix (Fin n) (Fin m) R :=
  M.submatrix (Fin.castAdd c) id

theorem topRows_def (M : Matrix (Fin (n + c)) (Fin m) R) :
    topRows M = M.submatrix (Fin.castAdd c) id := by rfl

@[simp] theorem topRows_apply (M : Matrix (Fin (n + c)) (Fin m) R) (i : Fin n) (j : Fin m) :
    topRows M i j = M (Fin.castAdd c i) j := by rfl

/-- Bottom `c` rows of an `(n + c) × m` matrix, corresponding to the vertical checksum block. -/
def botRows (M : Matrix (Fin (n + c)) (Fin m) R) : Matrix (Fin c) (Fin m) R :=
  M.submatrix (Fin.natAdd n) id

theorem botRows_def (M : Matrix (Fin (n + c)) (Fin m) R) :
    botRows M = M.submatrix (Fin.natAdd n) id := by rfl

@[simp] theorem botRows_apply (M : Matrix (Fin (n + c)) (Fin m) R) (i : Fin c) (j : Fin m) :
    botRows M i j = M (Fin.natAdd n i) j := by rfl

/-- Left `n` columns of an `m × (n + d)` matrix, corresponding to the systematic column block. -/
def leftCols (M : Matrix (Fin m) (Fin (n + d)) R) : Matrix (Fin m) (Fin n) R :=
  M.submatrix id (Fin.castAdd d)

theorem leftCols_def (M : Matrix (Fin m) (Fin (n + d)) R) :
    leftCols M = M.submatrix id (Fin.castAdd d) := by rfl

@[simp] theorem leftCols_apply (M : Matrix (Fin m) (Fin (n + d)) R) (i : Fin m) (j : Fin n) :
    leftCols M i j = M i (Fin.castAdd d j) := by rfl

/-- Right `d` columns of an `m × (n + d)` matrix, corresponding to the horizontal checksum
block. -/
def rightCols (M : Matrix (Fin m) (Fin (n + d)) R) : Matrix (Fin m) (Fin d) R :=
  M.submatrix id (Fin.natAdd n)

theorem rightCols_def (M : Matrix (Fin m) (Fin (n + d)) R) :
    rightCols M = M.submatrix id (Fin.natAdd n) := by rfl

@[simp] theorem rightCols_apply (M : Matrix (Fin m) (Fin (n + d)) R) (i : Fin m) (j : Fin d) :
    rightCols M i j = M i (Fin.natAdd n j) := by rfl

@[simp] theorem topRows_zero [Zero R] : topRows (0 : Matrix (Fin (n + c)) (Fin m) R) = 0 := by rfl
@[simp] theorem botRows_zero [Zero R] : botRows (0 : Matrix (Fin (n + c)) (Fin m) R) = 0 := by rfl
@[simp] theorem leftCols_zero [Zero R] :
    leftCols (0 : Matrix (Fin m) (Fin (n + d)) R) = 0 := by rfl
@[simp] theorem rightCols_zero [Zero R] :
    rightCols (0 : Matrix (Fin m) (Fin (n + d)) R) = 0 := by rfl

theorem topRows_add [Add R] (M N : Matrix (Fin (n + c)) (Fin m) R) :
    topRows (M + N) = topRows M + topRows N := by rfl
theorem botRows_add [Add R] (M N : Matrix (Fin (n + c)) (Fin m) R) :
    botRows (M + N) = botRows M + botRows N := by rfl
theorem leftCols_add [Add R] (M N : Matrix (Fin m) (Fin (n + d)) R) :
    leftCols (M + N) = leftCols M + leftCols N := by rfl
theorem rightCols_add [Add R] (M N : Matrix (Fin m) (Fin (n + d)) R) :
    rightCols (M + N) = rightCols M + rightCols N := by rfl

theorem topRows_sub [Sub R] (M N : Matrix (Fin (n + c)) (Fin m) R) :
    topRows (M - N) = topRows M - topRows N := by rfl
theorem botRows_sub [Sub R] (M N : Matrix (Fin (n + c)) (Fin m) R) :
    botRows (M - N) = botRows M - botRows N := by rfl
theorem leftCols_sub [Sub R] (M N : Matrix (Fin m) (Fin (n + d)) R) :
    leftCols (M - N) = leftCols M - leftCols N := by rfl
theorem rightCols_sub [Sub R] (M N : Matrix (Fin m) (Fin (n + d)) R) :
    rightCols (M - N) = rightCols M - rightCols N := by rfl

theorem topRows_smul [SMul S R] (a : S) (M : Matrix (Fin (n + c)) (Fin m) R) :
    topRows (a • M) = a • topRows M := by rfl
theorem botRows_smul [SMul S R] (a : S) (M : Matrix (Fin (n + c)) (Fin m) R) :
    botRows (a • M) = a • botRows M := by rfl
theorem leftCols_smul [SMul S R] (a : S) (M : Matrix (Fin m) (Fin (n + d)) R) :
    leftCols (a • M) = a • leftCols M := by rfl
theorem rightCols_smul [SMul S R] (a : S) (M : Matrix (Fin m) (Fin (n + d)) R) :
    rightCols (a • M) = a • rightCols M := by rfl

theorem topRows_mul [Mul R] [AddCommMonoid R] (M : Matrix (Fin (n + c)) (Fin k) R)
    (N : Matrix (Fin k) (Fin m) R) : topRows (M * N) = topRows M * N := by
  ext i j; simp [Matrix.mul_apply]

theorem botRows_mul [Mul R] [AddCommMonoid R] (M : Matrix (Fin (n + c)) (Fin k) R)
    (N : Matrix (Fin k) (Fin m) R) : botRows (M * N) = botRows M * N := by
  ext i j; simp [Matrix.mul_apply]

theorem leftCols_mul [Mul R] [AddCommMonoid R] (M : Matrix (Fin m) (Fin k) R)
    (N : Matrix (Fin k) (Fin (n + d)) R) : leftCols (M * N) = M * leftCols N := by
  ext i j; simp [Matrix.mul_apply]

theorem rightCols_mul [Mul R] [AddCommMonoid R] (M : Matrix (Fin m) (Fin k) R)
    (N : Matrix (Fin k) (Fin (n + d)) R) : rightCols (M * N) = M * rightCols N := by
  ext i j; simp [Matrix.mul_apply]

theorem topRows_leftCols (M : Matrix (Fin (n + c)) (Fin (m + d)) R) :
    topRows (leftCols M) = leftCols (topRows M) := by rfl
theorem topRows_rightCols (M : Matrix (Fin (n + c)) (Fin (m + d)) R) :
    topRows (rightCols M) = rightCols (topRows M) := by rfl
theorem botRows_leftCols (M : Matrix (Fin (n + c)) (Fin (m + d)) R) :
    botRows (leftCols M) = leftCols (botRows M) := by rfl
theorem botRows_rightCols (M : Matrix (Fin (n + c)) (Fin (m + d)) R) :
    botRows (rightCols M) = rightCols (botRows M) := by rfl

/-- Two `(n + c) × m` matrices are equal if their `topRows` and `botRows` agree. -/
theorem eq_of_topRows_eq_and_botRows_eq {M N : Matrix (Fin (n + c)) (Fin m) R}
    (ht : topRows M = topRows N) (hb : botRows M = botRows N) : M = N := by
  ext i j; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i; rcases x with i | i
  · simpa [finSumFinEquiv_apply_left] using congrFun (congrFun ht i) j
  · simpa [finSumFinEquiv_apply_right] using congrFun (congrFun hb i) j

/-- Two `m × (n + d)` matrices are equal if their `leftCols` and `rightCols` agree. -/
theorem eq_of_leftCols_eq_and_rightCols_eq {M N : Matrix (Fin m) (Fin (n + d)) R}
    (hl : leftCols M = leftCols N) (hr : rightCols M = rightCols N) : M = N := by
  ext i j; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j; rcases x with j | j
  · simpa [finSumFinEquiv_apply_left] using congrFun (congrFun hl i) j
  · simpa [finSumFinEquiv_apply_right] using congrFun (congrFun hr i) j

/-- Block inner-dimension decomposition of a product along `leftCols`/`rightCols` and
`topRows`/`botRows`. -/
theorem mul_eq_leftCols_mul_topRows_add_rightCols_mul_botRows [Mul R] [AddCommMonoid R]
    (M : Matrix (Fin m) (Fin (n + c)) R) (N : Matrix (Fin (n + c)) (Fin k) R) :
    M * N = leftCols M * topRows N + rightCols M * botRows N := by
  ext i j
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- Gram-product decomposition of `(n + c)`-tall matrices into `topRows` and `botRows`. -/
theorem transpose_mul_eq_topRows_add_botRows [Mul R] [AddCommMonoid R]
    (M : Matrix (Fin (n + c)) (Fin m) R) (N : Matrix (Fin (n + c)) (Fin k) R) :
    Mᵀ * N = (topRows M)ᵀ * topRows N + (botRows M)ᵀ * botRows N :=
  mul_eq_leftCols_mul_topRows_add_rightCols_mul_botRows Mᵀ N

theorem fromRows_topRows_botRows_reindex (M : Matrix (Fin (n + c)) (Fin m) R) :
    (Matrix.fromRows (topRows M) (botRows M)).reindex finSumFinEquiv (Equiv.refl (Fin m)) =
      M := by
  refine eq_of_topRows_eq_and_botRows_eq ?_ ?_ <;> (ext i j; simp [Matrix.reindex_apply])

theorem fromCols_leftCols_rightCols_reindex (M : Matrix (Fin m) (Fin (n + d)) R) :
    (Matrix.fromCols (leftCols M) (rightCols M)).reindex (Equiv.refl (Fin m)) finSumFinEquiv =
      M := by
  refine eq_of_leftCols_eq_and_rightCols_eq ?_ ?_ <;> (ext i j; simp [Matrix.reindex_apply])

end BlockSlicing

section TwoWayEncoding

/-- Two-way checksum block matrix `[A, A * Gh; Gv * A, Gv * A * Gh]` over sum index types. -/
def twoWayEncodedBlocks {R m n c d : Type*} [Fintype m] [Fintype n] [Semiring R]
    (A : Matrix m n R) (Gv : Matrix c m R) (Gh : Matrix n d R) : Matrix (m ⊕ c) (n ⊕ d) R :=
  Matrix.fromBlocks A (A * Gh) (Gv * A) (Gv * A * Gh)

theorem twoWayEncodedBlocks_def {R m n c d : Type*} [Fintype m] [Fintype n] [Semiring R]
    (A : Matrix m n R) (Gv : Matrix c m R) (Gh : Matrix n d R) :
    twoWayEncodedBlocks A Gv Gh = Matrix.fromBlocks A (A * Gh) (Gv * A) (Gv * A * Gh) := by rfl

/-- Outer-product factorization of `twoWayEncodedBlocks` as `[I; Gv] * A * [I | Gh]`. -/
theorem twoWayEncodedBlocks_eq_fromRows_mul_fromCols {R m n c d : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Semiring R]
    (A : Matrix m n R) (Gv : Matrix c m R) (Gh : Matrix n d R) :
    twoWayEncodedBlocks A Gv Gh =
      Matrix.fromRows (1 : Matrix m m R) Gv * A * Matrix.fromCols (1 : Matrix n n R) Gh := by
  rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  simp [twoWayEncodedBlocks, Matrix.mul_assoc]

variable {R : Type*} [Semiring R] {n c d m : ℕ}

/-- Two-way checksum encoded `(n + c) × (n + d)` matrix reindexed to `Fin` dimensions. -/
def encodedMatrix (A : Matrix (Fin n) (Fin n) R) (Gv : Matrix (Fin c) (Fin n) R)
    (Gh : Matrix (Fin n) (Fin d) R) : Matrix (Fin (n + c)) (Fin (n + d)) R :=
  (twoWayEncodedBlocks A Gv Gh).reindex finSumFinEquiv finSumFinEquiv

theorem encodedMatrix_def (A : Matrix (Fin n) (Fin n) R) (Gv : Matrix (Fin c) (Fin n) R)
    (Gh : Matrix (Fin n) (Fin d) R) :
    encodedMatrix A Gv Gh =
      (twoWayEncodedBlocks A Gv Gh).reindex finSumFinEquiv finSumFinEquiv := by rfl

/-- Vertically checksum-encoded `(n + c) × m` matrix `[A; Gv * A]` reindexed to `Fin (n + c)`. -/
def vertEncodedMatrix (A : Matrix (Fin n) (Fin m) R) (Gv : Matrix (Fin c) (Fin n) R) :
    Matrix (Fin (n + c)) (Fin m) R :=
  (Matrix.fromRows A (Gv * A)).reindex finSumFinEquiv (Equiv.refl (Fin m))

theorem vertEncodedMatrix_def (A : Matrix (Fin n) (Fin m) R) (Gv : Matrix (Fin c) (Fin n) R) :
    vertEncodedMatrix A Gv =
      (Matrix.fromRows A (Gv * A)).reindex finSumFinEquiv (Equiv.refl (Fin m)) := by rfl

@[simp] theorem topRows_vertEncodedMatrix (A : Matrix (Fin n) (Fin m) R)
    (Gv : Matrix (Fin c) (Fin n) R) : topRows (vertEncodedMatrix A Gv) = A := by
  ext i j; simp [vertEncodedMatrix, Matrix.reindex_apply]

@[simp] theorem botRows_vertEncodedMatrix (A : Matrix (Fin n) (Fin m) R)
    (Gv : Matrix (Fin c) (Fin n) R) : botRows (vertEncodedMatrix A Gv) = Gv * A := by
  ext i j; simp [vertEncodedMatrix, Matrix.reindex_apply]

/-- Gram matrix identity `[A; Gv * A]ᵀ * [A; Gv * A] = Aᵀ * (I + Gvᵀ * Gv) * A`. -/
theorem vertEncodedMatrix_transpose_mul_self {S : Type*} [CommSemiring S]
    (A : Matrix (Fin n) (Fin m) S) (Gv : Matrix (Fin c) (Fin n) S) :
    (vertEncodedMatrix A Gv)ᵀ * vertEncodedMatrix A Gv = Aᵀ * (1 + Gvᵀ * Gv) * A := by
  rw [transpose_mul_eq_topRows_add_botRows, topRows_vertEncodedMatrix, botRows_vertEncodedMatrix,
    Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
  simp [Matrix.mul_assoc]

@[simp] theorem topRows_leftCols_encodedMatrix (A : Matrix (Fin n) (Fin n) R)
    (Gv : Matrix (Fin c) (Fin n) R) (Gh : Matrix (Fin n) (Fin d) R) :
    topRows (leftCols (encodedMatrix A Gv Gh)) = A := by
  ext i j; simp [encodedMatrix, twoWayEncodedBlocks, Matrix.reindex_apply]

@[simp] theorem topRows_rightCols_encodedMatrix (A : Matrix (Fin n) (Fin n) R)
    (Gv : Matrix (Fin c) (Fin n) R) (Gh : Matrix (Fin n) (Fin d) R) :
    topRows (rightCols (encodedMatrix A Gv Gh)) = A * Gh := by
  ext i j; simp [encodedMatrix, twoWayEncodedBlocks, Matrix.reindex_apply]

@[simp] theorem botRows_leftCols_encodedMatrix (A : Matrix (Fin n) (Fin n) R)
    (Gv : Matrix (Fin c) (Fin n) R) (Gh : Matrix (Fin n) (Fin d) R) :
    botRows (leftCols (encodedMatrix A Gv Gh)) = Gv * A := by
  ext i j; simp [encodedMatrix, twoWayEncodedBlocks, Matrix.reindex_apply]

@[simp] theorem botRows_rightCols_encodedMatrix (A : Matrix (Fin n) (Fin n) R)
    (Gv : Matrix (Fin c) (Fin n) R) (Gh : Matrix (Fin n) (Fin d) R) :
    botRows (rightCols (encodedMatrix A Gv Gh)) = Gv * A * Gh := by
  ext i j; simp [encodedMatrix, twoWayEncodedBlocks, Matrix.reindex_apply]

/-- Vertical checksum relation on the full encoded matrix: `botRows = Gv * topRows`. -/
theorem botRows_encodedMatrix (A : Matrix (Fin n) (Fin n) R) (Gv : Matrix (Fin c) (Fin n) R)
    (Gh : Matrix (Fin n) (Fin d) R) :
    botRows (encodedMatrix A Gv Gh) = Gv * topRows (encodedMatrix A Gv Gh) := by
  refine eq_of_leftCols_eq_and_rightCols_eq ?_ ?_
  · rw [leftCols_mul, ← botRows_leftCols, ← topRows_leftCols,
      botRows_leftCols_encodedMatrix, topRows_leftCols_encodedMatrix]
  · rw [rightCols_mul, ← botRows_rightCols, ← topRows_rightCols,
      botRows_rightCols_encodedMatrix, topRows_rightCols_encodedMatrix, Matrix.mul_assoc]

/-- Horizontal checksum relation on the full encoded matrix: `rightCols = leftCols * Gh`. -/
theorem rightCols_encodedMatrix (A : Matrix (Fin n) (Fin n) R) (Gv : Matrix (Fin c) (Fin n) R)
    (Gh : Matrix (Fin n) (Fin d) R) :
    rightCols (encodedMatrix A Gv Gh) = leftCols (encodedMatrix A Gv Gh) * Gh := by
  refine eq_of_topRows_eq_and_botRows_eq ?_ ?_
  · rw [topRows_mul, topRows_rightCols_encodedMatrix, topRows_leftCols_encodedMatrix]
  · rw [botRows_mul, botRows_rightCols_encodedMatrix, botRows_leftCols_encodedMatrix]

/-- The systematic column block of `encodedMatrix A Gv Gh` is `vertEncodedMatrix A Gv`. -/
theorem leftCols_encodedMatrix (A : Matrix (Fin n) (Fin n) R) (Gv : Matrix (Fin c) (Fin n) R)
    (Gh : Matrix (Fin n) (Fin d) R) :
    leftCols (encodedMatrix A Gv Gh) = vertEncodedMatrix A Gv := by
  refine eq_of_topRows_eq_and_botRows_eq ?_ ?_
  · rw [topRows_leftCols_encodedMatrix, topRows_vertEncodedMatrix]
  · rw [botRows_leftCols_encodedMatrix, botRows_vertEncodedMatrix]

end TwoWayEncoding

/-! ### Kronecker Block Checksum Generators -/

section KroneckerGenerators

/-- Kronecker vertical checksum generator `GvTilde ⊗ₖ I_b` on a 2D node-block grid. -/
def kroneckerVertGen {R : Type*} [Semiring R] {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) R) (b : ℕ) :
    Matrix (Fin m_r × Fin b) (Fin p_r × Fin b) R :=
  GvTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) R)

theorem kroneckerVertGen_def {R : Type*} [Semiring R] {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) R) (b : ℕ) :
    kroneckerVertGen GvTilde b = GvTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) R) := by rfl

@[simp] theorem kroneckerVertGen_apply {R : Type*} [Semiring R] {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) R) (b : ℕ)
    (i : Fin m_r) (u : Fin b) (t : Fin p_r) (v : Fin b) :
    kroneckerVertGen GvTilde b (i, u) (t, v) = if u = v then GvTilde i t else 0 := by
  simp [kroneckerVertGen, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Kronecker horizontal checksum generator `GhTilde ⊗ₖ I_b` on a 2D node-block grid. -/
def kroneckerHorizGen {R : Type*} [Semiring R] {p_c m_c : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin m_c) R) (b : ℕ) :
    Matrix (Fin p_c × Fin b) (Fin m_c × Fin b) R :=
  GhTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) R)

theorem kroneckerHorizGen_def {R : Type*} [Semiring R] {p_c m_c : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin m_c) R) (b : ℕ) :
    kroneckerHorizGen GhTilde b = GhTilde ⊗ₖ (1 : Matrix (Fin b) (Fin b) R) := by rfl

@[simp] theorem kroneckerHorizGen_apply {R : Type*} [Semiring R] {p_c m_c : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin m_c) R) (b : ℕ)
    (t : Fin p_c) (u : Fin b) (j : Fin m_c) (v : Fin b) :
    kroneckerHorizGen GhTilde b (t, u) (j, v) = if u = v then GhTilde t j else 0 := by
  simp [kroneckerHorizGen, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Transpose swaps vertical and horizontal Kronecker block checksum generators. -/
theorem kroneckerVertGen_transpose {R : Type*} [Semiring R] {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) R) (b : ℕ) :
    (kroneckerVertGen GvTilde b)ᵀ = kroneckerHorizGen GvTildeᵀ b := by
  rw [kroneckerVertGen, kroneckerHorizGen, Matrix.transpose_kronecker, Matrix.transpose_one]

/-- Product of Kronecker block generators factors through the node-level matrix product. -/
theorem kroneckerVertGen_mul_kroneckerHorizGen {R : Type*} [CommSemiring R] {m_r p m_c : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p) R) (GhTilde : Matrix (Fin p) (Fin m_c) R) (b : ℕ) :
    kroneckerVertGen GvTilde b * kroneckerHorizGen GhTilde b =
      (GvTilde * GhTilde) ⊗ₖ (1 : Matrix (Fin b) (Fin b) R) := by
  rw [kroneckerVertGen, kroneckerHorizGen, ← Matrix.mul_kronecker_mul, mul_one]

/-- Extraction of the `(t, j)`-th `b_r × b_c` processor block from a 2D block-distributed
matrix. -/
def block2D {R : Type*} {p_r b_r p_c b_c : ℕ}
    (A : Matrix (Fin p_r × Fin b_r) (Fin p_c × Fin b_c) R)
    (t : Fin p_r) (j : Fin p_c) : Matrix (Fin b_r) (Fin b_c) R :=
  Matrix.of fun u v ↦ A (t, u) (j, v)

theorem block2D_def {R : Type*} {p_r b_r p_c b_c : ℕ}
    (A : Matrix (Fin p_r × Fin b_r) (Fin p_c × Fin b_c) R) (t : Fin p_r) (j : Fin p_c) :
    block2D A t j = Matrix.of fun u v ↦ A (t, u) (j, v) := by rfl

@[simp] theorem block2D_apply {R : Type*} {p_r b_r p_c b_c : ℕ}
    (A : Matrix (Fin p_r × Fin b_r) (Fin p_c × Fin b_c) R)
    (t : Fin p_r) (j : Fin p_c) (u : Fin b_r) (v : Fin b_c) :
    block2D A t j u v = A (t, u) (j, v) := by rfl

/-- Node-level block linear combination identity for vertical Kronecker checksum generation. -/
theorem block2D_kroneckerVertGen_mul {R : Type*} [Semiring R] {m_r p_r p_c b_r b_c : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) R)
    (A : Matrix (Fin p_r × Fin b_r) (Fin p_c × Fin b_c) R) (i : Fin m_r) (j : Fin p_c) :
    block2D (kroneckerVertGen GvTilde b_r * A) i j =
      ∑ t : Fin p_r, GvTilde i t • block2D A t j := by
  ext u v
  rw [block2D_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single u]
  · simp
  · intro w _ hwu; simp [Ne.symm hwu]
  · simp

/-- Node-level block linear combination identity for horizontal Kronecker checksum generation. -/
theorem block2D_mul_kroneckerHorizGen {R : Type*} [CommSemiring R] {p_r p_c m_c b_r b_c : ℕ}
    (A : Matrix (Fin p_r × Fin b_r) (Fin p_c × Fin b_c) R)
    (GhTilde : Matrix (Fin p_c) (Fin m_c) R) (i : Fin p_r) (j : Fin m_c) :
    block2D (A * kroneckerHorizGen GhTilde b_c) i j =
      ∑ t : Fin p_c, GhTilde t j • block2D A i t := by
  ext u v
  rw [block2D_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single v]
  · simp [mul_comm]
  · intro w _ hwv; simp [hwv]
  · simp

end KroneckerGenerators

/-! ### Systematic MDS Submatrix-Rank Equivalence -/

section SystematicMDS

/-- Over a field, a `k × k` matrix has rank `k` if and only if its determinant is a unit. -/
theorem rank_eq_iff_isUnit_det {F : Type*} [Field F] {k : ℕ} (S : Matrix (Fin k) (Fin k) F) :
    S.rank = k ↔ IsUnit S.det := by
  calc S.rank = k ↔ S.rank = Fintype.card (Fin k) := by simp
    _ ↔ Function.Injective S.mulVec := Matrix.rank_eq_card_iff_mulVec_injective S
    _ ↔ IsUnit S := Matrix.mulVec_injective_iff_isUnit
    _ ↔ IsUnit S.det := Matrix.isUnit_iff_isUnit_det S

/-- Over a field, a matrix is totally nonsingular if and only if every `k × k` embedded submatrix
has full rank `k`. -/
theorem isTotallyNonsingular_iff_forall_submatrix_rank_eq {F ι κ : Type*} [Field F]
    (M : Matrix ι κ F) :
    IsTotallyNonsingular M ↔
      ∀ (k : ℕ) (r : Fin k ↪ ι) (c : Fin k ↪ κ), (M.submatrix r c).rank = k := by
  simp_rw [isTotallyNonsingular_def, rank_eq_iff_isUnit_det]

theorem isTotallyNonsingular_neg_iff {R ι κ : Type*} [CommRing R] (M : Matrix ι κ R) :
    IsTotallyNonsingular (-M) ↔ IsTotallyNonsingular M := by
  simp only [isTotallyNonsingular_def]
  refine forall_congr' fun k ↦ forall₂_congr fun r c ↦ ?_
  have hneg : (-M).submatrix r c = -(M.submatrix r c) := rfl
  rw [hneg, Matrix.det_neg, Fintype.card_fin, IsUnit.mul_iff,
    and_iff_right (isUnit_neg_one.pow k)]

/-- Coordinate permutation swapping `[0, p_r) ⊕ [0, m_r)` with `[0, m_r) ⊕ [0, p_r)`. -/
def systematicSwapEquiv (p_r m_r : ℕ) : Fin (p_r + m_r) ≃ Fin (m_r + p_r) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin p_r) (Fin m_r)).trans finSumFinEquiv)

/-- Systematic generator matrix `[I_{p_r} | GvTildeᵀ]` of the vertical checksum code. -/
def verticalSystematicGen {R : Type*} [Semiring R] {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) R) : Matrix (Fin p_r) (Fin (p_r + m_r)) R :=
  (Matrix.fromCols (1 : Matrix (Fin p_r) (Fin p_r) R) GvTildeᵀ).reindex
    (Equiv.refl (Fin p_r)) finSumFinEquiv

theorem verticalSystematicGen_def {R : Type*} [Semiring R] {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) R) :
    verticalSystematicGen GvTilde =
      (Matrix.fromCols (1 : Matrix (Fin p_r) (Fin p_r) R) GvTildeᵀ).reindex
        (Equiv.refl (Fin p_r)) finSumFinEquiv := by rfl

/-- Systematic generator matrix `[I_{p_c} | GhTilde]` of the horizontal checksum code. -/
def horizontalSystematicGen {R : Type*} [Semiring R] {p_c m_c : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin m_c) R) : Matrix (Fin p_c) (Fin (p_c + m_c)) R :=
  (Matrix.fromCols (1 : Matrix (Fin p_c) (Fin p_c) R) GhTilde).reindex
    (Equiv.refl (Fin p_c)) finSumFinEquiv

theorem horizontalSystematicGen_def {R : Type*} [Semiring R] {p_c m_c : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin m_c) R) :
    horizontalSystematicGen GhTilde =
      (Matrix.fromCols (1 : Matrix (Fin p_c) (Fin p_c) R) GhTilde).reindex
        (Equiv.refl (Fin p_c)) finSumFinEquiv := by rfl

theorem horizontalSystematicGen_eq_verticalSystematicGen_transpose {R : Type*} [Semiring R]
    {p_c m_c : ℕ} (GhTilde : Matrix (Fin p_c) (Fin m_c) R) :
    horizontalSystematicGen GhTilde = verticalSystematicGen GhTildeᵀ := by
  simp [horizontalSystematicGen, verticalSystematicGen]

variable {F : Type*} [Field F]

/-- Linear code of length `p_r + m_r` generated by `verticalSystematicGen GvTilde`. -/
def verticalSystematicCode {m_r p_r : ℕ} (GvTilde : Matrix (Fin m_r) (Fin p_r) F) :
    TauCeti.LinearCode F (Fin (p_r + m_r)) :=
  (verticalSystematicGen GvTilde).generatedBy

theorem verticalSystematicCode_def {m_r p_r : ℕ} (GvTilde : Matrix (Fin m_r) (Fin p_r) F) :
    verticalSystematicCode GvTilde = (verticalSystematicGen GvTilde).generatedBy := by rfl

/-- Linear code of length `p_c + m_c` generated by `horizontalSystematicGen GhTilde`. -/
def horizontalSystematicCode {p_c m_c : ℕ} (GhTilde : Matrix (Fin p_c) (Fin m_c) F) :
    TauCeti.LinearCode F (Fin (p_c + m_c)) :=
  (horizontalSystematicGen GhTilde).generatedBy

theorem horizontalSystematicCode_def {p_c m_c : ℕ} (GhTilde : Matrix (Fin p_c) (Fin m_c) F) :
    horizontalSystematicCode GhTilde = (horizontalSystematicGen GhTilde).generatedBy := by rfl

theorem horizontalSystematicCode_eq_verticalSystematicCode_transpose {p_c m_c : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin m_c) F) :
    horizontalSystematicCode GhTilde = verticalSystematicCode GhTildeᵀ := by
  rw [horizontalSystematicCode, verticalSystematicCode,
    horizontalSystematicGen_eq_verticalSystematicGen_transpose]

private lemma fromCols_neg_one_submatrix_eq_systematicParityCheck {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) F) :
    (Matrix.fromCols (-GvTilde) (1 : Matrix (Fin m_r) (Fin m_r) F)).submatrix
        id finSumFinEquiv.symm =
      (systematicParityCheck (-GvTilde)).submatrix id (systematicSwapEquiv p_r m_r) := by
  ext i j; obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective j; rcases x with t | s
  · have hswap : systematicSwapEquiv p_r m_r (finSumFinEquiv (Sum.inl t)) = Fin.natAdd m_r t := by
      simp [systematicSwapEquiv]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, finSumFinEquiv.symm_apply_apply,
      Matrix.fromCols_apply_inl, hswap, systematicParityCheck_apply_ge (-GvTilde) i
        (Nat.le_add_right m_r t.1)]
    simp
  · have hswap : systematicSwapEquiv p_r m_r (finSumFinEquiv (Sum.inr s)) =
        Fin.castAdd p_r s := by simp [systematicSwapEquiv]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, finSumFinEquiv.symm_apply_apply,
      Matrix.fromCols_apply_inr, hswap, systematicParityCheck_apply_lt (-GvTilde) i
        (by simp)]
    simp [Matrix.one_apply, Fin.ext_iff]

/-- Parity-check equivalence: `verticalSystematicCode GvTilde` is the coordinate reindexing of
`(PaperLib.Matrix.systematicParityCheck (-GvTilde)).checkedBy` along
`systematicSwapEquiv p_r m_r`. -/
theorem verticalSystematicCode_eq_reindex_checkedBy {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) F) :
    verticalSystematicCode GvTilde =
      TauCeti.reindex (systematicParityCheck (-GvTilde)).checkedBy
        (systematicSwapEquiv p_r m_r) := by
  rw [verticalSystematicCode, verticalSystematicGen, Matrix.reindex_apply, Equiv.refl_symm,
    show (⇑(Equiv.refl (Fin p_r)) : Fin p_r → Fin p_r) = id from rfl,
    Matrix.generatedBy_one_fromCols_eq_checkedBy_fromCols_neg_transpose_one_submatrix
      GvTildeᵀ finSumFinEquiv.symm,
    Matrix.transpose_transpose, fromCols_neg_one_submatrix_eq_systematicParityCheck,
    Matrix.checkedBy_submatrix_equiv, TauCeti.reindex_def]

@[simp] theorem finrank_verticalSystematicCode {m_r p_r : ℕ}
    (GvTilde : Matrix (Fin m_r) (Fin p_r) F) :
    Module.finrank F (verticalSystematicCode GvTilde) = p_r := by
  rw [verticalSystematicCode_eq_reindex_checkedBy, TauCeti.finrank_reindex,
    finrank_checkedBy_systematicParityCheck]

@[simp] theorem finrank_horizontalSystematicCode {p_c m_c : ℕ}
    (GhTilde : Matrix (Fin p_c) (Fin m_c) F) :
    Module.finrank F (horizontalSystematicCode GhTilde) = p_c := by
  rw [horizontalSystematicCode_eq_verticalSystematicCode_transpose,
    finrank_verticalSystematicCode]

/-- When `0 < p_r`, the vertical systematic code is MDS if and only if `GvTilde` is totally
nonsingular. -/
theorem isMDS_verticalSystematicCode_iff_isTotallyNonsingular [DecidableEq F]
    {m_r p_r : ℕ} (hp : 0 < p_r) (GvTilde : Matrix (Fin m_r) (Fin p_r) F) :
    TauCeti.IsMDS (verticalSystematicCode GvTilde) ↔ IsTotallyNonsingular GvTilde := by
  rw [verticalSystematicCode_eq_reindex_checkedBy, TauCeti.isMDS_reindex_iff,
    isMDS_checkedBy_systematicParityCheck_iff hp, isTotallyNonsingular_neg_iff]

/-- Full-rank submatrix characterization of the MDS property for vertical checksum generators:
for `0 < p_r`, `verticalSystematicCode GvTilde` is MDS if and only if every `k × k` submatrix of
`GvTilde` has rank `k`. -/
theorem isMDS_verticalSystematicCode_iff [DecidableEq F]
    {m_r p_r : ℕ} (hp : 0 < p_r) (GvTilde : Matrix (Fin m_r) (Fin p_r) F) :
    TauCeti.IsMDS (verticalSystematicCode GvTilde) ↔
      ∀ (k : ℕ) (r : Fin k ↪ Fin m_r) (c : Fin k ↪ Fin p_r),
        (GvTilde.submatrix r c).rank = k := by
  rw [isMDS_verticalSystematicCode_iff_isTotallyNonsingular hp,
    isTotallyNonsingular_iff_forall_submatrix_rank_eq]

/-- When `0 < p_c`, the horizontal systematic code is MDS if and only if `GhTilde` is totally
nonsingular. -/
theorem isMDS_horizontalSystematicCode_iff_isTotallyNonsingular [DecidableEq F]
    {p_c m_c : ℕ} (hp : 0 < p_c) (GhTilde : Matrix (Fin p_c) (Fin m_c) F) :
    TauCeti.IsMDS (horizontalSystematicCode GhTilde) ↔ IsTotallyNonsingular GhTilde := by
  rw [horizontalSystematicCode_eq_verticalSystematicCode_transpose,
    isMDS_verticalSystematicCode_iff_isTotallyNonsingular hp,
    isTotallyNonsingular_transpose_iff]

/-- Full-rank submatrix characterization of the MDS property for horizontal checksum generators:
for `0 < p_c`, `horizontalSystematicCode GhTilde` is MDS if and only if every `k × k` submatrix of
`GhTilde` has rank `k`. -/
theorem isMDS_horizontalSystematicCode_iff [DecidableEq F]
    {p_c m_c : ℕ} (hp : 0 < p_c) (GhTilde : Matrix (Fin p_c) (Fin m_c) F) :
    TauCeti.IsMDS (horizontalSystematicCode GhTilde) ↔
      ∀ (k : ℕ) (r : Fin k ↪ Fin p_c) (c : Fin k ↪ Fin m_c),
        (GhTilde.submatrix r c).rank = k := by
  rw [isMDS_horizontalSystematicCode_iff_isTotallyNonsingular hp,
    isTotallyNonsingular_iff_forall_submatrix_rank_eq]

end SystematicMDS

/-! ### Out-of-Node Multiple-Failure Block Erasure Recovery -/

section ErasureRecovery

/-- Separating surviving systematic nodes (`A_failᶜ`) from failed systematic nodes (`A_fail`) in
each checksum equation. -/
theorem outOfNode_recovery_eq1 {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {f p_r : ℕ} (GvTilde : Matrix (Fin f) (Fin p_r) R) (A_blk : Fin p_r → M) (C_blk : Fin f → M)
    (hC : ∀ i : Fin f, C_blk i = ∑ t : Fin p_r, GvTilde i t • A_blk t)
    (A_fail : Finset (Fin p_r)) (i : Fin f) :
    C_blk i - ∑ t ∈ A_failᶜ, GvTilde i t • A_blk t = ∑ t ∈ A_fail, GvTilde i t • A_blk t := by
  rw [hC i, ← Finset.sum_add_sum_compl A_fail (fun t ↦ GvTilde i t • A_blk t),
    add_sub_cancel_right]

/-- Whenever at most `f` total node failures occur across a column of `p_r` systematic nodes and
`f` checksum nodes (`A_fail.card + C_fail.card ≤ f`), there exists a set `C_sub` of surviving
checksum nodes of cardinality equal to `A_fail.card`. -/
theorem exists_surviving_checksum_subset {f p_r : ℕ} (A_fail : Finset (Fin p_r))
    (C_fail : Finset (Fin f)) (hf : A_fail.card + C_fail.card ≤ f) :
    ∃ C_sub : Finset (Fin f), C_sub ⊆ C_failᶜ ∧ C_sub.card = A_fail.card := by
  refine Finset.exists_subset_card_eq ?_
  rw [Finset.card_compl, Fintype.card_fin]
  have hcard : C_fail.card ≤ f := C_fail.card_le_univ.trans_eq (Fintype.card_fin f)
  omega

/-- Square `A_fail × A_fail` erasure-decoding submatrix `Ghat` obtained by pairing `A_fail` with a
set `C_sub` of surviving checksum nodes along `e : A_fail ≃ C_sub`. -/
def erasureSubmatrix {R : Type*} {f p_r : ℕ} (GvTilde : Matrix (Fin f) (Fin p_r) R)
    {A_fail : Finset (Fin p_r)} {C_sub : Finset (Fin f)} (e : A_fail ≃ C_sub) :
    Matrix A_fail A_fail R :=
  Matrix.of fun i t ↦ GvTilde (e i).1 t.1

theorem erasureSubmatrix_def {R : Type*} {f p_r : ℕ} (GvTilde : Matrix (Fin f) (Fin p_r) R)
    {A_fail : Finset (Fin p_r)} {C_sub : Finset (Fin f)} (e : A_fail ≃ C_sub) :
    erasureSubmatrix GvTilde e = Matrix.of fun i t ↦ GvTilde (e i).1 t.1 := by rfl

@[simp] theorem erasureSubmatrix_apply {R : Type*} {f p_r : ℕ}
    (GvTilde : Matrix (Fin f) (Fin p_r) R) {A_fail : Finset (Fin p_r)} {C_sub : Finset (Fin f)}
    (e : A_fail ≃ C_sub) (i t : A_fail) :
    erasureSubmatrix GvTilde e i t = GvTilde (e i).1 t.1 := by rfl

variable {F : Type*} [Field F] {f p_r p_c b_r b_c : ℕ}

/-- When `GvTilde` is totally nonsingular over a field, every square erasure-decoding submatrix
`erasureSubmatrix GvTilde e` has unit determinant (and is therefore invertible). -/
theorem isUnit_det_erasureSubmatrix {GvTilde : Matrix (Fin f) (Fin p_r) F}
    (hMDS : IsTotallyNonsingular GvTilde) {A_fail : Finset (Fin p_r)} {C_sub : Finset (Fin f)}
    (e : A_fail ≃ C_sub) : IsUnit (erasureSubmatrix GvTilde e).det := by
  have hsub : erasureSubmatrix GvTilde e =
      GvTilde.submatrix (e.toEmbedding.trans (Function.Embedding.subtype _))
        (Function.Embedding.subtype _) := rfl
  rw [hsub]
  exact (hMDS.det_submatrix_fintype_ne_zero
    (e.toEmbedding.trans (Function.Embedding.subtype _)) (Function.Embedding.subtype _)).isUnit

/-- Exact linear-combination recovery of every failed data block `A_blk t.1` (`t : A_fail`) from
surviving checksum blocks `C_blk (e i).1` (`i : A_fail`) and surviving systematic blocks
`A_blk l` (`l ∈ A_failᶜ`). -/
theorem outOfNode_block_recovery {GvTilde : Matrix (Fin f) (Fin p_r) F}
    (hMDS : IsTotallyNonsingular GvTilde) (A_blk : Fin p_r → Matrix (Fin b_r) (Fin b_c) F)
    (C_blk : Fin f → Matrix (Fin b_r) (Fin b_c) F)
    (hC : ∀ i : Fin f, C_blk i = ∑ s : Fin p_r, GvTilde i s • A_blk s)
    {A_fail : Finset (Fin p_r)} {C_sub : Finset (Fin f)} (e : A_fail ≃ C_sub) (t : A_fail) :
    let Ghat := erasureSubmatrix GvTilde e
    A_blk t.1 =
      ∑ i : A_fail, Ghat⁻¹ t i • C_blk (e i).1 -
        ∑ l ∈ A_failᶜ, (∑ i : A_fail, Ghat⁻¹ t i * GvTilde (e i).1 l) • A_blk l := by
  intro Ghat
  have hinv : Ghat⁻¹ * Ghat = 1 :=
    Matrix.nonsing_inv_mul Ghat (isUnit_det_erasureSubmatrix hMDS e)
  have hstep1 :
      ∑ i : A_fail, Ghat⁻¹ t i • (C_blk (e i).1 - ∑ l ∈ A_failᶜ, GvTilde (e i).1 l • A_blk l) =
        A_blk t.1 := by
    have hrw : ∀ i : A_fail,
        C_blk (e i).1 - ∑ l ∈ A_failᶜ, GvTilde (e i).1 l • A_blk l =
          ∑ s : A_fail, GvTilde (e i).1 s.1 • A_blk s.1 := fun i ↦ by
      rw [outOfNode_recovery_eq1 GvTilde A_blk C_blk hC A_fail (e i).1,
        ← Finset.sum_coe_sort A_fail]
    simp_rw [hrw, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [smul_smul, ← Finset.sum_smul]
    have hcoeff : ∀ s : A_fail,
        (∑ i : A_fail, Ghat⁻¹ t i * GvTilde (e i).1 s.1) = if t = s then 1 else 0 := fun s ↦ by
      simpa [Ghat, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hinv t) s
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst; simp [Ne.symm hst]
    · simp
  rw [← hstep1]
  simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]

/-- Specialization of `outOfNode_block_recovery` directly to 2D Kronecker-encoded processor grids
`C = kroneckerVertGen GvTilde b_r * A` in any block-column `j : Fin p_c`. -/
theorem outOfNode_kronecker_block_recovery {GvTilde : Matrix (Fin f) (Fin p_r) F}
    (hMDS : IsTotallyNonsingular GvTilde) (A : Matrix (Fin p_r × Fin b_r) (Fin p_c × Fin b_c) F)
    (j : Fin p_c) {A_fail : Finset (Fin p_r)} {C_sub : Finset (Fin f)} (e : A_fail ≃ C_sub)
    (t : A_fail) :
    let Ghat := erasureSubmatrix GvTilde e
    let C := kroneckerVertGen GvTilde b_r * A
    block2D A t.1 j =
      ∑ i : A_fail, Ghat⁻¹ t i • block2D C (e i).1 j -
        ∑ l ∈ A_failᶜ, (∑ i : A_fail, Ghat⁻¹ t i * GvTilde (e i).1 l) • block2D A l j :=
  outOfNode_block_recovery hMDS (fun s ↦ block2D A s j)
    (fun i ↦ block2D (kroneckerVertGen GvTilde b_r * A) i j)
    (fun i ↦ block2D_kroneckerVertGen_mul GvTilde A i j) e t

/-- End-to-end existence of surviving checksum indices and exact recovery of all failed systematic
blocks in a column whenever `A_fail.card + C_fail.card ≤ f`. -/
theorem exists_outOfNode_column_recovery {GvTilde : Matrix (Fin f) (Fin p_r) F}
    (hMDS : IsTotallyNonsingular GvTilde) (A_blk : Fin p_r → Matrix (Fin b_r) (Fin b_c) F)
    (C_blk : Fin f → Matrix (Fin b_r) (Fin b_c) F)
    (hC : ∀ i : Fin f, C_blk i = ∑ s : Fin p_r, GvTilde i s • A_blk s)
    (A_fail : Finset (Fin p_r)) (C_fail : Finset (Fin f)) (hf : A_fail.card + C_fail.card ≤ f) :
    ∃ (C_sub : Finset (Fin f)) (_ : C_sub ⊆ C_failᶜ) (e : A_fail ≃ C_sub),
      let Ghat := erasureSubmatrix GvTilde e
      IsUnit Ghat.det ∧
      ∀ t : A_fail,
        A_blk t.1 =
          ∑ i : A_fail, Ghat⁻¹ t i • C_blk (e i).1 -
            ∑ l ∈ A_failᶜ, (∑ i : A_fail, Ghat⁻¹ t i * GvTilde (e i).1 l) • A_blk l := by
  obtain ⟨C_sub, hsub, hcard⟩ := exists_surviving_checksum_subset A_fail C_fail hf
  let e : A_fail ≃ C_sub := Finset.equivOfCardEq hcard.symm
  exact ⟨C_sub, hsub, e, isUnit_det_erasureSubmatrix hMDS e,
    outOfNode_block_recovery hMDS A_blk C_blk hC e⟩

/-- Concrete `(n, p_r, p_c, f) = (16, 4, 4, 2)` counterexample demonstrating that indexing the
subtracted surviving-block coefficient by `t` instead of `e i` (`GvTilde ⟨t.1, _⟩ l` rather than
`GvTilde (e i).1 l`) fails to recover `A_blk t.1` even when `t.1 < f` is in-bounds and `GvTilde`
is a totally nonsingular post-orthogonalization generator with entries of `Vtilde` in `(0, 1)`. -/
theorem outOfNode_recov_index_counterexample :
    let Vtilde : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (1 / 2 : ℝ) else 1 / 3)
        else (if j = 0 then (1 / 4 : ℝ) else 1 / 5)
    let G₁Tilde : Matrix (Fin 2) (Fin 2) ℝ := -(1 / 2 : ℝ) • (Vtilde * Vtildeᵀ)
    let GvTilde : Matrix (Fin 2) (Fin 4) ℝ :=
      Matrix.of fun i j ↦
        if h : j.1 < 2 then G₁Tilde i ⟨j.1, h⟩ else Vtilde i ⟨j.1 - 2, by omega⟩
    let A_blk : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun s ↦ if s = 2 then 1 else 0
    let C_blk : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun i ↦ ∑ s : Fin 4, GvTilde i s • A_blk s
    let A_fail : Finset (Fin 4) := {0, 1}
    let C_sub : Finset (Fin 2) := {0, 1}
    let e : A_fail ≃ C_sub :=
      { toFun := fun x ↦
          if x.1 = 0 then ⟨0, by simp [C_sub]⟩ else ⟨1, by simp [C_sub]⟩
        invFun := fun y ↦
          if y.1 = 0 then ⟨0, by simp [A_fail]⟩ else ⟨1, by simp [A_fail]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp [A_fail] at hx ⊢
        right_inv := fun ⟨y, hy⟩ ↦ by fin_cases y <;> simp [C_sub] at hy ⊢ }
    let Ghat := erasureSubmatrix GvTilde e
    let t0 : A_fail := ⟨0, by simp [A_fail]⟩
    (∀ i j : Fin 2, 0 < Vtilde i j ∧ Vtilde i j < 1) ∧
    G₁Tilde = -(1 / 2 : ℝ) • (Vtilde * Vtildeᵀ) ∧
    IsTotallyNonsingular GvTilde ∧
    (∑ i : A_fail, Ghat⁻¹ t0 i • C_blk (e i).1 -
      ∑ l ∈ A_failᶜ, (∑ i : A_fail, Ghat⁻¹ t0 i * GvTilde ⟨t0.1.1, by decide⟩ l) • A_blk l) ≠
      A_blk t0.1 := by
  intro Vtilde G₁Tilde GvTilde A_blk C_blk A_fail C_sub e Ghat t0
  have hV_bounds : ∀ i j : Fin 2, 0 < Vtilde i j ∧ Vtilde i j < 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [Vtilde]
  have hG1_00 : G₁Tilde 0 0 = -13 / 72 := by
    simp [G₁Tilde, Matrix.mul_apply, Fin.sum_univ_two, Vtilde]; norm_num
  have hG1_01 : G₁Tilde 0 1 = -23 / 240 := by
    simp [G₁Tilde, Matrix.mul_apply, Fin.sum_univ_two, Vtilde]; norm_num
  have hG1_10 : G₁Tilde 1 0 = -23 / 240 := by
    simp [G₁Tilde, Matrix.mul_apply, Fin.sum_univ_two, Vtilde]; norm_num
  have hG1_11 : G₁Tilde 1 1 = -41 / 800 := by
    simp [G₁Tilde, Matrix.mul_apply, Fin.sum_univ_two, Vtilde]; norm_num
  have hGv00 : GvTilde 0 0 = -13 / 72 := by simp [GvTilde, hG1_00]
  have hGv01 : GvTilde 0 1 = -23 / 240 := by simp [GvTilde, hG1_01]
  have hGv02 : GvTilde 0 2 = 1 / 2 := by simp [GvTilde, Vtilde]
  have hGv03 : GvTilde 0 3 = 1 / 3 := by simp [GvTilde, Vtilde]
  have hGv10 : GvTilde 1 0 = -23 / 240 := by simp [GvTilde, hG1_10]
  have hGv11 : GvTilde 1 1 = -41 / 800 := by simp [GvTilde, hG1_11]
  have hGv12 : GvTilde 1 2 = 1 / 4 := by simp [GvTilde, Vtilde]
  have hGv13 : GvTilde 1 3 = 1 / 5 := by simp [GvTilde, Vtilde]
  have hMDS : IsTotallyNonsingular GvTilde := by
    rw [isTotallyNonsingular_iff]
    intro k r c
    have hk : k ≤ 2 := by simpa using Fintype.card_le_of_embedding r
    interval_cases k
    · simp
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply]
      generalize r 0 = r0; generalize c 0 = c0
      fin_cases r0 <;> fin_cases c0 <;>
        norm_num [hGv00, hGv01, hGv02, hGv03, hGv10, hGv11, hGv12, hGv13]
    · rw [Matrix.det_fin_two]
      have hr01 : r 0 ≠ r 1 := r.injective.ne (by decide)
      have hc01 : c 0 ≠ c 1 := c.injective.ne (by decide)
      simp only [Matrix.submatrix_apply]
      generalize r 0 = r0 at hr01 ⊢
      generalize r 1 = r1 at hr01 ⊢
      generalize c 0 = c0 at hc01 ⊢
      generalize c 1 = c1 at hc01 ⊢
      fin_cases r0 <;> fin_cases r1 <;> try contradiction
      all_goals
        fin_cases c0 <;> fin_cases c1 <;> try contradiction
        all_goals
          norm_num [hGv00, hGv01, hGv02, hGv03, hGv10, hGv11, hGv12, hGv13]
  refine ⟨hV_bounds, rfl, hMDS, ?_⟩
  intro heq
  let f2 : Fin 2 ≃ A_fail :=
    { toFun := fun i ↦ if i = 0 then ⟨0, by simp [A_fail]⟩ else ⟨1, by simp [A_fail]⟩
      invFun := fun x ↦ if x.1 = 0 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp
      right_inv := fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp [A_fail] at hx ⊢ }
  have hinv := Matrix.nonsing_inv_mul Ghat (isUnit_det_erasureSubmatrix hMDS e)
  have hinv0 := congrFun (congrFun hinv t0) (f2 0)
  have hinv1 := congrFun (congrFun hinv t0) (f2 1)
  rw [Matrix.mul_apply, ← f2.sum_comp, Fin.sum_univ_two] at hinv0 hinv1
  have hg00 : Ghat (f2 0) (f2 0) = -13 / 72 := by simp [Ghat, f2, e, hGv00]
  have hg01 : Ghat (f2 0) (f2 1) = -23 / 240 := by simp [Ghat, f2, e, hGv01]
  have hg10 : Ghat (f2 1) (f2 0) = -23 / 240 := by simp [Ghat, f2, e, hGv10]
  have hg11 : Ghat (f2 1) (f2 1) = -41 / 800 := by simp [Ghat, f2, e, hGv11]
  have hone0 : (1 : Matrix A_fail A_fail ℝ) t0 (f2 0) = 1 := by
    rw [Matrix.one_apply]; simp [t0, f2]
  have hone1 : (1 : Matrix A_fail A_fail ℝ) t0 (f2 1) = 0 := by
    rw [Matrix.one_apply]; simp [t0, f2]
  rw [hg00, hg10, hone0] at hinv0
  rw [hg01, hg11, hone1] at hinv1
  have h00 := congrFun (congrFun heq 0) 0
  have hA0 : A_blk t0.1 0 0 = 0 := by simp [A_blk, t0]
  have hcompl : A_failᶜ = {2, 3} := by decide
  rw [hA0, Matrix.sub_apply, hcompl,
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.sum_singleton, ← f2.sum_comp, ← f2.sum_comp, ← f2.sum_comp,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h00
  have hC0 : C_blk (e (f2 0)).1 0 0 = 1 / 2 := by simp [C_blk, A_blk, f2, e, hGv02]
  have hC1 : C_blk (e (f2 1)).1 0 0 = 1 / 4 := by simp [C_blk, A_blk, f2, e, hGv12]
  have hA2 : A_blk 2 0 0 = 1 := by simp [A_blk]
  have hA3 : A_blk 3 0 0 = 0 := by simp [A_blk]
  have hGv02' : GvTilde ⟨t0.1.1, by decide⟩ 2 = 1 / 2 := hGv02
  rw [hC0, hC1, hA2, hA3, hGv02'] at h00
  linarith

end ErasureRecovery

end Papers.arxiv_2311_11943
