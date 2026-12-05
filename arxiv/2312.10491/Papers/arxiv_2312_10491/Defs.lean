module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. Evers, Markus Kontny, "A
   Generalized Representation of Fa\'a di Bruno's Formula Using Multivariate Bell Polynomials",
   arXiv:2312.10491, https://arxiv.org/abs/2312.10491. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.SemiTensorProduct.LexUnfolding
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Multivariate Bell Polynomials and Faà di Bruno's Formula

This module formalizes the foundational objects of Evers and Kontny (`arXiv:2312.10491v1`)
under standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

* `bellMultiIndices`, `bellAlphaCoeff`, `bellFactorList`, `bellFactorOrder`: partition
  multi-index tuples satisfying the Bell sum conditions `\label{Bell-Conditions-uni}`.
* `partialBellPoly`, `partialBellFunc`: univariate partial Bell polynomials `B_{n,k}` and
  `B^g_{n,k}`.
* `vecToCol`, `vecToRow`, `colToVec`, `vecRow`, `flatKronecker`, `kroneckerPow`,
  `rowKroneckerPow`, `colKroneckerPow`: lexicographically flattened Kronecker products and
  powers on `Matrix (Fin r) (Fin c) ℝ` and `EuclideanSpace ℝ (Fin d)`.
* `matrixDeriv`, `derivMatrix`, `matrixDifferential`, `totalDifferential`: Magnus--Neudecker
  row-wise partial derivative operators `\partial F / \partial x'`, higher derivative matrices
  `g_{x^l}`, and iterated differentials `d^n f`.
* `commutationMatrix`, `shuffleMatrix`, `uniformShuffleMatrix`, `symmetrizerMatrix`:
  commutation matrices `K_{m,n}`, D'Angeli--Donno Kronecker shuffle matrices `K^\sigma_r`, and
  Holmquist symmetrizer matrices `S_{n,m}`.
* `mvPartialBellBase`, `mvPartialBellBasePerm`, `mvPartialBellPoly`: multivariate matrix-valued
  partial Bell base polynomials `\tilde{\mathbf{B}}^g_{n,k,j}`, their factor permutations
  `\tilde{\mathbf{B}}^{g,\sigma}_{n,k,j}`, and partial Bell polynomials `\mathbf{B}^g_{n,k}`.

## Source correspondence

* Section 2, Definition 1:
  `bellMultiIndices`, `partialBellPoly`, `partialBellFunc`.
* Section 3, Definition 2 and derivative notation:
  `matrixDeriv`, `derivMatrix`, `totalDifferential`, `mvPartialBellPoly`.
* Section 4, shuffle matrices and Definitions 3--4:
  `commutationMatrix`, `shuffleMatrix`, `mvPartialBellBase`, `mvPartialBellBasePerm`.
* Appendix A and Appendix B, Definition 5:
  `matrixDifferential`, `symmetrizerMatrix`.

## Formalization Notes

* At `(n, k) = (0, 0)`, `partialBellPoly 0 0` is `1` (and `mvPartialBellPoly g x 0 0 = 1`),
  matching the empty-product multinomial sum and required by the `k = 1` recurrences; see
  `README.md#formalization-notes` for details.
* In `bellAlphaCoeff`, the scalar prefactor retains `(l !)^{j_l}` in the denominator, matching
  `\label{Bell-multivariate}`; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_10491

/-! ### Bell Multi-Indices and Univariate Partial Bell Polynomials -/

/-- The finite set of nonnegative integer multi-indices `j : Fin (n + 1 - k) → ℕ` satisfying the
Bell partition conditions `∑ l, j l = k` and `∑ l, (l + 1) * j l = n`. -/
def bellMultiIndices (n k : ℕ) : Finset (Fin (n + 1 - k) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1 - k) ↦ Finset.range (k + 1)).filter fun j ↦
    (∑ l : Fin (n + 1 - k), j l = k) ∧ (∑ l : Fin (n + 1 - k), (l.val + 1) * j l = n)

theorem bellMultiIndices_def (n k : ℕ) :
    bellMultiIndices n k =
      (Fintype.piFinset fun _ : Fin (n + 1 - k) ↦ Finset.range (k + 1)).filter fun j ↦
        (∑ l : Fin (n + 1 - k), j l = k) ∧ (∑ l : Fin (n + 1 - k), (l.val + 1) * j l = n) :=
  rfl

@[simp, grind =]
theorem mem_bellMultiIndices {n k : ℕ} {j : Fin (n + 1 - k) → ℕ} :
    j ∈ bellMultiIndices n k ↔
      (∑ l : Fin (n + 1 - k), j l = k) ∧ (∑ l : Fin (n + 1 - k), (l.val + 1) * j l = n) := by
  simp only [bellMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro ⟨hk, _⟩ l
  have hle : j l ≤ ∑ i : Fin (n + 1 - k), j i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  omega

theorem bellMultiIndices_eq_empty_of_gt {n k : ℕ} (h : n < k) :
    bellMultiIndices n k = ∅ := by
  ext j
  simp only [mem_bellMultiIndices, Finset.notMem_empty, iff_false, not_and]
  intro hk
  have hsum : ∑ l : Fin (n + 1 - k), j l = 0 :=
    Finset.sum_eq_zero fun l _ ↦ absurd l.isLt (by omega)
  omega

theorem bellMultiIndices_succ_zero (n : ℕ) :
    bellMultiIndices (n + 1) 0 = ∅ := by
  ext j
  simp only [mem_bellMultiIndices, Finset.notMem_empty, iff_false, not_and]
  intro hk hn
  have hzero : ∀ l : Fin (n + 1 + 1 - 0), j l = 0 :=
    fun l ↦ (Finset.sum_eq_zero_iff.mp hk) l (Finset.mem_univ l)
  have hsum : ∑ l : Fin (n + 1 + 1 - 0), (l.val + 1) * j l = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [hzero l]
  rw [hsum] at hn
  exact absurd hn (Nat.zero_ne_add_one n)

theorem bellMultiIndices_zero_zero :
    bellMultiIndices 0 0 = {fun _ ↦ 0} := by
  ext j
  rw [mem_bellMultiIndices, Finset.mem_singleton]
  constructor
  · intro ⟨hk, _⟩
    ext i
    exact (Finset.sum_eq_zero_iff.mp hk) i (Finset.mem_univ i)
  · intro hj
    subst hj
    simp

/-- The Bell multinomial coefficient `\alpha_j = n! / \prod_l (j_l! * ((l + 1)!)^{j_l})`. -/
noncomputable def bellAlphaCoeff {m : ℕ} (n : ℕ) (j : Fin m → ℕ) : ℝ :=
  (n.factorial : ℝ) /
    ∏ l : Fin m, ((j l).factorial : ℝ) * (((l.val + 1).factorial : ℝ) ^ j l)

theorem bellAlphaCoeff_def {m : ℕ} (n : ℕ) (j : Fin m → ℕ) :
    bellAlphaCoeff n j =
      (n.factorial : ℝ) /
        ∏ l : Fin m, ((j l).factorial : ℝ) * (((l.val + 1).factorial : ℝ) ^ j l) :=
  rfl

theorem bellAlphaCoeff_pos {m : ℕ} (n : ℕ) (j : Fin m → ℕ) :
    0 < bellAlphaCoeff n j := by
  rw [bellAlphaCoeff]
  refine div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
  refine Finset.prod_pos fun l _ ↦ mul_pos ?_ ?_
  · exact Nat.cast_pos.mpr (Nat.factorial_pos (j l))
  · exact pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos (l.val + 1))) (j l)

/-- Univariate partial Bell polynomial `B_{n,k}(x_1, ..., x_{n-k+1})` evaluated on `x : ℕ → ℝ`
at indices `1, ..., n - k + 1`. -/
noncomputable def partialBellPoly (n k : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ j ∈ bellMultiIndices n k,
    (n.factorial : ℝ) / (∏ l : Fin (n + 1 - k), ((j l).factorial : ℝ)) *
      ∏ l : Fin (n + 1 - k), (x (l.val + 1) / ((l.val + 1).factorial : ℝ)) ^ j l

theorem partialBellPoly_def (n k : ℕ) (x : ℕ → ℝ) :
    partialBellPoly n k x =
      ∑ j ∈ bellMultiIndices n k,
        (n.factorial : ℝ) / (∏ l : Fin (n + 1 - k), ((j l).factorial : ℝ)) *
          ∏ l : Fin (n + 1 - k), (x (l.val + 1) / ((l.val + 1).factorial : ℝ)) ^ j l :=
  rfl

theorem partialBellPoly_eq_sum_bellAlphaCoeff (n k : ℕ) (x : ℕ → ℝ) :
    partialBellPoly n k x =
      ∑ j ∈ bellMultiIndices n k,
        bellAlphaCoeff n j * ∏ l : Fin (n + 1 - k), x (l.val + 1) ^ j l := by
  rw [partialBellPoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bellAlphaCoeff, Finset.prod_mul_distrib]
  simp only [div_pow]
  rw [Finset.prod_div_distrib]
  ring

@[simp]
theorem partialBellPoly_zero_zero (x : ℕ → ℝ) :
    partialBellPoly 0 0 x = 1 := by
  simp [partialBellPoly, bellMultiIndices_zero_zero]

@[simp]
theorem partialBellPoly_of_gt {n k : ℕ} (h : n < k) (x : ℕ → ℝ) :
    partialBellPoly n k x = 0 := by
  simp [partialBellPoly, bellMultiIndices_eq_empty_of_gt h]

@[simp]
theorem partialBellPoly_succ_zero (n : ℕ) (x : ℕ → ℝ) :
    partialBellPoly (n + 1) 0 x = 0 := by
  simp [partialBellPoly, bellMultiIndices_succ_zero]

theorem partialBellPoly_zero_succ (k : ℕ) (x : ℕ → ℝ) :
    partialBellPoly 0 (k + 1) x = 0 :=
  partialBellPoly_of_gt (Nat.zero_lt_succ k) x

/-- Univariate partial Bell polynomial `B^g_{n,k}(x)` over the derivatives of `g : ℝ → ℝ` at `x`. -/
noncomputable def partialBellFunc (g : ℝ → ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  partialBellPoly n k (fun i ↦ iteratedDeriv i g x)

theorem partialBellFunc_def (g : ℝ → ℝ) (n k : ℕ) :
    partialBellFunc g n k = fun x ↦ partialBellPoly n k (fun i ↦ iteratedDeriv i g x) :=
  rfl

@[simp]
theorem partialBellFunc_apply (g : ℝ → ℝ) (n k : ℕ) (x : ℝ) :
    partialBellFunc g n k x = partialBellPoly n k (fun i ↦ iteratedDeriv i g x) :=
  rfl

/-! ### Flattened Kronecker Products and Powers on Finite Matrices -/

/-- Column-matrix view (`d × 1`) of a Euclidean vector in `ℝ^d`. -/
def vecToCol {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ v i

theorem vecToCol_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecToCol v = Matrix.of fun i _ ↦ v i :=
  rfl

@[simp]
theorem vecToCol_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) (j : Fin 1) :
    vecToCol v i j = v i :=
  rfl

/-- Row-matrix view (`1 × d`) of a Euclidean vector in `ℝ^d`. -/
def vecToRow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin 1) (Fin d) ℝ :=
  Matrix.of fun _ i ↦ v i

theorem vecToRow_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    vecToRow v = Matrix.of fun _ i ↦ v i :=
  rfl

@[simp]
theorem vecToRow_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin 1) (j : Fin d) :
    vecToRow v i j = v j :=
  rfl

/-- Euclidean vector view of a `d × 1` column matrix. -/
def colToVec {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ M i 0

theorem colToVec_def {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) :
    colToVec M = WithLp.toLp 2 fun i ↦ M i 0 :=
  rfl

@[simp]
theorem colToVec_apply {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) (i : Fin d) :
    colToVec M i = M i 0 :=
  rfl

@[simp]
theorem colToVec_vecToCol {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    colToVec (vecToCol v) = v := by
  ext i
  rfl

@[simp]
theorem vecToCol_colToVec {d : ℕ} (M : Matrix (Fin d) (Fin 1) ℝ) :
    vecToCol (colToVec M) = M := by
  ext i j
  rw [Subsingleton.elim j 0]
  rfl

/-- Transposed column-stacking row vector `vec(A)'` of size `1 × (c * r)`, built from
`Matrix.vec` via `finProdFinEquiv`. -/
def vecRow {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) : Matrix (Fin 1) (Fin (c * r)) ℝ :=
  Matrix.of fun _ p ↦ A.vec (finProdFinEquiv.symm p)

theorem vecRow_def {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) :
    vecRow A = Matrix.of fun _ p ↦ A.vec (finProdFinEquiv.symm p) :=
  rfl

@[simp]
theorem vecRow_apply {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (z : Fin 1) (p : Fin (c * r)) :
    vecRow A z p = A (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm p).1 :=
  rfl

/-- Lexicographically flattened Kronecker product `A ⊗ B` of sizes `(r₁ * r₂) × (c₁ * c₂)`,
obtained from `Matrix.kronecker` via `finProdFinEquiv`. -/
def flatKronecker {r₁ c₁ r₂ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₂) (Fin c₂) ℝ) : Matrix (Fin (r₁ * r₂)) (Fin (c₁ * c₂)) ℝ :=
  (Matrix.kronecker A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem flatKronecker_def {r₁ c₁ r₂ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₂) (Fin c₂) ℝ) :
    flatKronecker A B =
      (Matrix.kronecker A B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm :=
  rfl

@[simp]
theorem flatKronecker_apply {r₁ c₁ r₂ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₂) (Fin c₂) ℝ) (p : Fin (r₁ * r₂)) (q : Fin (c₁ * c₂)) :
    flatKronecker A B p q =
      A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1 *
        B (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 :=
  rfl

theorem flatKronecker_finProdFinEquiv {r₁ c₁ r₂ c₂ : ℕ} (A : Matrix (Fin r₁) (Fin c₁) ℝ)
    (B : Matrix (Fin r₂) (Fin c₂) ℝ) (i₁ : Fin r₁) (i₂ : Fin r₂) (j₁ : Fin c₁) (j₂ : Fin c₂) :
    flatKronecker A B (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      A i₁ j₁ * B i₂ j₂ := by
  rw [flatKronecker_apply, finProdFinEquiv.symm_apply_apply, finProdFinEquiv.symm_apply_apply]

/-- Lexicographically flattened `k`-fold Kronecker power `A^{\otimes k}` of size `r^k × c^k`,
defined via `Matrix.iteratedLexKronecker`. -/
def kroneckerPow {r c : ℕ} (k : ℕ) (A : Matrix (Fin r) (Fin c) ℝ) :
    Matrix (Fin (r ^ k)) (Fin (c ^ k)) ℝ :=
  (Matrix.iteratedLexKronecker fun _ : Fin k ↦ A).submatrix
    (finCongr (Fin.prod_const k r).symm) (finCongr (Fin.prod_const k c).symm)

theorem kroneckerPow_def {r c : ℕ} (k : ℕ) (A : Matrix (Fin r) (Fin c) ℝ) :
    kroneckerPow k A =
      (Matrix.iteratedLexKronecker fun _ : Fin k ↦ A).submatrix
        (finCongr (Fin.prod_const k r).symm) (finCongr (Fin.prod_const k c).symm) :=
  rfl

/-- Row-vector `k`-fold Kronecker power `D^{\otimes k}` of size `1 × d^k`. -/
def rowKroneckerPow {d : ℕ} (k : ℕ) (D : Matrix (Fin 1) (Fin d) ℝ) :
    Matrix (Fin 1) (Fin (d ^ k)) ℝ :=
  (kroneckerPow k D).submatrix (finCongr (one_pow k).symm) id

theorem rowKroneckerPow_def {d : ℕ} (k : ℕ) (D : Matrix (Fin 1) (Fin d) ℝ) :
    rowKroneckerPow k D = (kroneckerPow k D).submatrix (finCongr (one_pow k).symm) id :=
  rfl

/-- Column-vector `n`-fold Kronecker power `X^{\otimes n}` of size `d^n × 1`. -/
def colKroneckerPow {d : ℕ} (n : ℕ) (X : Matrix (Fin d) (Fin 1) ℝ) :
    Matrix (Fin (d ^ n)) (Fin 1) ℝ :=
  (kroneckerPow n X).submatrix id (finCongr (one_pow n).symm)

theorem colKroneckerPow_def {d : ℕ} (n : ℕ) (X : Matrix (Fin d) (Fin 1) ℝ) :
    colKroneckerPow n X = (kroneckerPow n X).submatrix id (finCongr (one_pow n).symm) :=
  rfl

/-! ### Matrix Derivatives and Iterated Differentials (Section 3 & Appendix A) -/

/-- Magnus--Neudecker matrix derivative `\partial F / \partial x'` of an `s × t` matrix-valued
map `F` on `ℝ^{n_x}`, producing an `s × (t * n_x)` matrix replacing each entry `F_{i,j}` by its
`1 × n_x` gradient row. -/
noncomputable def matrixDeriv {n_x s t : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) : Matrix (Fin s) (Fin (t * n_x)) ℝ :=
  Matrix.of fun i p ↦
    fderiv ℝ (fun z ↦ F z i (finProdFinEquiv.symm p).1) x
      (EuclideanSpace.single (finProdFinEquiv.symm p).2 1)

theorem matrixDeriv_def {n_x s t : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    matrixDeriv F x = Matrix.of fun i p ↦
      fderiv ℝ (fun z ↦ F z i (finProdFinEquiv.symm p).1) x
        (EuclideanSpace.single (finProdFinEquiv.symm p).2 1) :=
  rfl

@[simp]
theorem matrixDeriv_apply {n_x s t : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (i : Fin s) (p : Fin (t * n_x)) :
    matrixDeriv F x i p =
      fderiv ℝ (fun z ↦ F z i (finProdFinEquiv.symm p).1) x
        (EuclideanSpace.single (finProdFinEquiv.symm p).2 1) :=
  rfl

theorem matrixDeriv_finProdFinEquiv {n_x s t : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) (i : Fin s) (j : Fin t) (u : Fin n_x) :
    matrixDeriv F x i (finProdFinEquiv (j, u)) =
      fderiv ℝ (fun z ↦ F z i j) x (EuclideanSpace.single u 1) := by
  rw [matrixDeriv_apply, finProdFinEquiv.symm_apply_apply]

/-- Matrix of `l`-th order partial derivatives `g_{x^l}(x)` of size `n_y × n_x^l`, defined
recursively by `g_{x^0} = g` and `g_{x^{l+1}} = \partial (g_{x^l}) / \partial x'`. -/
noncomputable def derivMatrix {n_x n_y : ℕ} :
    (l : ℕ) → (EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y)) →
      EuclideanSpace ℝ (Fin n_x) → Matrix (Fin n_y) (Fin (n_x ^ l)) ℝ
  | 0, g, x => vecToCol (g x)
  | l + 1, g, x => matrixDeriv (derivMatrix l g) x

@[simp]
theorem derivMatrix_zero {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    derivMatrix 0 g x = vecToCol (g x) :=
  rfl

@[simp]
theorem derivMatrix_succ {n_x n_y : ℕ} (l : ℕ)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    derivMatrix (l + 1) g x = matrixDeriv (derivMatrix l g) x :=
  rfl

/-- Matrix differential `dF(x)(dx) = (\partial F / \partial x')(x) (I_t \otimes dx)`. -/
noncomputable def matrixDifferential {n_x s t : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x dx : EuclideanSpace ℝ (Fin n_x)) : Matrix (Fin s) (Fin t) ℝ :=
  (matrixDeriv F x * flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ) (vecToCol dx)).submatrix
    id (finCongr (mul_one t).symm)

theorem matrixDifferential_def {n_x s t : ℕ}
    (F : EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin t) ℝ)
    (x dx : EuclideanSpace ℝ (Fin n_x)) :
    matrixDifferential F x dx =
      (matrixDeriv F x * flatKronecker (1 : Matrix (Fin t) (Fin t) ℝ) (vecToCol dx)).submatrix
        id (finCongr (mul_one t).symm) :=
  rfl

/-- Iterated vector differential `d^n f(x)(dx)` of size `s × 1`, defined recursively by
`d^0 f(x)(dx) = f(x)` and `d^{n+1} f(x)(dx) = d(z ↦ d^n f(z)(dx))(x)(dx)`. -/
noncomputable def totalDifferential {n_x s : ℕ} :
    (n : ℕ) → (EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s)) →
      EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_x) → Matrix (Fin s) (Fin 1) ℝ
  | 0, f, x, _ => vecToCol (f x)
  | n + 1, f, x, dx => matrixDifferential (fun z ↦ totalDifferential n f z dx) x dx

@[simp]
theorem totalDifferential_zero {n_x s : ℕ}
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s))
    (x dx : EuclideanSpace ℝ (Fin n_x)) :
    totalDifferential 0 f x dx = vecToCol (f x) :=
  rfl

@[simp]
theorem totalDifferential_succ {n_x s : ℕ} (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin s))
    (x dx : EuclideanSpace ℝ (Fin n_x)) :
    totalDifferential (n + 1) f x dx =
      matrixDifferential (fun z ↦ totalDifferential n f z dx) x dx :=
  rfl

/-! ### Commutation, Shuffle, and Symmetrizer Matrices (Section 4 & Appendix B) -/

/-- Flattened Magnus--Neudecker commutation matrix `K_{m,n}` of size `(m * n) × (n * m)`,
obtained from `Matrix.kroneckerComm`. -/
def commutationMatrix (m n : ℕ) : Matrix (Fin (m * n)) (Fin (n * m)) ℝ :=
  (Matrix.kroneckerComm ℝ (Fin m) (Fin n)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

theorem commutationMatrix_def (m n : ℕ) :
    commutationMatrix m n =
      (Matrix.kroneckerComm ℝ (Fin m) (Fin n)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm :=
  rfl

/-- D'Angeli--Donno Kronecker shuffle matrix `K^\sigma_r` defined as the sum of `m`-fold
Kronecker products of elementary matrices
`E^{i_{\sigma^{-1}(s)}, i_s}_{r_{\sigma^{-1}(s)} × r_s}`. -/
def shuffleMatrix {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin (∏ s : Fin m, r (σ.symm s))) (Fin (∏ s : Fin m, r s)) ℝ :=
  ∑ i : (s : Fin m) → Fin (r s),
    Matrix.iteratedLexKronecker fun s : Fin m ↦
      Matrix.single (i (σ.symm s)) (i s) (1 : ℝ)

theorem shuffleMatrix_def {m : ℕ} (r : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    shuffleMatrix r σ =
      ∑ i : (s : Fin m) → Fin (r s),
        Matrix.iteratedLexKronecker fun s : Fin m ↦
          Matrix.single (i (σ.symm s)) (i s) (1 : ℝ) :=
  rfl

/-- Square `n^m × n^m` shuffle matrix for `m` Kronecker factors of uniform dimension `n`. -/
def uniformShuffleMatrix (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin (n ^ m)) (Fin (n ^ m)) ℝ :=
  (shuffleMatrix (fun _ : Fin m ↦ n) σ).submatrix
    (finCongr (Fin.prod_const m n).symm) (finCongr (Fin.prod_const m n).symm)

theorem uniformShuffleMatrix_def (n m : ℕ) (σ : Equiv.Perm (Fin m)) :
    uniformShuffleMatrix n m σ =
      (shuffleMatrix (fun _ : Fin m ↦ n) σ).submatrix
        (finCongr (Fin.prod_const m n).symm) (finCongr (Fin.prod_const m n).symm) :=
  rfl

/-- Holmquist symmetrizer matrix `S_{n,m} = (1 / m!) \sum_{\sigma \in Sym(m)} K^\sigma_{(n,...,n)}`
of size `n^m × n^m`. -/
noncomputable def symmetrizerMatrix (n m : ℕ) : Matrix (Fin (n ^ m)) (Fin (n ^ m)) ℝ :=
  ((m.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), uniformShuffleMatrix n m σ

theorem symmetrizerMatrix_def (n m : ℕ) :
    symmetrizerMatrix n m =
      ((m.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin m), uniformShuffleMatrix n m σ :=
  rfl

/-! ### Multivariate Partial Bell Base Polynomials and Bell Polynomials -/

/-- Ordered list of derivative orders `(1, ..., 1, 2, ..., 2, ..., m, ..., m)` where order
`l + 1` appears `j l` times. -/
def bellFactorList {m : ℕ} (j : Fin m → ℕ) : List ℕ :=
  (List.ofFn fun l : Fin m ↦ List.replicate (j l) (l.val + 1)).flatten

theorem bellFactorList_def {m : ℕ} (j : Fin m → ℕ) :
    bellFactorList j =
      (List.ofFn fun l : Fin m ↦ List.replicate (j l) (l.val + 1)).flatten :=
  rfl

@[simp]
theorem length_bellFactorList {m : ℕ} (j : Fin m → ℕ) :
    (bellFactorList j).length = ∑ l : Fin m, j l := by
  simp [bellFactorList, Function.comp_def, List.sum_ofFn]

@[simp]
theorem sum_bellFactorList {m : ℕ} (j : Fin m → ℕ) :
    (bellFactorList j).sum = ∑ l : Fin m, (l.val + 1) * j l := by
  simp only [bellFactorList, List.sum_flatten, List.map_ofFn, Function.comp_def,
    List.sum_replicate, smul_eq_mul, List.sum_ofFn]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The derivative order `l_s \in \{1, ..., n - k + 1\}` of the `s`-th Kronecker factor
(`s : Fin k`) of a partial Bell base polynomial associated with `j ∈ bellMultiIndices n k`. -/
def bellFactorOrder {n k : ℕ} (j : Fin (n + 1 - k) → ℕ) (hj : j ∈ bellMultiIndices n k)
    (s : Fin k) : ℕ :=
  (bellFactorList j)[s.val]'(by
    rw [length_bellFactorList, (mem_bellMultiIndices.mp hj).1]
    exact s.isLt)

theorem bellFactorOrder_def {n k : ℕ} (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) (s : Fin k) :
    bellFactorOrder j hj s = (bellFactorList j)[s.val]'(by
      rw [length_bellFactorList, (mem_bellMultiIndices.mp hj).1]
      exact s.isLt) :=
  rfl

theorem sum_bellFactorOrder {n k : ℕ} (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) :
    ∑ s : Fin k, bellFactorOrder j hj s = n := by
  have hk : (bellFactorList j).length = k := by
    rw [length_bellFactorList, (mem_bellMultiIndices.mp hj).1]
  have hsum : ∑ s : Fin (bellFactorList j).length, (bellFactorList j)[s.val] =
      (bellFactorList j).sum := by
    conv_rhs => rw [← List.ofFn_getElem (xs := bellFactorList j)]
    rw [List.sum_ofFn]
  calc
    ∑ s : Fin k, bellFactorOrder j hj s
      = ∑ s : Fin (bellFactorList j).length, (bellFactorList j)[s.val] := by
        refine Finset.sum_bij (fun s _ ↦ Fin.cast hk.symm s) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro a _ b _ hab
          exact Fin.ext (by simpa using congrArg Fin.val hab)
        · intro b _
          exact ⟨Fin.cast hk b, Finset.mem_univ _, by ext; simp⟩
        · intro s _
          rfl
    _ = (bellFactorList j).sum := hsum
    _ = n := by rw [sum_bellFactorList, (mem_bellMultiIndices.mp hj).2]

theorem prod_pow_bellFactorOrder {n k : ℕ} (d : ℕ) (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) :
    (∏ s : Fin k, d ^ bellFactorOrder j hj s) = d ^ n := by
  rw [Finset.prod_pow_eq_pow_sum, sum_bellFactorOrder j hj]

theorem prod_pow_bellFactorOrder_perm {n k : ℕ} (d : ℕ) (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) (σ : Equiv.Perm (Fin k)) :
    (∏ s : Fin k, d ^ bellFactorOrder j hj (σ s)) = d ^ n := by
  rw [Finset.prod_pow_eq_pow_sum,
    Equiv.Perm.sum_comp σ Finset.univ (fun s ↦ bellFactorOrder j hj s) (by simp),
    sum_bellFactorOrder j hj]

/-- Partial Bell base polynomial `\tilde{\mathbf{B}}^g_{n,k,j}(x)` of size `n_y^k × n_x^n`. -/
noncomputable def mvPartialBellBase {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (n k : ℕ) (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) :
    Matrix (Fin (n_y ^ k)) (Fin (n_x ^ n)) ℝ :=
  (Matrix.iteratedLexKronecker fun s : Fin k ↦ derivMatrix (bellFactorOrder j hj s) g x).submatrix
    (finCongr (Fin.prod_const k n_y).symm)
    (finCongr (prod_pow_bellFactorOrder n_x j hj).symm)

theorem mvPartialBellBase_def {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (n k : ℕ) (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) :
    mvPartialBellBase g x n k j hj =
      (Matrix.iteratedLexKronecker
        fun s : Fin k ↦ derivMatrix (bellFactorOrder j hj s) g x).submatrix
        (finCongr (Fin.prod_const k n_y).symm)
        (finCongr (prod_pow_bellFactorOrder n_x j hj).symm) :=
  rfl

/-- Permuted partial Bell base polynomial `\tilde{\mathbf{B}}^{g,\sigma}_{n,k,j}(x)` under a
factor permutation `\sigma \in Sym(k)`. -/
noncomputable def mvPartialBellBasePerm {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (n k : ℕ) (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) (σ : Equiv.Perm (Fin k)) :
    Matrix (Fin (n_y ^ k)) (Fin (n_x ^ n)) ℝ :=
  (Matrix.iteratedLexKronecker
    fun s : Fin k ↦ derivMatrix (bellFactorOrder j hj (σ s)) g x).submatrix
    (finCongr (Fin.prod_const k n_y).symm)
    (finCongr (prod_pow_bellFactorOrder_perm n_x j hj σ).symm)

theorem mvPartialBellBasePerm_def {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (n k : ℕ) (j : Fin (n + 1 - k) → ℕ)
    (hj : j ∈ bellMultiIndices n k) (σ : Equiv.Perm (Fin k)) :
    mvPartialBellBasePerm g x n k j hj σ =
      (Matrix.iteratedLexKronecker
        fun s : Fin k ↦ derivMatrix (bellFactorOrder j hj (σ s)) g x).submatrix
        (finCongr (Fin.prod_const k n_y).symm)
        (finCongr (prod_pow_bellFactorOrder_perm n_x j hj σ).symm) :=
  rfl

/-- Multivariate matrix-valued partial Bell polynomial `\mathbf{B}^g_{n,k}(x)` of size
`n_y^k × n_x^n`. -/
noncomputable def mvPartialBellPoly {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (n k : ℕ) :
    Matrix (Fin (n_y ^ k)) (Fin (n_x ^ n)) ℝ :=
  ∑ j ∈ (bellMultiIndices n k).attach,
    bellAlphaCoeff n j.1 • mvPartialBellBase g x n k j.1 j.2

theorem mvPartialBellPoly_def {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) (n k : ℕ) :
    mvPartialBellPoly g x n k =
      ∑ j ∈ (bellMultiIndices n k).attach,
        bellAlphaCoeff n j.1 • mvPartialBellBase g x n k j.1 j.2 :=
  rfl

@[simp]
theorem mvPartialBellPoly_of_gt {n_x n_y n k : ℕ} (h : n < k)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x n k = 0 :=
  Finset.sum_eq_zero fun j _ ↦
    False.elim (by simpa [bellMultiIndices_eq_empty_of_gt h] using j.2)

@[simp]
theorem mvPartialBellPoly_succ_zero {n_x n_y : ℕ} (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x (n + 1) 0 = 0 :=
  Finset.sum_eq_zero fun j _ ↦
    False.elim (by simpa [bellMultiIndices_succ_zero] using j.2)

theorem mvPartialBellPoly_zero_succ {n_x n_y : ℕ} (k : ℕ)
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x 0 (k + 1) = 0 :=
  mvPartialBellPoly_of_gt (Nat.zero_lt_succ k) g x

@[simp]
theorem mvPartialBellPoly_zero_zero {n_x n_y : ℕ}
    (g : EuclideanSpace ℝ (Fin n_x) → EuclideanSpace ℝ (Fin n_y))
    (x : EuclideanSpace ℝ (Fin n_x)) :
    mvPartialBellPoly g x 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [mvPartialBellPoly]
  have hmem : (fun _ : Fin (0 + 1 - 0) ↦ 0) ∈ bellMultiIndices 0 0 := by
    simp [bellMultiIndices_zero_zero]
  have hatt : (bellMultiIndices 0 0).attach = {⟨fun _ ↦ 0, hmem⟩} := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    simpa [bellMultiIndices_zero_zero] using hj
  rw [hatt, Finset.sum_singleton]
  have halpha : bellAlphaCoeff 0 (fun _ : Fin (0 + 1 - 0) ↦ 0) = 1 := by
    change bellAlphaCoeff 0 (fun _ : Fin 1 ↦ 0) = 1
    simp [bellAlphaCoeff]
  rw [halpha, one_smul]
  change mvPartialBellBase g x 0 0 (fun _ ↦ 0) hmem = (1 : Matrix (Fin 1) (Fin 1) ℝ)
  ext (i : Fin 1) (j : Fin 1)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [mvPartialBellBase]

end Papers.arxiv_2312_10491
