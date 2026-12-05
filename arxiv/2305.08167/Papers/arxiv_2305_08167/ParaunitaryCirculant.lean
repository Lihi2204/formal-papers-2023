module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasha Ephremidze, Ilya Spitkovsky, "Random
   Generator of Orthogonal Matrices in Finite Fields", arXiv:2305.08167 (v1),
   https://arxiv.org/abs/2305.08167. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SymmetricLaurent
public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2305_08167.LaurentPrelims

import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Paraunitary Matrix Polynomials and Block Circulant Orthogonal Matrices

This module develops matrix Laurent-polynomial para-conjugation, coefficient matrices, evaluations
at `t = 1` and `t = -1`, paraunitarity, and the orthogonal matrices `W₀ = U(-1)` and block
circulant `W` constructed from a paraunitary polynomial matrix `U(t)`.

## Main declarations

1. **Para-conjugation and coefficient matrices**: `paraConj`, `coeffMatrix`,
   `coeffMatrix_mul_of_isPolyDegLe_left`, `coeffMatrix_mul_of_isPolyDegLe_right`,
   `coeffMatrix_mul_paraConj_of_isPolyDegLe`, `isLaurentNonneg_mul`, `isLaurentNonpos_mul`.
2. **Evaluations at `1` and `-1`**: `evalMatrixOne`, `evalNegOne`, `evalMatrixNegOne`,
   `evalMatrixNegOne_eq_sum_of_isPolyDegLe`, `evalMatrixNegOne_eq_evalMatrixOne_of_char_two`.
3. **Paraunitarity**: `IsParaunitary`, `isParaunitary_iff_paraConj_mul`,
   `evalMatrixOne_isOrthogonal_of_isParaunitary`, `isLaurentNonneg_adjugate`.
4. **Orthogonal matrices `W₀` and `W`**: `evalMatrixNegOne_isOrthogonal`,
   `blockCirculantFirstRow`, `blockCirculantFirstRow_isOrthogonal`, `blockCirculantIndexEquiv`,
   `blockCirculantMatrix`, `blockCirculantMatrix_isOrthogonal`.

## Source correspondence

* `document.tex` (`arXiv:2305.08167v1`):
  * Section 1 (`\label{W1}`, `\label{W0W}`): `evalMatrixNegOne_isOrthogonal`,
    `blockCirculantMatrix`, `blockCirculantMatrix_isOrthogonal`.
  * Section 2 (`\label{Pt}`, `\label{wdtP}`, `\label{AAT}`): `paraConj`, `coeffMatrix`,
    `IsParaunitary`.
  * Section 1 (Remark 1): `evalMatrixNegOne_eq_evalMatrixOne_of_char_two`.
-/

@[expose] public section

open scoped BigOperators LaurentPolynomial Matrix

namespace Papers.arxiv_2305_08167

/-! ### 1. Matrix Laurent polynomials and para-conjugation -/

section MatrixLaurentCommSemiring

variable {α β γ R : Type*} [CommSemiring R]

/-- Para-conjugation of a matrix Laurent polynomial `P(t)`, sending `P(t) = [Pᵢⱼ(t)]` to
`P~(t) = [invert (Pⱼᵢ(t))]`. -/
noncomputable def paraConj (U : Matrix α β (R[T;T⁻¹])) : Matrix β α (R[T;T⁻¹]) :=
  (U.map LaurentPolynomial.invert)ᵀ

/-- Unfolding characterization of `paraConj`. -/
theorem paraConj_def (U : Matrix α β (R[T;T⁻¹])) :
    paraConj U = (U.map LaurentPolynomial.invert)ᵀ :=
  rfl

/-- Entrywise evaluation of `paraConj U`. -/
@[simp, grind =]
theorem paraConj_apply (U : Matrix α β (R[T;T⁻¹])) (i : β) (j : α) :
    paraConj U i j = LaurentPolynomial.invert (U j i) :=
  rfl

/-- Para-conjugate of the zero matrix is zero. -/
@[simp]
theorem paraConj_zero : paraConj (0 : Matrix α β (R[T;T⁻¹])) = 0 := by
  ext i j
  simp

/-- Para-conjugate of the identity matrix is the identity matrix. -/
@[simp]
theorem paraConj_one [DecidableEq α] : paraConj (1 : Matrix α α (R[T;T⁻¹])) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

/-- Para-conjugate distributes over addition. -/
@[simp]
theorem paraConj_add (U V : Matrix α β (R[T;T⁻¹])) :
    paraConj (U + V) = paraConj U + paraConj V := by
  ext i j
  simp

/-- Para-conjugate commutes with scalar multiplication. -/
@[simp]
theorem paraConj_smul (r : R) (U : Matrix α β (R[T;T⁻¹])) :
    paraConj (r • U) = r • paraConj U := by
  ext i j
  simp

/-- Para-conjugate is an involution. -/
@[simp]
theorem paraConj_paraConj (U : Matrix α β (R[T;T⁻¹])) : paraConj (paraConj U) = U := by
  ext i j
  simp [LaurentPolynomial.involutive_invert (U i j)]

/-- Para-conjugate of a constant matrix polynomial is the transpose of the constant matrix. -/
@[simp]
theorem paraConj_C (M : Matrix α β R) :
    paraConj (M.map LaurentPolynomial.C) = Mᵀ.map LaurentPolynomial.C := by
  ext i j
  simp

/-- Para-conjugate of a diagonal matrix polynomial inverts each diagonal entry. -/
@[simp]
theorem paraConj_diagonal [DecidableEq α] (d : α → R[T;T⁻¹]) :
    paraConj (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ LaurentPolynomial.invert (d i)) := by
  ext i j
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Para-conjugate reverses matrix multiplication. -/
theorem paraConj_mul [Fintype β] (U : Matrix α β (R[T;T⁻¹])) (V : Matrix β γ (R[T;T⁻¹])) :
    paraConj (U * V) = paraConj V * paraConj U := by
  ext i j
  simp only [paraConj_apply, Matrix.mul_apply, map_sum, map_mul, mul_comm]

/-- Para-conjugate commutes with reindexing. -/
theorem paraConj_reindex {α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (U : Matrix α β (R[T;T⁻¹])) :
    paraConj (U.reindex e₁ e₂) = (paraConj U).reindex e₂ e₁ := by
  ext i j
  simp

end MatrixLaurentCommSemiring

section MatrixLaurentCommRing

variable {α β R : Type*} [CommRing R]

/-- Para-conjugate commutes with negation. -/
@[simp]
theorem paraConj_neg (U : Matrix α β (R[T;T⁻¹])) : paraConj (-U) = -paraConj U := by
  ext i j
  simp

/-- Para-conjugate distributes over subtraction. -/
@[simp]
theorem paraConj_sub (U V : Matrix α β (R[T;T⁻¹])) :
    paraConj (U - V) = paraConj U - paraConj V := by
  ext i j
  simp

/-- Determinant of `paraConj U` is `invert U.det`. -/
@[simp]
theorem det_paraConj [Fintype α] [DecidableEq α] (U : Matrix α α (R[T;T⁻¹])) :
    (paraConj U).det = LaurentPolynomial.invert U.det := by
  rw [paraConj_def, Matrix.det_transpose]
  simpa using
    (RingHom.map_det (LaurentPolynomial.invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingHom U).symm

end MatrixLaurentCommRing

/-! ### 2. Coefficient matrices and evaluations -/

section CoeffMatrixSemiring

variable {α β γ R : Type*} [Semiring R]

/-- Extract the coefficient matrix at exponent `k : ℤ` from a matrix Laurent polynomial. -/
noncomputable def coeffMatrix (U : Matrix α β (R[T;T⁻¹])) (k : ℤ) : Matrix α β R :=
  U.map fun p ↦ p.coeff k

/-- Unfolding characterization of `coeffMatrix`. -/
theorem coeffMatrix_def (U : Matrix α β (R[T;T⁻¹])) (k : ℤ) :
    coeffMatrix U k = U.map fun p ↦ p.coeff k :=
  rfl

/-- Entrywise evaluation of `coeffMatrix`. -/
@[simp, grind =]
theorem coeffMatrix_apply (U : Matrix α β (R[T;T⁻¹])) (k : ℤ) (i : α) (j : β) :
    coeffMatrix U k i j = (U i j).coeff k :=
  rfl

/-- Coefficient matrix of `0` is `0`. -/
@[simp]
theorem coeffMatrix_zero (k : ℤ) : coeffMatrix (0 : Matrix α β (R[T;T⁻¹])) k = 0 := by
  ext i j
  simp

/-- Coefficient matrix of `1` is `1` at `k = 0` and `0` otherwise. -/
@[simp]
theorem coeffMatrix_one [DecidableEq α] (k : ℤ) :
    coeffMatrix (1 : Matrix α α (R[T;T⁻¹])) k = if k = 0 then 1 else 0 := by
  ext i j
  by_cases hk : k = 0 <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hk, hij]

/-- Coefficient matrix distributes over addition. -/
@[simp]
theorem coeffMatrix_add (U V : Matrix α β (R[T;T⁻¹])) (k : ℤ) :
    coeffMatrix (U + V) k = coeffMatrix U k + coeffMatrix V k := by
  ext i j
  simp

/-- Coefficient matrix commutes with scalar multiplication. -/
@[simp]
theorem coeffMatrix_smul (r : R) (U : Matrix α β (R[T;T⁻¹])) (k : ℤ) :
    coeffMatrix (r • U) k = r • coeffMatrix U k := by
  ext i j
  rw [coeffMatrix_apply, Matrix.smul_apply, Matrix.smul_apply, coeffMatrix_apply,
    LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.coeff_C_mul, smul_eq_mul]

/-- Coefficient matrix commutes with matrix transpose. -/
theorem coeffMatrix_transpose (U : Matrix α β (R[T;T⁻¹])) (k : ℤ) :
    coeffMatrix Uᵀ k = (coeffMatrix U k)ᵀ :=
  rfl

/-- Product coefficient matrix when the left factor has entries in `P⁺_N`. -/
theorem coeffMatrix_mul_of_isPolyDegLe_left [Fintype β] {N : ℕ}
    {U : Matrix α β (R[T;T⁻¹])} (hU : ∀ i j, IsPolyDegLe N (U i j))
    (V : Matrix β γ (R[T;T⁻¹])) (d : ℤ) :
    coeffMatrix (U * V) d =
      ∑ k : Fin (N + 1), coeffMatrix U (k : ℤ) * coeffMatrix V (d - k) := by
  ext i j
  simp only [coeffMatrix_apply, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', Matrix.sum_apply]
  simp_rw [coeff_mul_of_isPolyDegLe_left (hU i _) _ d]
  rw [Finset.sum_comm]

/-- Product coefficient matrix when the right factor has entries in `P⁺_N`. -/
theorem coeffMatrix_mul_of_isPolyDegLe_right [Fintype β] {N : ℕ}
    (U : Matrix α β (R[T;T⁻¹])) {V : Matrix β γ (R[T;T⁻¹])} (hV : ∀ i j, IsPolyDegLe N (V i j))
    (d : ℤ) :
    coeffMatrix (U * V) d =
      ∑ k : Fin (N + 1), coeffMatrix U (d - k) * coeffMatrix V (k : ℤ) := by
  ext i j
  simp only [coeffMatrix_apply, Matrix.mul_apply, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', Matrix.sum_apply]
  simp_rw [coeff_mul_of_isPolyDegLe_right _ (hV _ j) d]
  rw [Finset.sum_comm]

/-- Product of two matrix Laurent polynomials with entries in `P⁺` has entries in `P⁺`. -/
theorem isLaurentNonneg_mul [Fintype β] {U : Matrix α β (R[T;T⁻¹])} {V : Matrix β γ (R[T;T⁻¹])}
    (hU : ∀ i j, IsLaurentNonneg (U i j)) (hV : ∀ i j, IsLaurentNonneg (V i j))
    (i : α) (j : γ) :
    IsLaurentNonneg ((U * V) i j) := by
  rw [Matrix.mul_apply]
  exact IsLaurentNonneg.sum fun b _ ↦ (hU i b).mul (hV b j)

/-- Product of two matrix Laurent polynomials with entries in `P⁻` has entries in `P⁻`. -/
theorem isLaurentNonpos_mul [Fintype β] {U : Matrix α β (R[T;T⁻¹])} {V : Matrix β γ (R[T;T⁻¹])}
    (hU : ∀ i j, IsLaurentNonpos (U i j)) (hV : ∀ i j, IsLaurentNonpos (V i j))
    (i : α) (j : γ) :
    IsLaurentNonpos ((U * V) i j) := by
  rw [Matrix.mul_apply]
  exact IsLaurentNonpos.sum fun b _ ↦ (hU i b).mul (hV b j)

end CoeffMatrixSemiring

section CoeffMatrixRing

variable {α β R : Type*} [Ring R]

/-- Coefficient matrix commutes with negation. -/
@[simp]
theorem coeffMatrix_neg (U : Matrix α β (R[T;T⁻¹])) (k : ℤ) :
    coeffMatrix (-U) k = -coeffMatrix U k := by
  ext i j
  simp

/-- Coefficient matrix distributes over subtraction. -/
@[simp]
theorem coeffMatrix_sub (U V : Matrix α β (R[T;T⁻¹])) (k : ℤ) :
    coeffMatrix (U - V) k = coeffMatrix U k - coeffMatrix V k := by
  ext i j
  simp

end CoeffMatrixRing

section EvalMatrixCommSemiring

variable {α β γ R : Type*} [CommSemiring R]

/-- Coefficient matrix of `paraConj U` at `k` equals `(coeffMatrix U (-k))ᵀ`. -/
theorem coeffMatrix_paraConj (U : Matrix α β (R[T;T⁻¹])) (k : ℤ) :
    coeffMatrix (paraConj U) k = (coeffMatrix U (-k))ᵀ := by
  ext i j
  simp [LaurentPolynomial.invert_apply]

/-- Coefficient matrix of `U * paraConj V` when `V` has entries in `P⁺_N`. -/
theorem coeffMatrix_mul_paraConj_of_isPolyDegLe [Fintype β] {N : ℕ}
    (U : Matrix α β (R[T;T⁻¹])) {V : Matrix γ β (R[T;T⁻¹])} (hV : ∀ i j, IsPolyDegLe N (V i j))
    (d : ℤ) :
    coeffMatrix (U * paraConj V) d =
      ∑ k : Fin (N + 1), coeffMatrix U ((k : ℤ) + d) * (coeffMatrix V (k : ℤ))ᵀ := by
  ext i j
  simp only [coeffMatrix_apply, Matrix.mul_apply, paraConj_apply, AddMonoidAlgebra.coeff_sum,
    Finset.sum_apply', Matrix.sum_apply, Matrix.transpose_apply]
  simp_rw [coeff_mul_invert_of_isPolyDegLe_right _ (hV j _) d]
  rw [Finset.sum_comm]

/-- Evaluation of a matrix Laurent polynomial `U(t)` at `t = 1`. -/
noncomputable def evalMatrixOne (U : Matrix α β (R[T;T⁻¹])) : Matrix α β R :=
  U.map LaurentPolynomial.evalOne

/-- Unfolding characterization of `evalMatrixOne`. -/
theorem evalMatrixOne_def (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixOne U = U.map LaurentPolynomial.evalOne :=
  rfl

/-- Entrywise evaluation of `evalMatrixOne`. -/
@[simp, grind =]
theorem evalMatrixOne_apply (U : Matrix α β (R[T;T⁻¹])) (i : α) (j : β) :
    evalMatrixOne U i j = (U i j).evalOne :=
  rfl

/-- Evaluation at `t = 1` sends `0` to `0`. -/
@[simp]
theorem evalMatrixOne_zero : evalMatrixOne (0 : Matrix α β (R[T;T⁻¹])) = 0 := by
  ext i j
  simp

/-- Evaluation at `t = 1` sends `1` to `1`. -/
@[simp]
theorem evalMatrixOne_one [DecidableEq α] :
    evalMatrixOne (1 : Matrix α α (R[T;T⁻¹])) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Evaluation at `t = 1` distributes over addition. -/
@[simp]
theorem evalMatrixOne_add (U V : Matrix α β (R[T;T⁻¹])) :
    evalMatrixOne (U + V) = evalMatrixOne U + evalMatrixOne V := by
  ext i j
  simp

/-- Evaluation at `t = 1` commutes with scalar multiplication. -/
@[simp]
theorem evalMatrixOne_smul (r : R) (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixOne (r • U) = r • evalMatrixOne U := by
  ext i j
  simp

/-- Evaluation at `t = 1` fixes constant matrices. -/
@[simp]
theorem evalMatrixOne_C (M : Matrix α β R) :
    evalMatrixOne (M.map LaurentPolynomial.C) = M := by
  ext i j
  simp

/-- Evaluation at `t = 1` preserves matrix multiplication. -/
theorem evalMatrixOne_mul [Fintype β] (U : Matrix α β (R[T;T⁻¹])) (V : Matrix β γ (R[T;T⁻¹])) :
    evalMatrixOne (U * V) = evalMatrixOne U * evalMatrixOne V := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Evaluation at `t = 1` commutes with transpose. -/
theorem evalMatrixOne_transpose (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixOne Uᵀ = (evalMatrixOne U)ᵀ :=
  rfl

/-- Evaluation at `t = 1` turns para-conjugation into matrix transpose. -/
@[simp]
theorem evalMatrixOne_paraConj (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixOne (paraConj U) = (evalMatrixOne U)ᵀ := by
  ext i j
  simp

/-- Evaluation at `t = 1` of a polynomial matrix in `P⁺_N` is the sum of its coefficient
matrices. -/
theorem evalMatrixOne_eq_sum_fin_of_isPolyDegLe {N : ℕ} {U : Matrix α β (R[T;T⁻¹])}
    (hU : ∀ i j, IsPolyDegLe N (U i j)) :
    evalMatrixOne U = ∑ k : Fin (N + 1), coeffMatrix U (k : ℤ) := by
  ext i j
  rw [evalMatrixOne_apply, evalOne_eq_sum_fin_of_isPolyDegLe (hU i j)]
  simp only [Matrix.sum_apply, coeffMatrix_apply]

/-- Evaluation at `t = 1` commutes with reindexing. -/
theorem evalMatrixOne_reindex {α' β' : Type*} (e₁ : α ≃ α') (e₂ : β ≃ β')
    (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixOne (U.reindex e₁ e₂) = (evalMatrixOne U).reindex e₁ e₂ := by
  ext i j
  simp

/-- Evaluation at `t = 1` commutes with determinant over a commutative ring. -/
theorem det_evalMatrixOne {R' : Type*} [CommRing R'] [Fintype α] [DecidableEq α]
    (U : Matrix α α (R'[T;T⁻¹])) :
    (evalMatrixOne U).det = LaurentPolynomial.evalOne U.det := by
  simpa [evalMatrixOne_def] using
    (RingHom.map_det (LaurentPolynomial.evalOne : R'[T;T⁻¹] →+* R') U).symm

end EvalMatrixCommSemiring

section EvalNegOneCommRing

variable {α β γ R : Type*} [CommRing R]

/-- Evaluation of a Laurent polynomial `p : R[T;T⁻¹]` at `T = -1`. -/
noncomputable def evalNegOne : R[T;T⁻¹] →+* R :=
  LaurentPolynomial.eval₂ (RingHom.id R) (-1 : Rˣ)

/-- Unfolding characterization of `evalNegOne`. -/
theorem evalNegOne_def :
    (evalNegOne (R := R) : R[T;T⁻¹] →+* R) = LaurentPolynomial.eval₂ (RingHom.id R) (-1 : Rˣ) :=
  rfl

/-- Applying `evalNegOne` to `p : R[T;T⁻¹]`. -/
theorem evalNegOne_apply (p : R[T;T⁻¹]) :
    evalNegOne p = LaurentPolynomial.eval₂ (RingHom.id R) (-1 : Rˣ) p :=
  rfl

/-- Evaluating a constant Laurent polynomial `C r` at `T = -1` yields `r`. -/
@[simp, grind =]
theorem evalNegOne_C (r : R) : evalNegOne (LaurentPolynomial.C r) = r := by
  rw [evalNegOne_apply, LaurentPolynomial.eval₂_C, RingHom.id_apply]

/-- Evaluating a monomial `T k` at `T = -1` yields the unit power `((-1 : Rˣ) ^ k : R)`. -/
theorem evalNegOne_T (k : ℤ) :
    evalNegOne (LaurentPolynomial.T k : R[T;T⁻¹]) = (((-1 : Rˣ) ^ k : Rˣ) : R) := by
  rw [evalNegOne_apply, LaurentPolynomial.eval₂_T]

/-- Evaluating a nonnegative monomial `T (k : ℕ)` at `T = -1` yields `(-1 : R) ^ k`. -/
@[simp, grind =]
theorem evalNegOne_T_natCast (k : ℕ) :
    evalNegOne (LaurentPolynomial.T (k : ℤ) : R[T;T⁻¹]) = (-1 : R) ^ k := by
  rw [evalNegOne_T, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- Evaluating a nonpositive monomial `T (-(k : ℤ))` at `T = -1` yields `(-1 : R) ^ k`. -/
@[simp, grind =]
theorem evalNegOne_T_neg_natCast (k : ℕ) :
    evalNegOne (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) = (-1 : R) ^ k := by
  have hinv : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := Units.ext (by simp)
  rw [evalNegOne_T, zpow_neg, zpow_natCast, ← inv_pow, hinv, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

/-- Evaluating `invert p` at `T = -1` equals `evalNegOne p`. -/
@[simp, grind =]
theorem evalNegOne_invert (p : R[T;T⁻¹]) :
    evalNegOne (LaurentPolynomial.invert p) = evalNegOne p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T n r =>
    have hinv : (-1 : Rˣ)⁻¹ = (-1 : Rˣ) := Units.ext (by simp)
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, evalNegOne_C,
      evalNegOne_T, zpow_neg, ← inv_zpow, hinv]

/-- Evaluating `q.toLaurent` at `T = -1` equals `q.eval (-1)`. -/
@[simp, grind =]
theorem evalNegOne_toLaurent (q : Polynomial R) : evalNegOne q.toLaurent = q.eval (-1) := by
  rw [evalNegOne_apply, LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
    Units.val_neg, Units.val_one]

/-- Evaluation of an element of `P⁺_N` at `T = -1` as an alternating sum of coefficients. -/
theorem evalNegOne_eq_sum_fin_of_isPolyDegLe {N : ℕ} {p : R[T;T⁻¹]} (hp : IsPolyDegLe N p) :
    evalNegOne p = ∑ k : Fin (N + 1), p.coeff (k : ℤ) * (-1 : R) ^ (k : ℕ) := by
  conv_lhs => rw [eq_sum_fin_of_isPolyDegLe hp]
  simp [map_sum, map_mul]

/-- Evaluation of a matrix Laurent polynomial `U(t)` at `t = -1`. -/
noncomputable def evalMatrixNegOne (U : Matrix α β (R[T;T⁻¹])) : Matrix α β R :=
  U.map evalNegOne

/-- Unfolding characterization of `evalMatrixNegOne`. -/
theorem evalMatrixNegOne_def (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne U = U.map evalNegOne :=
  rfl

/-- Entrywise evaluation of `evalMatrixNegOne`. -/
@[simp, grind =]
theorem evalMatrixNegOne_apply (U : Matrix α β (R[T;T⁻¹])) (i : α) (j : β) :
    evalMatrixNegOne U i j = evalNegOne (U i j) :=
  rfl

/-- Evaluation at `t = -1` sends `0` to `0`. -/
@[simp]
theorem evalMatrixNegOne_zero : evalMatrixNegOne (0 : Matrix α β (R[T;T⁻¹])) = 0 := by
  ext i j
  simp

/-- Evaluation at `t = -1` sends `1` to `1`. -/
@[simp]
theorem evalMatrixNegOne_one [DecidableEq α] :
    evalMatrixNegOne (1 : Matrix α α (R[T;T⁻¹])) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Evaluation at `t = -1` distributes over addition. -/
@[simp]
theorem evalMatrixNegOne_add (U V : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne (U + V) = evalMatrixNegOne U + evalMatrixNegOne V := by
  ext i j
  simp

/-- Evaluation at `t = -1` commutes with negation. -/
@[simp]
theorem evalMatrixNegOne_neg (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne (-U) = -evalMatrixNegOne U := by
  ext i j
  simp

/-- Evaluation at `t = -1` distributes over subtraction. -/
@[simp]
theorem evalMatrixNegOne_sub (U V : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne (U - V) = evalMatrixNegOne U - evalMatrixNegOne V := by
  ext i j
  simp

/-- Evaluation at `t = -1` commutes with scalar multiplication. -/
@[simp]
theorem evalMatrixNegOne_smul (r : R) (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne (r • U) = r • evalMatrixNegOne U := by
  ext i j
  rw [evalMatrixNegOne_apply, Matrix.smul_apply, Matrix.smul_apply, evalMatrixNegOne_apply,
    LaurentPolynomial.smul_eq_C_mul, map_mul, evalNegOne_C, smul_eq_mul]

/-- Evaluation at `t = -1` preserves matrix multiplication. -/
theorem evalMatrixNegOne_mul [Fintype β] (U : Matrix α β (R[T;T⁻¹]))
    (V : Matrix β γ (R[T;T⁻¹])) :
    evalMatrixNegOne (U * V) = evalMatrixNegOne U * evalMatrixNegOne V := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- Evaluation at `t = -1` commutes with transpose. -/
theorem evalMatrixNegOne_transpose (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne Uᵀ = (evalMatrixNegOne U)ᵀ :=
  rfl

/-- Evaluation at `t = -1` turns para-conjugation into matrix transpose. -/
@[simp]
theorem evalMatrixNegOne_paraConj (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne (paraConj U) = (evalMatrixNegOne U)ᵀ := by
  ext i j
  simp

/-- Alternating-sum formula `W₀ = U₀ - U₁ + U₂ - ... + (-1)^N U_N` for `U` in `P⁺_N`. -/
theorem evalMatrixNegOne_eq_sum_of_isPolyDegLe {N : ℕ} {U : Matrix α β (R[T;T⁻¹])}
    (hU : ∀ i j, IsPolyDegLe N (U i j)) :
    evalMatrixNegOne U = ∑ k : Fin (N + 1), (-1 : R) ^ (k : ℕ) • coeffMatrix U (k : ℤ) := by
  ext i j
  rw [evalMatrixNegOne_apply, evalNegOne_eq_sum_fin_of_isPolyDegLe (hU i j), Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm, coeffMatrix_apply]

/-- Evaluation at `t = -1` commutes with determinant. -/
theorem det_evalMatrixNegOne [Fintype α] [DecidableEq α] (U : Matrix α α (R[T;T⁻¹])) :
    (evalMatrixNegOne U).det = evalNegOne U.det := by
  simpa [evalMatrixNegOne_def] using (RingHom.map_det (evalNegOne : R[T;T⁻¹] →+* R) U).symm

/-- Over a ring of characteristic `2`, evaluation at `-1` coincides with evaluation at `1`. -/
theorem evalMatrixNegOne_eq_evalMatrixOne_of_char_two [CharP R 2] (U : Matrix α β (R[T;T⁻¹])) :
    evalMatrixNegOne U = evalMatrixOne U := by
  ext i j
  have hneg : (-1 : R) = 1 := CharTwo.neg_eq 1
  have hu : (-1 : Rˣ) = 1 := Units.ext hneg
  rw [evalMatrixNegOne_apply, evalNegOne_apply, hu, evalMatrixOne_apply,
    LaurentPolynomial.evalOne_apply]

end EvalNegOneCommRing

/-! ### 3. Paraunitary matrix polynomials -/

section Paraunitary

/-- A square matrix Laurent polynomial `U(t)` is paraunitary when `U(t) * U~(t) = I`. -/
def IsParaunitary {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (U : Matrix α α (R[T;T⁻¹])) : Prop :=
  U * paraConj U = 1

/-- Unfolding characterization of `IsParaunitary`. -/
theorem isParaunitary_def {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (U : Matrix α α (R[T;T⁻¹])) : IsParaunitary U ↔ U * paraConj U = 1 :=
  Iff.rfl

/-- A matrix Laurent polynomial `U` is paraunitary iff `U * paraConj U = 1`. -/
@[simp, grind =]
theorem isParaunitary_iff {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    {U : Matrix α α (R[T;T⁻¹])} : IsParaunitary U ↔ U * paraConj U = 1 :=
  Iff.rfl

/-- The identity matrix is paraunitary. -/
theorem isParaunitary_one {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R] :
    IsParaunitary (1 : Matrix α α (R[T;T⁻¹])) := by
  rw [isParaunitary_iff, paraConj_one, Matrix.mul_one]

/-- Reindexing preserves paraunitarity. -/
theorem isParaunitary_reindex {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommSemiring R] (e : α ≃ β) {U : Matrix α α (R[T;T⁻¹])} :
    IsParaunitary (U.reindex e e) ↔ IsParaunitary U := by
  rw [isParaunitary_iff, isParaunitary_iff, paraConj_reindex]
  have hmul : (U.reindex e e) * (paraConj U).reindex e e = (U * paraConj U).reindex e e := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rfl
  rw [hmul, ← Matrix.submatrix_one_equiv e.symm, ← Matrix.reindex_apply e e 1]
  exact (Matrix.reindex e e).injective.eq_iff

section ParaunitaryCommRing

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- Over a commutative ring, `U * paraConj U = 1` iff `paraConj U * U = 1`. -/
theorem isParaunitary_iff_paraConj_mul {U : Matrix α α (R[T;T⁻¹])} :
    IsParaunitary U ↔ paraConj U * U = 1 := by
  rw [isParaunitary_iff, _root_.mul_eq_one_comm]

/-- Left para-conjugate inverse identity `paraConj U * U = 1` for paraunitary `U`. -/
theorem IsParaunitary.paraConj_mul_self {U : Matrix α α (R[T;T⁻¹])} (hU : IsParaunitary U) :
    paraConj U * U = 1 :=
  isParaunitary_iff_paraConj_mul.mp hU

/-- Para-conjugate of a paraunitary matrix is paraunitary. -/
theorem IsParaunitary.paraConj {U : Matrix α α (R[T;T⁻¹])} (hU : IsParaunitary U) :
    IsParaunitary (paraConj U) := by
  rw [isParaunitary_iff, paraConj_paraConj]
  exact hU.paraConj_mul_self

/-- Product of two paraunitary matrices is paraunitary. -/
theorem IsParaunitary.mul {U V : Matrix α α (R[T;T⁻¹])}
    (hU : IsParaunitary U) (hV : IsParaunitary V) : IsParaunitary (U * V) := by
  rw [isParaunitary_iff] at hU hV ⊢
  rw [paraConj_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, hU]

/-- For paraunitary `U`, `U.det * invert U.det = 1`. -/
theorem IsParaunitary.det_mul_invert_det {U : Matrix α α (R[T;T⁻¹])} (hU : IsParaunitary U) :
    U.det * LaurentPolynomial.invert U.det = 1 := by
  have h := congrArg Matrix.det (isParaunitary_iff.mp hU)
  rwa [Matrix.det_mul, det_paraConj, Matrix.det_one] at h

/-- Evaluating a paraunitary matrix at `t = 1` gives an orthogonal matrix. -/
theorem evalMatrixOne_isOrthogonal_of_isParaunitary {U : Matrix α α (R[T;T⁻¹])}
    (hU : IsParaunitary U) : IsOrthogonal (evalMatrixOne U) := by
  rw [isOrthogonal_iff, ← evalMatrixOne_paraConj, ← evalMatrixOne_mul, isParaunitary_iff.mp hU,
    evalMatrixOne_one]

/-- Every entry of `adjugate A` lies in `P⁺` when every entry of `A` lies in `P⁺`. -/
theorem isLaurentNonneg_adjugate {A : Matrix α α (R[T;T⁻¹])}
    (hA : ∀ i j, IsLaurentNonneg (A i j)) (i j : α) :
    IsLaurentNonneg (A.adjugate i j) := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine IsLaurentNonneg.sum fun σ _ ↦ ?_
  rw [← zsmul_eq_mul]
  refine IsLaurentNonneg.smul ?_ _
  have hprod : ∀ (s : Finset α) (f : α → R[T;T⁻¹]),
      (∀ k ∈ s, IsLaurentNonneg (f k)) → IsLaurentNonneg (∏ k ∈ s, f k) := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
  refine hprod Finset.univ _ fun k _ ↦ ?_
  by_cases hk : σ k = j
  · subst hk
    rw [Matrix.updateRow_self, Pi.single_apply]
    split_ifs <;> simp
  · rw [Matrix.updateRow_ne hk]
    exact hA (σ k) k

end ParaunitaryCommRing

end Paraunitary

/-! ### 4. Orthogonal matrices from paraunitary matrices -/

section OrthogonalFromParaunitary

/-- Evaluating a paraunitary matrix `U(t)` at `t = -1` produces an orthogonal matrix
`W₀ = U(-1)`. -/
theorem evalMatrixNegOne_isOrthogonal {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    {U : Matrix α α (R[T;T⁻¹])} (hU : IsParaunitary U) :
    IsOrthogonal (evalMatrixNegOne U) := by
  rw [isOrthogonal_iff, ← evalMatrixNegOne_paraConj, ← evalMatrixNegOne_mul,
    isParaunitary_iff.mp hU, evalMatrixNegOne_one]

/-- Block circulant matrix of block size `(N + 1)` determined by its first block row
`(B₀, B₁, …, B_N)`. -/
def blockCirculantFirstRow {N : ℕ} {α β R : Type*} (B : Fin (N + 1) → Matrix α β R) :
    Matrix (Fin (N + 1) × α) (Fin (N + 1) × β) R :=
  Matrix.blockCirculant (fun k ↦ B (-k))

/-- Unfolding characterization of `blockCirculantFirstRow`. -/
theorem blockCirculantFirstRow_def {N : ℕ} {α β R : Type*}
    (B : Fin (N + 1) → Matrix α β R) :
    blockCirculantFirstRow B = Matrix.blockCirculant (fun k ↦ B (-k)) :=
  rfl

/-- Entrywise evaluation of `blockCirculantFirstRow`. -/
@[simp, grind =]
theorem blockCirculantFirstRow_apply {N : ℕ} {α β R : Type*}
    (B : Fin (N + 1) → Matrix α β R) (i j : Fin (N + 1)) (a : α) (c : β) :
    blockCirculantFirstRow B (i, a) (j, c) = B (j - i) a c := by
  rw [blockCirculantFirstRow_def, Matrix.blockCirculant_apply, neg_sub]

/-- The zero-th block row of `blockCirculantFirstRow B` recovers `B`. -/
theorem blockCirculantFirstRow_row_zero {N : ℕ} {α β R : Type*}
    (B : Fin (N + 1) → Matrix α β R) (j : Fin (N + 1)) (a : α) (c : β) :
    blockCirculantFirstRow B (0, a) (j, c) = B j a c := by
  simp

/-- Every `blockCirculantFirstRow B` matrix satisfies `Matrix.IsBlockCirculant`. -/
theorem blockCirculantFirstRow_isBlockCirculant {N : ℕ} {α β R : Type*}
    (B : Fin (N + 1) → Matrix α β R) :
    Matrix.IsBlockCirculant (blockCirculantFirstRow B) :=
  Matrix.isBlockCirculant_blockCirculant _

private lemma val_sub_of_le_fin {N : ℕ} {i j : Fin (N + 1)} (h : (j : ℕ) ≤ i) :
    ((i - j : Fin (N + 1)) : ℕ) = (i : ℕ) - j := by
  have hi := i.isLt
  rw [Fin.val_sub, show N + 1 - j.val + i.val = (i.val - j.val) + (N + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma val_sub_of_lt_fin {N : ℕ} {i j : Fin (N + 1)} (h : (i : ℕ) < j) :
    ((i - j : Fin (N + 1)) : ℕ) = N + 1 + (i : ℕ) - j := by
  have hj := j.isLt
  rw [Fin.val_sub, show N + 1 - j.val + i.val = N + 1 + i.val - j.val by omega,
    Nat.mod_eq_of_lt (by omega)]

/-- For a paraunitary polynomial matrix `U(t)` in `(P⁺_N)^{α × α}`, the block circulant matrix
`W` with first block row `(U₀, U₁, …, U_N)` is orthogonal. -/
theorem blockCirculantFirstRow_isOrthogonal {N : ℕ} {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] {U : Matrix α α (R[T;T⁻¹])} (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hU : IsParaunitary U) :
    IsOrthogonal (blockCirculantFirstRow (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ))) := by
  let B : Fin (N + 1) → Matrix α α R := fun k ↦ coeffMatrix U (k : ℤ)
  have hmul :
      blockCirculantFirstRow B * (blockCirculantFirstRow B)ᵀ =
        Matrix.blockCirculant (fun m ↦ ∑ d : Fin (N + 1), B (d - m) * (B d)ᵀ) := by
    rw [blockCirculantFirstRow_def, Matrix.transpose_blockCirculant, Matrix.blockCirculant_mul]
    congr 1
    ext m
    simp [neg_sub]
  rw [isOrthogonal_iff, hmul, ← Matrix.blockCirculant_one (N := N + 1) (α := α) (R := R)]
  congr 1
  ext m a c
  have hcoeff (d : ℤ) :
      coeffMatrix (U * paraConj U) d =
        ∑ k : Fin (N + 1), coeffMatrix U ((k : ℤ) + d) * (coeffMatrix U (k : ℤ))ᵀ :=
    coeffMatrix_mul_paraConj_of_isPolyDegLe U hdeg d
  by_cases hm : m = 0
  · subst hm
    have h0 := congrFun (congrFun (hcoeff 0) a) c
    rw [isParaunitary_iff.mp hU, coeffMatrix_one, ite_eq_left rfl] at h0
    simpa [B] using h0.symm
  · have hm_pos : 0 < (m : ℕ) := Nat.pos_of_ne_zero fun h ↦ hm (Fin.ext h)
    have hlow : (coeffMatrix (U * paraConj U) (-(m : ℤ))) a c = 0 := by
      rw [isParaunitary_iff.mp hU, coeffMatrix_one, ite_eq_right (by omega)]
      rfl
    have hhigh : (coeffMatrix (U * paraConj U) ((N : ℤ) + 1 - m)) a c = 0 := by
      rw [isParaunitary_iff.mp hU, coeffMatrix_one, ite_eq_right (by have := m.isLt; omega)]
      rfl
    rw [hcoeff] at hlow hhigh
    simp only [Matrix.sum_apply] at hlow hhigh
    rw [Pi.single_eq_of_ne hm, Matrix.zero_apply, Matrix.sum_apply]
    let sLe := Finset.univ.filter (fun d : Fin (N + 1) ↦ (m : ℕ) ≤ d)
    let sLt := Finset.univ.filter (fun d : Fin (N + 1) ↦ (d : ℕ) < m)
    have hsplit :
        ∑ d : Fin (N + 1), (B (d - m) * (B d)ᵀ) a c =
          (∑ d ∈ sLe, (B (d - m) * (B d)ᵀ) a c) + ∑ d ∈ sLt, (B (d - m) * (B d)ᵀ) a c := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun d : Fin (N + 1) ↦ (m : ℕ) ≤ d)]
      congr 2
      ext d
      simp [sLt, not_le]
    have hpart1 :
        ∑ d ∈ sLe, (B (d - m) * (B d)ᵀ) a c =
          ∑ k : Fin (N + 1),
            (coeffMatrix U ((k : ℤ) + -(m : ℤ)) * (coeffMatrix U (k : ℤ))ᵀ) a c := by
      symm
      calc
        ∑ k : Fin (N + 1),
            (coeffMatrix U ((k : ℤ) + -(m : ℤ)) * (coeffMatrix U (k : ℤ))ᵀ) a c
            = ∑ k ∈ sLe,
                (coeffMatrix U ((k : ℤ) + -(m : ℤ)) * (coeffMatrix U (k : ℤ))ᵀ) a c := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
              rw [Finset.mem_filter, not_and, not_le] at hk
              have hlt : (k : ℕ) < m := hk (Finset.mem_univ k)
              have hzero : coeffMatrix U ((k : ℤ) + -(m : ℤ)) = 0 := by
                ext x y
                exact (hdeg x y) _ (Or.inl (by omega))
              rw [hzero, Matrix.zero_mul, Matrix.zero_apply]
        _ = ∑ d ∈ sLe, (B (d - m) * (B d)ᵀ) a c := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              rw [Finset.mem_filter] at hd
              have hsub : ((d - m : Fin (N + 1)) : ℤ) = (d : ℤ) + -(m : ℤ) := by
                have := val_sub_of_le_fin hd.2
                omega
              simp only [B, hsub]
    have hpart2 :
        ∑ d ∈ sLt, (B (d - m) * (B d)ᵀ) a c =
          ∑ k : Fin (N + 1),
            (coeffMatrix U ((k : ℤ) + ((N : ℤ) + 1 - m)) * (coeffMatrix U (k : ℤ))ᵀ) a c := by
      symm
      calc
        ∑ k : Fin (N + 1),
            (coeffMatrix U ((k : ℤ) + ((N : ℤ) + 1 - m)) * (coeffMatrix U (k : ℤ))ᵀ) a c
            = ∑ k ∈ sLt,
                (coeffMatrix U ((k : ℤ) + ((N : ℤ) + 1 - m)) * (coeffMatrix U (k : ℤ))ᵀ) a c := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
              rw [Finset.mem_filter, not_and, not_lt] at hk
              have hle : (m : ℕ) ≤ k := hk (Finset.mem_univ k)
              have hzero : coeffMatrix U ((k : ℤ) + ((N : ℤ) + 1 - m)) = 0 := by
                ext x y
                exact (hdeg x y) _ (Or.inr (by omega))
              rw [hzero, Matrix.zero_mul, Matrix.zero_apply]
        _ = ∑ d ∈ sLt, (B (d - m) * (B d)ᵀ) a c := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              rw [Finset.mem_filter] at hd
              have hsub : ((d - m : Fin (N + 1)) : ℤ) = (d : ℤ) + ((N : ℤ) + 1 - m) := by
                have := val_sub_of_lt_fin hd.2
                omega
              simp only [B, hsub]
    rw [hsplit, hpart1, hpart2, hlow, hhigh, zero_add]

/-- Canonical index equivalence identifying `Fin (N + 1) × Fin n` with `Fin (n * (N + 1))`. -/
def blockCirculantIndexEquiv (n N : ℕ) : Fin (N + 1) × Fin n ≃ Fin (n * (N + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (N + 1) n))

/-- The `n(N + 1) × n(N + 1)` block circulant matrix `W` with first block row
`(U₀, U₁, …, U_N)`. -/
noncomputable def blockCirculantMatrix {n N : ℕ} {R : Type*} [Semiring R]
    (U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) :
    Matrix (Fin (n * (N + 1))) (Fin (n * (N + 1))) R :=
  (blockCirculantFirstRow (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ))).reindex
    (blockCirculantIndexEquiv n N) (blockCirculantIndexEquiv n N)

/-- Unfolding characterization of `blockCirculantMatrix`. -/
theorem blockCirculantMatrix_def {n N : ℕ} {R : Type*} [Semiring R]
    (U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])) :
    blockCirculantMatrix (N := N) U =
      (blockCirculantFirstRow (fun k : Fin (N + 1) ↦ coeffMatrix U (k : ℤ))).reindex
        (blockCirculantIndexEquiv n N) (blockCirculantIndexEquiv n N) :=
  rfl

/-- For a paraunitary polynomial matrix `U(t)` in `(P⁺_N)^{n × n}`, the `n(N + 1) × n(N + 1)`
block circulant matrix `W` with first block row `(U₀, U₁, …, U_N)` is orthogonal. -/
theorem blockCirculantMatrix_isOrthogonal {n N : ℕ} {R : Type*} [CommRing R]
    {U : Matrix (Fin n) (Fin n) (R[T;T⁻¹])} (hdeg : ∀ i j, IsPolyDegLe N (U i j))
    (hU : IsParaunitary U) :
    IsOrthogonal (blockCirculantMatrix (N := N) U) := by
  rw [blockCirculantMatrix_def, isOrthogonal_reindex]
  exact blockCirculantFirstRow_isOrthogonal hdeg hU

end OrthogonalFromParaunitary

end Papers.arxiv_2305_08167
