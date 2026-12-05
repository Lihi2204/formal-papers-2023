module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Misael E. Marriaga, Guillermo Vera de Salas, Marta Latorre, Rubén Muñoz Alcázar, "On classical
orthogonal polynomials and the Cholesky factorization of a class of Hankel matrices",
arXiv:2302.12035 (v1), https://arxiv.org/abs/2302.12035. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import Mathlib.Algebra.Order.Star.Real

/-!
# Symmetric Cholesky Factorization of Hankel Matrices and Formal Orthogonal Polynomials

This module formalizes Section 4 (*Sequences of numbers and orthogonality*) of Marriaga, Vera de
Salas, Latorre, and Muñoz Alcázar, *On classical orthogonal polynomials and the Cholesky
factorization of a class of Hankel matrices* (`arXiv:2302.12035`).

## Main declarations

* `OrthogonalPolynomial.IsCholeskyFactorization`,
  `OrthogonalPolynomial.isCholeskyFactorization_iff_mul`,
  `OrthogonalPolynomial.IsCholeskyFactorization.unique`,
  `OrthogonalPolynomial.IsCholeskyFactorization.det_eq_prod`,
  `OrthogonalPolynomial.IsCholeskyFactorization.columns_orthogonal`,
  `OrthogonalPolynomial.IsCholeskyFactorization.basis`,
  `OrthogonalPolynomial.IsCholeskyFactorization.posDef_iff`: symmetric unit-lower-triangular
  `LDLᵀ` (Cholesky) factorization, uniqueness, determinant identity, orthogonal basis of `ℝⁿ`, and
  positivity criterion.
* `OrthogonalPolynomial.hankelBorderVec`, `OrthogonalPolynomial.sHat`,
  `OrthogonalPolynomial.choleskyS`, `OrthogonalPolynomial.choleskyDiag`,
  `OrthogonalPolynomial.sCol`, `OrthogonalPolynomial.isUnitLowerTriangular_choleskyS`,
  `OrthogonalPolynomial.isCholeskyFactorization_border`,
  `OrthogonalPolynomial.isCholeskyFactorization_choleskyS`,
  `OrthogonalPolynomial.sHat_eq_adjugate_div_det`,
  `OrthogonalPolynomial.hankelMatrix_posDef_iff_det_pos`,
  `OrthogonalPolynomial.not_posDef_hankelMatrix_two_neg_one`,
  `OrthogonalPolynomial.not_isCholeskyFactorization_diracSeq_one`: recursive bordering of
  Hankel matrices, unconditional congruence identity, cofactor/Cramer expression for the border
  vector, Sylvester's criterion for Hankel matrices, and negative witnesses for `det G₁ > 0`
  positivity and `det G₁ = 0` bordering.
* `OrthogonalPolynomial.vecToPoly`, `OrthogonalPolynomial.momentFunctional_vecToPoly_mul`,
  `OrthogonalPolynomial.choleskyPoly`, `OrthogonalPolynomial.vecToPoly_sCol`,
  `OrthogonalPolynomial.choleskyPoly_monic`, `OrthogonalPolynomial.choleskyPoly_natDegree`,
  `OrthogonalPolynomial.isOrthogonalFamily_choleskyPoly`,
  `OrthogonalPolynomial.hankelPolyMatrix`, `OrthogonalPolynomial.choleskyPoly_succ_eq_det`:
  polynomial reformulation connecting rows of `S_n` to monic formal orthogonal polynomials and
  their formal determinant representation.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
* `\label{def:bilinearform}` and Sylvester positive-definiteness discussion (lines 326–348):
  `IsCholeskyFactorization`, `isCholeskyFactorization_iff_mul`, `IsCholeskyFactorization.unique`,
  `IsCholeskyFactorization.det_eq_prod`, `IsCholeskyFactorization.posDef_iff`,
  `hankelMatrix_posDef_iff_det_pos`, `not_posDef_hankelMatrix_two_neg_one`.
* `\label{th:choleskyorth}`: `IsCholeskyFactorization.columns_orthogonal`,
  `IsCholeskyFactorization.basis`.
* `\label{th:choleskySn+1}`, `\label{eq:choleskyvector}`: `hankelBorderVec`, `sHat`, `choleskyS`,
  `choleskyDiag`, `sCol`, `isUnitLowerTriangular_choleskyS`, `border_mul_eq_diagonal`,
  `isCholeskyFactorization_border`, `isCholeskyFactorization_choleskyS`,
  `sHat_eq_adjugate_div_det`, `choleskyDiag_succ`, `not_isCholeskyFactorization_diracSeq_one`.
* Polynomial reformulation and formal determinant formula (lines 468–501): `vecToPoly`,
  `momentFunctional_vecToPoly_mul`, `choleskyPoly`, `vecToPoly_sCol`, `choleskyPoly_monic`,
  `choleskyPoly_natDegree`, `isOrthogonalFamily_choleskyPoly`, `hankelPolyMatrix`,
  `choleskyPoly_succ_eq_det`.

## Formalization Notes

* Line 334 of `main.tex` states informally that `det G_n > 0` implies the bilinear form
  `B_n(u, v) = uᵀ G_n v` is an inner product on `ℝ^{n+1}`. Positive definiteness holds if and
  only if all leading principal Hankel determinants `det G_k > 0` for `0 ≤ k ≤ n` (Sylvester's
  criterion, proved in `hankelMatrix_posDef_iff_det_pos`); `not_posDef_hankelMatrix_two_neg_one`
  gives a `2 × 2` Hankel matrix with `det G_1 = 1 > 0` that is not positive definite.
* Theorem `\label{th:choleskySn+1}` (`main.tex:382-406`) states `G_{n+1} = S_{n+1}^{-1} H_{n+1}
  S_{n+1}^{-T}` with nonsingular `H_{n+1}` without assuming `det G_{n+1} ≠ 0`: while the
  matrix congruence `S_{n+1} G_{n+1} S_{n+1}ᵀ = diag(h, det G_{n+1} / det G_n)` holds
  unconditionally (`border_mul_eq_diagonal`), `H_{n+1}` is singular whenever `det G_{n+1} = 0`
  (witnessed by `not_isCholeskyFactorization_diracSeq_one`), so `isCholeskyFactorization_border`
  requires `det G_{n+1} ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12035

open PaperLib
open scoped Matrix Polynomial

namespace OrthogonalPolynomial

/-! ### 1. Symmetric Cholesky (`LDLᵀ`) Factorization and Orthogonality -/

section CholeskyFactorization

variable {n : ℕ}

/-- Symmetric unit-lower-triangular Cholesky (`LDLᵀ`) factorization of a real `n × n` matrix `G`:
`S` is unit lower triangular, every diagonal entry `h i` is nonzero, and
`G = S⁻¹ * Matrix.diagonal h * (S⁻¹)ᵀ`. -/
def IsCholeskyFactorization (G S : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) : Prop :=
  S.IsUnitLowerTriangular ∧ (∀ i, h i ≠ 0) ∧ G = S⁻¹ * Matrix.diagonal h * (S⁻¹)ᵀ

theorem isCholeskyFactorization_def (G S : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    IsCholeskyFactorization G S h =
      (S.IsUnitLowerTriangular ∧ (∀ i, h i ≠ 0) ∧ G = S⁻¹ * Matrix.diagonal h * (S⁻¹)ᵀ) := rfl

@[simp, grind =]
theorem isCholeskyFactorization_iff (G S : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    IsCholeskyFactorization G S h ↔
      S.IsUnitLowerTriangular ∧ (∀ i, h i ≠ 0) ∧ G = S⁻¹ * Matrix.diagonal h * (S⁻¹)ᵀ :=
  Iff.rfl

/-- Equivalent congruence formulation of `IsCholeskyFactorization`: `G = S⁻¹ * D * (S⁻¹)ᵀ` holds
if and only if `S * G * Sᵀ = D`, where `D = Matrix.diagonal h`. -/
theorem isCholeskyFactorization_iff_mul (G S : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    IsCholeskyFactorization G S h ↔
      S.IsUnitLowerTriangular ∧ (∀ i, h i ≠ 0) ∧ S * G * Sᵀ = Matrix.diagonal h := by
  refine ⟨fun ⟨hS, hh, hG⟩ ↦ ⟨hS, hh, ?_⟩, fun ⟨hS, hh, hmul⟩ ↦ ⟨hS, hh, ?_⟩⟩
  · have h1 : S * S⁻¹ = 1 := hS.mul_inv
    have h2 : (S⁻¹)ᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc
      S * G * Sᵀ = (S * S⁻¹) * Matrix.diagonal h * ((S⁻¹)ᵀ * Sᵀ) := by
        rw [hG]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal h := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  · have h1 : S⁻¹ * S = 1 := hS.inv_mul
    have h2 : Sᵀ * (S⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc
      G = (S⁻¹ * S) * G * (Sᵀ * (S⁻¹)ᵀ) := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      _ = S⁻¹ * (S * G * Sᵀ) * (S⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * Matrix.diagonal h * (S⁻¹)ᵀ := by rw [hmul]

section BasicProps

variable {G S : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}

theorem IsCholeskyFactorization.isUnitLowerTriangular (hC : IsCholeskyFactorization G S h) :
    S.IsUnitLowerTriangular := hC.1

theorem IsCholeskyFactorization.diag_ne_zero (hC : IsCholeskyFactorization G S h) (i : Fin n) :
    h i ≠ 0 := hC.2.1 i

theorem IsCholeskyFactorization.eq_inv_mul_diagonal (hC : IsCholeskyFactorization G S h) :
    G = S⁻¹ * Matrix.diagonal h * (S⁻¹)ᵀ := hC.2.2

theorem IsCholeskyFactorization.mul_eq_diagonal (hC : IsCholeskyFactorization G S h) :
    S * G * Sᵀ = Matrix.diagonal h :=
  ((isCholeskyFactorization_iff_mul G S h).mp hC).2.2

/-- A matrix admitting a symmetric Cholesky factorization is symmetric. -/
theorem IsCholeskyFactorization.isSymm (hC : IsCholeskyFactorization G S h) : G.IsSymm := by
  rw [Matrix.IsSymm, hC.eq_inv_mul_diagonal]
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The determinant of a matrix with Cholesky factorization `(S, h)` is the product `∏ i, h i`. -/
theorem IsCholeskyFactorization.det_eq_prod (hC : IsCholeskyFactorization G S h) :
    G.det = ∏ i : Fin n, h i := by
  have hdet := congrArg Matrix.det hC.mul_eq_diagonal
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC.isUnitLowerTriangular.det_eq_one,
    one_mul, mul_one, Matrix.det_diagonal] at hdet
  exact hdet

/-- A matrix admitting a symmetric Cholesky factorization has nonzero determinant. -/
theorem IsCholeskyFactorization.det_ne_zero (hC : IsCholeskyFactorization G S h) : G.det ≠ 0 := by
  rw [hC.det_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hC.diag_ne_zero i

/-- **Uniqueness of symmetric Cholesky factorization**: if `G` admits two factorizations
`(S₁, h₁)` and `(S₂, h₂)`, then `S₁ = S₂` and `h₁ = h₂`. -/
theorem IsCholeskyFactorization.unique {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} {h₁ h₂ : Fin n → ℝ}
    (hC₁ : IsCholeskyFactorization G S₁ h₁) (hC₂ : IsCholeskyFactorization G S₂ h₂) :
    S₁ = S₂ ∧ h₁ = h₂ := by
  let U : Matrix (Fin n) (Fin n) ℝ := S₂ * S₁⁻¹
  have hU_ult : U.IsUnitLowerTriangular :=
    hC₂.isUnitLowerTriangular.mul hC₁.isUnitLowerTriangular.inv
  have hU_eq : U * Matrix.diagonal h₁ * Uᵀ = Matrix.diagonal h₂ := by
    calc
      U * Matrix.diagonal h₁ * Uᵀ = S₂ * (S₁⁻¹ * Matrix.diagonal h₁ * (S₁⁻¹)ᵀ) * S₂ᵀ := by
        simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = S₂ * G * S₂ᵀ := by rw [← hC₁.eq_inv_mul_diagonal]
      _ = Matrix.diagonal h₂ := hC₂.mul_eq_diagonal
  have hU_id : U = 1 := by
    have hdiag_mul : U * Matrix.diagonal h₁ = Matrix.diagonal h₂ * (U⁻¹)ᵀ := by
      have hUt : Uᵀ * (U⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hU_ult.inv_mul, Matrix.transpose_one]
      calc
        U * Matrix.diagonal h₁ = (U * Matrix.diagonal h₁) * (Uᵀ * (U⁻¹)ᵀ) := by
          rw [hUt, Matrix.mul_one]
        _ = (U * Matrix.diagonal h₁ * Uᵀ) * (U⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal h₂ * (U⁻¹)ᵀ := by rw [hU_eq]
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hU_ult.apply_of_lt hij, Matrix.one_apply_ne hij.ne]
    · rw [hU_ult.apply_diag i, Matrix.one_apply_eq]
    · have hij := congrFun (congrFun hdiag_mul i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at hij
      have hzero : (U⁻¹) j i = 0 := hU_ult.inv.apply_of_lt hji
      rw [hzero, mul_zero] at hij
      rw [Matrix.one_apply_ne hji.ne']
      exact (mul_eq_zero.mp hij).resolve_right (hC₁.diag_ne_zero j)
  have hS : S₁ = S₂ := by
    calc
      S₁ = 1 * S₁ := (Matrix.one_mul S₁).symm
      _ = U * S₁ := by rw [hU_id]
      _ = S₂ * (S₁⁻¹ * S₁) := by simp only [U, Matrix.mul_assoc]
      _ = S₂ := by rw [hC₁.isUnitLowerTriangular.inv_mul, Matrix.mul_one]
  have hh : h₁ = h₂ := by
    rw [hU_id, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hU_eq
    funext i
    simpa [Matrix.diagonal_apply_eq] using congrFun (congrFun hU_eq i) i
  exact ⟨hS, hh⟩

/-- The rows of `S` (equivalently, the columns of `Sᵀ`) form a basis of `Fin n → ℝ`. -/
noncomputable def IsCholeskyFactorization.basis (hC : IsCholeskyFactorization G S h) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  let hunit : IsUnit Sᵀ.det := by
    rw [Matrix.det_transpose]; exact hC.isUnitLowerTriangular.isUnit_det
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLinearEquiv' Sᵀ (Matrix.invertibleOfIsUnitDet Sᵀ hunit)
  (Pi.basisFun ℝ (Fin n)).map e

@[simp, grind =]
theorem IsCholeskyFactorization.basis_apply (hC : IsCholeskyFactorization G S h) (i : Fin n) :
    hC.basis i = S i := by
  ext j
  simp only [IsCholeskyFactorization.basis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (Sᵀ *ᵥ Pi.single i 1) j = S i j
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Orthogonality of the rows of `S` (the columns of `Sᵀ`) with respect to the bilinear form
`(u, v) ↦ u ⬝ᵥ (G *ᵥ v)` and linear independence / basis property. -/
theorem IsCholeskyFactorization.columns_orthogonal (hC : IsCholeskyFactorization G S h) :
    LinearIndependent ℝ (fun i : Fin n ↦ S i) ∧
      ∀ i j : Fin n, dotProduct (S i) (G.mulVec (S j)) = if i = j then h i else 0 := by
  refine ⟨?_, fun i j ↦ ?_⟩
  · have hfun : (fun i : Fin n ↦ S i) = (fun i : Fin n ↦ hC.basis i) :=
      funext fun i ↦ (hC.basis_apply i).symm
    rw [hfun]
    exact hC.basis.linearIndependent
  · have hij := congrFun (congrFun hC.mul_eq_diagonal i) j
    rw [Matrix.diagonal_apply] at hij
    rw [← hij]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Positive definiteness of a matrix with symmetric Cholesky factorization `(S, h)` is equivalent
to positivity of every diagonal pivot `h i`. -/
theorem IsCholeskyFactorization.posDef_iff (hC : IsCholeskyFactorization G S h) :
    G.PosDef ↔ ∀ i : Fin n, 0 < h i := by
  have hS_unit : IsUnit S := hC.isUnitLowerTriangular.isUnit
  have hconj : (S * G * Sᵀ).PosDef ↔ G.PosDef := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.IsUnit.posDef_star_right_conjugate_iff (x := G) hS_unit
  rw [← hconj, hC.mul_eq_diagonal, Matrix.posDef_diagonal_iff]

end BasicProps

end CholeskyFactorization

/-! ### 2. Recursive Bordering of Hankel Matrices and Cofactor Representation -/

section HankelBordering

/-- The border vector `(μ_{n+1}, μ_{n+2}, ..., μ_{2n+1})` appearing in the last column and last
row of the `(n + 2) × (n + 2)` Hankel matrix `G_{n+1}`. -/
def hankelBorderVec (μ : ℕ → ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦ μ (n + 1 + (i : ℕ))

theorem hankelBorderVec_def (μ : ℕ → ℝ) (n : ℕ) :
    hankelBorderVec μ n = fun i : Fin (n + 1) ↦ μ (n + 1 + (i : ℕ)) := rfl

@[simp, grind =]
theorem hankelBorderVec_apply (μ : ℕ → ℝ) (n : ℕ) (i : Fin (n + 1)) :
    hankelBorderVec μ n i = μ (n + 1 + (i : ℕ)) := rfl

/-- The new subdiagonal row `ŝ_{n+1} = -G_n⁻¹ *ᵥ (μ_{n+1}, ..., μ_{2n+1})ᵀ` appended when
bordering the Cholesky factor `S_n` to `S_{n+1}`. -/
noncomputable def sHat (μ : ℕ → ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  -((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1))⁻¹.mulVec
    (hankelBorderVec μ n))

theorem sHat_def (μ : ℕ → ℝ) (n : ℕ) :
    sHat μ n = -((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1))⁻¹.mulVec
      (hankelBorderVec μ n)) := rfl

/-- Canonical unit-lower-triangular Cholesky factor `S_n` of size `(n + 1) × (n + 1)` defined
recursively by bordering with `sHat μ n`. -/
noncomputable def choleskyS (μ : ℕ → ℝ) : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  | 0 => 1
  | n + 1 => Matrix.borderLower (choleskyS μ n) (sHat μ n)

@[simp, grind =]
theorem choleskyS_zero (μ : ℕ → ℝ) : choleskyS μ 0 = 1 := rfl

@[simp, grind =]
theorem choleskyS_succ (μ : ℕ → ℝ) (n : ℕ) :
    choleskyS μ (n + 1) = Matrix.borderLower (choleskyS μ n) (sHat μ n) := rfl

/-- The `k`-th Cholesky diagonal pivot `h_k = det G_k / det G_{k-1}` (with `h_0 = μ 0`). -/
noncomputable def choleskyDiag (μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then μ 0
  else (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 1)).det /
    (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) k).det

theorem choleskyDiag_def (μ : ℕ → ℝ) (k : ℕ) :
    choleskyDiag μ k = if k = 0 then μ 0
      else (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 1)).det /
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) k).det := rfl

@[simp, grind =]
theorem choleskyDiag_zero (μ : ℕ → ℝ) : choleskyDiag μ 0 = μ 0 := by
  simp [choleskyDiag_def]

@[simp, grind =]
theorem choleskyDiag_succ (μ : ℕ → ℝ) (n : ℕ) :
    choleskyDiag μ (n + 1) =
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).det /
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det := by
  simp [choleskyDiag_def]

/-- The `j`-th column of `(choleskyS μ n)ᵀ` (equivalently, the `j`-th row of `choleskyS μ n`). -/
noncomputable def sCol (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  (choleskyS μ n)ᵀ.col j

theorem sCol_def (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    sCol μ n j = (choleskyS μ n)ᵀ.col j := rfl

/-- Column `j` of `(choleskyS μ n)ᵀ` equals row `j` of `choleskyS μ n`. -/
theorem sCol_eq_row (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    sCol μ n j = choleskyS μ n j := rfl

/-- Coordinate `i` of `sCol μ n j` is `choleskyS μ n j i`. -/
theorem sCol_apply (μ : ℕ → ℝ) (n : ℕ) (j i : Fin (n + 1)) :
    sCol μ n j i = choleskyS μ n j i := rfl

/-- Every recursively bordered matrix `choleskyS μ n` is unit lower triangular. -/
theorem isUnitLowerTriangular_choleskyS (μ : ℕ → ℝ) (n : ℕ) :
    (choleskyS μ n).IsUnitLowerTriangular := by
  induction n with
  | zero => exact Matrix.isUnitLowerTriangular_one
  | succ k ih => exact ih.borderLower (sHat μ k)

/-- Stabilization of columns of `S_nᵀ` across successive dimensions: embedding `j` into
`Fin (n + 2)` appends a trailing zero to `sCol μ n j`. -/
@[simp, grind =]
theorem sCol_succ_castSucc (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    sCol μ (n + 1) j.castSucc = Fin.snoc (sCol μ n j) 0 := by
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp [sCol_apply, choleskyS_succ]
  · simp [sCol_apply, choleskyS_succ]

/-- The final column of `S_{n+1}ᵀ` is `Fin.snoc (sHat μ n) 1`. -/
@[simp, grind =]
theorem sCol_succ_last (μ : ℕ → ℝ) (n : ℕ) :
    sCol μ (n + 1) (Fin.last (n + 1)) = Fin.snoc (sHat μ n) 1 := by
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp [sCol_apply, choleskyS_succ]
  · simp [sCol_apply, choleskyS_succ]

/-- The `0`-th column of `S_nᵀ` is the first canonical basis vector `Pi.single 0 1`. -/
@[simp, grind =]
theorem sCol_zero (μ : ℕ → ℝ) (n : ℕ) : sCol μ n 0 = Pi.single 0 1 := by
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simpa [sCol_apply] using (isUnitLowerTriangular_choleskyS μ n).apply_diag 0
  · have hpos : (0 : Fin (n + 1)) < i := Fin.pos_of_ne_zero hi
    rw [Pi.single_eq_of_ne hi, sCol_apply]
    exact (isUnitLowerTriangular_choleskyS μ n).apply_of_lt hpos

/-- Diagonal entries of `sCol μ n j` equal `1`. -/
@[simp, grind =]
theorem sCol_apply_diag (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 1)) : sCol μ n j j = 1 :=
  (isUnitLowerTriangular_choleskyS μ n).apply_diag j

/-- Entries of `sCol μ n j` strictly past index `j` vanish. -/
theorem sCol_apply_of_lt (μ : ℕ → ℝ) (n : ℕ) {i j : Fin (n + 1)} (hij : j < i) :
    sCol μ n j i = 0 :=
  (isUnitLowerTriangular_choleskyS μ n).apply_of_lt hij

private theorem hankelMatrix_succ_eq_borderSymm (μ : ℕ → ℝ) (n : ℕ) :
    Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2) =
      Matrix.borderSymm (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1))
        (hankelBorderVec μ n) (μ (2 * n + 2)) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow]
    congr 1; omega
  · simp [Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow, hankelBorderVec_apply]
  · simp [Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow, hankelBorderVec_apply]
    congr 1; omega
  · simp [Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow]

/-- The `(last, last)` adjugate entry of `G_{n+1}` equals `det G_n`. -/
theorem hankelMatrix_adjugate_last_last (μ : ℕ → ℝ) (n : ℕ) :
    (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).adjugate
      (Fin.last (n + 1)) (Fin.last (n + 1)) =
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hpow : (-1 : ℝ) ^ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) +
      ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hpow, one_mul]
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, Fin.succAbove_last, Polynomial.hankelMatrix_apply]

/-- Linear system characterization of `sHat μ n`: whenever `det G_n ≠ 0`,
`G_n *ᵥ sHat μ n = -hankelBorderVec μ n`. -/
theorem hankelMatrix_mulVec_sHat (μ : ℕ → ℝ) (n : ℕ)
    (hdet : (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det ≠ 0) :
    (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).mulVec (sHat μ n) =
      -hankelBorderVec μ n := by
  rw [sHat_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- **Cofactor / Cramer formula for `sHat`**: whenever `det G_n ≠ 0`, each coordinate of
`sHat μ n` equals the corresponding last-row cofactor of `G_{n+1}` divided by `det G_n`. -/
theorem sHat_eq_adjugate_div_det (μ : ℕ → ℝ) (n : ℕ)
    (hdet : (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det ≠ 0)
    (j : Fin (n + 1)) :
    sHat μ n j =
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).adjugate
        (Fin.last (n + 1)) j.castSucc /
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det := by
  let G := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)
  let G' := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)
  let a : Fin (n + 1) → ℝ := fun k ↦ G'.adjugate (Fin.last (n + 1)) k.castSucc
  have hsymm : G'.adjugate.IsSymm := (Polynomial.isSymm_hankelMatrix _ _).adjugate
  have hrow : G.mulVec a = -(G.det • hankelBorderVec μ n) := by
    ext i
    have hmul := congrFun (congrFun (Matrix.mul_adjugate G') i.castSucc) (Fin.last (n + 1))
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.smul_apply, Matrix.one_apply_ne
      (Fin.castSucc_lt_last i).ne, smul_zero] at hmul
    have hlast : G'.adjugate (Fin.last (n + 1)) (Fin.last (n + 1)) = G.det :=
      hankelMatrix_adjugate_last_last μ n
    have hsum : ∑ k : Fin (n + 1), G' i.castSucc k.castSucc * G'.adjugate k.castSucc
        (Fin.last (n + 1)) = (G.mulVec a) i := by
      simp only [Matrix.mulVec, dotProduct, a]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hGeq : G' i.castSucc k.castSucc = G i k := by
        simp [G', G, Polynomial.hankelMatrix_apply]
      rw [hGeq, hsymm.apply]
    have hborder : G' i.castSucc (Fin.last (n + 1)) = hankelBorderVec μ n i := by
      simp [G', Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow,
        hankelBorderVec_apply, add_comm]
    rw [hsum, hborder, hlast] at hmul
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hlin : G.mulVec (fun k ↦ a k / G.det) = -hankelBorderVec μ n := by
    have hdiv : (fun k ↦ a k / G.det) = G.det⁻¹ • a := by
      ext k; simp [div_eq_inv_mul]
    rw [hdiv, Matrix.mulVec_smul, hrow, smul_neg, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have huniq : sHat μ n = fun k ↦ a k / G.det := by
    have hinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet)
    calc
      sHat μ n = (G⁻¹ * G).mulVec (sHat μ n) := by rw [hinv, Matrix.one_mulVec]
      _ = G⁻¹.mulVec (G.mulVec (sHat μ n)) := by rw [Matrix.mulVec_mulVec]
      _ = G⁻¹.mulVec (-hankelBorderVec μ n) := by rw [hankelMatrix_mulVec_sHat μ n hdet]
      _ = G⁻¹.mulVec (G.mulVec (fun k ↦ a k / G.det)) := by rw [← hlin]
      _ = (G⁻¹ * G).mulVec (fun k ↦ a k / G.det) := by rw [← Matrix.mulVec_mulVec]
      _ = fun k ↦ a k / G.det := by rw [hinv, Matrix.one_mulVec]
  exact congrFun huniq j

private theorem dotProduct_sHat_borderVec_add (μ : ℕ → ℝ) (n : ℕ)
    (hdet : (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det ≠ 0) :
    dotProduct (sHat μ n) (hankelBorderVec μ n) + μ (2 * n + 2) =
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).det /
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det := by
  let G := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)
  let G' := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)
  have hsymm : G'.adjugate.IsSymm := (Polynomial.isSymm_hankelMatrix _ _).adjugate
  have hexp := Matrix.det_eq_sum_mul_adjugate_row G' (Fin.last (n + 1))
  rw [Fin.sum_univ_castSucc, hankelMatrix_adjugate_last_last μ n] at hexp
  have hlast_entry : G' (Fin.last (n + 1)) (Fin.last (n + 1)) = μ (2 * n + 2) := by
    simp only [G', Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow, Fin.val_last]
    congr 1; omega
  have hsum_eq : ∑ j : Fin (n + 1), G' (Fin.last (n + 1)) j.castSucc *
      G'.adjugate j.castSucc (Fin.last (n + 1)) =
      (∑ j : Fin (n + 1), sHat μ n j * hankelBorderVec μ n j) * G.det := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsj : sHat μ n j = G'.adjugate (Fin.last (n + 1)) j.castSucc / G.det :=
      sHat_eq_adjugate_div_det μ n hdet j
    have hbj : G' (Fin.last (n + 1)) j.castSucc = hankelBorderVec μ n j := by
      simp [G', Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow,
        hankelBorderVec_apply]
    rw [hsj, hsymm.apply, hbj, mul_comm (G'.adjugate (Fin.last (n + 1)) j.castSucc / G.det),
      mul_div_assoc', div_mul_cancel₀ _ hdet]
  rw [hsum_eq, hlast_entry] at hexp
  rw [eq_div_iff hdet, dotProduct]
  linarith

/-- **Unconditional bordering congruence for Hankel matrices**: given any Cholesky factorization
`(S, h)` of `G_n`, bordering `S` with `sHat μ n` satisfies
`S_{n+1} G_{n+1} S_{n+1}ᵀ = Matrix.diagonal (Fin.snoc h (det G_{n+1} / det G_n))` even when
`det G_{n+1} = 0`. -/
theorem border_mul_eq_diagonal (μ : ℕ → ℝ) (n : ℕ)
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {h : Fin (n + 1) → ℝ}
    (hC : IsCholeskyFactorization
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)) S h) :
    Matrix.borderLower S (sHat μ n) *
        Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2) *
        (Matrix.borderLower S (sHat μ n))ᵀ =
      Matrix.diagonal
        (Fin.snoc h
          ((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).det /
            (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det)) := by
  let G := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)
  let G' := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)
  let b := hankelBorderVec μ n
  let s := sHat μ n
  let hnew : ℝ := G'.det / G.det
  have hdet : G.det ≠ 0 := hC.det_ne_zero
  have hGs : G.mulVec s = -b := hankelMatrix_mulVec_sHat μ n hdet
  have hsG : Matrix.vecMul s G = -b := by
    have hGsymm : Gᵀ = G := Polynomial.isSymm_hankelMatrix (Polynomial.momentFunctional μ) (n + 1)
    rw [← hGsymm, Matrix.vecMul_transpose, hGs]
  have hschur : dotProduct s b + μ (2 * n + 2) = hnew :=
    dotProduct_sHat_borderVec_add μ n hdet
  have hborder : G' = Matrix.borderSymm G b (μ (2 * n + 2)) :=
    hankelMatrix_succ_eq_borderSymm μ n
  change Matrix.borderLower S s * G' * (Matrix.borderLower S s)ᵀ =
    Matrix.diagonal (Fin.snoc h hnew)
  rw [hborder]
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc (n := n + 1)]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp only [Matrix.borderLower_last_castSucc, Matrix.borderLower_last_last,
      Matrix.borderSymm_castSucc_castSucc, Matrix.borderSymm_last_castSucc,
      Matrix.borderSymm_castSucc_last, Matrix.borderSymm_last_last, one_mul, mul_one,
      ↓reduceIte, Fin.snoc_last]
    have h1 : ∀ k : Fin (n + 1), (∑ x : Fin (n + 1), s x * G x k) + b k = 0 := fun k ↦ by
      have hk := congrFun hsG k
      simp only [Matrix.vecMul, dotProduct, Pi.neg_apply] at hk
      linarith
    simp only [h1, zero_mul, Finset.sum_const_zero, zero_add]
    exact hschur
  · simp only [Matrix.borderLower_last_castSucc, Matrix.borderLower_last_last,
      Matrix.borderLower_castSucc_castSucc, Matrix.borderLower_castSucc_last,
      Matrix.borderSymm_castSucc_castSucc, Matrix.borderSymm_last_castSucc,
      Matrix.borderSymm_castSucc_last, Matrix.borderSymm_last_last,
      one_mul, mul_zero, add_zero, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
    have h1 : ∀ k : Fin (n + 1), (∑ x : Fin (n + 1), s x * G x k) + b k = 0 := fun k ↦ by
      have hk := congrFun hsG k
      simp only [Matrix.vecMul, dotProduct, Pi.neg_apply] at hk
      linarith
    simp only [h1, zero_mul, Finset.sum_const_zero]
  · simp only [Matrix.borderLower_castSucc_castSucc, Matrix.borderLower_castSucc_last,
      Matrix.borderLower_last_castSucc, Matrix.borderLower_last_last,
      Matrix.borderSymm_castSucc_castSucc, Matrix.borderSymm_castSucc_last,
      zero_mul, add_zero, mul_one, Fin.castSucc_ne_last, ↓reduceIte]
    have hsum : ∑ x : Fin (n + 1), (∑ k : Fin (n + 1), S i' k * G k x) * s x +
        ∑ k : Fin (n + 1), S i' k * b k =
        ∑ k : Fin (n + 1), S i' k * ((∑ x : Fin (n + 1), G k x * s x) + b k) := by
      calc
        ∑ x : Fin (n + 1), (∑ k : Fin (n + 1), S i' k * G k x) * s x +
            ∑ k : Fin (n + 1), S i' k * b k
            = ∑ x : Fin (n + 1), ∑ k : Fin (n + 1), S i' k * (G k x * s x) +
                ∑ k : Fin (n + 1), S i' k * b k := by
              congr 1
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        _ = ∑ k : Fin (n + 1), ∑ x : Fin (n + 1), S i' k * (G k x * s x) +
              ∑ k : Fin (n + 1), S i' k * b k := by rw [Finset.sum_comm]
        _ = ∑ k : Fin (n + 1), (S i' k * ∑ x : Fin (n + 1), G k x * s x) +
              ∑ k : Fin (n + 1), S i' k * b k := by
              congr 1
              exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ k : Fin (n + 1), S i' k * ((∑ x : Fin (n + 1), G k x * s x) + b k) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ ↦ (mul_add ..).symm
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := congrFun hGs k
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at hk
    rw [show (∑ x : Fin (n + 1), G k x * s x) + b k = 0 by linarith, mul_zero]
  · simp only [Matrix.borderLower_castSucc_castSucc, Matrix.borderLower_castSucc_last,
      Matrix.borderSymm_castSucc_castSucc, zero_mul, add_zero, mul_zero,
      Fin.castSucc_inj, Fin.snoc_castSucc]
    have hij := congrFun (congrFun hC.mul_eq_diagonal i') j'
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] using hij

/-- **Bordering theorem for Hankel Cholesky factorizations**: given any Cholesky factorization
`(S, h)` of `G_n` and `det G_{n+1} ≠ 0`, bordering `S` with `sHat μ n` and `h` with
`det G_{n+1} / det G_n` produces a Cholesky factorization of `G_{n+1}`. -/
theorem isCholeskyFactorization_border (μ : ℕ → ℝ) (n : ℕ)
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {h : Fin (n + 1) → ℝ}
    (hC : IsCholeskyFactorization
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)) S h)
    (hdet_succ : (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).det ≠ 0) :
    IsCholeskyFactorization
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2))
      (Matrix.borderLower S (sHat μ n))
      (Fin.snoc h
        ((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).det /
          (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det)) := by
  have hhnew_ne :
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)).det /
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det ≠ 0 :=
    div_ne_zero hdet_succ hC.det_ne_zero
  rw [isCholeskyFactorization_iff_mul]
  refine ⟨hC.isUnitLowerTriangular.borderLower (sHat μ n), ?_, border_mul_eq_diagonal μ n hC⟩
  intro i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simpa using hhnew_ne
  · simpa using hC.diag_ne_zero i'

/-- **Recursive Cholesky factorization of Hankel matrices**: if every leading principal Hankel
matrix `G_k` (`k ≤ n`) has nonzero determinant, then `(choleskyS μ n, fun i ↦ choleskyDiag μ i)`
is the symmetric Cholesky factorization of `G_n`. -/
theorem isCholeskyFactorization_choleskyS (μ : ℕ → ℝ) (n : ℕ)
    (hdet : ∀ k ≤ n, (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 1)).det ≠ 0) :
    IsCholeskyFactorization
      (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1))
      (choleskyS μ n) (fun i : Fin (n + 1) ↦ choleskyDiag μ i) := by
  induction n with
  | zero =>
    rw [isCholeskyFactorization_iff_mul]
    refine ⟨isUnitLowerTriangular_choleskyS μ 0, ?_, ?_⟩
    · intro i
      fin_cases i
      have h0 := hdet 0 le_rfl
      simpa [choleskyDiag_zero, Matrix.det_unique, Polynomial.hankelMatrix_apply] using h0
    · ext i j
      fin_cases i; fin_cases j
      simp [choleskyS_zero, choleskyDiag_zero, Polynomial.hankelMatrix_apply]
  | succ k ih =>
    have hprev := ih (fun m hm ↦ hdet m (hm.trans (Nat.le_succ k)))
    have hborder := isCholeskyFactorization_border μ k hprev (hdet (k + 1) le_rfl)
    have hdiag_eq : (fun i : Fin (k + 2) ↦ choleskyDiag μ i) =
        Fin.snoc (fun i : Fin (k + 1) ↦ choleskyDiag μ i)
          ((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 2)).det /
            (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 1)).det) := by
      funext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [choleskyDiag_succ]
      · simp
    rw [choleskyS_succ, hdiag_eq]
    exact hborder

/-- **Sylvester's criterion for Hankel matrices**: `G_n` is positive definite if and only if
every leading principal Hankel determinant `det G_k` (`0 ≤ k ≤ n`) is strictly positive. -/
theorem hankelMatrix_posDef_iff_det_pos (μ : ℕ → ℝ) (n : ℕ) :
    (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).PosDef ↔
      ∀ k ≤ n, 0 < (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 1)).det := by
  constructor
  · intro hpd k hk
    let e : Fin (k + 1) → Fin (n + 1) := Fin.castLE (Nat.succ_le_succ hk)
    have he : Function.Injective e := Fin.castLE_injective (Nat.succ_le_succ hk)
    have hsub :
        ((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).submatrix e e).PosDef :=
      hpd.submatrix he
    have hmat :
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).submatrix e e =
          Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 1) := by
      ext i j
      simp [e, Polynomial.hankelMatrix_apply]
    rw [hmat] at hsub
    exact hsub.det_pos
  · intro hpos
    have hdet : ∀ k ≤ n,
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (k + 1)).det ≠ 0 :=
      fun k hk ↦ (hpos k hk).ne'
    have hC := isCholeskyFactorization_choleskyS μ n hdet
    rw [hC.posDef_iff]
    intro i
    rcases i with ⟨k, hk⟩
    cases k with
    | zero =>
      have h0 := hpos 0 (Nat.zero_le n)
      simpa [choleskyDiag_zero, Matrix.det_unique, Polynomial.hankelMatrix_apply] using h0
    | succ m =>
      rw [choleskyDiag_succ]
      exact div_pos (hpos (m + 1) (Nat.lt_succ_iff.mp hk))
        (hpos m (Nat.le_of_succ_le (Nat.lt_succ_iff.mp hk)))

/-- Sharpness witness for Sylvester's criterion on `2 × 2` Hankel matrices: for the sequence
`μ = (-1, 0, -1, 0, ...)`, `det G₁ = 1 > 0` yet `G₁ = -I₂` is not positive definite. -/
theorem not_posDef_hankelMatrix_two_neg_one :
    let μ : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = 2 then -1 else 0
    0 < (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) 2).det ∧
      ¬ (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) 2).PosDef := by
  intro μ
  constructor
  · rw [Matrix.det_fin_two]
    simp [μ, Polynomial.hankelMatrix_apply]
  · intro hpd
    have hdiag : 0 < Polynomial.hankelMatrix (Polynomial.momentFunctional μ) 2 0 0 := hpd.diag_pos
    simp [μ, Polynomial.hankelMatrix_apply] at hdiag
    linarith

/-- Sharpness witness for `isCholeskyFactorization_border`: for the Dirac delta sequence
`μ = (1, 0, 0, ...)`, `G₀ = [1]` has a Cholesky factorization `(1, ![1])`, yet `G₁` admits no
nonsingular `IsCholeskyFactorization` because `det G₁ = 0`. -/
theorem not_isCholeskyFactorization_diracSeq_one :
    let μ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 0
    IsCholeskyFactorization (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) 1)
        1 (fun _ ↦ 1) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ h : Fin 2 → ℝ,
        ¬ IsCholeskyFactorization
            (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) 2) S h := by
  intro μ
  refine ⟨?_, fun S h hC ↦ ?_⟩
  · rw [isCholeskyFactorization_iff_mul]
    refine ⟨Matrix.isUnitLowerTriangular_one, fun _ ↦ one_ne_zero, ?_⟩
    ext i j
    fin_cases i; fin_cases j
    simp [μ, Polynomial.hankelMatrix_apply]
  · have hdet_ne : (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) 2).det ≠ 0 :=
      hC.det_ne_zero
    have hdet_zero : (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) 2).det = 0 := by
      rw [Matrix.det_fin_two]
      simp [μ, Polynomial.hankelMatrix_apply]
    exact hdet_ne hdet_zero

end HankelBordering

/-! ### 3. Polynomial Reformulation and Formal Determinant Representation -/

section PolynomialReformulation

/-- Convert a coefficient vector `v : Fin (n + 1) → ℝ` into the polynomial
`∑ i : Fin (n + 1), C (v i) * X ^ (i : ℕ)` of degree at most `n`. -/
noncomputable def vecToPoly {n : ℕ} (v : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)

theorem vecToPoly_def {n : ℕ} (v : Fin (n + 1) → ℝ) :
    vecToPoly v = ∑ i : Fin (n + 1), Polynomial.C (v i) * Polynomial.X ^ (i : ℕ) := rfl

@[simp, grind =]
theorem vecToPoly_coeff {n : ℕ} (v : Fin (n + 1) → ℝ) (k : ℕ) :
    (vecToPoly v).coeff k = if hk : k < n + 1 then v ⟨k, hk⟩ else 0 := by
  have hsum : (vecToPoly v).coeff k =
      ∑ i : Fin (n + 1), (Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).coeff k := by
    rw [vecToPoly_def]
    exact map_sum (Polynomial.lcoeff ℝ k) _ _
  rw [hsum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hne
      have hne' : k ≠ (b : ℕ) := fun h ↦ hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : k ≠ (b : ℕ) := fun h ↦ hk (h ▸ b.isLt)
    simp [hne]

/-- Every polynomial `vecToPoly v` for `v : Fin (n + 1) → ℝ` has `natDegree ≤ n`. -/
theorem vecToPoly_natDegree_le {n : ℕ} (v : Fin (n + 1) → ℝ) : (vecToPoly v).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [vecToPoly_coeff, dite_eq_right (by omega)]

@[simp, grind =]
theorem vecToPoly_snoc_zero {n : ℕ} (v : Fin (n + 1) → ℝ) :
    vecToPoly (Fin.snoc v 0) = vecToPoly v := by
  rw [vecToPoly_def, Fin.sum_univ_castSucc]
  simp [vecToPoly_def]

@[simp, grind =]
theorem vecToPoly_zero (n : ℕ) : vecToPoly (0 : Fin (n + 1) → ℝ) = 0 := by
  simp [vecToPoly_def]

@[simp, grind =]
theorem vecToPoly_add {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    vecToPoly (u + v) = vecToPoly u + vecToPoly v := by
  simp [vecToPoly_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem vecToPoly_smul {n : ℕ} (c : ℝ) (v : Fin (n + 1) → ℝ) :
    vecToPoly (c • v) = Polynomial.C c * vecToPoly v := by
  simp [vecToPoly_def, Finset.mul_sum, mul_assoc]

/-- The map `vecToPoly : (Fin (n + 1) → ℝ) → ℝ[X]` is injective. -/
theorem vecToPoly_injective (n : ℕ) : Function.Injective (vecToPoly (n := n)) := by
  intro u v huv
  funext i
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff i) huv
  simpa [vecToPoly_coeff, i.isLt] using hc

/-- Bilinear-form identity identifying the moment functional pairing
`momentFunctional μ (vecToPoly u * vecToPoly v)` with the Hankel quadratic/bilinear pairing
`u ⬝ᵥ (G_n *ᵥ v)`. -/
theorem momentFunctional_vecToPoly_mul (μ : ℕ → ℝ) {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    Polynomial.momentFunctional μ (vecToPoly u * vecToPoly v) =
      dotProduct u
        ((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).mulVec v) := by
  rw [vecToPoly_def, vecToPoly_def, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, dotProduct, Matrix.mulVec,
    Polynomial.hankelMatrix_apply, Polynomial.momentFunctional_X_pow]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : (Polynomial.C (u i) * Polynomial.X ^ (i : ℕ)) *
      (Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) =
      (u i * v j) • (Polynomial.X ^ ((i : ℕ) + (j : ℕ)) : ℝ[X]) := by
    rw [Polynomial.smul_eq_C_mul, map_mul, pow_add]; ring
  rw [hterm, map_smul, Polynomial.momentFunctional_X_pow, smul_eq_mul]; ring

/-- The `k`-th monic polynomial `P_k` built from the last row of `choleskyS μ k`. -/
noncomputable def choleskyPoly (μ : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  vecToPoly (sCol μ k (Fin.last k))

theorem choleskyPoly_def (μ : ℕ → ℝ) (k : ℕ) :
    choleskyPoly μ k = vecToPoly (sCol μ k (Fin.last k)) := rfl

@[simp, grind =]
theorem choleskyPoly_zero (μ : ℕ → ℝ) : choleskyPoly μ 0 = 1 := by
  rw [choleskyPoly_def, vecToPoly_def]
  simp

/-- Coherence of `sCol` under `vecToPoly`: for any `j : Fin (n + 1)`, the polynomial associated
with the `j`-th row of `choleskyS μ n` is `choleskyPoly μ j`. -/
@[simp, grind =]
theorem vecToPoly_sCol (μ : ℕ → ℝ) {n : ℕ} (j : Fin (n + 1)) :
    vecToPoly (sCol μ n j) = choleskyPoly μ j := by
  induction n with
  | zero =>
    fin_cases j
    rfl
  | succ k ih =>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rfl
    · rw [sCol_succ_castSucc, vecToPoly_snoc_zero, ih j']
      simp

/-- Every `choleskyPoly μ k` has exact `natDegree` equal to `k`. -/
@[simp, grind =]
theorem choleskyPoly_natDegree (μ : ℕ → ℝ) (k : ℕ) : (choleskyPoly μ k).natDegree = k := by
  refine le_antisymm (vecToPoly_natDegree_le _) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [choleskyPoly_def, vecToPoly_coeff, dite_eq_left (Nat.lt_succ_self k)]
  have hdiag : sCol μ k (Fin.last k) ⟨k, Nat.lt_succ_self k⟩ = 1 := sCol_apply_diag μ k (Fin.last k)
  rw [hdiag]
  exact one_ne_zero

/-- Every `choleskyPoly μ k` is monic. -/
theorem choleskyPoly_monic (μ : ℕ → ℝ) (k : ℕ) : (choleskyPoly μ k).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, choleskyPoly_natDegree, choleskyPoly_def,
    vecToPoly_coeff, dite_eq_left (Nat.lt_succ_self k)]
  exact sCol_apply_diag μ k (Fin.last k)

/-- Orthogonality pairing of the Cholesky polynomials for a quasi-definite moment sequence:
`momentFunctional μ (choleskyPoly μ i * choleskyPoly μ j) = if i = j then choleskyDiag μ i else 0`.
-/
theorem momentFunctional_choleskyPoly_mul (μ : ℕ → ℝ)
    (hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ)) (i j : ℕ) :
    Polynomial.momentFunctional μ (choleskyPoly μ i * choleskyPoly μ j) =
      if i = j then choleskyDiag μ i else 0 := by
  let n : ℕ := max i j
  let i' : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩
  let j' : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩
  have hC := isCholeskyFactorization_choleskyS μ n (fun k _ ↦ hQ.det_ne_zero (k + 1))
  have horth := (hC.columns_orthogonal).2 i' j'
  have hi : choleskyPoly μ i = vecToPoly (sCol μ n i') := (vecToPoly_sCol μ i').symm
  have hj : choleskyPoly μ j = vecToPoly (sCol μ n j') := (vecToPoly_sCol μ j').symm
  rw [hi, hj, momentFunctional_vecToPoly_mul]
  simp only [sCol_eq_row] at horth ⊢
  rw [horth]
  have hiff : i' = j' ↔ i = j := by simp [i', j', Fin.ext_iff]
  simp [hiff, i']

/-- **Formal orthogonal polynomial family from Cholesky factorization**: whenever
`Polynomial.momentFunctional μ` is quasi-definite, `choleskyPoly μ` is a formal orthogonal
polynomial family for `Polynomial.momentFunctional μ`, with squared norms
`choleskyDiag μ i`. -/
theorem isOrthogonalFamily_choleskyPoly (μ : ℕ → ℝ)
    (hQ : Polynomial.IsQuasiDefinite (Polynomial.momentFunctional μ)) :
    Polynomial.IsOrthogonalFamily (Polynomial.momentFunctional μ) (choleskyPoly μ) ∧
      ∀ i j : ℕ, Polynomial.momentFunctional μ (choleskyPoly μ i * choleskyPoly μ j) =
        if i = j then choleskyDiag μ i else 0 := by
  have hpair := momentFunctional_choleskyPoly_mul μ hQ
  refine ⟨⟨fun i ↦ ⟨choleskyPoly_natDegree μ i, (choleskyPoly_monic μ i).ne_zero⟩,
    fun i j hij ↦ by rw [hpair i j, ite_eq_right hij], fun i ↦ ?_⟩, hpair⟩
  rw [sq, hpair i i, ite_eq_left rfl]
  cases i with
  | zero =>
    simpa [choleskyDiag_zero, Matrix.det_unique, Polynomial.hankelMatrix_apply] using
      hQ.det_ne_zero 1
  | succ k =>
    rw [choleskyDiag_succ]
    exact div_ne_zero (hQ.det_ne_zero (k + 2)) (hQ.det_ne_zero (k + 1))

/-- The `(n + 2) × (n + 2)` matrix over `ℝ[X]` whose first `n + 1` rows are the constant
polynomials `C (G_{n+1} i j)` and whose last row is `(1, X, ..., X^{n+1})`. -/
noncomputable def hankelPolyMatrix (μ : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ[X] :=
  Matrix.of fun i j ↦
    Fin.lastCases (Polynomial.X ^ (j : ℕ))
      (fun i' ↦ Polynomial.C
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2) i'.castSucc j)) i

theorem hankelPolyMatrix_def (μ : ℕ → ℝ) (n : ℕ) :
    hankelPolyMatrix μ n = Matrix.of fun i j ↦
      Fin.lastCases (Polynomial.X ^ (j : ℕ))
        (fun i' ↦ Polynomial.C
          (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2) i'.castSucc j)) i :=
  rfl

@[simp, grind =]
theorem hankelPolyMatrix_castSucc (μ : ℕ → ℝ) (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    hankelPolyMatrix μ n i.castSucc j =
      Polynomial.C
        (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2) i.castSucc j) := by
  simp [hankelPolyMatrix]

@[simp, grind =]
theorem hankelPolyMatrix_last (μ : ℕ → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    hankelPolyMatrix μ n (Fin.last (n + 1)) j = Polynomial.X ^ (j : ℕ) := by
  simp [hankelPolyMatrix]

/-- **Formal determinant formula for `choleskyPoly μ (n + 1)`**: whenever `det G_n ≠ 0`,
`choleskyPoly μ (n + 1) = C (det G_n)⁻¹ * (hankelPolyMatrix μ n).det`. -/
theorem choleskyPoly_succ_eq_det (μ : ℕ → ℝ) (n : ℕ)
    (hdet : (Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det ≠ 0) :
    choleskyPoly μ (n + 1) =
      Polynomial.C ((Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)).det)⁻¹ *
        (hankelPolyMatrix μ n).det := by
  let G := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 1)
  let G' := Polynomial.hankelMatrix (Polynomial.momentFunctional μ) (n + 2)
  have hsymm : G'.adjugate.IsSymm := (Polynomial.isSymm_hankelMatrix _ _).adjugate
  have hdet_exp : (hankelPolyMatrix μ n).det =
      ∑ j : Fin (n + 2),
        Polynomial.C (G'.adjugate (Fin.last (n + 1)) j) * Polynomial.X ^ (j : ℕ) := by
    rw [Matrix.det_succ_row (hankelPolyMatrix μ n) (Fin.last (n + 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hankelPolyMatrix_last]
    have hsub : (hankelPolyMatrix μ n).submatrix (Fin.last (n + 1)).succAbove j.succAbove =
        Polynomial.C.mapMatrix (G'.submatrix (Fin.last (n + 1)).succAbove j.succAbove) := by
      ext a b
      simp [Matrix.submatrix_apply, Fin.succAbove_last, RingHom.mapMatrix_apply, G']
    have hadj : G'.adjugate (Fin.last (n + 1)) j =
        (-1) ^ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) + (j : ℕ)) *
          (G'.submatrix (Fin.last (n + 1)).succAbove j.succAbove).det := by
      rw [← hsymm.apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
    rw [hsub, ← RingHom.map_det Polynomial.C, hadj, map_mul, map_pow, map_neg, map_one]
    ring
  rw [hdet_exp, Finset.mul_sum, choleskyPoly_def, sCol_succ_last, vecToPoly_def]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.snoc_castSucc, sHat_eq_adjugate_div_det μ n hdet j, div_eq_inv_mul, map_mul,
      mul_assoc]
  · rw [Fin.snoc_last, hankelMatrix_adjugate_last_last μ n, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hdet, map_one, one_mul]

end PolynomialReformulation

end OrthogonalPolynomial

end Papers.arxiv_2302_12035
