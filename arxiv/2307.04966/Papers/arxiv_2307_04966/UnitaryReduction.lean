module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.Optimization.Control.QParameterization
public import Papers.arxiv_2307_04966.SystemDynamics
public import Papers.arxiv_2307_04966.YoulaRegret
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Tactic.Abel

/-!
# Block Cholesky Factors and Unitary Transfer Reduction

Formalizes the block lower-triangular inner and outer minimal Cholesky factorizations of the
system Gram matrices $S, T, U, V$, the unitary operators $\Theta, \Psi$, the transformed transfer
operator $\Theta T(E) \Psi$, and the transformed regret matrix $\bar{\mathcal{C}}_K$
(`main.tex:294–360`) of `arXiv:2307.04966v1`.

## Main declarations

- `blockOuterFactor`, `blockInnerFactor`, `factorS`, `factorT`, `factorU`, `factorV`
- `unitaryTheta`, `unitaryPsi`, `nehariW`, `nehariP`, `nehariZ`
- `transformedTransferOp`, `transformedRegretMat`, `transformedTransferOp_eq_fromBlocks`

## Source correspondence

- `main.tex:295–312` (`eq::V`): `factorS`, `factorT`, `factorU`, `factorV`, `unitaryTheta`,
  `unitaryPsi`, `unitaryTheta_mem_unitaryGroup`, `unitaryPsi_mem_unitaryGroup`.
- `main.tex:318, 355–359` (`eq::Z`, `eq::W`, `eq::P`): `nehariW`, `nehariP`, `nehariZ`,
  `transformedTransferOp`, `transformedRegretMat`, `transformedTransferOp_eq_fromBlocks`.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2307_04966

/-! ### Block Lower-Triangular Inner and Outer Minimal Cholesky Factors -/

section BlockCholeskyDefs

variable {N k : ℕ}

private def prodLexEquiv (N k : ℕ) : (Fin N × Fin k) ≃ (Fin N ×ₗ Fin k) where
  toFun := toLex
  invFun := ofLex
  left_inv _ := rfl
  right_inv _ := rfl

private def prodDualLexEquiv (N k : ℕ) : (Fin N × Fin k) ≃ (Fin N ×ₗ Fin k)ᵒᵈ where
  toFun p := OrderDual.toDual (toLex p)
  invFun p := ofLex (OrderDual.ofDual p)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma inv_submatrix_equiv {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing R] (M : Matrix β β R) (e : α ≃ β) (hM : IsUnit M) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.submatrix_mul_equiv M M⁻¹ e e e, Matrix.mul_nonsing_inv M hdet,
    Matrix.submatrix_one_equiv]

private lemma isUnit_submatrix_equiv {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing R] {M : Matrix β β R} (e : α ≃ β) (hM : IsUnit M) :
    IsUnit (M.submatrix e e) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨⟨M.submatrix e e, M⁻¹.submatrix e e, ?_, ?_⟩, rfl⟩
  · rw [Matrix.submatrix_mul_equiv M M⁻¹ e e e, Matrix.mul_nonsing_inv M hdet,
      Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv M⁻¹ M e e e, Matrix.nonsing_inv_mul M hdet,
      Matrix.submatrix_one_equiv]

/-- Outer block lower-triangular minimal Cholesky factor `L` (`L * Lᵀ = A`) for a positive definite
matrix `A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ`. -/
public def blockOuterFactor {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ :=
  (hA.submatrix (prodLexEquiv N k).symm.injective).posSemidef.minimalCholesky.submatrix
    (prodLexEquiv N k) (prodLexEquiv N k)

/-- `blockOuterFactor hA` is block lower-triangular (`IsBlockLowerTriangular`). -/
public theorem blockOuterFactor_isBlockLowerTriangular
    {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    (blockOuterFactor hA).IsBlockLowerTriangular := by
  intro t τ i j hlt
  have hlex : prodLexEquiv N k (t, i) < prodLexEquiv N k (τ, j) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
  exact (hA.submatrix (prodLexEquiv N k).symm.injective).posSemidef.minimalCholesky_isMinimal
    |>.isLowerTriangular hlex

/-- `blockOuterFactor hA` is invertible for positive definite `A`. -/
public theorem blockOuterFactor_isUnit {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ}
    (hA : A.PosDef) : IsUnit (blockOuterFactor hA) :=
  isUnit_submatrix_equiv (prodLexEquiv N k)
    (PosSemidef.minimalCholesky_isPosDiag_of_posDef
      (hA.submatrix (prodLexEquiv N k).symm.injective)).isUnit

/-- The inverse of `blockOuterFactor hA` is block lower-triangular. -/
public theorem blockOuterFactor_inv_isBlockLowerTriangular
    {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    (blockOuterFactor hA)⁻¹.IsBlockLowerTriangular := by
  have hpos := PosSemidef.minimalCholesky_isPosDiag_of_posDef
    (hA.submatrix (prodLexEquiv N k).symm.injective)
  rw [blockOuterFactor, inv_submatrix_equiv _ (prodLexEquiv N k) hpos.isUnit]
  intro t τ i j hlt
  have hlex : prodLexEquiv N k (t, i) < prodLexEquiv N k (τ, j) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
  exact hpos.inv.isLowerTriangular hlex

/-- Outer Cholesky identity `blockOuterFactor hA * (blockOuterFactor hA)ᵀ = A`. -/
public theorem blockOuterFactor_mul_transpose
    {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    blockOuterFactor hA * (blockOuterFactor hA)ᵀ = A := by
  set e := prodLexEquiv N k
  have hL := (hA.submatrix e.symm.injective).posSemidef.minimalCholesky_mul_transpose
  rw [blockOuterFactor, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv _ _ e e e, hL]
  ext p q
  simp [e]

/-- The outer block Cholesky factor of the identity matrix `1` is `1`. -/
public theorem blockOuterFactor_one :
    blockOuterFactor (Matrix.PosDef.one : (1 : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ).PosDef) =
      1 := by
  set e := prodLexEquiv N k
  have hsub1 : (1 : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ).submatrix e.symm e.symm = 1 :=
    Matrix.submatrix_one_equiv e.symm
  have hchol : ((Matrix.PosDef.one :
      (1 : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ).PosDef).submatrix
      e.symm.injective).posSemidef.minimalCholesky = 1 := by
    rw [PosSemidef.minimalCholesky_congr _ Matrix.PosDef.one.posSemidef hsub1]
    exact PosSemidef.minimalCholesky_one _
  rw [blockOuterFactor, hchol, Matrix.submatrix_one_equiv]

/-- Inner block lower-triangular minimal Cholesky factor `L` (`Lᵀ * L = A`) for a positive definite
matrix `A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ`. -/
public def blockInnerFactor {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ :=
  ((hA.submatrix (prodDualLexEquiv N k).symm.injective).posSemidef.minimalCholesky)ᵀ.submatrix
    (prodDualLexEquiv N k) (prodDualLexEquiv N k)

/-- `blockInnerFactor hA` is block lower-triangular (`IsBlockLowerTriangular`). -/
public theorem blockInnerFactor_isBlockLowerTriangular
    {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    (blockInnerFactor hA).IsBlockLowerTriangular := by
  intro t τ i j hlt
  have hdual : prodDualLexEquiv N k (τ, j) < prodDualLexEquiv N k (t, i) := by
    change prodLexEquiv N k (t, i) < prodLexEquiv N k (τ, j)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
  change (hA.submatrix (prodDualLexEquiv N k).symm.injective).posSemidef.minimalCholesky
      (prodDualLexEquiv N k (τ, j)) (prodDualLexEquiv N k (t, i)) = 0
  exact (hA.submatrix (prodDualLexEquiv N k).symm.injective).posSemidef.minimalCholesky_isMinimal
    |>.isLowerTriangular hdual

/-- `blockInnerFactor hA` is invertible for positive definite `A`. -/
public theorem blockInnerFactor_isUnit {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ}
    (hA : A.PosDef) : IsUnit (blockInnerFactor hA) := by
  have hpos := PosSemidef.minimalCholesky_isPosDiag_of_posDef
    (hA.submatrix (prodDualLexEquiv N k).symm.injective)
  have hunitT : IsUnit
      ((hA.submatrix (prodDualLexEquiv N k).symm.injective).posSemidef.minimalCholesky)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hpos.isUnit
  exact isUnit_submatrix_equiv (prodDualLexEquiv N k) hunitT

/-- The inverse of `blockInnerFactor hA` is block lower-triangular. -/
public theorem blockInnerFactor_inv_isBlockLowerTriangular
    {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    (blockInnerFactor hA)⁻¹.IsBlockLowerTriangular := by
  set e := prodDualLexEquiv N k
  set R₀ := (hA.submatrix e.symm.injective).posSemidef.minimalCholesky
  have hpos : R₀.IsPosDiagLowerTriangular :=
    PosSemidef.minimalCholesky_isPosDiag_of_posDef (hA.submatrix e.symm.injective)
  have hunitT : IsUnit R₀ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hpos.isUnit
  have hinvT : (R₀ᵀ)⁻¹ = (R₀⁻¹)ᵀ := (Matrix.transpose_nonsing_inv R₀).symm
  rw [blockInnerFactor, inv_submatrix_equiv _ e hunitT, hinvT]
  intro t τ i j hlt
  have hdual : e (τ, j) < e (t, i) := by
    change prodLexEquiv N k (t, i) < prodLexEquiv N k (τ, j)
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
  exact hpos.inv.isLowerTriangular hdual

/-- Inner Cholesky identity `(blockInnerFactor hA)ᵀ * blockInnerFactor hA = A`. -/
public theorem blockInnerFactor_transpose_mul
    {A : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ} (hA : A.PosDef) :
    (blockInnerFactor hA)ᵀ * blockInnerFactor hA = A := by
  set e := prodDualLexEquiv N k
  have hL := (hA.submatrix e.symm.injective).posSemidef.minimalCholesky_mul_transpose
  rw [blockInnerFactor, Matrix.transpose_submatrix, Matrix.transpose_transpose,
    Matrix.submatrix_mul_equiv _ _ e e e, hL]
  ext p q
  simp [e]

/-- The inner block Cholesky factor of the identity matrix `1` is `1`. -/
public theorem blockInnerFactor_one :
    blockInnerFactor (Matrix.PosDef.one : (1 : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ).PosDef) =
      1 := by
  set e := prodDualLexEquiv N k
  have hsub1 : (1 : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ).submatrix e.symm e.symm = 1 :=
    Matrix.submatrix_one_equiv e.symm
  have hchol : ((Matrix.PosDef.one :
      (1 : Matrix (Fin N × Fin k) (Fin N × Fin k) ℝ).PosDef).submatrix
      e.symm.injective).posSemidef.minimalCholesky = 1 := by
    rw [PosSemidef.minimalCholesky_congr _ Matrix.PosDef.one.posSemidef hsub1]
    exact PosSemidef.minimalCholesky_one _
  rw [blockInnerFactor, hchol, Matrix.transpose_one, Matrix.submatrix_one_equiv]

end BlockCholeskyDefs

@[expose] public section

/-! ### System Gram Factorizations and Unitary Operators $\Theta, \Psi$ -/

section SystemFactorsAndUnitary

variable {N n m p : ℕ}

/-- Block lower-triangular outer Cholesky factor $S^{1/2}$ satisfying $S^{1/2} S^{T/2} = I + F F^T$.
-/
def factorS (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  blockOuterFactor (gramS_posDef F)

/-- Block lower-triangular inner Cholesky factor $T^{1/2}$ satisfying $T^{T/2} T^{1/2} = I + F^T F$.
-/
def factorT (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  blockInnerFactor (gramT_posDef F)

theorem factorT_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    factorT F = blockInnerFactor (gramT_posDef F) := rfl

/-- Block lower-triangular outer Cholesky factor $U^{1/2}$ satisfying $U^{1/2} U^{T/2} = I + L L^T$.
-/
def factorU (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ :=
  blockOuterFactor (gramU_posDef L)

theorem factorU_def (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    factorU L = blockOuterFactor (gramU_posDef L) := rfl

/-- Block lower-triangular inner Cholesky factor $V^{1/2}$ satisfying $V^{T/2} V^{1/2} = I + L^T L$.
-/
def factorV (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  blockInnerFactor (gramV_posDef L)

/-- Outer Cholesky factorization $S^{1/2} (S^{1/2})^T = I + F F^T$. -/
theorem factorS_mul_transpose (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    factorS F * (factorS F)ᵀ = gramS F :=
  blockOuterFactor_mul_transpose (gramS_posDef F)

/-- Inner Cholesky factorization $(T^{1/2})^T T^{1/2} = I + F^T F$. -/
theorem factorT_transpose_mul (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    (factorT F)ᵀ * factorT F = gramT F :=
  blockInnerFactor_transpose_mul (gramT_posDef F)

/-- Outer Cholesky factorization $U^{1/2} (U^{1/2})^T = I + L L^T$. -/
theorem factorU_mul_transpose (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    factorU L * (factorU L)ᵀ = gramU L :=
  blockOuterFactor_mul_transpose (gramU_posDef L)

/-- Inner Cholesky factorization $(V^{1/2})^T V^{1/2} = I + L^T L$. -/
theorem factorV_transpose_mul (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    (factorV L)ᵀ * factorV L = gramV L :=
  blockInnerFactor_transpose_mul (gramV_posDef L)

/-- `factorS F` is invertible. -/
theorem isUnit_factorS (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) : IsUnit (factorS F) :=
  blockOuterFactor_isUnit (gramS_posDef F)

/-- `factorT F` is invertible. -/
theorem isUnit_factorT (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) : IsUnit (factorT F) :=
  blockInnerFactor_isUnit (gramT_posDef F)

/-- `factorU L` is invertible. -/
theorem isUnit_factorU (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) : IsUnit (factorU L) :=
  blockOuterFactor_isUnit (gramU_posDef L)

/-- `factorV L` is invertible. -/
theorem isUnit_factorV (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) : IsUnit (factorV L) :=
  blockInnerFactor_isUnit (gramV_posDef L)

/-- `factorT F` is causal (`IsBlockLowerTriangular`). -/
theorem factorT_isBlockLowerTriangular (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    (factorT F).IsBlockLowerTriangular :=
  blockInnerFactor_isBlockLowerTriangular (gramT_posDef F)

/-- `(factorT F)⁻¹` is causal (`IsBlockLowerTriangular`). -/
theorem factorT_inv_isBlockLowerTriangular (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    (factorT F)⁻¹.IsBlockLowerTriangular :=
  blockInnerFactor_inv_isBlockLowerTriangular (gramT_posDef F)

/-- `factorU L` is causal (`IsBlockLowerTriangular`). -/
theorem factorU_isBlockLowerTriangular (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    (factorU L).IsBlockLowerTriangular :=
  blockOuterFactor_isBlockLowerTriangular (gramU_posDef L)

/-- `(factorU L)⁻¹` is causal (`IsBlockLowerTriangular`). -/
theorem factorU_inv_isBlockLowerTriangular (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    (factorU L)⁻¹.IsBlockLowerTriangular :=
  blockOuterFactor_inv_isBlockLowerTriangular (gramU_posDef L)

private lemma outer_inv_gram_inv_transpose {α : Type*} [Fintype α] [DecidableEq α]
    {L G : Matrix α α ℝ} (hunit : IsUnit L) (hgram : L * Lᵀ = G) :
    L⁻¹ * G * (L⁻¹)ᵀ = 1 := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hunit
  have hdetT : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
  calc L⁻¹ * G * (L⁻¹)ᵀ = (L⁻¹ * L) * (Lᵀ * (Lᵀ)⁻¹) := by
        rw [← hgram, Matrix.transpose_nonsing_inv]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.nonsing_inv_mul L hdet, Matrix.mul_nonsing_inv Lᵀ hdetT, Matrix.mul_one]

private lemma inner_inv_transpose_gram_inv {α : Type*} [Fintype α] [DecidableEq α]
    {L G : Matrix α α ℝ} (hunit : IsUnit L) (hgram : Lᵀ * L = G) :
    (L⁻¹)ᵀ * G * L⁻¹ = 1 := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hunit
  have hdetT : IsUnit Lᵀ.det := by rwa [Matrix.det_transpose]
  calc (L⁻¹)ᵀ * G * L⁻¹ = ((Lᵀ)⁻¹ * Lᵀ) * (L * L⁻¹) := by
        rw [← hgram, Matrix.transpose_nonsing_inv]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.nonsing_inv_mul Lᵀ hdetT, Matrix.mul_nonsing_inv L hdet, Matrix.mul_one]

/-- Unitary matrix $\Theta = \mathrm{diag}(S^{-1/2}, T^{-T/2}) \begin{bmatrix} I & -F \\ F^T & I
\end{bmatrix}$ (`eq. (296)`). -/
def unitaryTheta (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    Matrix (RespIdx N n m) (RespIdx N n m) ℝ :=
  Matrix.fromBlocks (factorS F)⁻¹ 0 0 ((factorT F)⁻¹)ᵀ *
    Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (-F) Fᵀ
      (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)

/-- Right orthogonality identity $\Theta \Theta^T = I$. -/
theorem unitaryTheta_mul_transpose (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    unitaryTheta F * (unitaryTheta F)ᵀ = 1 := by
  have hmid : Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (-F) Fᵀ
        (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) *
      (Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (-F) Fᵀ
        (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ))ᵀ =
      Matrix.fromBlocks (gramS F) 0 0 (gramT F) := by
    rw [Matrix.fromBlocks_transpose]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.fromBlocks_multiply, gramS_def, gramT_def, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel, add_comm]
  calc unitaryTheta F * (unitaryTheta F)ᵀ
      = Matrix.fromBlocks (factorS F)⁻¹ 0 0 ((factorT F)⁻¹)ᵀ *
          (Matrix.fromBlocks 1 (-F) Fᵀ 1 * (Matrix.fromBlocks 1 (-F) Fᵀ 1)ᵀ) *
          (Matrix.fromBlocks (factorS F)⁻¹ 0 0 ((factorT F)⁻¹)ᵀ)ᵀ := by
          rw [unitaryTheta, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = Matrix.fromBlocks (factorS F)⁻¹ 0 0 ((factorT F)⁻¹)ᵀ *
          Matrix.fromBlocks (gramS F) 0 0 (gramT F) *
          Matrix.fromBlocks ((factorS F)⁻¹)ᵀ 0 0 (factorT F)⁻¹ := by
          rw [hmid, Matrix.fromBlocks_transpose]
          simp only [Matrix.transpose_zero, Matrix.transpose_transpose]
    _ = 1 := by
          rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          rw [outer_inv_gram_inv_transpose (isUnit_factorS F) (factorS_mul_transpose F),
            inner_inv_transpose_gram_inv (isUnit_factorT F) (factorT_transpose_mul F),
            Matrix.fromBlocks_one]

/-- Left orthogonality identity $\Theta^T \Theta = I$. -/
theorem unitaryTheta_transpose_mul (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    (unitaryTheta F)ᵀ * unitaryTheta F = 1 :=
  mul_eq_one_comm.mp (unitaryTheta_mul_transpose F)

/-- `unitaryTheta F` belongs to the orthogonal/unitary matrix group. -/
theorem unitaryTheta_mem_unitaryGroup (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ) :
    unitaryTheta F ∈ Matrix.unitaryGroup (RespIdx N n m) ℝ :=
  Matrix.mem_unitaryGroup_iff'.mpr <| by
    simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitaryTheta_transpose_mul F

/-- Unitary matrix $\Psi = \begin{bmatrix} I & L^T \\ -L & I \end{bmatrix}
\mathrm{diag}(V^{-1/2}, U^{-T/2})$ (`eq. (301)`). -/
def unitaryPsi (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (JointIdx N n p) (JointIdx N n p) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) Lᵀ (-L)
      (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) *
    Matrix.fromBlocks (factorV L)⁻¹ 0 0 ((factorU L)⁻¹)ᵀ

/-- Left orthogonality identity $\Psi^T \Psi = I$. -/
theorem unitaryPsi_transpose_mul (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    (unitaryPsi L)ᵀ * unitaryPsi L = 1 := by
  have hmid : (Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) Lᵀ (-L)
        (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ))ᵀ *
      Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) Lᵀ (-L)
        (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) =
      Matrix.fromBlocks (gramV L) 0 0 (gramU L) := by
    rw [Matrix.fromBlocks_transpose]
    simp only [Matrix.transpose_one, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.fromBlocks_multiply, gramV_def, gramU_def, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel, add_comm]
  calc (unitaryPsi L)ᵀ * unitaryPsi L
      = (Matrix.fromBlocks (factorV L)⁻¹ 0 0 ((factorU L)⁻¹)ᵀ)ᵀ *
          ((Matrix.fromBlocks 1 Lᵀ (-L) 1)ᵀ * Matrix.fromBlocks 1 Lᵀ (-L) 1) *
          Matrix.fromBlocks (factorV L)⁻¹ 0 0 ((factorU L)⁻¹)ᵀ := by
          rw [unitaryPsi, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = Matrix.fromBlocks ((factorV L)⁻¹)ᵀ 0 0 (factorU L)⁻¹ *
          Matrix.fromBlocks (gramV L) 0 0 (gramU L) *
          Matrix.fromBlocks (factorV L)⁻¹ 0 0 ((factorU L)⁻¹)ᵀ := by
          rw [hmid, Matrix.fromBlocks_transpose]
          simp only [Matrix.transpose_zero, Matrix.transpose_transpose]
    _ = 1 := by
          rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
          rw [inner_inv_transpose_gram_inv (isUnit_factorV L) (factorV_transpose_mul L),
            outer_inv_gram_inv_transpose (isUnit_factorU L) (factorU_mul_transpose L),
            Matrix.fromBlocks_one]

/-- Right orthogonality identity $\Psi \Psi^T = I$. -/
theorem unitaryPsi_mul_transpose (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    unitaryPsi L * (unitaryPsi L)ᵀ = 1 :=
  mul_eq_one_comm.mp (unitaryPsi_transpose_mul L)

/-- `unitaryPsi L` belongs to the orthogonal/unitary matrix group. -/
theorem unitaryPsi_mem_unitaryGroup (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    unitaryPsi L ∈ Matrix.unitaryGroup (JointIdx N n p) ℝ :=
  Matrix.mem_unitaryGroup_iff'.mpr <| by
    simpa only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitaryPsi_transpose_mul L

end SystemFactorsAndUnitary

/-! ### Transformed Operators $W, P, Z, \Theta T(E) \Psi, \bar{\mathcal{C}}_K$ -/

section TransformedOperators

variable {N n m p : ℕ}

/-- Matrix $W = -T^{-T/2} F^T G L^T U^{-T/2}$ (`eq::W`). -/
def nehariW (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  -((factorT F)⁻¹)ᵀ * Fᵀ * G * Lᵀ * ((factorU L)⁻¹)ᵀ

/-- Matrix $P = V^{-T/2} G^T F T^{-1/2}$ (`eq::P`). -/
def nehariP (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ :=
  ((factorV L)⁻¹)ᵀ * Gᵀ * F * (factorT F)⁻¹

/-- Transformed Youla residual $Z = T^{1/2} E U^{1/2} - W$ (`eq::Z`). -/
def nehariZ (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ :=
  factorT F * E * factorU L - nehariW F G L

/-- Unitary-transformed transfer operator $\Theta T(E) \Psi$. -/
def transformedTransferOp (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (RespIdx N n m) (JointIdx N n p) ℝ :=
  unitaryTheta F * transferOpOfYoula F G L E * unitaryPsi L

/-- Unitary-transformed regret matrix
$\bar{\mathcal{C}}_K = (\Theta T_K \Psi)^T (\Theta T_K \Psi) -
(\Theta T_{K_0} \Psi)^T (\Theta T_{K_0} \Psi)$ (`eq. (318)`). -/
def transformedRegretMat (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    Matrix (JointIdx N n p) (JointIdx N n p) ℝ :=
  (unitaryTheta F * transferOp F G J L K * unitaryPsi L)ᵀ *
      (unitaryTheta F * transferOp F G J L K * unitaryPsi L) -
    (unitaryTheta F * benchmarkTransferOp F G L * unitaryPsi L)ᵀ *
      (unitaryTheta F * benchmarkTransferOp F G L * unitaryPsi L)

theorem nehariZ_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    nehariZ F G L E = factorT F * E * factorU L - nehariW F G L := rfl

theorem nehariW_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    nehariW F G L = -((factorT F)⁻¹)ᵀ * Fᵀ * G * Lᵀ * ((factorU L)⁻¹)ᵀ := rfl

theorem nehariP_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    nehariP F G L = ((factorV L)⁻¹)ᵀ * Gᵀ * F * (factorT F)⁻¹ := rfl

theorem transformedRegretMat_def (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    transformedRegretMat F G J L K =
      (unitaryTheta F * transferOp F G J L K * unitaryPsi L)ᵀ *
          (unitaryTheta F * transferOp F G J L K * unitaryPsi L) -
        (unitaryTheta F * benchmarkTransferOp F G L * unitaryPsi L)ᵀ *
          (unitaryTheta F * benchmarkTransferOp F G L * unitaryPsi L) := rfl

/-- Hassibi–Sayed–Kailath $2 \times 2$ block decomposition of the unitary-transformed transfer
operator $\Theta T(E) \Psi$, isolating the Youla parameter $E$ in the $(2, 2)$ block $Z(E)$. -/
theorem transformedTransferOp_eq_fromBlocks (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    transformedTransferOp F G L E =
      Matrix.fromBlocks
        ((factorS F)⁻¹ * G * (factorV L)⁻¹)
        ((factorS F)⁻¹ * G * Lᵀ * ((factorU L)⁻¹)ᵀ)
        (((factorT F)⁻¹)ᵀ * Fᵀ * G * (factorV L)⁻¹)
        (nehariZ F G L E) := by
  have hTleft : ((factorT F)⁻¹)ᵀ * gramT F = factorT F := by
    have hdetT : IsUnit (factorT F)ᵀ.det := by
      rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact isUnit_factorT F
    calc ((factorT F)⁻¹)ᵀ * gramT F = ((factorT F)ᵀ)⁻¹ * ((factorT F)ᵀ * factorT F) := by
          rw [Matrix.transpose_nonsing_inv, factorT_transpose_mul]
      _ = (((factorT F)ᵀ)⁻¹ * (factorT F)ᵀ) * factorT F := (Matrix.mul_assoc _ _ _).symm
      _ = factorT F := by rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mul]
  have hUright : gramU L * ((factorU L)⁻¹)ᵀ = factorU L := by
    have hdetU : IsUnit (factorU L)ᵀ.det := by
      rw [Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
      exact isUnit_factorU L
    calc gramU L * ((factorU L)⁻¹)ᵀ = (factorU L * (factorU L)ᵀ) * ((factorU L)ᵀ)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv, factorU_mul_transpose]
      _ = factorU L * ((factorU L)ᵀ * ((factorU L)ᵀ)⁻¹) := Matrix.mul_assoc _ _ _
      _ = factorU L := by rw [Matrix.mul_nonsing_inv _ hdetU, Matrix.mul_one]
  set BF : Matrix (RespIdx N n m) (RespIdx N n m) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) F
      (0 : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ)
      (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ)
  set BE : Matrix (RespIdx N n m) (JointIdx N n p) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
      (0 : Matrix (Fin N × Fin n) (Fin N × Fin p) ℝ)
      (0 : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) E
  set BL : Matrix (JointIdx N n p) (JointIdx N n p) ℝ :=
    Matrix.fromBlocks (0 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
      (0 : Matrix (Fin N × Fin n) (Fin N × Fin p) ℝ) L
      (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ)
  have hsplit : transferOpOfYoula F G L E =
      Matrix.fromBlocks G (0 : Matrix (Fin N × Fin n) (Fin N × Fin p) ℝ)
        (0 : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) 0 + BF * BE * BL := by
    rw [transferOpOfYoula_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
    simp [Matrix.mul_assoc, add_comm]
  have hThetaE : unitaryTheta F * BF =
      Matrix.fromBlocks (0 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) 0 0 (factorT F) := by
    rw [unitaryTheta, Matrix.mul_assoc]
    have h1 : Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) (-F) Fᵀ
          (1 : Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ) * BF =
        Matrix.fromBlocks 0 0 0 (gramT F) := by
      rw [Matrix.fromBlocks_multiply, gramT_def]
      simp [add_comm]
    rw [h1, Matrix.fromBlocks_multiply]
    simp [hTleft]
  have hEPsi : BL * unitaryPsi L =
      Matrix.fromBlocks (0 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) 0 0 (factorU L) := by
    rw [unitaryPsi, ← Matrix.mul_assoc]
    have h1 : BL * Matrix.fromBlocks (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) Lᵀ (-L)
          (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) =
        Matrix.fromBlocks 0 0 0 (gramU L) := by
      rw [Matrix.fromBlocks_multiply, gramU_def]
      simp [add_comm]
    rw [h1, Matrix.fromBlocks_multiply]
    simp [hUright]
  have hTermE : unitaryTheta F * (BF * BE * BL) * unitaryPsi L =
      Matrix.fromBlocks 0 0 0 (factorT F * E * factorU L) := by
    calc unitaryTheta F * (BF * BE * BL) * unitaryPsi L
        = (unitaryTheta F * BF) * BE * (BL * unitaryPsi L) := by simp only [Matrix.mul_assoc]
      _ = Matrix.fromBlocks 0 0 0 (factorT F) * BE * Matrix.fromBlocks 0 0 0 (factorU L) := by
            rw [hThetaE, hEPsi]
      _ = Matrix.fromBlocks 0 0 0 (factorT F * E * factorU L) := by
            rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
            simp [Matrix.mul_assoc]
  have hTermG : unitaryTheta F *
      Matrix.fromBlocks G (0 : Matrix (Fin N × Fin n) (Fin N × Fin p) ℝ)
        (0 : Matrix (Fin N × Fin m) (Fin N × Fin n) ℝ) 0 * unitaryPsi L =
      Matrix.fromBlocks
        ((factorS F)⁻¹ * G * (factorV L)⁻¹)
        ((factorS F)⁻¹ * G * Lᵀ * ((factorU L)⁻¹)ᵀ)
        (((factorT F)⁻¹)ᵀ * Fᵀ * G * (factorV L)⁻¹)
        (((factorT F)⁻¹)ᵀ * Fᵀ * G * Lᵀ * ((factorU L)⁻¹)ᵀ) := by
    rw [unitaryTheta, unitaryPsi]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.mul_assoc]
  rw [transformedTransferOp, hsplit, Matrix.mul_add, Matrix.add_mul, hTermG, hTermE,
    Matrix.fromBlocks_add]
  simp [nehariZ_def, nehariW_def, sub_eq_add_neg, add_comm, Matrix.mul_assoc]

end TransformedOperators

end

end Papers.arxiv_2307_04966
