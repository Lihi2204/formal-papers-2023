module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Pratik Rathore, Shipu
   Zhao, Madeleine Udell, "PROMISE: Preconditioned Stochastic Optimization Methods by
   Incorporating Scalable Curvature Estimates", arXiv:2309.02014,
   https://arxiv.org/abs/2309.02014. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Generalized Linear Model Objectives, Gradients, Hessians, and SSN Preconditioners

Formalizes the generalized linear model (GLM) finite-sum empirical risk objective, scalar
curvature diagonal matrices, exact Fréchet gradients and `TauCeti.hessianOperator` identities,
and the Subsampled Newton (SSN) preconditioner from Zachary Frangella, Pratik Rathore, Shipu
Zhao, and Madeleine Udell, *PROMISE: Preconditioned Stochastic Optimization Methods by
Incorporating Scalable Curvature Estimates*, arXiv:2309.02014.

## Main declarations

* `Papers.arxiv_2309_02014.glmLoss`, `Papers.arxiv_2309_02014.glmObjective`: unregularized
  and `L²`-regularized GLM empirical risk objectives.
* `Papers.arxiv_2309_02014.glmHessianDiag`, `Papers.arxiv_2309_02014.glmHessian`,
  `Papers.arxiv_2309_02014.glmRegHessian`: GLM curvature diagonal, Hessian, and regularized
  Hessian matrices with symmetry and `PosSemidef`/`PosDef` guarantees.
* `Papers.arxiv_2309_02014.ssnPrecond`: Subsampled Newton (SSN) preconditioner with rank-one
  sum, square-root Gram factorization, symmetry, and `PosDef` guarantees.
* `Papers.arxiv_2309_02014.hasGradientAt_glmLoss`,
  `Papers.arxiv_2309_02014.gradient_glmLoss`,
  `Papers.arxiv_2309_02014.hasGradientAt_glmObjective`,
  `Papers.arxiv_2309_02014.gradient_glmObjective`: exact Fréchet and Riesz gradients.
* `Papers.arxiv_2309_02014.hasFDerivAt_gradient_glmLoss`,
  `Papers.arxiv_2309_02014.hessianOperator_glmLoss`,
  `Papers.arxiv_2309_02014.hasFDerivAt_gradient_glmObjective`,
  `Papers.arxiv_2309_02014.hessianOperator_glmObjective`: exact Fréchet derivatives of the
  gradients and `TauCeti.hessianOperator` formulas.

## Source correspondence

Formalized from the compiled (`\preprintfalse`) JMLR revision of `arXiv:2309.02014`
(dated `2023-09-05`; distinct from `arXiv:2309.02014v2` cited in `main.tex:131`):

* `introduction.tex` (compiled): `\label{eq:EmpRiskProb}`
  (`Papers.arxiv_2309_02014.glmObjective`).
* `preconditioners.tex` (compiled): `\label{eq:ssn_precond_glm}`
  (`Papers.arxiv_2309_02014.ssnPrecond`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_02014

open InnerProductSpace Matrix
open scoped Gradient

section GLM

variable {n p b : ℕ}

/-- Unregularized empirical GLM loss `f(w) = (1 / n) ∑_{i=1}^n φ_i((A w)_i)`. -/
def glmLoss (A : Matrix (Fin n) (Fin p) ℝ) (φ : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, φ i ((A *ᵥ w.ofLp) i)

theorem glmLoss_def (A : Matrix (Fin n) (Fin p) ℝ) (φ : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    glmLoss A φ w = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i ((A *ᵥ w.ofLp) i) := rfl

@[simp]
theorem glmLoss_zero_samples (A : Matrix (Fin 0) (Fin p) ℝ) (φ : Fin 0 → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : glmLoss A φ w = 0 := by simp [glmLoss]

@[simp]
theorem glmLoss_zero_loss (A : Matrix (Fin n) (Fin p) ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    glmLoss A (fun _ _ ↦ 0) w = 0 := by simp [glmLoss]

/-- Regularized empirical GLM objective `F(w) = glmLoss A φ w + (ν / 2) ‖w‖²` (`eq:EmpRiskProb`). -/
def glmObjective (A : Matrix (Fin n) (Fin p) ℝ) (φ : Fin n → ℝ → ℝ) (ν : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  glmLoss A φ w + (ν / 2) * ‖w‖ ^ 2

theorem glmObjective_def (A : Matrix (Fin n) (Fin p) ℝ) (φ : Fin n → ℝ → ℝ) (ν : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    glmObjective A φ ν w = glmLoss A φ w + (ν / 2) * ‖w‖ ^ 2 := rfl

@[simp]
theorem glmObjective_zero_reg (A : Matrix (Fin n) (Fin p) ℝ) (φ : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : glmObjective A φ 0 w = glmLoss A φ w := by
  simp [glmObjective]

@[simp]
theorem glmObjective_at_zero (A : Matrix (Fin n) (Fin p) ℝ) (φ : Fin n → ℝ → ℝ) (ν : ℝ) :
    glmObjective A φ ν 0 = (n : ℝ)⁻¹ * ∑ i : Fin n, φ i 0 := by
  simp [glmObjective, glmLoss]

/-- Diagonal matrix `Φ''(A w) = diagonal (fun i ↦ φ''_i((A w)_i))` of scalar second derivatives. -/
def glmHessianDiag (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i : Fin n ↦ φ'' i ((A *ᵥ w.ofLp) i)

theorem glmHessianDiag_def (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    glmHessianDiag A φ'' w = diagonal fun i : Fin n ↦ φ'' i ((A *ᵥ w.ofLp) i) := rfl

@[simp]
theorem glmHessianDiag_apply_self (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    glmHessianDiag A φ'' w i i = φ'' i ((A *ᵥ w.ofLp) i) := by
  simp [glmHessianDiag]

/-- Off-diagonal entries of `glmHessianDiag` vanish. -/
theorem glmHessianDiag_apply_of_ne (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) {i j : Fin n} (hij : i ≠ j) :
    glmHessianDiag A φ'' w i j = 0 := by
  simp [glmHessianDiag, hij]

@[simp]
theorem glmHessianDiag_zero (A : Matrix (Fin n) (Fin p) ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    glmHessianDiag A (fun _ _ ↦ 0) w = 0 := by
  simp [glmHessianDiag]

/-- Symmetry of `glmHessianDiag A φ'' w`. -/
theorem isSymm_glmHessianDiag (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : (glmHessianDiag A φ'' w).IsSymm :=
  isSymm_diagonal _

/-- Positive semidefiniteness of `glmHessianDiag A φ'' w` when `φ''_i((A w)_i) ≥ 0`. -/
theorem posSemidef_glmHessianDiag {A : Matrix (Fin n) (Fin p) ℝ} {φ'' : Fin n → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i)) :
    (glmHessianDiag A φ'' w).PosSemidef :=
  PosSemidef.diagonal hφ''

/-- Unregularized GLM Hessian matrix `(1 / n) • (Aᵀ * Φ''(A w) * A)`. -/
def glmHessian (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • (Aᵀ * glmHessianDiag A φ'' w * A)

theorem glmHessian_def (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    glmHessian A φ'' w = (n : ℝ)⁻¹ • (Aᵀ * glmHessianDiag A φ'' w * A) := rfl

@[simp]
theorem glmHessian_zero_samples (A : Matrix (Fin 0) (Fin p) ℝ) (φ'' : Fin 0 → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : glmHessian A φ'' w = 0 := by simp [glmHessian]

@[simp]
theorem glmHessian_zero_curv (A : Matrix (Fin n) (Fin p) ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    glmHessian A (fun _ _ ↦ 0) w = 0 := by simp [glmHessian]

/-- Rank-one sum expansion `glmHessian A φ'' w = (1 / n) • ∑ i, φ''_i((A w)_i) • a_i a_iᵀ`. -/
theorem glmHessian_eq_sum_vecMulVec (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    glmHessian A φ'' w =
      (n : ℝ)⁻¹ • ∑ i : Fin n, φ'' i ((A *ᵥ w.ofLp) i) • vecMulVec (A i) (A i) := by
  rw [glmHessian_def, glmHessianDiag_def]; congr 1; ext j k
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.sum_apply, transpose_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Square-root Gram factorization `Aᵀ * Φ''(A w) * A = Mᵀ * M` for
`M = diagonal (√(φ''_i((A w)_i))) * A` when `φ'' ≥ 0`. -/
theorem transpose_mul_glmHessianDiag_mul_eq_gram {A : Matrix (Fin n) (Fin p) ℝ}
    {φ'' : Fin n → ℝ → ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i)) :
    Aᵀ * glmHessianDiag A φ'' w * A =
      (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A)ᵀ *
        (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A) := by
  have hsq : (fun i : Fin n ↦
      Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i)) * Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) =
      fun i : Fin n ↦ φ'' i ((A *ᵥ w.ofLp) i) := funext fun i ↦ Real.mul_self_sqrt (hφ'' i)
  calc Aᵀ * glmHessianDiag A φ'' w * A
      = Aᵀ * (diagonal (fun i ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) *
          diagonal (fun i ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i)))) * A := by
        rw [diagonal_mul_diagonal, hsq, glmHessianDiag_def]
    _ = (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A)ᵀ *
          (diagonal (fun i : Fin n ↦ Real.sqrt (φ'' i ((A *ᵥ w.ofLp) i))) * A) := by
        rw [transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]

/-- Symmetry of `glmHessian A φ'' w`. -/
theorem isSymm_glmHessian (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : (glmHessian A φ'' w).IsSymm := by
  rw [glmHessian_def, IsSymm, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_glmHessianDiag A φ'' w).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `glmHessian A φ'' w` when `φ''_i((A w)_i) ≥ 0`. -/
theorem posSemidef_glmHessian {A : Matrix (Fin n) (Fin p) ℝ} {φ'' : Fin n → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i)) :
    (glmHessian A φ'' w).PosSemidef := by
  rw [glmHessian_def]
  have hinner : (Aᵀ * glmHessianDiag A φ'' w * A).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_glmHessianDiag hφ'').conjTranspose_mul_mul_same A
  exact hinner.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Regularized GLM Hessian matrix `∇² F(w) = glmHessian A φ'' w + ν • 1`. -/
def glmRegHessian (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (ν : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  glmHessian A φ'' w + ν • 1

theorem glmRegHessian_def (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (ν : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) :
    glmRegHessian A φ'' ν w = glmHessian A φ'' w + ν • 1 := rfl

@[simp]
theorem glmRegHessian_zero_reg (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : glmRegHessian A φ'' 0 w = glmHessian A φ'' w := by
  simp [glmRegHessian]

/-- Symmetry of `glmRegHessian A φ'' ν w`. -/
theorem isSymm_glmRegHessian (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (ν : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) : (glmRegHessian A φ'' ν w).IsSymm :=
  (isSymm_glmHessian A φ'' w).add (isSymm_one.smul ν)

/-- Positive definiteness of `glmRegHessian A φ'' ν w` when `0 < ν` and `φ''_i((A w)_i) ≥ 0`. -/
theorem posDef_glmRegHessian {A : Matrix (Fin n) (Fin p) ℝ} {φ'' : Fin n → ℝ → ℝ} {ν : ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hν : 0 < ν)
    (hφ'' : ∀ i : Fin n, 0 ≤ φ'' i ((A *ᵥ w.ofLp) i)) :
    (glmRegHessian A φ'' ν w).PosDef := by
  rw [glmRegHessian_def, add_comm]
  exact ((PosDef.one (n := Fin p) (R := ℝ)).smul hν).add_posSemidef (posSemidef_glmHessian hφ'')

/-- Subsampled Newton (SSN) preconditioner (`eq:ssn_precond_glm`) on a batch `B : Fin b → Fin n`. -/
def ssnPrecond (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (B : Fin b → Fin n)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  glmRegHessian (A.submatrix B id) (fun j ↦ φ'' (B j)) ρ w

theorem ssnPrecond_def (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (B : Fin b → Fin n)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    ssnPrecond A φ'' B ρ w = glmRegHessian (A.submatrix B id) (fun j ↦ φ'' (B j)) ρ w := rfl

/-- Explicit subsampled matrix formula `(1 / b) • (A_Bᵀ * Φ''_B(A_B w) * A_B) + ρ • 1`. -/
theorem ssnPrecond_eq (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ) (B : Fin b → Fin n)
    (ρ : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    ssnPrecond A φ'' B ρ w =
      (b : ℝ)⁻¹ • ((A.submatrix B id)ᵀ *
        diagonal (fun j : Fin b ↦ φ'' (B j) ((A *ᵥ w.ofLp) (B j))) *
        A.submatrix B id) + ρ • 1 := rfl

/-- Rank-one batch sum formula for `ssnPrecond`. -/
theorem ssnPrecond_eq_sum_vecMulVec (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (B : Fin b → Fin n) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    ssnPrecond A φ'' B ρ w =
      (b : ℝ)⁻¹ •
        (∑ j : Fin b, φ'' (B j) ((A *ᵥ w.ofLp) (B j)) • vecMulVec (A (B j)) (A (B j))) +
        ρ • 1 := by
  rw [ssnPrecond_def, glmRegHessian_def, glmHessian_eq_sum_vecMulVec]; rfl

/-- Factored square-root form `ssnPrecond = Xᵀ * X + ρ • 1` for `0 < b` and `φ'' ≥ 0`. -/
theorem ssnPrecond_eq_transpose_mul_self_add {A : Matrix (Fin n) (Fin p) ℝ} {φ'' : Fin n → ℝ → ℝ}
    (B : Fin b → Fin n) (ρ : ℝ) {w : EuclideanSpace ℝ (Fin p)} (hb : 0 < b)
    (hφ'' : ∀ j : Fin b, 0 ≤ φ'' (B j) ((A *ᵥ w.ofLp) (B j))) :
    let X : Matrix (Fin b) (Fin p) ℝ := (Real.sqrt (b : ℝ))⁻¹ •
      (diagonal (fun j : Fin b ↦ Real.sqrt (φ'' (B j) ((A *ᵥ w.ofLp) (B j)))) *
        A.submatrix B id)
    ssnPrecond A φ'' B ρ w = Xᵀ * X + ρ • 1 := by
  intro X
  rw [ssnPrecond_def, glmRegHessian_def, glmHessian_def,
    transpose_mul_glmHessianDiag_mul_eq_gram (A := A.submatrix B id) hφ'']
  congr 1; dsimp only [X]
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_pos.mpr hb).le]; rfl

/-- Symmetry of `ssnPrecond`. -/
theorem isSymm_ssnPrecond (A : Matrix (Fin n) (Fin p) ℝ) (φ'' : Fin n → ℝ → ℝ)
    (B : Fin b → Fin n) (ρ : ℝ) (w : EuclideanSpace ℝ (Fin p)) :
    (ssnPrecond A φ'' B ρ w).IsSymm :=
  isSymm_glmRegHessian _ _ _ _

/-- Positive definiteness of `ssnPrecond A φ'' B ρ w` when `0 < ρ` and `φ''_{B j} ≥ 0`. -/
theorem posDef_ssnPrecond {A : Matrix (Fin n) (Fin p) ℝ} {φ'' : Fin n → ℝ → ℝ}
    {B : Fin b → Fin n} {ρ : ℝ} {w : EuclideanSpace ℝ (Fin p)} (hρ : 0 < ρ)
    (hφ'' : ∀ j : Fin b, 0 ≤ φ'' (B j) ((A *ᵥ w.ofLp) (B j))) :
    (ssnPrecond A φ'' B ρ w).PosDef :=
  posDef_glmRegHessian hρ hφ''

private lemma hasFDerivAt_row_linear (A : Matrix (Fin n) (Fin p) ℝ) (i : Fin n)
    (w : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin p) ↦ (A *ᵥ u.ofLp) i)
      (innerSL ℝ (WithLp.toLp 2 (A i))) w := by
  have heq : (fun u : EuclideanSpace ℝ (Fin p) ↦ (A *ᵥ u.ofLp) i) =
      ⇑(innerSL ℝ (WithLp.toLp 2 (A i))) := by
    ext u
    simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, mulVec, dotProduct,
      mul_comm]
  rw [heq]; exact (innerSL ℝ (WithLp.toLp 2 (A i))).hasFDerivAt

/-- Exact Fréchet gradient of `glmLoss A φ` at `w`. -/
theorem hasGradientAt_glmLoss (A : Matrix (Fin n) (Fin p) ℝ) {φ φ' : Fin n → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, HasDerivAt (φ i) (φ' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    HasGradientAt (glmLoss A φ)
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • (Aᵀ *ᵥ fun i : Fin n ↦ φ' i ((A *ᵥ w.ofLp) i)))) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum :
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin n, φ i ((A *ᵥ u.ofLp) i))
        (∑ i : Fin n, innerSL ℝ (φ' i ((A *ᵥ w.ofLp) i) • WithLp.toLp 2 (A i))) w :=
    HasFDerivAt.fun_sum fun i _ ↦
      (hasFDerivAt_row_linear A i w |> (hφ i).comp_hasFDerivAt w).congr_fderiv (by ext v; simp)
  refine (hsum.const_mul (n : ℝ)⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, innerSL_apply_apply, toDual_apply_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [dotProduct, Pi.smul_apply, mulVec, transpose_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact Riesz gradient `∇ (glmLoss A φ) w = (1 / n) • Aᵀ φ'(A w)`. -/
theorem gradient_glmLoss (A : Matrix (Fin n) (Fin p) ℝ) {φ φ' : Fin n → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, HasDerivAt (φ i) (φ' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    ∇ (glmLoss A φ) w =
      WithLp.toLp 2 ((n : ℝ)⁻¹ • (Aᵀ *ᵥ fun i : Fin n ↦ φ' i ((A *ᵥ w.ofLp) i))) :=
  (hasGradientAt_glmLoss A hφ).gradient

/-- Exact Fréchet gradient of `glmObjective A φ ν` at `w`. -/
theorem hasGradientAt_glmObjective (A : Matrix (Fin n) (Fin p) ℝ) {φ φ' : Fin n → ℝ → ℝ}
    (ν : ℝ) {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, HasDerivAt (φ i) (φ' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    HasGradientAt (glmObjective A φ ν)
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • (Aᵀ *ᵥ fun i : Fin n ↦ φ' i ((A *ᵥ w.ofLp) i))) + ν • w)
      w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hloss := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_glmLoss A hφ)
  have hquad : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin p) ↦ (ν / 2) * ‖u‖ ^ 2)
      (toDual ℝ (EuclideanSpace ℝ (Fin p)) (ν • w)) w := by
    simpa only [add_zero, hasGradientAt_iff_hasFDerivAt] using
      TauCeti.hasGradientAt_mul_norm_sq_add ν 0 w
  have hadd := hloss.add hquad; rwa [← map_add] at hadd

/-- Exact Riesz gradient `∇ (glmObjective A φ ν) w = (1 / n) • Aᵀ φ'(A w) + ν • w`. -/
theorem gradient_glmObjective (A : Matrix (Fin n) (Fin p) ℝ) {φ φ' : Fin n → ℝ → ℝ}
    (ν : ℝ) {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, HasDerivAt (φ i) (φ' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    ∇ (glmObjective A φ ν) w =
      WithLp.toLp 2 ((n : ℝ)⁻¹ • (Aᵀ *ᵥ fun i : Fin n ↦ φ' i ((A *ᵥ w.ofLp) i))) + ν • w :=
  (hasGradientAt_glmObjective A ν hφ).gradient

/-- Exact Fréchet derivative of `∇ (glmLoss A φ)` at `w`. -/
theorem hasFDerivAt_gradient_glmLoss (A : Matrix (Fin n) (Fin p) ℝ)
    {φ φ' φ'' : Fin n → ℝ → ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, HasDerivAt (φ' i) (φ'' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    HasFDerivAt (∇ (glmLoss A φ)) (toEuclideanCLM (𝕜 := ℝ) (glmHessian A φ'' w)) w := by
  have hgrad_eq : ∇ (glmLoss A φ) = fun u : EuclideanSpace ℝ (Fin p) ↦
      (n : ℝ)⁻¹ • ∑ i : Fin n, φ' i ((A *ᵥ u.ofLp) i) • WithLp.toLp 2 (A i) := by
    ext u j; rw [gradient_glmLoss A (fun i ↦ hφ i _)]
    simp [mulVec, dotProduct, transpose_apply, Finset.mul_sum, mul_comm]
  rw [hgrad_eq]
  have hterm : ∀ i : Fin n,
      HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin p) ↦ φ' i ((A *ᵥ u.ofLp) i) • WithLp.toLp 2 (A i))
        ((innerSL ℝ (WithLp.toLp 2 (A i))).smulRight
          (φ'' i ((A *ᵥ w.ofLp) i) • WithLp.toLp 2 (A i))) w := fun i ↦ by
    refine (((hφ' i).comp_hasFDerivAt w (hasFDerivAt_row_linear A i w)).smul_const
      (WithLp.toLp 2 (A i))).congr_fderiv ?_
    ext v j
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
  refine ((HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_smul (n : ℝ)⁻¹).congr_fderiv ?_
  ext v j
  have hrhs : ((toEuclideanCLM (𝕜 := ℝ) (glmHessian A φ'' w)) v).ofLp j =
      (glmHessian A φ'' w *ᵥ v.ofLp) j := rfl
  rw [hrhs, glmHessian_eq_sum_vecMulVec, smul_mulVec, sum_mulVec]
  simp only [smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [Matrix.smul_mulVec, vecMulVec_mulVec, Pi.smul_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]; ring

/-- Exact `TauCeti.hessianOperator` formula for `glmLoss A φ`. -/
theorem hessianOperator_glmLoss (A : Matrix (Fin n) (Fin p) ℝ)
    {φ φ' φ'' : Fin n → ℝ → ℝ} {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, HasDerivAt (φ' i) (φ'' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    TauCeti.hessianOperator (glmLoss A φ) w =
      toEuclideanCLM (𝕜 := ℝ) (glmHessian A φ'' w) := by
  rw [← TauCeti.fderiv_gradient]; exact (hasFDerivAt_gradient_glmLoss A hφ hφ').fderiv

/-- Exact Fréchet derivative of `∇ (glmObjective A φ ν)` at `w`. -/
theorem hasFDerivAt_gradient_glmObjective (A : Matrix (Fin n) (Fin p) ℝ)
    {φ φ' φ'' : Fin n → ℝ → ℝ} (ν : ℝ) {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, HasDerivAt (φ' i) (φ'' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    HasFDerivAt (∇ (glmObjective A φ ν))
      (toEuclideanCLM (𝕜 := ℝ) (glmRegHessian A φ'' ν w)) w := by
  have hgrad_eq : ∇ (glmObjective A φ ν) = fun u ↦ ∇ (glmLoss A φ) u + ν • u := by
    ext u j
    rw [gradient_glmObjective A ν (fun i ↦ hφ i _), gradient_glmLoss A (fun i ↦ hφ i _)]
  rw [hgrad_eq]
  refine ((hasFDerivAt_gradient_glmLoss A hφ hφ').add
    ((hasFDerivAt_id w).const_smul ν)).congr_fderiv ?_
  ext v j
  have h1 : ((toEuclideanCLM (𝕜 := ℝ) (glmHessian A φ'' w)) v).ofLp j =
      (glmHessian A φ'' w *ᵥ v.ofLp) j := rfl
  have h2 : ((toEuclideanCLM (𝕜 := ℝ) (glmRegHessian A φ'' ν w)) v).ofLp j =
      (glmRegHessian A φ'' ν w *ᵥ v.ofLp) j := rfl
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, h1, h2, glmRegHessian_def, add_mulVec, smul_mulVec, one_mulVec,
    Pi.add_apply, Pi.smul_apply]

/-- Exact `TauCeti.hessianOperator` formula for `glmObjective A φ ν`. -/
theorem hessianOperator_glmObjective (A : Matrix (Fin n) (Fin p) ℝ)
    {φ φ' φ'' : Fin n → ℝ → ℝ} (ν : ℝ) {w : EuclideanSpace ℝ (Fin p)}
    (hφ : ∀ i : Fin n, ∀ t : ℝ, HasDerivAt (φ i) (φ' i t) t)
    (hφ' : ∀ i : Fin n, HasDerivAt (φ' i) (φ'' i ((A *ᵥ w.ofLp) i)) ((A *ᵥ w.ofLp) i)) :
    TauCeti.hessianOperator (glmObjective A φ ν) w =
      toEuclideanCLM (𝕜 := ℝ) (glmRegHessian A φ'' ν w) := by
  rw [← TauCeti.fderiv_gradient]; exact (hasFDerivAt_gradient_glmObjective A ν hφ hφ').fderiv

end GLM

end Papers.arxiv_2309_02014
