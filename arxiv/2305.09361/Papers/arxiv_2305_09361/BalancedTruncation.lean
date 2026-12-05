module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Hamadi, K. Jbilou, A. Ratnani, "A
   model reduction method for large-scale linear multidimensional dynamical systems",
   arXiv:2305.09361v1, https://arxiv.org/abs/2305.09361. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09361/README.md.
-/

public import Papers.arxiv_2305_09361.MLTISystems

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Tensor Balanced Truncation for Fourth-Order MLTI Systems

This module formalizes Section 4 (lines 745–780) of Hamadi, Jbilou, and Ratnani,
*A model reduction method for large-scale linear multidimensional dynamical systems*
(`arXiv:2305.09361v1`), under standard Lean axioms inside `namespace Papers.arxiv_2305_09361`:

1. **Fourth-Order Gramians and Cholesky-Like Factorizations** (Eq. (45), lines
   748–756): infinite-horizon reachability and observability Gramians `MLTISystem4.reachGramian`
   and `MLTISystem4.obsGramian` via `Matrix.steinSeries`, and positive-semidefinite Gramian
   factorization `exists_bt_gramian_factors` (`P = Z * Zᵀ`, `Q = W * Wᵀ`).
2. **Hankel Singular Value Decomposition** (lines 757–772): `exists_hankel_svd` proving that for
   positive-definite Gramians `P = Z * Zᵀ` and `Q = W * Wᵀ`, the unfolded cross-factor
   `Ψ(Wᵀ * Z)` admits an orthogonal SVD `U * diag(σ) * Vᵀ` with strictly positive Hankel singular
   values `σ i > 0`.
3. **Balanced-Truncation Projection Factors and Reduced System** (lines 773–780): left and right
   truncation factors `btLeftFactor` and `btRightFactor`, reduced fourth-order MLTI system
   `btReducedSystem`, partitioned-SVD biorthogonality `bt_biorthogonal` (`Y_rᵀ * X_r = 1`),
   full-order Gramian balancing `bt_full_balanced_gramians`
   (`Yᵀ * P * Y = Xᵀ * Q * X = Ψ⁻¹(diag(σ))`), and a coupled non-diagonal witness
   `bt_coupled_witness`.

## Source correspondence

Corresponds to `ML_MOR_arxiv_ver.tex`, Section 4 (lines 745–780):
* Eq. (45) (lines 749–756): `MLTISystem4.reachGramian`, `MLTISystem4.obsGramian`,
  `exists_bt_gramian_factors`.
* Equations (lines 758–779): `exists_hankel_svd`, `btLeftFactor`, `btRightFactor`,
  `btReducedSystem`, `bt_biorthogonal`, `bt_full_balanced_gramians`, `bt_coupled_witness`.
-/

public section

namespace Papers.arxiv_2305_09361

open Filter
open scoped Topology Matrix Matrix.Norms.Frobenius

/-- Infinite-horizon reachability Gramian of a fourth-order MLTI system. -/
noncomputable def MLTISystem4.reachGramian {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) : Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  Matrix.steinSeries sys.Aᵀ (sys.B * sys.Bᵀ)

theorem MLTISystem4.reachGramian_def {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) :
    sys.reachGramian = Matrix.steinSeries sys.Aᵀ (sys.B * sys.Bᵀ) := by rfl

/-- Infinite-horizon observability Gramian of a fourth-order MLTI system. -/
noncomputable def MLTISystem4.obsGramian {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) : Tensor4 J₁ J₂ J₁ J₂ ℝ :=
  Matrix.steinSeries sys.A (sys.Cᵀ * sys.C)

theorem MLTISystem4.obsGramian_def {J₁ J₂ K₁ K₂ I₁ I₂ : ℕ}
    (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂) :
    sys.obsGramian = Matrix.steinSeries sys.A (sys.Cᵀ * sys.C) := by rfl

/-- Left balanced-truncation projection factor `Y_r = W * Ψ⁻¹(U₁) * Ψ⁻¹(S₁⁻¹/²)`. -/
def btLeftFactor {J₁ J₂ Z₁ Z₂ R₁ R₂ : ℕ} (W : Tensor4 J₁ J₂ Z₁ Z₂ ℝ)
    (U₁ : Matrix (Fin (Z₁ * Z₂)) (Fin (R₁ * R₂)) ℝ)
    (S_inv_half : Matrix (Fin (R₁ * R₂)) (Fin (R₁ * R₂)) ℝ) : Tensor4 J₁ J₂ R₁ R₂ ℝ :=
  W * (psiUnfold4 Z₁ Z₂ R₁ R₂ ℝ).symm U₁ * (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).symm S_inv_half

theorem btLeftFactor_def {J₁ J₂ Z₁ Z₂ R₁ R₂ : ℕ} (W : Tensor4 J₁ J₂ Z₁ Z₂ ℝ)
    (U₁ : Matrix (Fin (Z₁ * Z₂)) (Fin (R₁ * R₂)) ℝ)
    (S_inv_half : Matrix (Fin (R₁ * R₂)) (Fin (R₁ * R₂)) ℝ) :
    btLeftFactor W U₁ S_inv_half =
      W * (psiUnfold4 Z₁ Z₂ R₁ R₂ ℝ).symm U₁ * (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).symm S_inv_half := by rfl

/-- Right balanced-truncation projection factor `X_r = Z * Ψ⁻¹(V₁) * Ψ⁻¹(S₁⁻¹/²)`. -/
def btRightFactor {J₁ J₂ Z₁ Z₂ R₁ R₂ : ℕ} (Z : Tensor4 J₁ J₂ Z₁ Z₂ ℝ)
    (V₁ : Matrix (Fin (Z₁ * Z₂)) (Fin (R₁ * R₂)) ℝ)
    (S_inv_half : Matrix (Fin (R₁ * R₂)) (Fin (R₁ * R₂)) ℝ) : Tensor4 J₁ J₂ R₁ R₂ ℝ :=
  Z * (psiUnfold4 Z₁ Z₂ R₁ R₂ ℝ).symm V₁ * (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).symm S_inv_half

theorem btRightFactor_def {J₁ J₂ Z₁ Z₂ R₁ R₂ : ℕ} (Z : Tensor4 J₁ J₂ Z₁ Z₂ ℝ)
    (V₁ : Matrix (Fin (Z₁ * Z₂)) (Fin (R₁ * R₂)) ℝ)
    (S_inv_half : Matrix (Fin (R₁ * R₂)) (Fin (R₁ * R₂)) ℝ) :
    btRightFactor Z V₁ S_inv_half =
      Z * (psiUnfold4 Z₁ Z₂ R₁ R₂ ℝ).symm V₁ * (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).symm S_inv_half := by rfl

/-- Balanced-truncation reduced fourth-order MLTI system `(Y_rᵀ * (A * X_r), Y_rᵀ * B, C * X_r)`. -/
def btReducedSystem {J₁ J₂ K₁ K₂ I₁ I₂ R₁ R₂ : ℕ} (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (Y_r X_r : Tensor4 J₁ J₂ R₁ R₂ ℝ) : MLTISystem4 R₁ R₂ K₁ K₂ I₁ I₂ where
  A := Y_rᵀ * (sys.A * X_r)
  B := Y_rᵀ * sys.B
  C := sys.C * X_r

@[simp]
theorem btReducedSystem_A {J₁ J₂ K₁ K₂ I₁ I₂ R₁ R₂ : ℕ} (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (Y_r X_r : Tensor4 J₁ J₂ R₁ R₂ ℝ) :
    (btReducedSystem sys Y_r X_r).A = Y_rᵀ * (sys.A * X_r) := by rfl

@[simp]
theorem btReducedSystem_B {J₁ J₂ K₁ K₂ I₁ I₂ R₁ R₂ : ℕ} (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (Y_r X_r : Tensor4 J₁ J₂ R₁ R₂ ℝ) :
    (btReducedSystem sys Y_r X_r).B = Y_rᵀ * sys.B := by rfl

@[simp]
theorem btReducedSystem_C {J₁ J₂ K₁ K₂ I₁ I₂ R₁ R₂ : ℕ} (sys : MLTISystem4 J₁ J₂ K₁ K₂ I₁ I₂)
    (Y_r X_r : Tensor4 J₁ J₂ R₁ R₂ ℝ) :
    (btReducedSystem sys Y_r X_r).C = sys.C * X_r := by rfl

/-- Tensor balanced-truncation biorthogonality: given Gramian factors `W, Z` with partitioned
singular value decomposition `Ψ(Wᵀ * Z) = U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ` where `U₁ᵀ * U₁ = 1`,
`V₁ᵀ * V₁ = 1`, `U₁ᵀ * U₂ = 0`, `V₂ᵀ * V₁ = 0`, and `S_inv_halfᵀ * S₁ * S_inv_half = 1`, the
truncation factors satisfy `Y_rᵀ * X_r = 1`. -/
theorem bt_biorthogonal {J₁ J₂ W₁ W₂ Z₁ Z₂ R₁ R₂ S_rem : ℕ}
    (W : Tensor4 J₁ J₂ W₁ W₂ ℝ) (Z : Tensor4 J₁ J₂ Z₁ Z₂ ℝ)
    (U₁ : Matrix (Fin (W₁ * W₂)) (Fin (R₁ * R₂)) ℝ) (U₂ : Matrix (Fin (W₁ * W₂)) (Fin S_rem) ℝ)
    (V₁ : Matrix (Fin (Z₁ * Z₂)) (Fin (R₁ * R₂)) ℝ) (V₂ : Matrix (Fin (Z₁ * Z₂)) (Fin S_rem) ℝ)
    (S₁ : Matrix (Fin (R₁ * R₂)) (Fin (R₁ * R₂)) ℝ) (S₂ : Matrix (Fin S_rem) (Fin S_rem) ℝ)
    (S_inv_half : Matrix (Fin (R₁ * R₂)) (Fin (R₁ * R₂)) ℝ)
    (hsvd : psiUnfold4 W₁ W₂ Z₁ Z₂ ℝ (Wᵀ * Z) = U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ)
    (hU : U₁ᵀ * U₁ = 1) (hV : V₁ᵀ * V₁ = 1) (hU_orth : U₁ᵀ * U₂ = 0) (hV_orth : V₂ᵀ * V₁ = 0)
    (hS : S_inv_halfᵀ * S₁ * S_inv_half = 1) :
    (btLeftFactor W U₁ S_inv_half)ᵀ * btRightFactor Z V₁ S_inv_half = 1 := by
  apply (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).injective
  simp only [btLeftFactor, btRightFactor, psiUnfold4_mul, psiUnfold4_transpose,
    (psiUnfold4 _ _ _ _ ℝ).apply_symm_apply, psiUnfold4_one, Matrix.transpose_mul]
  calc
    S_inv_halfᵀ * (U₁ᵀ * (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ) *
        (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z * V₁ * S_inv_half)
        = S_inv_halfᵀ * (U₁ᵀ * psiUnfold4 W₁ W₂ Z₁ Z₂ ℝ (Wᵀ * Z) * V₁) * S_inv_half := by
          rw [psiUnfold4_mul, psiUnfold4_transpose]
          simp only [Matrix.mul_assoc]
    _ = S_inv_halfᵀ * (U₁ᵀ * (U₁ * S₁ * V₁ᵀ + U₂ * S₂ * V₂ᵀ) * V₁) * S_inv_half := by rw [hsvd]
    _ = S_inv_halfᵀ * ((U₁ᵀ * U₁) * S₁ * (V₁ᵀ * V₁) + (U₁ᵀ * U₂) * S₂ * (V₂ᵀ * V₁)) *
          S_inv_half := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = S_inv_halfᵀ * S₁ * S_inv_half := by rw [hU, hV, hU_orth, hV_orth]; simp [Matrix.mul_assoc]
    _ = 1 := hS

/-- Full-order balanced Gramians: when `P = Z * Zᵀ`, `Q = W * Wᵀ`, and
`Ψ(Wᵀ * Z) = U * diag(σ) * Vᵀ` with `σ i > 0`, `Uᵀ * U = 1`, and `Vᵀ * V = 1`, the transformed
Gramians are equal and diagonalized to `Ψ⁻¹(diag(σ))`:
`Yᵀ * P * Y = Ψ⁻¹(diag(σ))` and `Xᵀ * Q * X = Ψ⁻¹(diag(σ))`. -/
theorem bt_full_balanced_gramians {J₁ J₂ W₁ W₂ Z₁ Z₂ R₁ R₂ : ℕ}
    (W : Tensor4 J₁ J₂ W₁ W₂ ℝ) (Z : Tensor4 J₁ J₂ Z₁ Z₂ ℝ)
    (U : Matrix (Fin (W₁ * W₂)) (Fin (R₁ * R₂)) ℝ)
    (V : Matrix (Fin (Z₁ * Z₂)) (Fin (R₁ * R₂)) ℝ)
    (σ : Fin (R₁ * R₂) → ℝ) (hσ : ∀ i, 0 < σ i)
    (hsvd : psiUnfold4 W₁ W₂ Z₁ Z₂ ℝ (Wᵀ * Z) = U * Matrix.diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    let S_inv_half := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
    let P := Z * Zᵀ
    let Q := W * Wᵀ
    let Y := btLeftFactor W U S_inv_half
    let X := btRightFactor Z V S_inv_half
    Yᵀ * P * Y = (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).symm (Matrix.diagonal σ) ∧
      Xᵀ * Q * X = (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).symm (Matrix.diagonal σ) := by
  dsimp only
  let S := Matrix.diagonal σ
  let S_inv_half := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
  have hSsym : Sᵀ = S := Matrix.diagonal_transpose σ
  have hS_sq : S_inv_half * (S * S) * S_inv_half = S := by
    simp only [S, S_inv_half, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      calc
        (Real.sqrt (σ i))⁻¹ * (σ i * σ i) * (Real.sqrt (σ i))⁻¹
            = σ i * σ i * ((Real.sqrt (σ i))⁻¹ * (Real.sqrt (σ i))⁻¹) := by ring
        _ = σ i * σ i * (Real.sqrt (σ i) * Real.sqrt (σ i))⁻¹ := by rw [mul_inv_rev]
        _ = σ i * σ i * (σ i)⁻¹ := by rw [Real.mul_self_sqrt (le_of_lt (hσ i))]
        _ = σ i := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt (hσ i)), mul_one]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hWZT : psiUnfold4 W₁ W₂ Z₁ Z₂ ℝ (Wᵀ * Z) =
      (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ * psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z := by
    rw [psiUnfold4_mul, psiUnfold4_transpose]
  have hZWT : (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ * psiUnfold4 J₁ J₂ W₁ W₂ ℝ W = V * S * Uᵀ := by
    calc
      (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ * psiUnfold4 J₁ J₂ W₁ W₂ ℝ W
          = ((psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ * psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (U * S * Vᵀ)ᵀ := by rw [← hWZT, hsvd]
      _ = V * S * Uᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hSsym, Matrix.mul_assoc]
  constructor
  · apply (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).injective
    simp only [btLeftFactor, psiUnfold4_mul, psiUnfold4_transpose,
      (psiUnfold4 _ _ _ _ ℝ).apply_symm_apply, Matrix.transpose_mul, Matrix.diagonal_transpose]
    change S_inv_half * (Uᵀ * (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ) *
        (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z * (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ) *
        (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W * U * S_inv_half) = S
    calc
      S_inv_half * (Uᵀ * (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ) *
          (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z * (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ) *
          (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W * U * S_inv_half)
          = S_inv_half * (Uᵀ * ((psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ * psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z) *
              ((psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ * psiUnfold4 J₁ J₂ W₁ W₂ ℝ W) * U) *
              S_inv_half := by simp only [Matrix.mul_assoc]
      _ = S_inv_half * (Uᵀ * (U * S * Vᵀ) * (V * S * Uᵀ) * U) * S_inv_half := by
            rw [← hWZT, hsvd, hZWT]
      _ = S_inv_half * ((Uᵀ * U) * S * (Vᵀ * V) * S * (Uᵀ * U)) * S_inv_half := by
            simp only [Matrix.mul_assoc]
      _ = S_inv_half * (S * S) * S_inv_half := by
            rw [hU, hV, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = S := hS_sq
  · apply (psiUnfold4 R₁ R₂ R₁ R₂ ℝ).injective
    simp only [btRightFactor, psiUnfold4_mul, psiUnfold4_transpose,
      (psiUnfold4 _ _ _ _ ℝ).apply_symm_apply, Matrix.transpose_mul, Matrix.diagonal_transpose]
    change S_inv_half * (Vᵀ * (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ) *
        (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W * (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ) *
        (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z * V * S_inv_half) = S
    calc
      S_inv_half * (Vᵀ * (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ) *
          (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W * (psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ) *
          (psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z * V * S_inv_half)
          = S_inv_half * (Vᵀ * ((psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z)ᵀ * psiUnfold4 J₁ J₂ W₁ W₂ ℝ W) *
              ((psiUnfold4 J₁ J₂ W₁ W₂ ℝ W)ᵀ * psiUnfold4 J₁ J₂ Z₁ Z₂ ℝ Z) * V) *
              S_inv_half := by simp only [Matrix.mul_assoc]
      _ = S_inv_half * (Vᵀ * (V * S * Uᵀ) * (U * S * Vᵀ) * V) * S_inv_half := by
            rw [hZWT, ← hWZT, hsvd]
      _ = S_inv_half * ((Vᵀ * V) * S * (Uᵀ * U) * S * (Vᵀ * V)) * S_inv_half := by
            simp only [Matrix.mul_assoc]
      _ = S_inv_half * (S * S) * S_inv_half := by
            rw [hV, hU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = S := hS_sq

/-- Every pair of positive-semidefinite fourth-order Gramians `P, Q` admits Cholesky-like
factorizations `P = Z * Zᵀ` and `Q = W * Wᵀ`. -/
theorem exists_bt_gramian_factors {J₁ J₂ : ℕ} {P Q : Tensor4 J₁ J₂ J₁ J₂ ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ∃ W Z : Tensor4 J₁ J₂ J₁ J₂ ℝ, P = Z * Zᵀ ∧ Q = W * Wᵀ := by
  obtain ⟨Z₀, hZ₀⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hP
  obtain ⟨W₀, hW₀⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hQ
  exact ⟨W₀ᵀ, Z₀ᵀ, by simpa using hZ₀, by simpa using hW₀⟩

/-- When `P = Z * Zᵀ` and `Q = W * Wᵀ` are positive definite, the matrix unfolding `Ψ(Wᵀ * Z)`
admits a singular value decomposition `U * diag(σ) * Vᵀ` with orthogonal `U, V` and strictly
positive Hankel singular values `σ i > 0`. -/
theorem exists_hankel_svd {J₁ J₂ : ℕ} {P Q W Z : Tensor4 J₁ J₂ J₁ J₂ ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hPZ : P = Z * Zᵀ) (hQW : Q = W * Wᵀ) :
    ∃ (U V : Matrix.unitaryGroup (Fin (J₁ * J₂)) ℝ) (σ : Fin (J₁ * J₂) → ℝ),
      (∀ i, 0 < σ i) ∧
      psiUnfold4 J₁ J₂ J₁ J₂ ℝ (Wᵀ * Z) =
        (U : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ) * Matrix.diagonal σ *
          (V : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ)ᵀ := by
  let M : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ := psiUnfold4 J₁ J₂ J₁ J₂ ℝ (Wᵀ * Z)
  obtain ⟨U, V₀, hM⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary M
  let σ : Fin (J₁ * J₂) → ℝ := fun i ↦ (Matrix.toEuclideanLin M).singularValues i
  have hZ_det : Z.det ≠ 0 := by
    have hP_det : 0 < P.det := hP.det_pos
    rw [hPZ, Matrix.det_mul, Matrix.det_transpose] at hP_det
    intro h0; simp [h0] at hP_det
  have hW_det : W.det ≠ 0 := by
    have hQ_det : 0 < Q.det := hQ.det_pos
    rw [hQW, Matrix.det_mul, Matrix.det_transpose] at hQ_det
    intro h0; simp [h0] at hQ_det
  have hM_unit : IsUnit M := by
    rw [← psiUnfold4_isUnit_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul,
      Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hW_det hZ_det)
  have hM_det : M.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit |>.ne_zero
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ by
    refine lt_of_le_of_ne (LinearMap.singularValues_nonneg _ i) ?_
    intro h0
    apply hM_det
    have hdiag : (Matrix.diagonal σ).det = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    have hM' : M = (U : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ) * Matrix.diagonal σ *
        (V₀ : Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ) := hM
    rw [hM', Matrix.det_mul, Matrix.det_mul, hdiag, mul_zero, zero_mul]
  refine ⟨U, star V₀, σ, hσ_pos, ?_⟩
  have hVt : ((star V₀ : Matrix.unitaryGroup (Fin (J₁ * J₂)) ℝ) :
      Matrix (Fin (J₁ * J₂)) (Fin (J₁ * J₂)) ℝ)ᵀ = (V₀ : Matrix _ _ ℝ) := by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rwa [hVt]

/-- Non-diagonal coupled fourth-order balanced-truncation witness: an upper-triangular
`2 × 1 × 2 × 1` system with `A = Ψ⁻¹(![![1/2, 1/4], ![0, 1/4]])`, `B = 1`, and `C = 1` has
`‖A‖ < 1` (hence is Schur stable), positive-definite Gramians `P = Z * Zᵀ` and `Q = W * Wᵀ`,
strictly positive Hankel singular values `σ`, biorthogonal projection factors `Yᵀ * X = 1`, and
balanced Gramians `Yᵀ * P * Y = Xᵀ * Q * X = Ψ⁻¹(diag(σ))`. -/
theorem bt_coupled_witness :
    ∃ (sys : MLTISystem4 2 1 2 1 2 1)
      (W Z : Tensor4 2 1 2 1 ℝ) (U V : Matrix.unitaryGroup (Fin (2 * 1)) ℝ) (σ : Fin (2 * 1) → ℝ),
      sys.A.IsSchurStable ∧ sys.reachGramian.PosDef ∧ sys.obsGramian.PosDef ∧
      sys.reachGramian = Z * Zᵀ ∧ sys.obsGramian = W * Wᵀ ∧ (∀ i, 0 < σ i) ∧
      let S_inv_half := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
      let Y := btLeftFactor W (U : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) S_inv_half
      let X := btRightFactor Z (V : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) S_inv_half
      Yᵀ * X = 1 ∧
      Yᵀ * sys.reachGramian * Y = (psiUnfold4 2 1 2 1 ℝ).symm (Matrix.diagonal σ) ∧
      Xᵀ * sys.obsGramian * X = (psiUnfold4 2 1 2 1 ℝ).symm (Matrix.diagonal σ) := by
  let Aₘ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 4]]
  let sys : MLTISystem4 2 1 2 1 2 1 := ⟨(psiUnfold4 2 1 2 1 ℝ).symm Aₘ, 1, 1⟩
  have hnorm_sq : ‖sys.A‖ ^ 2 = 3 / 8 := by
    rw [← psiUnfold4_norm, (psiUnfold4 2 1 2 1 ℝ).apply_symm_apply, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    simp [Aₘ, Fin.sum_univ_two]; norm_num
  have hnorm_lt : ‖sys.A‖ < 1 := by
    have h1 : ‖sys.A‖ ^ 2 < 1 ^ 2 := by rw [hnorm_sq]; norm_num
    nlinarith [norm_nonneg sys.A]
  have hpow_bound : ∀ k : ℕ, ‖sys.A ^ (k + 1)‖ ≤ ‖sys.A‖ ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ sys.A (k + 1), pow_succ ‖sys.A‖ (k + 1)]
      exact (norm_tensor4_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hSchur : sys.A.IsSchurStable := by
    rw [Matrix.isSchurStable_iff, ← tendsto_add_atTop_iff_nat 1]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hpow_bound ?_)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm_lt).comp
      (tendsto_add_atTop_nat 1)
  have hP : sys.reachGramian.PosDef := by
    simpa [MLTISystem4.reachGramian, sys] using
      hSchur.transpose.posDef_steinSeries Matrix.PosDef.one
  have hQ : sys.obsGramian.PosDef := by
    simpa [MLTISystem4.obsGramian, sys] using hSchur.posDef_steinSeries Matrix.PosDef.one
  obtain ⟨W, Z, hPZ, hQW⟩ := exists_bt_gramian_factors hP.posSemidef hQ.posSemidef
  obtain ⟨U, V, σ, hσ, hsvd⟩ := exists_hankel_svd hP hQ hPZ hQW
  have hU : (U : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self U
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hV : (V : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ)ᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self V
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  let S_inv_half := Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹)
  have hS : S_inv_halfᵀ * Matrix.diagonal σ * S_inv_half = 1 := by
    simp only [S_inv_half, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      calc (Real.sqrt (σ i))⁻¹ * σ i * (Real.sqrt (σ i))⁻¹
          = σ i * ((Real.sqrt (σ i))⁻¹ * (Real.sqrt (σ i))⁻¹) := by ring
        _ = σ i * (Real.sqrt (σ i) * Real.sqrt (σ i))⁻¹ := by rw [mul_inv_rev]
        _ = σ i * (σ i)⁻¹ := by rw [Real.mul_self_sqrt (le_of_lt (hσ i))]
        _ = 1 := mul_inv_cancel₀ (ne_of_gt (hσ i))
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hbio := bt_biorthogonal W Z U (0 : Matrix (Fin (2 * 1)) (Fin 0) ℝ) V
    (0 : Matrix (Fin (2 * 1)) (Fin 0) ℝ) (Matrix.diagonal σ) (0 : Matrix (Fin 0) (Fin 0) ℝ)
    S_inv_half (by simpa using hsvd) hU hV (by simp) (by simp) hS
  have hbal := bt_full_balanced_gramians W Z U V σ hσ hsvd hU hV
  rw [← hPZ, ← hQW] at hbal
  exact ⟨sys, W, Z, U, V, σ, hSchur, hP, hQ, hPZ, hQW, hσ, hbio, hbal.1, hbal.2⟩

end Papers.arxiv_2305_09361
