module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: II. Multi-dimensional case", arXiv:2312.16323,
   https://arxiv.org/abs/2312.16323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16323/README.md.
-/

public import Papers.arxiv_2312_16323.MomentsAndJinXin
public import PaperLib.NumericalAnalysis.TimeIntegration.LobattoIIIC
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First-Order IMEX, Deferred Correction with Lobatto IIIC, and Regularized Collision Inverses

Formalizes Sections 4, 4.1, and 4.2 of Wissocq and Abgrall (`arXiv:2312.16323`), under
standard Lean axioms. The equivalent Jin--Xin IMEX and DeC discretizations of Section 4.5 and
Section 5.1 Eq. (72) are formalized in `Papers.arxiv_2312_16323.IMEXJinXin`.

## Source correspondence

- `main.tex` (`arXiv:2312.16323`):
  - Sec. 4 (, `main.tex:1000-1003`):
    `kineticSemidiscreteRHS`, `kineticProjector_mulVec_kineticSemidiscreteRHS`,
    `kineticProjector_mulVec_kineticSemidiscreteRHS_collisionMatrix`.
  - Sec. 4.1 (, ,
    , `main.tex:1007-1029`): `IsFirstOrderIMEXStep`,
    `firstOrderIMEXMacro`, `firstOrderIMEXStep`, `firstOrderIMEXMacro_eq_of_isFirstOrderIMEXStep`,
    `isFirstOrderIMEXStep_iff_firstOrderIMEXStep`,
    `isFirstOrderIMEXStep_iff_firstOrderIMEXStep_collisionMatrix`,
    `isUnit_one_add_smul_regCollisionInv_iff`, `inv_one_add_smul_regCollisionInv`.
  - Sec. 4.2 (, , ,
    , `main.tex:1031-1081`): `decHighOrderOp`, `decLowOrderOp`,
    `decMacroUpdate`, `decExplicitStep`, `decHighOrderOp_eq_zero_iff_isStageSolution`,
    `decStageUpdate_eq_last_of_isStifflyAccurate`, `dec_macros_of_isIteration`,
    `dec_explicit_of_isIteration`, `decExplicitStep_macro_eq_reg`,
    `isIteration_of_decExplicitStep`, `lobattoIIICTwo_dec_stageOut`,
    `lobattoIIICThree_dec_stageOut`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2312_16323

/-! ### 1. Moment-Block Algebra and Regularized Collision Inverse Identities -/

section RegularizedInverseAlgebra

/-- Three-block diagonal matrix `blockDiag(B₀, B₁, B₂)` on `MomentRow d h p`. -/
def momentDiagBlock (d h p : ℕ) (B₀ : Matrix (Fin p) (Fin p) ℝ)
    (B₁ : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (B₂ : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) :
    Matrix (MomentRow d h p) (MomentRow d h p) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks B₀ 0 0 B₁) 0 0 B₂

lemma momentDiagBlock_def (d h p : ℕ) (B₀ : Matrix (Fin p) (Fin p) ℝ)
    (B₁ : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (B₂ : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) :
    momentDiagBlock d h p B₀ B₁ B₂ =
      Matrix.fromBlocks (Matrix.fromBlocks B₀ 0 0 B₁) 0 0 B₂ := by rfl

@[simp]
lemma momentDiagBlock_one (d h p : ℕ) : momentDiagBlock d h p 1 1 1 = 1 := by
  rw [momentDiagBlock_def, Matrix.fromBlocks_one, Matrix.fromBlocks_one]

@[simp]
lemma momentDiagBlock_mul (d h p : ℕ) (A₀ B₀ : Matrix (Fin p) (Fin p) ℝ)
    (A₁ B₁ : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (A₂ B₂ : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) :
    momentDiagBlock d h p A₀ A₁ A₂ * momentDiagBlock d h p B₀ B₁ B₂ =
      momentDiagBlock d h p (A₀ * B₀) (A₁ * B₁) (A₂ * B₂) := by
  simp only [momentDiagBlock_def, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

lemma regCollisionInvBlock_eq_momentDiagBlock (d h p : ℕ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    regCollisionInvBlock d h p C_tilde_inv = momentDiagBlock d h p 0 C_tilde_inv 0 := by
  rw [regCollisionInvBlock_def, momentDiagBlock_def]

lemma one_add_smul_regCollisionInvBlock (d h p : ℕ) (scale : ℝ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    1 + scale • regCollisionInvBlock d h p C_tilde_inv =
      momentDiagBlock d h p 1 (1 + scale • C_tilde_inv) 1 := by
  rw [regCollisionInvBlock_eq_momentDiagBlock, ← momentDiagBlock_one d h p]
  ext row col; rcases row with (r | r) | r <;> rcases col with (c | c) | c <;>
    simp [momentDiagBlock_def, Matrix.one_apply]

private lemma momentSelector0_mul_momentDiagBlock (d h p : ℕ) (B₀ : Matrix (Fin p) (Fin p) ℝ)
    (B₁ : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (B₂ : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) :
    momentSelector0 d h p * momentDiagBlock d h p B₀ B₁ B₂ = B₀ * momentSelector0 d h p := by
  ext r col; rcases col with (c | jc) | lc <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, momentDiagBlock_def, momentSelector0_def]

private lemma momentSelector1_mul_momentDiagBlock (d h p : ℕ) (B₀ : Matrix (Fin p) (Fin p) ℝ)
    (B₁ : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (B₂ : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) :
    momentSelector1 d h p * momentDiagBlock d h p B₀ B₁ B₂ = B₁ * momentSelector1 d h p := by
  ext ir col; rcases col with (c | jc) | lc <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, momentDiagBlock_def, momentSelector1_def]

private lemma momentSelector2_mul_momentDiagBlock (d h p : ℕ) (B₀ : Matrix (Fin p) (Fin p) ℝ)
    (B₁ : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (B₂ : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) :
    momentSelector2 d h p * momentDiagBlock d h p B₀ B₁ B₂ = B₂ * momentSelector2 d h p := by
  ext lr col; rcases col with (c | jc) | lc <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, momentDiagBlock_def, momentSelector2_def]

private lemma momentDiagBlock_mul_momentSelector1_transpose (d h p : ℕ)
    (B₀ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (B₂ : Matrix (Fin h × Fin p) (Fin h × Fin p) ℝ) :
    momentDiagBlock d h p B₀ B₁ B₂ * (momentSelector1 d h p)ᵀ = (momentSelector1 d h p)ᵀ * B₁ := by
  ext row jc; rcases row with (c | ir) | lr <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, momentDiagBlock_def, momentSelector1_def]

private lemma momentSelector1_mul_momentSelector1_transpose (d h p : ℕ) :
    momentSelector1 d h p * (momentSelector1 d h p)ᵀ = 1 := by
  ext ir jc
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, momentSelector1_apply_inl_inl, momentSelector1_apply_inl_inr,
    momentSelector1_apply_inr, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    Matrix.one_apply]
  rw [Finset.sum_eq_single ir]
  · simp [eq_comm]
  · intro x _ hx; simp [hx.symm]
  · intro hir; exact absurd (Finset.mem_univ ir) hir

private lemma isUnit_momentsConj_iff {d h k p : ℕ} (hk : 1 + d + h = k)
    {Q : Matrix (MomentRow d h p) (Fin k × Fin p) ℝ} (hQ : IsInvertibleMomentsMatrix hk Q)
    (M : Matrix (MomentRow d h p) (MomentRow d h p) ℝ) :
    IsUnit (momentsInv hk Q * M * Q) ↔ IsUnit M := by
  constructor
  · intro hA; have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
    let X := Q * (momentsInv hk Q * M * Q)⁻¹ * momentsInv hk Q
    refine ⟨⟨M, X, ?_, ?_⟩, rfl⟩
    · calc M * X = (Q * momentsInv hk Q) * M * X := by
              rw [momentsMatrix_mul_inv hk hQ, Matrix.one_mul]
        _ = Q * ((momentsInv hk Q * M * Q) * (momentsInv hk Q * M * Q)⁻¹) * momentsInv hk Q := by
            simp only [X, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, momentsMatrix_mul_inv hk hQ]
    · calc X * M = X * M * (Q * momentsInv hk Q) := by
              rw [momentsMatrix_mul_inv hk hQ, Matrix.mul_one]
        _ = Q * ((momentsInv hk Q * M * Q)⁻¹ * (momentsInv hk Q * M * Q)) * momentsInv hk Q := by
            simp only [X, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, momentsMatrix_mul_inv hk hQ]
  · intro hM; have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
    refine ⟨⟨momentsInv hk Q * M * Q, momentsInv hk Q * M⁻¹ * Q, ?_, ?_⟩, rfl⟩
    · calc (momentsInv hk Q * M * Q) * (momentsInv hk Q * M⁻¹ * Q)
          = momentsInv hk Q * (M * (Q * momentsInv hk Q) * M⁻¹) * Q := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [momentsMatrix_mul_inv hk hQ, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, inv_mul_momentsMatrix hk hQ]
    · calc (momentsInv hk Q * M⁻¹ * Q) * (momentsInv hk Q * M * Q)
          = momentsInv hk Q * (M⁻¹ * (Q * momentsInv hk Q) * M) * Q := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [momentsMatrix_mul_inv hk hQ, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, inv_mul_momentsMatrix hk hQ]

/-- Block invertibility equivalence `IsUnit (blockDiag(I_p, B, I_{hp})) ↔ IsUnit B`. -/
theorem isUnit_momentDiagBlock_one_iff (d h p : ℕ)
    (B : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    IsUnit (momentDiagBlock d h p 1 B 1) ↔ IsUnit B := by
  constructor
  · intro hM; have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hM
    let S₁ := momentSelector1 d h p; let X := (momentDiagBlock d h p 1 B 1)⁻¹
    refine ⟨⟨B, S₁ * X * S₁ᵀ, ?_, ?_⟩, rfl⟩
    · calc B * (S₁ * X * S₁ᵀ) = S₁ * (momentDiagBlock d h p 1 B 1 * X) * S₁ᵀ := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
                ← momentSelector1_mul_momentDiagBlock d h p 1 B 1]; simp only [S₁, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
              momentSelector1_mul_momentSelector1_transpose]
    · calc S₁ * X * S₁ᵀ * B = S₁ * X * (S₁ᵀ * B) := by simp only [Matrix.mul_assoc]
        _ = S₁ * (X * momentDiagBlock d h p 1 B 1) * S₁ᵀ := by
              rw [← momentDiagBlock_mul_momentSelector1_transpose d h p 1 B 1]
              simp only [S₁, Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
              momentSelector1_mul_momentSelector1_transpose]
  · intro hB; have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
    refine ⟨⟨momentDiagBlock d h p 1 B 1, momentDiagBlock d h p 1 B⁻¹ 1, ?_, ?_⟩, rfl⟩
    · rw [momentDiagBlock_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet,
        momentDiagBlock_one]
    · rw [momentDiagBlock_mul, Matrix.mul_one, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet,
        momentDiagBlock_one]

section RegInvQ
variable {d h k p : ℕ} (hk : 1 + d + h = k) {vel : Fin d → Fin k → ℝ}
  {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
  (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
include hQ

/-- Regularized inverse annihilates the zeroth-order projector: `ℙ Ω⁻¹ = 0`. -/
theorem kineticProjector_mul_regCollisionInv
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    kineticProjector k p * regCollisionInv hk (momentsMatrix vel H) C_tilde_inv = 0 := by
  rw [regCollisionInv_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    kineticProjector_mul_momentsInv hk hQ, regCollisionInvBlock_eq_momentDiagBlock,
    momentSelector0_mul_momentDiagBlock, Matrix.zero_mul, Matrix.zero_mul]

private lemma one_add_smul_regCollisionInv_eq (scale : ℝ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    1 + scale • regCollisionInv hk (momentsMatrix vel H) C_tilde_inv =
      momentsInv hk (momentsMatrix vel H) *
        momentDiagBlock d h p 1 (1 + scale • C_tilde_inv) 1 * momentsMatrix vel H := by
  let Q := momentsMatrix vel H
  calc 1 + scale • regCollisionInv hk Q C_tilde_inv
      = momentsInv hk Q * (1 : Matrix (MomentRow d h p) (MomentRow d h p) ℝ) * Q +
          scale • (momentsInv hk Q * regCollisionInvBlock d h p C_tilde_inv * Q) := by
        rw [Matrix.mul_one, inv_mul_momentsMatrix hk hQ, regCollisionInv_def]
    _ = momentsInv hk Q * momentDiagBlock d h p 1 (1 + scale • C_tilde_inv) 1 * Q := by
        rw [← one_add_smul_regCollisionInvBlock]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Invertibility equivalence for regularized `(I + scale • Ω⁻¹)`:
`IsUnit (I + scale • Ω⁻¹) ↔ IsUnit (I + scale • C̃⁻¹)`, even when `C̃⁻¹` is singular or zero. -/
theorem isUnit_one_add_smul_regCollisionInv_iff (scale : ℝ)
    (C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) :
    IsUnit (1 + scale • regCollisionInv hk (momentsMatrix vel H) C_tilde_inv) ↔
      IsUnit (1 + scale • C_tilde_inv) := by
  rw [one_add_smul_regCollisionInv_eq hk hQ, isUnit_momentsConj_iff hk hQ,
    isUnit_momentDiagBlock_one_iff]

/-- Explicit block-diagonal inverse formula for `(I + scale • Ω⁻¹)⁻¹` in the regularized case:
`Q⁻¹ blockDiag(I_p, (I_{dp} + scale • C̃⁻¹)⁻¹, I_{hp}) Q`. -/
theorem inv_one_add_smul_regCollisionInv (scale : ℝ)
    {C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ}
    (hC : IsUnit (1 + scale • C_tilde_inv)) :
    (1 + scale • regCollisionInv hk (momentsMatrix vel H) C_tilde_inv)⁻¹ =
      momentsInv hk (momentsMatrix vel H) *
        momentDiagBlock d h p 1 (1 + scale • C_tilde_inv)⁻¹ 1 * momentsMatrix vel H := by
  let Q := momentsMatrix vel H
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hC
  refine Matrix.inv_eq_right_inv ?_
  rw [one_add_smul_regCollisionInv_eq hk hQ]
  calc (momentsInv hk Q * momentDiagBlock d h p 1 (1 + scale • C_tilde_inv) 1 * Q) *
        (momentsInv hk Q * momentDiagBlock d h p 1 (1 + scale • C_tilde_inv)⁻¹ 1 * Q)
      = momentsInv hk Q * (momentDiagBlock d h p 1 (1 + scale • C_tilde_inv) 1 *
          (Q * momentsInv hk Q) * momentDiagBlock d h p 1 (1 + scale • C_tilde_inv)⁻¹ 1) * Q := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [momentsMatrix_mul_inv hk hQ, Matrix.mul_one, momentDiagBlock_mul, Matrix.mul_one,
          Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet, momentDiagBlock_one, Matrix.mul_one,
          inv_mul_momentsMatrix hk hQ]

/-- When `C̃⁻¹ = 0`, `I + scale • Ω⁻¹` is always invertible. -/
theorem isUnit_one_add_smul_regCollisionInv_zero (scale : ℝ) :
    IsUnit (1 + scale • regCollisionInv hk (momentsMatrix vel H) 0) := by
  rw [isUnit_one_add_smul_regCollisionInv_iff hk hQ scale 0, smul_zero, add_zero]; exact isUnit_one

/-- When `C̃⁻¹ = 0`, `(I + scale • Ω⁻¹)⁻¹ = I`. -/
theorem inv_one_add_smul_regCollisionInv_zero (scale : ℝ) :
    (1 + scale • regCollisionInv hk (momentsMatrix vel H) 0)⁻¹ = 1 := by
  rw [inv_one_add_smul_regCollisionInv hk hQ scale (by simp), smul_zero, add_zero, inv_one,
    momentDiagBlock_one, Matrix.mul_one, inv_mul_momentsMatrix hk hQ]

theorem kineticProjector_mul_inv_one_add_smul_regCollisionInv (scale : ℝ)
    {C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ}
    (hC : IsUnit (1 + scale • C_tilde_inv)) :
    kineticProjector k p * (1 + scale • regCollisionInv hk (momentsMatrix vel H) C_tilde_inv)⁻¹ =
      kineticProjector k p := by
  rw [inv_one_add_smul_regCollisionInv hk hQ scale hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    kineticProjector_mul_momentsInv hk hQ, momentSelector0_mul_momentDiagBlock, Matrix.one_mul,
    ← kineticProjector_eq_momentSelector0_mul_momentsMatrix vel H]

theorem highMoment_mul_inv_one_add_smul_regCollisionInv (scale : ℝ)
    {C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ}
    (hC : IsUnit (1 + scale • C_tilde_inv)) :
    H * (1 + scale • regCollisionInv hk (momentsMatrix vel H) C_tilde_inv)⁻¹ = H := by
  rw [inv_one_add_smul_regCollisionInv hk hQ scale hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    highMoment_mul_momentsInv hk hQ, momentSelector2_mul_momentDiagBlock, Matrix.one_mul,
    ← highMoment_eq_momentSelector2_mul_momentsMatrix vel H]

theorem firstOrderBlock_mul_inv_one_add_smul_regCollisionInv (scale : ℝ)
    {C_tilde_inv : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ}
    (hC : IsUnit (1 + scale • C_tilde_inv)) :
    firstOrderBlock p vel * (1 + scale • regCollisionInv hk (momentsMatrix vel H) C_tilde_inv)⁻¹ =
      (1 + scale • C_tilde_inv)⁻¹ * firstOrderBlock p vel := by
  rw [inv_one_add_smul_regCollisionInv hk hQ scale hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    firstOrderBlock_mul_momentsInv hk hQ, momentSelector1_mul_momentDiagBlock, Matrix.mul_assoc,
    ← firstOrderBlock_eq_momentSelector1_mul_momentsMatrix vel H]

end RegInvQ

end RegularizedInverseAlgebra

/-! ### 2. Semi-Discrete Kinetic Formulation (`main.tex:1000-1003`) -/

section SemidiscreteFormulation

variable {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
  (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))
  (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
  (normLambda ℓ ε : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))

/-- Semi-discrete right-hand side operator `ℱ(F)` (,
`main.tex:1002`):
`ℱ(F)(x) = -∑_i Λ_i δ_i F(x) + (‖Λ‖ / (ℓ ε)) Ω(ℙ F(x)) (M(ℙ F(x)) - F(x))`. -/
noncomputable def kineticSemidiscreteRHS (F : X → Fin k × Fin p → ℝ) (x : X) : Fin k × Fin p → ℝ :=
  -(∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i F x) +
    (normLambda / (ℓ * ε)) •
      (Ω (kineticProjector k p *ᵥ F x) *ᵥ (M (kineticProjector k p *ᵥ F x) - F x))

@[simp, grind =]
lemma kineticSemidiscreteRHS_apply (F : X → Fin k × Fin p → ℝ) (x : X) :
    kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M F x =
      -(∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i F x) +
        (normLambda / (ℓ * ε)) •
          (Ω (kineticProjector k p *ᵥ F x) *ᵥ (M (kineticProjector k p *ᵥ F x) - F x)) := by rfl

/-- Macroscopic conservation of `kineticSemidiscreteRHS`: when `ℙ Ω(u) = α ℙ` and `ℙ M(u) = u`,
`ℙ ℱ(F) = -∑_i ℙ Λ_i δ_i F`. -/
theorem kineticProjector_mulVec_kineticSemidiscreteRHS
    (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (hPΩ : ∀ u : Fin p → ℝ, ∃ α : ℝ, kineticProjector k p * Ω u = α • kineticProjector k p)
    (F : X → Fin k × Fin p → ℝ) (x : X) :
    kineticProjector k p *ᵥ kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M F x =
      -(∑ i : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i F x)) := by
  obtain ⟨α, hα⟩ := hPΩ (kineticProjector k p *ᵥ F x)
  rw [kineticSemidiscreteRHS_apply, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_sum,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hα, Matrix.smul_mulVec, Matrix.mulVec_sub,
    hM (kineticProjector k p *ᵥ F x), sub_self, smul_zero, smul_zero, add_zero]

/-- Specialization of `kineticProjector_mulVec_kineticSemidiscreteRHS` to block collision
matrices `Ω(u) = collisionMatrix hk Q (momentCollisionBlock d h p α (C_tilde u))`. -/
theorem kineticProjector_mulVec_kineticSemidiscreteRHS_collisionMatrix {h : ℕ} (hk : 1 + d + h = k)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) (α : ℝ)
    (C_tilde : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (F : X → Fin k × Fin p → ℝ) (x : X) :
    kineticProjector k p *ᵥ kineticSemidiscreteRHS vel delta
        (fun u ↦ collisionMatrix hk (momentsMatrix vel H)
          (momentCollisionBlock d h p α (C_tilde u))) normLambda ℓ ε M F x =
      -(∑ i : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i F x)) :=
  kineticProjector_mulVec_kineticSemidiscreteRHS vel delta _ normLambda ℓ ε M hM
    (fun u ↦ ⟨α, kineticProjector_mul_collisionMatrix hk hQ α (C_tilde u)⟩) F x

end SemidiscreteFormulation

/-! ### 3. Section 4.1 First-Order IMEX Scheme (`main.tex:1007-1029`) -/

section FirstOrderIMEX

section Defs1
variable {d k p : ℕ} {X : Type*} (vel : Fin d → Fin k → ℝ)
  (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))

/-- Explicit macroscopic update (, `main.tex:1018`):
`u_{n+1}(x) = ℙ F_n(x) - Δt ∑_i ℙ Λ_i δ_i F_n(x)`. -/
def firstOrderIMEXMacro (dt : ℝ) (Fn : X → Fin k × Fin p → ℝ) (x : X) : Fin p → ℝ :=
  kineticProjector k p *ᵥ Fn x -
    dt • ∑ i : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i Fn x)

@[simp, grind =]
lemma firstOrderIMEXMacro_apply (dt : ℝ) (Fn : X → Fin k × Fin p → ℝ) (x : X) :
    firstOrderIMEXMacro vel delta dt Fn x = kineticProjector k p *ᵥ Fn x -
      dt • ∑ i : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i Fn x) := by
  rfl

lemma firstOrderIMEXMacro_eq_kineticProjector_mulVec (dt : ℝ) (Fn : X → Fin k × Fin p → ℝ)
    (x : X) :
    firstOrderIMEXMacro vel delta dt Fn x = kineticProjector k p *ᵥ
      (Fn x - dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) := by
  rw [firstOrderIMEXMacro_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum]

/-- Implicit first-order IMEX step predicate (,
`main.tex:1013`). -/
def IsFirstOrderIMEXStep (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn Fn1 : X → Fin k × Fin p → ℝ) : Prop :=
  ∀ x : X, Fn1 x - Fn x = -(dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) +
    ((dt * normLambda) / (ℓ * ε)) •
      (Ω (kineticProjector k p *ᵥ Fn1 x) *ᵥ (M (kineticProjector k p *ᵥ Fn1 x) - Fn1 x))

/-- Explicit first-order IMEX update (, `main.tex:1027`), via
`Ω_inv` and `Ω̂_{n+1}⁻¹ = (ℓ ε / (Δt ‖Λ‖)) Ω_inv(u_{n+1})`. -/
noncomputable def firstOrderIMEXStep
    (Ω_inv : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (x : X) : Fin k × Fin p → ℝ :=
  let u1 := firstOrderIMEXMacro vel delta dt Fn x
  let Ωhat_inv := ((ℓ * ε) / (dt * normLambda)) • Ω_inv u1
  (1 + Ωhat_inv)⁻¹ *ᵥ
    (Ωhat_inv *ᵥ (Fn x - dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) + M u1)

@[simp, grind =]
lemma firstOrderIMEXStep_apply
    (Ω_inv : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (x : X) :
    firstOrderIMEXStep vel delta Ω_inv normLambda ℓ ε dt M Fn x =
      let u1 := firstOrderIMEXMacro vel delta dt Fn x
      let Ωhat_inv := ((ℓ * ε) / (dt * normLambda)) • Ω_inv u1
      (1 + Ωhat_inv)⁻¹ *ᵥ
        (Ωhat_inv *ᵥ (Fn x - dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) +
          M u1) := by rfl

end Defs1

@[simp, grind =]
lemma isFirstOrderIMEXStep_iff {d k p : ℕ} {X : Type*} {vel : Fin d → Fin k → ℝ}
    {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
    {Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ}
    {normLambda ℓ ε dt : ℝ} {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
    {Fn Fn1 : X → Fin k × Fin p → ℝ} :
    IsFirstOrderIMEXStep vel delta Ω normLambda ℓ ε dt M Fn Fn1 ↔
      ∀ x : X, Fn1 x - Fn x = -(dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) +
        ((dt * normLambda) / (ℓ * ε)) •
          (Ω (kineticProjector k p *ᵥ Fn1 x) *ᵥ (M (kineticProjector k p *ᵥ Fn1 x) - Fn1 x)) := by
  exact Iff.rfl

/-- Eq. (, `main.tex:1018`): any solution of the implicit scheme
 satisfies `ℙ F_{n+1} = ℙ F_n - Δt ∑_i ℙ Λ_i δ_i F_n`. -/
theorem firstOrderIMEXMacro_eq_of_isFirstOrderIMEXStep {d k p : ℕ} {X : Type*}
    {vel : Fin d → Fin k → ℝ} {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
    {Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {normLambda ℓ ε dt : ℝ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} {Fn Fn1 : X → Fin k × Fin p → ℝ}
    (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (hPΩ : ∀ u : Fin p → ℝ, ∃ α : ℝ, kineticProjector k p * Ω u = α • kineticProjector k p)
    (hStep : IsFirstOrderIMEXStep vel delta Ω normLambda ℓ ε dt M Fn Fn1) (x : X) :
    kineticProjector k p *ᵥ Fn1 x = firstOrderIMEXMacro vel delta dt Fn x := by
  obtain ⟨α, hα⟩ := hPΩ (kineticProjector k p *ᵥ Fn1 x)
  have h := congrArg (kineticProjector k p *ᵥ ·) (hStep x)
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul,
    Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hα, Matrix.smul_mulVec,
    Matrix.mulVec_sub, hM (kineticProjector k p *ᵥ Fn1 x), sub_self, smul_zero, smul_zero,
    add_zero] at h
  rw [firstOrderIMEXMacro_apply, sub_eq_add_neg, ← h]; abel

private lemma kineticProjector_ne_zero {k p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    kineticProjector k p ≠ 0 := fun h0 ↦ by
  have hentry := congrFun (congrFun h0 ⟨0, hp⟩) (⟨0, hk⟩, ⟨0, hp⟩); simp at hentry

private lemma kineticProjector_mulVec_explicit_eq {k p : ℕ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)} (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    {Ω : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} (hΩ : IsUnit Ω)
    {α : ℝ} (hPΩ : kineticProjector k p * Ω = α • kineticProjector k p)
    {c : ℝ} {u1 : Fin p → ℝ} {rhs w : Fin k × Fin p → ℝ}
    (hrhs : kineticProjector k p *ᵥ rhs = u1) (h1Ω : IsUnit (1 + c⁻¹ • Ω⁻¹))
    (hw : (1 + c⁻¹ • Ω⁻¹) *ᵥ w = (c⁻¹ • Ω⁻¹) *ᵥ rhs + M u1) :
    kineticProjector k p *ᵥ w = u1 := by
  by_cases hp : p = 0
  · subst hp; ext r; exact r.elim0
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hk_pos : 0 < k := by
    by_contra hk0; have hk : k = 0 := by omega
    subst hk; have h1 := congrFun (hM (fun _ ↦ 1)) ⟨0, hp_pos⟩; simp at h1
  have hP_ne := kineticProjector_ne_zero hk_pos hp_pos
  have hΩdet := (Matrix.isUnit_iff_isUnit_det Ω).mp hΩ
  have hPΩinv : α • (kineticProjector k p * Ω⁻¹) = kineticProjector k p := by
    rw [← Matrix.smul_mul, ← hPΩ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hΩdet, Matrix.mul_one]
  have hα : α ≠ 0 := fun h0 ↦ by rw [h0, zero_smul] at hPΩinv; exact hP_ne hPΩinv.symm
  have hsum_ne : α + c⁻¹ ≠ 0 := fun h0 ↦ by
    have hmul0 : α • (kineticProjector k p * (1 + c⁻¹ • Ω⁻¹)) = 0 := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, smul_add, smul_comm α c⁻¹, hPΩinv,
        ← add_smul, h0, zero_smul]
    have hP0 := (smul_eq_zero.mp hmul0).resolve_left hα
    have h1det := (Matrix.isUnit_iff_isUnit_det _).mp h1Ω
    exact hP_ne (by rw [← Matrix.mul_one (kineticProjector k p), ← Matrix.mul_nonsing_inv _ h1det,
      ← Matrix.mul_assoc, hP0, Matrix.zero_mul])
  have hL := congrArg (fun v ↦ α • (kineticProjector k p *ᵥ v)) hw
  have hLHS : α • (kineticProjector k p *ᵥ ((1 + c⁻¹ • Ω⁻¹) *ᵥ w)) =
      (α + c⁻¹) • (kineticProjector k p *ᵥ w) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, smul_add, smul_comm α c⁻¹, Matrix.mulVec_mulVec]
    conv_lhs => rhs; rw [← Matrix.smul_mulVec]
    rw [hPΩinv, add_smul]
  have hRHS : α • (kineticProjector k p *ᵥ ((c⁻¹ • Ω⁻¹) *ᵥ rhs + M u1)) = (α + c⁻¹) • u1 := by
    rw [Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_add, smul_comm α c⁻¹,
      Matrix.mulVec_mulVec]
    conv_lhs => lhs; rw [← Matrix.smul_mulVec]
    rw [hPΩinv, hrhs, hM u1, add_smul, add_comm]
  rw [hLHS, hRHS] at hL; exact smul_right_injective (Fin p → ℝ) hsum_ne hL

/-- Exact equivalence between the implicit scheme  and the
explicit scheme  (`main.tex:1013-1027`). -/
theorem isFirstOrderIMEXStep_iff_firstOrderIMEXStep {d k p : ℕ} {X : Type*}
    {vel : Fin d → Fin k → ℝ} {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
    {Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} {normLambda ℓ ε dt : ℝ}
    {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
    (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (hPΩ : ∀ u : Fin p → ℝ, ∃ α : ℝ, kineticProjector k p * Ω u = α • kineticProjector k p)
    (hdt : dt ≠ 0) (hnorm : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hε : ε ≠ 0)
    {Fn Fn1 : X → Fin k × Fin p → ℝ}
    (hΩ : ∀ x : X, IsUnit (Ω (firstOrderIMEXMacro vel delta dt Fn x)))
    (h1Ω : ∀ x : X, IsUnit (1 + ((ℓ * ε) / (dt * normLambda)) •
      (Ω (firstOrderIMEXMacro vel delta dt Fn x))⁻¹)) :
    IsFirstOrderIMEXStep vel delta Ω normLambda ℓ ε dt M Fn Fn1 ↔
      Fn1 = firstOrderIMEXStep vel delta (fun u ↦ (Ω u)⁻¹) normLambda ℓ ε dt M Fn := by
  have hc : (dt * normLambda) / (ℓ * ε) ≠ 0 :=
    div_ne_zero (mul_ne_zero hdt hnorm) (mul_ne_zero hℓ hε)
  have hcinv : ((dt * normLambda) / (ℓ * ε))⁻¹ = (ℓ * ε) / (dt * normLambda) :=
    inv_div (dt * normLambda) (ℓ * ε)
  constructor
  · intro hStep; ext x wr
    let u1 := firstOrderIMEXMacro vel delta dt Fn x; let Ωx := Ω u1
    let Ωhat_inv := ((ℓ * ε) / (dt * normLambda)) • Ωx⁻¹
    let rhs := Fn x - dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x
    have hu1 := firstOrderIMEXMacro_eq_of_isFirstOrderIMEXStep hM hPΩ hStep x
    have hEq := hStep x; rw [hu1] at hEq
    have hΩdet := (Matrix.isUnit_iff_isUnit_det Ωx).mp (hΩ x)
    have h1det := (Matrix.isUnit_iff_isUnit_det (1 + Ωhat_inv)).mp (h1Ω x)
    have hdiff : Fn1 x - rhs = ((dt * normLambda) / (ℓ * ε)) • (Ωx *ᵥ (M u1 - Fn1 x)) := by
      have hsub : Fn1 x - rhs = Fn1 x - Fn x +
          dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x := by simp [rhs]; abel
      rw [hsub, hEq]; abel
    have hmul : Ωhat_inv *ᵥ (Fn1 x - rhs) = M u1 - Fn1 x := by
      rw [hdiff, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec,
        ← hcinv, inv_mul_cancel₀ hc, Matrix.nonsing_inv_mul _ hΩdet, one_smul, Matrix.one_mulVec]
    have hlin : (1 + Ωhat_inv) *ᵥ Fn1 x = Ωhat_inv *ᵥ rhs + M u1 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec]
      have hsplit : Ωhat_inv *ᵥ Fn1 x = Ωhat_inv *ᵥ (Fn1 x - rhs) + Ωhat_inv *ᵥ rhs := by
        rw [Matrix.mulVec_sub]; abel
      rw [hsplit, hmul]; abel
    have hsol : Fn1 x = (1 + Ωhat_inv)⁻¹ *ᵥ (Ωhat_inv *ᵥ rhs + M u1) := by
      calc Fn1 x = ((1 + Ωhat_inv)⁻¹ * (1 + Ωhat_inv)) *ᵥ Fn1 x := by
              rw [Matrix.nonsing_inv_mul _ h1det, Matrix.one_mulVec]
        _ = (1 + Ωhat_inv)⁻¹ *ᵥ (Ωhat_inv *ᵥ rhs + M u1) := by rw [← Matrix.mulVec_mulVec, hlin]
    change Fn1 x wr = firstOrderIMEXStep vel delta (fun u ↦ (Ω u)⁻¹) normLambda ℓ ε dt M Fn x wr
    rw [firstOrderIMEXStep_apply]; exact congrFun hsol wr
  · intro hFn1; subst hFn1; intro x
    let u1 := firstOrderIMEXMacro vel delta dt Fn x; let Ωx := Ω u1
    let Ωhat_inv := ((ℓ * ε) / (dt * normLambda)) • Ωx⁻¹
    let rhs := Fn x - dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x
    let w := firstOrderIMEXStep vel delta (fun u ↦ (Ω u)⁻¹) normLambda ℓ ε dt M Fn x
    have h1det := (Matrix.isUnit_iff_isUnit_det (1 + Ωhat_inv)).mp (h1Ω x)
    have hΩdet := (Matrix.isUnit_iff_isUnit_det Ωx).mp (hΩ x)
    have hw_eq : (1 + Ωhat_inv) *ᵥ w = Ωhat_inv *ᵥ rhs + M u1 := by
      change (1 + Ωhat_inv) *ᵥ ((1 + Ωhat_inv)⁻¹ *ᵥ (Ωhat_inv *ᵥ rhs + M u1)) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1det, Matrix.one_mulVec]
    obtain ⟨α, hα⟩ := hPΩ u1
    have hw_proj : kineticProjector k p *ᵥ w = u1 :=
      kineticProjector_mulVec_explicit_eq hM (hΩ x) hα
        (firstOrderIMEXMacro_eq_kineticProjector_mulVec vel delta dt Fn x).symm
        (by rw [hcinv]; exact h1Ω x) (by rw [hcinv]; exact hw_eq)
    have hΩinv_diff : Ωhat_inv *ᵥ (w - rhs) = M u1 - w := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec] at hw_eq; rw [Matrix.mulVec_sub]
      calc Ωhat_inv *ᵥ w - Ωhat_inv *ᵥ rhs = (w + Ωhat_inv *ᵥ w) - Ωhat_inv *ᵥ rhs - w := by abel
        _ = M u1 - w := by rw [hw_eq]; abel
    have hΩ_diff : w - rhs = ((dt * normLambda) / (ℓ * ε)) • (Ωx *ᵥ (M u1 - w)) := by
      calc w - rhs = ((((dt * normLambda) / (ℓ * ε)) • Ωx) * Ωhat_inv) *ᵥ (w - rhs) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hcinv, mul_inv_cancel₀ hc,
                Matrix.mul_nonsing_inv _ hΩdet, one_smul, Matrix.one_mulVec]
        _ = ((dt * normLambda) / (ℓ * ε)) • (Ωx *ᵥ (M u1 - w)) := by
              rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hΩinv_diff]
    change w - Fn x = -(dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) +
        ((dt * normLambda) / (ℓ * ε)) •
          (Ω (kineticProjector k p *ᵥ w) *ᵥ (M (kineticProjector k p *ᵥ w) - w))
    rw [hw_proj]
    have hsplit : w - Fn x =
        (w - rhs) - dt • ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x := by
      simp [rhs]; abel
    rw [hsplit, hΩ_diff]; abel

/-- Specialization of `isFirstOrderIMEXStep_iff_firstOrderIMEXStep` to a block collision
matrix `Ω(u) = collisionMatrix hk Q (momentCollisionBlock d h p α (C_tilde u))`. -/
theorem isFirstOrderIMEXStep_iff_firstOrderIMEXStep_collisionMatrix {d h k p : ℕ} {X : Type*}
    (hk : 1 + d + h = k) {vel : Fin d → Fin k → ℝ}
    {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H)) {α : ℝ} (hα : α ≠ 0)
    (C_tilde : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    {normLambda ℓ ε dt : ℝ} {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}
    (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (hdt : dt ≠ 0) (hnorm : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hε : ε ≠ 0)
    {Fn Fn1 : X → Fin k × Fin p → ℝ}
    (hC : ∀ x : X, IsUnit (C_tilde (firstOrderIMEXMacro vel delta dt Fn x)))
    (h1Ω : ∀ x : X, IsUnit (1 + ((ℓ * ε) / (dt * normLambda)) •
      (collisionMatrix hk (momentsMatrix vel H)
        (momentCollisionBlock d h p α (C_tilde (firstOrderIMEXMacro vel delta dt Fn x))))⁻¹)) :
    let Ω := fun u ↦
      collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α (C_tilde u))
    IsFirstOrderIMEXStep vel delta Ω normLambda ℓ ε dt M Fn Fn1 ↔
      Fn1 = firstOrderIMEXStep vel delta (fun u ↦ (Ω u)⁻¹) normLambda ℓ ε dt M Fn := by
  intro Ω
  refine isFirstOrderIMEXStep_iff_firstOrderIMEXStep hM
    (fun u ↦ ⟨α, kineticProjector_mul_collisionMatrix hk hQ α (C_tilde u)⟩)
    hdt hnorm hℓ hε (fun x ↦ ?_) h1Ω
  let u1 := firstOrderIMEXMacro vel delta dt Fn x
  exact ⟨⟨Ω u1,
    collisionMatrix hk (momentsMatrix vel H) (momentCollisionBlock d h p α⁻¹ (C_tilde u1)⁻¹),
    collisionMatrix_mul_inv hk hQ hα (hC x), inv_mul_collisionMatrix hk hQ hα (hC x)⟩, rfl⟩

end FirstOrderIMEX

/-! ### 4. Stage Kronecker Matrices, DeC Operators, and Lobatto IIIC (`main.tex:1031-1081`) -/

section StageKroneckerAlgebra

/-- Stage-wise block-diagonal matrix `diag(M₀, ..., M_{s-1})` on `Fin s × m → Fin s × n`. -/
def stageBlockDiag {s : ℕ} {m n : Type*} (M : Fin s → Matrix m n ℝ) :
    Matrix (Fin s × m) (Fin s × n) ℝ :=
  Matrix.of fun ⟨i, r⟩ ⟨j, c⟩ ↦ if i = j then M i r c else 0

@[simp, grind =]
lemma stageBlockDiag_apply {s : ℕ} {m n : Type*} (M : Fin s → Matrix m n ℝ)
    (i j : Fin s) (r : m) (c : n) :
    stageBlockDiag M (i, r) (j, c) = if i = j then M i r c else 0 := by rfl

@[simp]
lemma stageBlockDiag_const {s : ℕ} {m n : Type*} (B : Matrix m n ℝ) :
    stageBlockDiag (fun _ : Fin s ↦ B) = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ B := by
  ext ⟨i, r⟩ ⟨j, c⟩; by_cases h : i = j <;> simp [h]

lemma stageBlockDiag_one {s : ℕ} {n : Type*} [DecidableEq n] :
    stageBlockDiag (fun _ : Fin s ↦ (1 : Matrix n n ℝ)) = 1 := by
  ext ⟨i, r⟩ ⟨j, c⟩; by_cases h : i = j <;> simp [h, Matrix.one_apply]

@[simp]
lemma stageBlockDiag_mul {s : ℕ} {l m n : Type*} [Fintype m]
    (M₁ : Fin s → Matrix l m ℝ) (M₂ : Fin s → Matrix m n ℝ) :
    stageBlockDiag M₁ * stageBlockDiag M₂ = stageBlockDiag (fun i ↦ M₁ i * M₂ i) := by
  ext ⟨i, r⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, stageBlockDiag_apply]
  by_cases h : i = j
  · subst h; rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp [h]
    · simp [hik]

@[simp]
lemma stageBlockDiag_mulVec_uncurry {s : ℕ} {m n : Type*} [Fintype n]
    (M : Fin s → Matrix m n ℝ) (V : Fin s → (n → ℝ)) :
    stageBlockDiag M *ᵥ Function.uncurry V = Function.uncurry (fun i ↦ M i *ᵥ V i) := by
  ext ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stageBlockDiag_apply,
    Function.uncurry_apply_pair]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma one_kronecker_mul_stageBlockDiag {s : ℕ} {l m n : Type*} [Fintype m]
    (B : Matrix l m ℝ) (M : Fin s → Matrix m n ℝ) :
    ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ B) * stageBlockDiag M =
      stageBlockDiag (fun i ↦ B * M i) := by
  rw [← stageBlockDiag_const, stageBlockDiag_mul]

lemma stageBlockDiag_mul_one_kronecker {s : ℕ} {l m n : Type*} [Fintype m]
    (M : Fin s → Matrix l m ℝ) (B : Matrix m n ℝ) :
    stageBlockDiag M * ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ B) =
      stageBlockDiag (fun i ↦ M i * B) := by
  rw [← stageBlockDiag_const, stageBlockDiag_mul]

private lemma one_kronecker_mulVec_uncurry {s : ℕ} {m n : Type*} [Fintype n]
    (B : Matrix m n ℝ) (V : Fin s → (n → ℝ)) :
    ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ B) *ᵥ Function.uncurry V =
      Function.uncurry (fun i ↦ B *ᵥ V i) := by
  rw [← stageBlockDiag_const, stageBlockDiag_mulVec_uncurry]

private lemma kronecker_one_mulVec_uncurry {s : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin s) (Fin s) ℝ) (V : Fin s → (n → ℝ)) :
    (A ⊗ₖ (1 : Matrix n n ℝ)) *ᵥ Function.uncurry V =
      Function.uncurry (fun i ↦ ∑ j : Fin s, A i j • V j) := by
  ext ⟨i, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, Function.uncurry_apply_pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single r]
  · simp
  · intro c _ hc; simp [hc.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma uncurry_sub {s : ℕ} {n : Type*} (V W : Fin s → (n → ℝ)) :
    Function.uncurry (fun i ↦ V i - W i) = Function.uncurry V - Function.uncurry W := by
  ext ⟨i, r⟩; simp

/-- Stage coefficient matrix `Â = Δt A ⊗ I_{kp}` (`main.tex:1059`). -/
def decStageA {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  (dt • T.matrix) ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)

lemma decStageA_def {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    decStageA T dt k p =
      (dt • T.matrix) ⊗ₖ (1 : Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ) := by rfl

/-- Reduced stage coefficient matrix `Ã = Δt A ⊗ I_{dp}` (`main.tex:1319`). -/
def decStageAtilde {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (d p : ℕ) :
    Matrix (Fin s × (Fin d × Fin p)) (Fin s × (Fin d × Fin p)) ℝ :=
  (dt • T.matrix) ⊗ₖ (1 : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)

lemma decStageAtilde_def {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (d p : ℕ) :
    decStageAtilde T dt d p =
      (dt • T.matrix) ⊗ₖ (1 : Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ) := by rfl

/-- Stage-replicated velocity matrix `Λ̂_i = I_s ⊗ Λ_i` (`main.tex:1059`). -/
def decVelMatrix (s : ℕ) {k : ℕ} (p : ℕ) (v : Fin k → ℝ) :
    Matrix (Fin s × (Fin k × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticVelMatrix p v

lemma decVelMatrix_def (s : ℕ) {k : ℕ} (p : ℕ) (v : Fin k → ℝ) :
    decVelMatrix s p v = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticVelMatrix p v := by rfl

/-- Stage-replicated projector `I_s ⊗ ℙ` (`main.tex:1043`). -/
def decBlockProj (s k p : ℕ) : Matrix (Fin s × Fin p) (Fin s × (Fin k × Fin p)) ℝ :=
  (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p

lemma decBlockProj_def (s k p : ℕ) :
    decBlockProj s k p = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p := by rfl

/-- Stage-replicated first-order block `I_s ⊗ [ℙ Λ₁; ...; ℙ Λ_d]`. -/
def decBlockFirstOrder (s : ℕ) {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    Matrix (Fin s × (Fin d × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ firstOrderBlock p vel

lemma decBlockFirstOrder_def (s : ℕ) {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    decBlockFirstOrder s p vel = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ firstOrderBlock p vel := by rfl

/-- Stage-replicated high-order moments block `I_s ⊗ ℍ`. -/
def decBlockHighMoment (s : ℕ) {h k p : ℕ} (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    Matrix (Fin s × (Fin h × Fin p)) (Fin s × (Fin k × Fin p)) ℝ :=
  (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ H

lemma decBlockHighMoment_def (s : ℕ) {h k p : ℕ} (H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ) :
    decBlockHighMoment s H = (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ H := by rfl

lemma decBlockProj_mul_decStageA {s : ℕ} (T : ButcherTableau s) (dt : ℝ) (k p : ℕ) :
    decBlockProj s k p * decStageA T dt k p =
      ((dt • T.matrix) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * decBlockProj s k p := by
  rw [decBlockProj_def, decStageA_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

lemma decBlockFirstOrder_mul_decStageA {s : ℕ} (T : ButcherTableau s) (dt : ℝ)
    {d k : ℕ} (p : ℕ) (vel : Fin d → Fin k → ℝ) :
    decBlockFirstOrder s p vel * decStageA T dt k p =
      decStageAtilde T dt d p * decBlockFirstOrder s p vel := by
  rw [decBlockFirstOrder_def, decStageA_def, decStageAtilde_def, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

private lemma isUnit_smul_matrix {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) {A : Matrix m m ℝ} (hA : IsUnit A) : IsUnit (c • A) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨⟨c • A, c⁻¹ • A⁻¹, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
      Matrix.mul_nonsing_inv _ hdet, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc,
      Matrix.nonsing_inv_mul _ hdet, one_smul]

private lemma isUnit_kronecker_one_of_isUnit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} (hA : IsUnit A) :
    IsUnit (A ⊗ₖ (1 : Matrix n n ℝ)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  refine ⟨⟨A ⊗ₖ 1, A⁻¹ ⊗ₖ 1, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
      Matrix.one_kronecker_one]

lemma isUnit_decStageAtilde_of_isUnit {s : ℕ} {T : ButcherTableau s} {dt : ℝ}
    (hdt : dt ≠ 0) (hA : IsUnit T.matrix) (d p : ℕ) : IsUnit (decStageAtilde T dt d p) := by
  rw [decStageAtilde_def]; exact isUnit_kronecker_one_of_isUnit (isUnit_smul_matrix hdt hA)

end StageKroneckerAlgebra

section HighOrderDeC

section Defs4
variable {d k p s : ℕ} {X : Type*} (T : ButcherTableau s) (vel : Fin d → Fin k → ℝ)
  (delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ))

/-- Constant stage-replicated initial vector `F̂^{(0)} = [F_n, ..., F_n]^T` (`main.tex:1038`). -/
def constStageField (Fn : X → Fin k × Fin p → ℝ) : X → Fin s → Fin k × Fin p → ℝ :=
  fun x _ ↦ Fn x

@[simp, grind =]
lemma constStageField_apply (Fn : X → Fin k × Fin p → ℝ) (x : X) (m : Fin s) :
    constStageField (s := s) Fn x m = Fn x := by rfl

/-- High-order Runge--Kutta DeC operator `ℒ²(F̂)` (`main.tex:1036, 1063`):
`(ℒ² F̂)(x, m) = F̂_m(x) - F_n(x) - Δt ∑_j a_{mj} ℱ(F̂_j)(x)`. -/
noncomputable def decHighOrderOp (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (Fhat : X → Fin s → Fin k × Fin p → ℝ)
    (x : X) (m : Fin s) : Fin k × Fin p → ℝ :=
  Fhat x m - Fn x - dt • ∑ j : Fin s, T.matrix m j •
    kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M (fun y ↦ Fhat y j) x

@[simp, grind =]
lemma decHighOrderOp_apply (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (Fhat : X → Fin s → Fin k × Fin p → ℝ) (x : X) (m : Fin s) :
    decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fhat x m =
      Fhat x m - Fn x - dt • ∑ j : Fin s, T.matrix m j •
        kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M (fun y ↦ Fhat y j) x := by rfl

/-- Low-order IMEX DeC operator `ℒ¹(F̂)` (`main.tex:1036`): explicit transport at `F_n` and
implicit collision at `F̂` with the same Butcher matrix `A`. -/
noncomputable def decLowOrderOp (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (Fhat : X → Fin s → Fin k × Fin p → ℝ)
    (x : X) (m : Fin s) : Fin k × Fin p → ℝ :=
  Fhat x m - Fn x - dt • ∑ j : Fin s, T.matrix m j •
    (-(∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) + (normLambda / (ℓ * ε)) •
      (Ω (kineticProjector k p *ᵥ Fhat x j) *ᵥ (M (kineticProjector k p *ᵥ Fhat x j) - Fhat x j)))

@[simp, grind =]
lemma decLowOrderOp_apply (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (Fhat : X → Fin s → Fin k × Fin p → ℝ) (x : X) (m : Fin s) :
    decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fhat x m =
      Fhat x m - Fn x - dt • ∑ j : Fin s, T.matrix m j •
        (-(∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) + (normLambda / (ℓ * ε)) •
          (Ω (kineticProjector k p *ᵥ Fhat x j) *ᵥ
            (M (kineticProjector k p *ᵥ Fhat x j) - Fhat x j))) := by rfl

/-- Stage-stacked convection RHS `B = F̂^{(0)} - Â ∑_i Λ̂_i δ_i F̂^{(p)}` (`main.tex:1045`). -/
def decStageRHS (dt : ℝ) (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) :
    Fin s × (Fin k × Fin p) → ℝ :=
  Function.uncurry (F0 x) - decStageA T dt k p *ᵥ
    ∑ i : Fin d, decVelMatrix s p (vel i) *ᵥ Function.uncurry (fun j ↦ delta i (fun y ↦ Fp y j) x)

lemma decStageRHS_def (dt : ℝ) (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) :
    decStageRHS T vel delta dt F0 Fp x = Function.uncurry (F0 x) - decStageA T dt k p *ᵥ
      ∑ i : Fin d, decVelMatrix s p (vel i) *ᵥ
        Function.uncurry (fun j ↦ delta i (fun y ↦ Fp y j) x) := by rfl

lemma decStageRHS_apply (dt : ℝ) (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) (m : Fin s)
    (wr : Fin k × Fin p) :
    decStageRHS T vel delta dt F0 Fp x (m, wr) = F0 x m wr - (dt • ∑ j : Fin s, T.matrix m j •
      ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ Fp y j) x) wr := by
  rw [decStageRHS_def, Pi.sub_apply, Function.uncurry_apply_pair, decStageA_def]
  have hsum : (∑ i : Fin d, decVelMatrix s p (vel i) *ᵥ
      Function.uncurry (fun j ↦ delta i (fun y ↦ Fp y j) x)) = Function.uncurry (fun j ↦
        ∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ Fp y j) x) := by
    ext ⟨j, wr'⟩; simp [decVelMatrix_def, one_kronecker_mulVec_uncurry]
  rw [hsum, kronecker_one_mulVec_uncurry, Function.uncurry_apply_pair]
  simp only [Pi.smul_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

/-- Explicit DeC macroscopic stage update (, `main.tex:1043`):
`û^{(p+1)} = (I_s ⊗ ℙ) F̂^{(0)} - (I_s ⊗ ℙ) Â ∑_i Λ̂_i δ_i F̂^{(p)}`. -/
def decMacroUpdate (dt : ℝ) (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) (m : Fin s) :
    Fin p → ℝ :=
  kineticProjector k p *ᵥ F0 x m - dt • ∑ j : Fin s, T.matrix m j •
    ∑ i : Fin d, kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ Fp y j) x)

@[simp, grind =]
lemma decMacroUpdate_apply (dt : ℝ) (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) (m : Fin s) :
    decMacroUpdate T vel delta dt F0 Fp x m = kineticProjector k p *ᵥ F0 x m - dt • ∑ j : Fin s,
      T.matrix m j • ∑ i : Fin d,
        kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ Fp y j) x) := by rfl

lemma uncurry_decMacroUpdate_eq (dt : ℝ) (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) :
    Function.uncurry (decMacroUpdate T vel delta dt F0 Fp x) =
      decBlockProj s k p *ᵥ decStageRHS T vel delta dt F0 Fp x := by
  have hsum : decBlockProj s k p *ᵥ (∑ i : Fin d, decVelMatrix s p (vel i) *ᵥ
        Function.uncurry (fun j ↦ delta i (fun y ↦ Fp y j) x)) = Function.uncurry (fun j ↦
          ∑ i : Fin d, kineticProjector k p *ᵥ
            (kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ Fp y j) x)) := by
    rw [Matrix.mulVec_sum]; ext ⟨j, r'⟩
    simp only [Finset.sum_apply, decBlockProj_def, decVelMatrix_def,
      one_kronecker_mulVec_uncurry, Function.uncurry_apply_pair]
  have hR : decBlockProj s k p *ᵥ decStageRHS T vel delta dt F0 Fp x =
      Function.uncurry (fun i ↦ kineticProjector k p *ᵥ F0 x i) -
        Function.uncurry (fun m ↦ ∑ j : Fin s, (dt • T.matrix) m j • ∑ i : Fin d,
          kineticProjector k p *ᵥ (kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ Fp y j) x)) := by
    rw [decStageRHS_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, decBlockProj_mul_decStageA,
      ← Matrix.mulVec_mulVec, hsum, kronecker_one_mulVec_uncurry, decBlockProj_def,
      one_kronecker_mulVec_uncurry]
  rw [hR]; ext ⟨m, r⟩
  simp only [Function.uncurry_apply_pair, decMacroUpdate_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Explicit DeC stage update (, `main.tex:1045`) via `Ω_inv` and
`R := Ω̂_{(p+1)}⁻¹ + Â`: `F̂^{(p+1)} = Ω̂_{(p+1)}⁻¹ R⁻¹ B + Â R⁻¹ M̂^{(p+1)}`. -/
noncomputable def decExplicitStep (Ω_inv : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) : Fin s → Fin k × Fin p → ℝ :=
  let uNext := decMacroUpdate T vel delta dt F0 Fp x
  let Ωhat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • Ω_inv (uNext m))
  let Ahat := decStageA T dt k p
  let R := Ωhat_inv + Ahat
  let B := decStageRHS T vel delta dt F0 Fp x
  let Mhat := Function.uncurry (fun m ↦ M (uNext m))
  Function.curry (Ωhat_inv *ᵥ (R⁻¹ *ᵥ B) + Ahat *ᵥ (R⁻¹ *ᵥ Mhat))

lemma uncurry_decExplicitStep_eq (Ω_inv : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X) :
    let uNext := decMacroUpdate T vel delta dt F0 Fp x
    let Ωhat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • Ω_inv (uNext m))
    let Ahat := decStageA T dt k p
    let R := Ωhat_inv + Ahat
    let B := decStageRHS T vel delta dt F0 Fp x
    let Mhat := Function.uncurry (fun m ↦ M (uNext m))
    Function.uncurry (decExplicitStep T vel delta Ω_inv normLambda ℓ ε dt M F0 Fp x) =
      Ωhat_inv *ᵥ (R⁻¹ *ᵥ B) + Ahat *ᵥ (R⁻¹ *ᵥ Mhat) :=
  Function.uncurry_curry _

lemma decLowOrderOp_sub_decHighOrderOp (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (Fhat : X → Fin s → Fin k × Fin p → ℝ) (x : X) (m : Fin s) :
    decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fhat x m -
        decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fhat x m =
      dt • ∑ j : Fin s, T.matrix m j • (∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i Fn x) -
        dt • ∑ j : Fin s, T.matrix m j •
          (∑ i : Fin d, kineticVelMatrix p (vel i) *ᵥ delta i (fun y ↦ Fhat y j) x) := by
  ext wr
  simp only [Pi.sub_apply, decLowOrderOp_apply, decHighOrderOp_apply, kineticSemidiscreteRHS_apply,
    Pi.smul_apply, Finset.sum_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  rw [show ∀ a b c e : ℝ, (a - b - c) - (a - b - e) = e - c from fun _ _ _ _ ↦ by ring]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∀ a b c : ℝ, dt * (T.matrix m j * (-a + b)) - dt * (T.matrix m j * (-c + b)) =
      dt * (T.matrix m j * (c - a)) := fun _ _ _ ↦ by ring
  rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma isIteration_dec_step_iff (Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ)
    (normLambda ℓ ε dt : ℝ) (M : (Fin p → ℝ) → (Fin k × Fin p → ℝ))
    (Fn : X → Fin k × Fin p → ℝ) (Fp Fnext : X → Fin s → Fin k × Fin p → ℝ) :
    decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fnext =
        decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fp -
          decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fp ↔
      ∀ x : X, Function.uncurry (Fnext x) - decStageA T dt k p *ᵥ
          (stageBlockDiag (fun m ↦ (normLambda / (ℓ * ε)) •
            Ω (kineticProjector k p *ᵥ Fnext x m)) *ᵥ
              Function.uncurry (fun m ↦ M (kineticProjector k p *ᵥ Fnext x m) - Fnext x m)) =
        decStageRHS T vel delta dt (constStageField Fn) Fp x := by
  have hpt : ∀ x m wr,
      (decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fnext x m wr =
        (decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fp -
          decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fp) x m wr) ↔
      ((Function.uncurry (Fnext x) - decStageA T dt k p *ᵥ
          (stageBlockDiag (fun j ↦ (normLambda / (ℓ * ε)) •
            Ω (kineticProjector k p *ᵥ Fnext x j)) *ᵥ
              Function.uncurry (fun j ↦ M (kineticProjector k p *ᵥ Fnext x j) - Fnext x j)))
        (m, wr) = decStageRHS T vel delta dt (constStageField Fn) Fp x (m, wr)) := fun x m wr ↦ by
    have hsub := congrFun (decLowOrderOp_sub_decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn
      Fp x m) wr
    simp only [Pi.sub_apply] at hsub ⊢
    rw [hsub, decLowOrderOp_apply, Function.uncurry_apply_pair, decStageRHS_apply,
      constStageField_apply, decStageA_def, stageBlockDiag_mulVec_uncurry,
      kronecker_one_mulVec_uncurry, Function.uncurry_apply_pair]
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Pi.add_apply, Pi.neg_apply, Pi.sub_apply, mul_assoc]
    constructor <;> intro h <;> linarith
  exact ⟨fun h x ↦ by ext ⟨m, wr⟩; exact (hpt x m wr).mp (congrFun (congrFun (congrFun h x) m) wr),
    fun h ↦ by ext x m wr; exact (hpt x m wr).mpr (congrFun (h x) (m, wr))⟩

end Defs4

section Thms4
variable {d k p s : ℕ} {X : Type*} {T : ButcherTableau s} {vel : Fin d → Fin k → ℝ}
  {delta : Fin d → (X → Fin k × Fin p → ℝ) → (X → Fin k × Fin p → ℝ)}
  {Ω : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ}
  {normLambda ℓ ε dt : ℝ} {M : (Fin p → ℝ) → (Fin k × Fin p → ℝ)}

/-- `decHighOrderOp ... Fhat = 0` is equivalent to `T.IsStageSolution` for
`kineticSemidiscreteRHS`. -/
theorem decHighOrderOp_eq_zero_iff_isStageSolution {Fn : X → Fin k × Fin p → ℝ}
    {Fhat : X → Fin s → Fin k × Fin p → ℝ} :
    decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fhat = 0 ↔
      T.IsStageSolution (kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M) dt Fn
        (fun m x ↦ Fhat x m) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  constructor
  · intro h m; ext x wr
    have hxm := congrFun (congrFun (congrFun h x) m) wr
    simp only [decHighOrderOp_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul] at hxm ⊢; linarith
  · intro h; ext x m wr
    have hm := congrFun (congrFun (h m) x) wr
    simp only [decHighOrderOp_apply, Pi.zero_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul] at hm ⊢; linarith

/-- For any stiffly accurate `(s + 1)`-stage Butcher tableau, a zero `Fhat` of `decHighOrderOp`
has stage update equal to the final stage `F_{s-1}` (`\bF_s^{(q)}`, `main.tex:1063-1065`). -/
theorem decStageUpdate_eq_last_of_isStifflyAccurate {T : ButcherTableau (s + 1)}
    (hSA : T.IsStifflyAccurate) {Fn : X → Fin k × Fin p → ℝ}
    {Fhat : X → Fin (s + 1) → Fin k × Fin p → ℝ}
    (hZero : decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn Fhat = 0) :
    T.stageOut (kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M) dt Fn (fun m x ↦ Fhat x m) =
      fun x ↦ Fhat x (Fin.last s) :=
  T.stageOut_eq_last_of_isStageSolution hSA (decHighOrderOp_eq_zero_iff_isStageSolution.mp hZero)

/-- 2-stage, second-order Lobatto IIIC wiring (, `main.tex:1070`). -/
theorem lobattoIIICTwo_dec_stageOut {Fn : X → Fin k × Fin p → ℝ}
    {Fhat : X → Fin 2 → Fin k × Fin p → ℝ}
    (hZero : decHighOrderOp ButcherTableau.lobattoIIICTwoTableau vel delta Ω normLambda ℓ ε dt
      M Fn Fhat = 0) :
    ButcherTableau.lobattoIIICTwoTableau.IsOrderTwo ∧
      ButcherTableau.lobattoIIICTwoTableau.IsStifflyAccurate ∧
      ButcherTableau.lobattoIIICTwoTableau.IsAStable ∧
      ButcherTableau.lobattoIIICTwoTableau.IsLStable ∧
      IsUnit ButcherTableau.lobattoIIICTwoTableau.matrix ∧
      ButcherTableau.lobattoIIICTwoTableau.stageOut
          (kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M) dt Fn (fun m x ↦ Fhat x m) =
        fun x ↦ Fhat x 1 :=
  ⟨ButcherTableau.lobattoIIICTwoTableau_isOrderTwo,
    ButcherTableau.lobattoIIICTwoTableau_isStifflyAccurate,
    ButcherTableau.lobattoIIICTwoTableau_isAStable,
    ButcherTableau.lobattoIIICTwoTableau_isLStable,
    ButcherTableau.isUnit_lobattoIIICTwoTableau_matrix,
    decStageUpdate_eq_last_of_isStifflyAccurate
      ButcherTableau.lobattoIIICTwoTableau_isStifflyAccurate hZero⟩

/-- 3-stage, fourth-order Lobatto IIIC wiring (, `main.tex:1076`). -/
theorem lobattoIIICThree_dec_stageOut {Fn : X → Fin k × Fin p → ℝ}
    {Fhat : X → Fin 3 → Fin k × Fin p → ℝ}
    (hZero : decHighOrderOp ButcherTableau.lobattoIIICThreeTableau vel delta Ω normLambda ℓ ε dt
      M Fn Fhat = 0) :
    ButcherTableau.lobattoIIICThreeTableau.IsOrderFour ∧
      ButcherTableau.lobattoIIICThreeTableau.IsStifflyAccurate ∧
      ButcherTableau.lobattoIIICThreeTableau.IsAStable ∧
      ButcherTableau.lobattoIIICThreeTableau.IsLStable ∧
      IsUnit ButcherTableau.lobattoIIICThreeTableau.matrix ∧
      ButcherTableau.lobattoIIICThreeTableau.stageOut
          (kineticSemidiscreteRHS vel delta Ω normLambda ℓ ε M) dt Fn (fun m x ↦ Fhat x m) =
        fun x ↦ Fhat x 2 :=
  ⟨ButcherTableau.lobattoIIICThreeTableau_isOrderFour,
    ButcherTableau.lobattoIIICThreeTableau_isStifflyAccurate,
    ButcherTableau.lobattoIIICThreeTableau_isAStable,
    ButcherTableau.lobattoIIICThreeTableau_isLStable,
    ButcherTableau.isUnit_lobattoIIICThreeTableau_matrix,
    decStageUpdate_eq_last_of_isStifflyAccurate
      ButcherTableau.lobattoIIICThreeTableau_isStifflyAccurate hZero⟩

/-- Difference identity `decExplicitStep - M̂ = Ω̂⁻¹ (R⁻¹ (B - M̂))` (`I = (Ω̂⁻¹ + Â) R⁻¹`),
valid whenever `R = Ω̂⁻¹ + Â` is invertible without requiring commutativity. -/
theorem uncurry_decExplicitStep_sub_maxwellian
    {Ω_inv : (Fin p → ℝ) → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ}
    {F0 Fp : X → Fin s → Fin k × Fin p → ℝ} (x : X)
    (hR : IsUnit (stageBlockDiag (fun m ↦
        ((ℓ * ε) / normLambda) • Ω_inv (decMacroUpdate T vel delta dt F0 Fp x m)) +
      decStageA T dt k p)) :
    let uNext := decMacroUpdate T vel delta dt F0 Fp x
    let Ωhat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • Ω_inv (uNext m))
    let Ahat := decStageA T dt k p; let R := Ωhat_inv + Ahat
    let B := decStageRHS T vel delta dt F0 Fp x
    let Mhat := Function.uncurry (fun m ↦ M (uNext m))
    Function.uncurry (decExplicitStep T vel delta Ω_inv normLambda ℓ ε dt M F0 Fp x) - Mhat =
      Ωhat_inv *ᵥ (R⁻¹ *ᵥ (B - Mhat)) := by
  intro uNext Ωhat_inv Ahat R B Mhat
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hMhat : Mhat = Ωhat_inv *ᵥ (R⁻¹ *ᵥ Mhat) + Ahat *ᵥ (R⁻¹ *ᵥ Mhat) := by
    calc Mhat = (R * R⁻¹) *ᵥ Mhat := by rw [Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mulVec]
      _ = (Ωhat_inv + Ahat) *ᵥ (R⁻¹ *ᵥ Mhat) := by rw [Matrix.mulVec_mulVec]
      _ = Ωhat_inv *ᵥ (R⁻¹ *ᵥ Mhat) + Ahat *ᵥ (R⁻¹ *ᵥ Mhat) := Matrix.add_mulVec _ _ _
  rw [uncurry_decExplicitStep_eq]; dsimp only [uNext, Ωhat_inv, Ahat, R, B, Mhat] at hMhat ⊢
  nth_rw 2 [hMhat]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; abel

/-- Eq. (, `main.tex:1043`) derived directly from
`DeferredCorrection.IsIteration` for `decLowOrderOp` (`ℒ¹`) and `decHighOrderOp` (`ℒ²`). -/
theorem dec_macros_of_isIteration (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (hPΩ : ∀ u : Fin p → ℝ, ∃ α : ℝ, kineticProjector k p * Ω u = α • kineticProjector k p)
    {Fn : X → Fin k × Fin p → ℝ} {FhatSeq : ℕ → X → Fin s → Fin k × Fin p → ℝ}
    (hIter : DeferredCorrection.IsIteration
      (decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn)
      (decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn) FhatSeq) (q : ℕ) (x : X) (m : Fin s) :
    kineticProjector k p *ᵥ FhatSeq (q + 1) x m =
      decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x m := by
  have hStep := (isIteration_dec_step_iff T vel delta Ω normLambda ℓ ε dt M Fn
    (FhatSeq q) (FhatSeq (q + 1))).mp ((DeferredCorrection.isIteration_iff.mp hIter) q) x
  have hP := congrArg (decBlockProj s k p *ᵥ ·) hStep
  rw [← uncurry_decMacroUpdate_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    decBlockProj_mul_decStageA, Matrix.mulVec_mulVec, decBlockProj_def, Matrix.mul_assoc,
    one_kronecker_mul_stageBlockDiag, ← Matrix.mulVec_mulVec] at hP
  have hzero : stageBlockDiag (fun j ↦ kineticProjector k p *
      ((normLambda / (ℓ * ε)) • Ω (kineticProjector k p *ᵥ FhatSeq (q + 1) x j))) *ᵥ
        Function.uncurry (fun j ↦
          M (kineticProjector k p *ᵥ FhatSeq (q + 1) x j) - FhatSeq (q + 1) x j) = 0 := by
    rw [stageBlockDiag_mulVec_uncurry]; ext ⟨j, r⟩
    obtain ⟨α, hα⟩ := hPΩ (kineticProjector k p *ᵥ FhatSeq (q + 1) x j)
    simp only [Function.uncurry_apply_pair, Pi.zero_apply]
    rw [Matrix.mul_smul, Matrix.smul_mulVec, hα, Matrix.smul_mulVec, Matrix.mulVec_sub, hM,
      sub_self, smul_zero, smul_zero, Pi.zero_apply]
  rw [hzero, Matrix.mulVec_zero, sub_zero, one_kronecker_mulVec_uncurry] at hP
  ext r; exact congrFun hP (m, r)

/-- Eq. (, `main.tex:1045`) derived from `DeferredCorrection.IsIteration`
when `Ω(û_m^{(p+1)})` and `R = Ω̂_{(p+1)}⁻¹ + Â` are invertible. -/
theorem dec_explicit_of_isIteration (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (hPΩ : ∀ u : Fin p → ℝ, ∃ α : ℝ, kineticProjector k p * Ω u = α • kineticProjector k p)
    (hnorm : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hε : ε ≠ 0)
    {Fn : X → Fin k × Fin p → ℝ} {FhatSeq : ℕ → X → Fin s → Fin k × Fin p → ℝ}
    (hIter : DeferredCorrection.IsIteration
      (decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn)
      (decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn) FhatSeq) (q : ℕ) (x : X)
    (hΩ : ∀ m : Fin s,
      IsUnit (Ω (decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x m)))
    (hR : IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) •
        (Ω (decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x m))⁻¹) +
      decStageA T dt k p)) :
    FhatSeq (q + 1) x = decExplicitStep T vel delta (fun u ↦ (Ω u)⁻¹) normLambda ℓ ε dt M
        (constStageField Fn) (FhatSeq q) x := by
  let uNext := decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x
  let Ωhat := stageBlockDiag (fun m ↦ (normLambda / (ℓ * ε)) • Ω (uNext m))
  let Ωhat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • (Ω (uNext m))⁻¹)
  let Ahat := decStageA T dt k p; let R := Ωhat_inv + Ahat
  let B := decStageRHS T vel delta dt (constStageField Fn) (FhatSeq q) x
  let Mhat := Function.uncurry (fun m ↦ M (uNext m))
  let FnextVec := Function.uncurry (FhatSeq (q + 1) x)
  have hu : ∀ m : Fin s, kineticProjector k p *ᵥ FhatSeq (q + 1) x m = uNext m := fun m ↦
    dec_macros_of_isIteration hM hPΩ hIter q x m
  have hStep := (isIteration_dec_step_iff T vel delta Ω normLambda ℓ ε dt M Fn
    (FhatSeq q) (FhatSeq (q + 1))).mp ((DeferredCorrection.isIteration_iff.mp hIter) q) x
  have hStep' : FnextVec - Ahat *ᵥ (Ωhat *ᵥ (Mhat - FnextVec)) = B := by
    simp_rw [hu] at hStep; rw [← uncurry_sub]; exact hStep
  have hc : normLambda / (ℓ * ε) ≠ 0 := div_ne_zero hnorm (mul_ne_zero hℓ hε)
  have hcinv : (normLambda / (ℓ * ε))⁻¹ = (ℓ * ε) / normLambda := inv_div normLambda (ℓ * ε)
  have hΩinv_mul : Ωhat_inv * Ωhat = 1 := by
    rw [stageBlockDiag_mul]
    have heach : ∀ m : Fin s, (((ℓ * ε) / normLambda) • (Ω (uNext m))⁻¹) *
        ((normLambda / (ℓ * ε)) • Ω (uNext m)) = 1 := fun m ↦ by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hΩ m)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hcinv, inv_mul_cancel₀ hc,
        Matrix.nonsing_inv_mul _ hdet, one_smul]
    simp_rw [heach]; exact stageBlockDiag_one
  let Z := Ωhat *ᵥ (Mhat - FnextVec)
  have hZ1 : Ωhat_inv *ᵥ Z = Mhat - FnextVec := by
    rw [Matrix.mulVec_mulVec, hΩinv_mul, Matrix.one_mulVec]
  have hZ2 : Ahat *ᵥ Z = FnextVec - B := by
    calc Ahat *ᵥ Z = FnextVec - (FnextVec - Ahat *ᵥ Z) := by abel
      _ = FnextVec - B := by rw [hStep']
  have hRZ : R *ᵥ Z = Mhat - B := by rw [Matrix.add_mulVec, hZ1, hZ2]; abel
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hZsol : Z = R⁻¹ *ᵥ (Mhat - B) := by
    calc Z = (R⁻¹ * R) *ᵥ Z := by rw [Matrix.nonsing_inv_mul _ hRdet, Matrix.one_mulVec]
      _ = R⁻¹ *ᵥ (Mhat - B) := by rw [← Matrix.mulVec_mulVec, hRZ]
  have hFsol : FnextVec = Ωhat_inv *ᵥ (R⁻¹ *ᵥ B) + Ahat *ᵥ (R⁻¹ *ᵥ Mhat) := by
    have h1 : FnextVec = Mhat - Ωhat_inv *ᵥ Z := by rw [hZ1]; abel
    have hMhat_split : Mhat = Ωhat_inv *ᵥ (R⁻¹ *ᵥ Mhat) + Ahat *ᵥ (R⁻¹ *ᵥ Mhat) := by
      rw [← Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRdet,
        Matrix.one_mulVec]
    rw [h1, hZsol, Matrix.mulVec_sub, Matrix.mulVec_sub]; nth_rw 1 [hMhat_split]; abel
  exact Function.uncurry_injective (hFsol.trans (uncurry_decExplicitStep_eq T vel delta
    (fun u ↦ (Ω u)⁻¹) normLambda ℓ ε dt M (constStageField Fn) (FhatSeq q) x).symm)

/-- In the regularized case (`Ω_inv u = regCollisionInv hk Q (C_tilde_inv u)`), `decExplicitStep`
preserves : `ℙ F̂^{(p+1)}_m = decMacroUpdate ... m`. -/
theorem decExplicitStep_macro_eq_reg {h : ℕ} (hk : 1 + d + h = k)
    {H : Matrix (Fin h × Fin p) (Fin k × Fin p) ℝ}
    (hQ : IsInvertibleMomentsMatrix hk (momentsMatrix vel H))
    (C_tilde_inv : (Fin p → ℝ) → Matrix (Fin d × Fin p) (Fin d × Fin p) ℝ)
    (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (F0 Fp : X → Fin s → Fin k × Fin p → ℝ) (x : X)
    (hR : IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) •
        regCollisionInv hk (momentsMatrix vel H)
          (C_tilde_inv (decMacroUpdate T vel delta dt F0 Fp x m))) + decStageA T dt k p))
    (m : Fin s) :
    kineticProjector k p *ᵥ decExplicitStep T vel delta
        (fun u ↦ regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv u))
        normLambda ℓ ε dt M F0 Fp x m =
      decMacroUpdate T vel delta dt F0 Fp x m := by
  let uNext := decMacroUpdate T vel delta dt F0 Fp x
  let Ωhat_inv := stageBlockDiag (fun j ↦ ((ℓ * ε) / normLambda) •
    regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv (uNext j)))
  have hdiff := uncurry_decExplicitStep_sub_maxwellian (T := T) (vel := vel) (delta := delta)
    (Ω_inv := fun u ↦ regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv u))
    (normLambda := normLambda) (ℓ := ℓ) (ε := ε) (dt := dt) (M := M) (F0 := F0) (Fp := Fp) x hR
  dsimp only at hdiff
  have hP := congrArg (decBlockProj s k p *ᵥ ·) hdiff
  have hPΩ : decBlockProj s k p * Ωhat_inv = 0 := by
    rw [decBlockProj_def, one_kronecker_mul_stageBlockDiag]
    have heach : ∀ j : Fin s, kineticProjector k p * (((ℓ * ε) / normLambda) •
        regCollisionInv hk (momentsMatrix vel H) (C_tilde_inv (uNext j))) = 0 := fun j ↦ by
      rw [Matrix.mul_smul, kineticProjector_mul_regCollisionInv hk hQ, smul_zero]
    simp_rw [heach]; ext ⟨i, r⟩ ⟨j, c⟩; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPΩ, Matrix.zero_mulVec] at hP
  have hPMhat : decBlockProj s k p *ᵥ Function.uncurry (fun j ↦ M (uNext j)) =
      Function.uncurry uNext := by
    rw [decBlockProj_def, one_kronecker_mulVec_uncurry]; congr 1; funext j; exact hM (uNext j)
  rw [hPMhat, decBlockProj_def, one_kronecker_mulVec_uncurry] at hP
  ext r; exact congrFun (sub_eq_zero.mp hP) (m, r)

private lemma dec_macros_invertible_aux (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    {Ωs : Fin s → Matrix (Fin k × Fin p) (Fin k × Fin p) ℝ} (hΩ : ∀ m, IsUnit (Ωs m))
    {α : Fin s → ℝ} (hPΩ : ∀ m, kineticProjector k p * Ωs m = α m • kineticProjector k p)
    {scale : ℝ} {B Mhat Fvec : Fin s × (Fin k × Fin p) → ℝ}
    (hR : IsUnit (stageBlockDiag (fun m ↦ scale • (Ωs m)⁻¹) + decStageA T dt k p))
    (hBM : ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p) *ᵥ B =
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p) *ᵥ Mhat)
    (hF : Fvec - Mhat = stageBlockDiag (fun m ↦ scale • (Ωs m)⁻¹) *ᵥ
      ((stageBlockDiag (fun m ↦ scale • (Ωs m)⁻¹) + decStageA T dt k p)⁻¹ *ᵥ (B - Mhat))) :
    ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p) *ᵥ Fvec =
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p) *ᵥ Mhat := by
  by_cases hs : s = 0
  · subst hs; ext ⟨m, _⟩; exact m.elim0
  by_cases hp : p = 0
  · subst hp; ext ⟨_, r⟩; exact r.elim0
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hk_pos : 0 < k := by
    by_contra hk0; have hk : k = 0 := by omega
    subst hk; have h1 := congrFun (hM (fun _ ↦ 1)) ⟨0, hp_pos⟩; simp at h1
  have hP_ne := kineticProjector_ne_zero hk_pos hp_pos
  have hPΩinv : ∀ m, α m • (kineticProjector k p * (Ωs m)⁻¹) = kineticProjector k p := fun m ↦ by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hΩ m)
    rw [← Matrix.smul_mul, ← hPΩ m, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.mul_one]
  have hα : ∀ m, α m ≠ 0 := fun m h0 ↦ by
    have h := hPΩinv m; rw [h0, zero_smul] at h; exact hP_ne h.symm
  have hPΩinv' : ∀ m, kineticProjector k p * (Ωs m)⁻¹ = (α m)⁻¹ • kineticProjector k p := fun m ↦ by
    calc kineticProjector k p * (Ωs m)⁻¹ = (α m)⁻¹ • (α m • (kineticProjector k p * (Ωs m)⁻¹)) := by
            rw [smul_smul, inv_mul_cancel₀ (hα m), one_smul]
      _ = (α m)⁻¹ • kineticProjector k p := by rw [hPΩinv m]
  let Phat : Matrix (Fin s × Fin p) (Fin s × (Fin k × Fin p)) ℝ :=
    (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p
  let Ωhat_inv := stageBlockDiag (fun m ↦ scale • (Ωs m)⁻¹)
  let R := Ωhat_inv + decStageA T dt k p
  let Dinv : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal (fun m ↦ scale * (α m)⁻¹)
  let Smat : Matrix (Fin s) (Fin s) ℝ := Dinv + dt • T.matrix
  have hPΩ_mat : Phat * Ωhat_inv = (Dinv ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * Phat := by
    rw [one_kronecker_mul_stageBlockDiag]
    have heach : ∀ m, kineticProjector k p * (scale • (Ωs m)⁻¹) =
        (scale * (α m)⁻¹) • kineticProjector k p := fun m ↦ by
      rw [Matrix.mul_smul, hPΩinv' m, smul_smul]
    simp_rw [heach]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨i, r⟩ ⟨j, c⟩; by_cases hij : i = j <;> simp [Dinv, hij]
  have hPR : Phat * R = (Smat ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * Phat := by
    have hPA : Phat * decStageA T dt k p =
        ((dt • T.matrix) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * Phat :=
      decBlockProj_mul_decStageA T dt k p
    rw [Matrix.mul_add, hPΩ_mat, hPA, ← Matrix.add_mul, ← Matrix.add_kronecker]
  let E : Matrix (Fin k × Fin p) (Fin p) ℝ :=
    Matrix.of fun ⟨w, r⟩ c ↦ if w = ⟨0, hk_pos⟩ ∧ r = c then 1 else 0
  have hPE : kineticProjector k p * E = 1 := by
    ext r c; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kineticProjector_apply, Matrix.of_apply, E, Matrix.one_apply]
    rw [Finset.sum_eq_single (⟨0, hk_pos⟩ : Fin k)]
    · rw [Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'; simp [hc']
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · intro w _ hw; simp [hw]
    · intro h0; exact absurd (Finset.mem_univ (⟨0, hk_pos⟩ : Fin k)) h0
  let Ehat := (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ E
  have hPhatEhat : Phat * Ehat = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hPE, Matrix.one_kronecker_one]
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hSmat_unit : IsUnit Smat := by
    rw [← Matrix.vecMul_injective_iff_isUnit]; intro v w hvw; dsimp only at hvw; rw [← sub_eq_zero]
    let d := v - w; have hd0 : d ᵥ* Smat = 0 := by rw [Matrix.sub_vecMul, hvw, sub_self]
    let vd : Matrix (Fin 1) (Fin s) ℝ := Matrix.of fun _ m ↦ d m
    have hvd0 : vd * Smat = 0 := by
      ext _ j; simpa [vd, Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hd0 j
    have hkill : vd ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
      calc vd ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)
          = (vd ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * (Phat * Ehat) := by
              rw [hPhatEhat, Matrix.mul_one]
        _ = ((vd ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * (Phat * R)) * R⁻¹ * Ehat := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc R,
                Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mul, ← Matrix.mul_assoc]
        _ = (((vd * Smat) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) * Phat) * R⁻¹ * Ehat := by
              rw [hPR, ← Matrix.mul_assoc _ (Smat ⊗ₖ _), ← Matrix.mul_kronecker_mul,
                Matrix.one_mul]
        _ = 0 := by rw [hvd0, Matrix.zero_kronecker, Matrix.zero_mul, Matrix.zero_mul,
              Matrix.zero_mul]
    ext m; simpa [vd, d] using congrFun (congrFun hkill (0, ⟨0, hp_pos⟩)) (m, ⟨0, hp_pos⟩)
  let Z := R⁻¹ *ᵥ (B - Mhat)
  have hRZ : R *ᵥ Z = B - Mhat := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hRdet, Matrix.one_mulVec]
  have hSPZ : (Smat ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ (Phat *ᵥ Z) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hPR, ← Matrix.mulVec_mulVec, hRZ, Matrix.mulVec_sub, hBM, sub_self]
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_kronecker_one_of_isUnit (n := Fin p) hSmat_unit)
  have hPZ : Phat *ᵥ Z = 0 := by
    calc Phat *ᵥ Z = ((Smat ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ *
            (Smat ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))) *ᵥ (Phat *ᵥ Z) := by
              rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, hSPZ, Matrix.mulVec_zero]
  have hPF0 : Phat *ᵥ (Fvec - Mhat) = 0 := by
    rw [hF, Matrix.mulVec_mulVec, hPΩ_mat, ← Matrix.mulVec_mulVec, hPZ, Matrix.mulVec_zero]
  rw [Matrix.mulVec_sub] at hPF0; exact sub_eq_zero.mp hPF0

/-- Invertible-`Ω` DeC equivalence: if `FhatSeq` satisfies  at each step
with invertible `Ω` and invertible `R = Ω̂⁻¹ + Â`, then `DeferredCorrection.IsIteration` holds. -/
theorem isIteration_of_decExplicitStep (hM : ∀ u : Fin p → ℝ, kineticProjector k p *ᵥ M u = u)
    (hPΩ : ∀ u : Fin p → ℝ, ∃ α : ℝ, kineticProjector k p * Ω u = α • kineticProjector k p)
    (hnorm : normLambda ≠ 0) (hℓ : ℓ ≠ 0) (hε : ε ≠ 0)
    {Fn : X → Fin k × Fin p → ℝ} {FhatSeq : ℕ → X → Fin s → Fin k × Fin p → ℝ}
    (hΩ : ∀ q : ℕ, ∀ x : X, ∀ m : Fin s,
      IsUnit (Ω (decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x m)))
    (hR : ∀ q : ℕ, ∀ x : X, IsUnit (stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) •
        (Ω (decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x m))⁻¹) +
      decStageA T dt k p))
    (hStep : ∀ q : ℕ, FhatSeq (q + 1) = decExplicitStep T vel delta (fun u ↦ (Ω u)⁻¹)
      normLambda ℓ ε dt M (constStageField Fn) (FhatSeq q)) :
    DeferredCorrection.IsIteration
      (decLowOrderOp T vel delta Ω normLambda ℓ ε dt M Fn)
      (decHighOrderOp T vel delta Ω normLambda ℓ ε dt M Fn) FhatSeq := by
  rw [DeferredCorrection.isIteration_iff]; intro q; rw [isIteration_dec_step_iff]; intro x
  rw [hStep q]
  let uNext := decMacroUpdate T vel delta dt (constStageField Fn) (FhatSeq q) x
  let Ωm := fun m ↦ Ω (uNext m)
  let Ωhat := stageBlockDiag (fun m ↦ (normLambda / (ℓ * ε)) • Ωm m)
  let Ωhat_inv := stageBlockDiag (fun m ↦ ((ℓ * ε) / normLambda) • (Ωm m)⁻¹)
  let Ahat := decStageA T dt k p; let R := Ωhat_inv + Ahat
  let B := decStageRHS T vel delta dt (constStageField Fn) (FhatSeq q) x
  let Mhat := Function.uncurry (fun m ↦ M (uNext m))
  let FnextVec := Function.uncurry (decExplicitStep T vel delta (fun u ↦ (Ω u)⁻¹)
    normLambda ℓ ε dt M (constStageField Fn) (FhatSeq q) x)
  have hc : normLambda / (ℓ * ε) ≠ 0 := div_ne_zero hnorm (mul_ne_zero hℓ hε)
  have hcinv : (normLambda / (ℓ * ε))⁻¹ = (ℓ * ε) / normLambda := inv_div normLambda (ℓ * ε)
  have hBM : ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p) *ᵥ B =
      ((1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ kineticProjector k p) *ᵥ Mhat := by
    rw [← decBlockProj_def, ← uncurry_decMacroUpdate_eq, decBlockProj_def,
      one_kronecker_mulVec_uncurry]; congr 1; funext m; exact (hM (uNext m)).symm
  have hdiff := uncurry_decExplicitStep_sub_maxwellian (T := T) (vel := vel) (delta := delta)
    (Ω_inv := fun u ↦ (Ω u)⁻¹) (normLambda := normLambda) (ℓ := ℓ) (ε := ε) (dt := dt)
    (M := M) (F0 := constStageField Fn) (Fp := FhatSeq q) x (hR q x)
  dsimp only at hdiff; choose α hα using fun m ↦ hPΩ (uNext m)
  have hPF := dec_macros_invertible_aux hM (hΩ q x) hα (hR q x) hBM hdiff
  have hu_proj : ∀ m : Fin s, kineticProjector k p *ᵥ
      decExplicitStep T vel delta (fun u ↦ (Ω u)⁻¹) normLambda ℓ ε dt M
        (constStageField Fn) (FhatSeq q) x m = uNext m := fun m ↦ by
    rw [one_kronecker_mulVec_uncurry, one_kronecker_mulVec_uncurry] at hPF
    ext r; simpa [hM] using congrFun hPF (m, r)
  simp_rw [hu_proj]
  have hRdet := (Matrix.isUnit_iff_isUnit_det R).mp (hR q x)
  have hΩmul : Ωhat * Ωhat_inv = 1 := by
    rw [stageBlockDiag_mul]
    have heach : ∀ m : Fin s, ((normLambda / (ℓ * ε)) • Ωm m) *
        (((ℓ * ε) / normLambda) • (Ωm m)⁻¹) = 1 := fun m ↦ by
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hΩ q x m)
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← hcinv, mul_inv_cancel₀ hc,
        Matrix.mul_nonsing_inv _ hdet, one_smul]
    simp_rw [heach]; exact stageBlockDiag_one
  have hΩ_diff : Ωhat *ᵥ (Mhat - FnextVec) = R⁻¹ *ᵥ (Mhat - B) := by
    rw [← neg_sub FnextVec Mhat, hdiff, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hΩmul,
      Matrix.one_mulVec, ← Matrix.mulVec_neg, neg_sub]
  have hA_diff : Ahat *ᵥ (Ωhat *ᵥ (Mhat - FnextVec)) = FnextVec - B := by
    have hAR : Ahat * R⁻¹ = 1 - Ωhat_inv * R⁻¹ := by
      have h1 : (Ωhat_inv + Ahat) * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hRdet
      rw [Matrix.add_mul] at h1; exact eq_sub_of_add_eq' h1
    calc Ahat *ᵥ (Ωhat *ᵥ (Mhat - FnextVec)) = (Ahat * R⁻¹) *ᵥ (Mhat - B) := by
              rw [hΩ_diff, Matrix.mulVec_mulVec]
      _ = (Mhat - B) + Ωhat_inv *ᵥ (R⁻¹ *ᵥ (B - Mhat)) := by
              rw [hAR, Matrix.sub_mulVec, Matrix.one_mulVec, ← neg_sub B Mhat, Matrix.mulVec_neg,
                ← Matrix.mulVec_mulVec]; abel
      _ = FnextVec - B := by rw [← hdiff]; abel
  change FnextVec - Ahat *ᵥ (Ωhat *ᵥ _) = B; rw [uncurry_sub, hA_diff]; abel

end Thms4

end HighOrderDeC

end Papers.arxiv_2312_16323

