module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Pestana, David J. Silvester, "Fast
   solution of incompressible flow problems with two-level pressure approximation",
   arXiv:2303.10233, https://arxiv.org/abs/2303.10233, DOI:
   https://doi.org/10.1007/s00211-024-01420-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Field Pressure Preconditioning Strategies for Discrete Oseen Flow

This module formalizes the discrete Oseen preconditioning analysis from Pestana and Silvester,
*Fast solution of incompressible flow problems with two-level pressure approximation*
(`arXiv:2303.10233`), under standard Lean axioms:

1. **Discrete Oseen system, Euclidean residual, and block-triangular preconditioners**: defines the
   nonsymmetric saddle-point matrix `[[F, Bᵀ], [B, 0]]`, its block residual and squared Euclidean
   residual norm, the general block-triangular preconditioner `[[M, Bᵀ], [0, -M_S]]` (including the
   scaled-mass preconditioner `M₁`), its block inverse, and the nilpotency identity
   `((P_ideal)⁻¹ * A - 1) ^ 2 = 0` yielding exact GMRES convergence in at most two iterations.
2. **Two-field pressure convection-diffusion (PCD) Schur complement approximation**: formalizes the
   discrete convection-diffusion commutators, the exact error identity relating each commutator to
   the Schur complement block difference, exact recovery of the two-field Schur complement when both
   commutators vanish, and the exact nullspace equality `ker M_S = ker (B * F⁻¹ * Bᵀ) = ker Bᵀ` for
   positive-definite velocity mass scaling and coercive velocity operators.
3. **Two-stage refined PCD and intermediate residual bound**: formalizes the three-block augmented
   Oseen system, the reduced Taylor-Hood system, the intermediate residual decomposition for
   `[u₁*, q₁*, 0]`, the upper bound `‖z*‖² ≤ c² η² ‖f‖² + ‖B₀ u₁*‖²`, and the saturation lower
   bound `‖B₀ u₁*‖² ≤ ‖z*‖²`.
4. **Least-squares commutator (LSC) Schur complement approximation**: formalizes the diagonally
   scaled velocity mass matrix `H = D⁻¹/² M D⁻¹/²`, its positive definiteness, the algebraic LSC
   Schur complement `M_S = (B H⁻¹ Bᵀ) (B M⁻¹ F H⁻¹ Bᵀ)⁻¹ (B M⁻¹ Bᵀ)`, nullspace inclusion
   `ker Bᵀ ⊆ ker M_S`, exactness for scalar multiples `F = α • M`, and invertibility when `H = M`
   for full-row-rank `B` and coercive `F`.

## Main declarations

- `oseenMatrix`, `oseenResidual`, `norm_sq_oseenResidual`, `oseenBlockPrecond`, `oseenPrecondM1`
- `oseenBlockPrecond_inv`, `oseenBlockPrecond_ideal_inv_mul_sub_one_sq`,
  `oseenBlockPrecond_ideal_gmres_two_steps`
- `isUnit_of_coercive`, `coercive_of_posDef_add_skew`
- `pcdCommutator`, `pcdBlockError_identity`, `pcdBlock_exact_of_commutator_eq_zero`
- `twoFieldPcdSchur`, `oseenPrecondM2`, `twoFieldPcdSchur_exact_of_commutators_eq_zero`
- `ker_oseenSchur_eq_ker_transpose`, `ker_twoFieldPcdSchur_eq_ker_transpose`,
  `ker_twoFieldPcdSchur_le_ker_oseenSchur`, `ker_twoFieldPcdSchur_eq_ker_oseenSchur`
- `oseenFullMatrix`, `oseenReducedMatrix`, `oseenFullResidual`, `oseenReducedResidual`
- `oseenFullResidual_intermediate_eq`, `norm_sq_oseenFullResidual_intermediate`,
  `norm_sq_oseenFullResidual_intermediate_eq_reduced_add`, `norm_oseenReducedResidual_zero`,
  `norm_oseenFullResidual_zero`
- `twoStage_residual_bound`, `twoStage_residual_bound_of_norm_le`, `twoStage_residual_lower_bound`
- `invSqrtDiag`, `lscScaledMass`, `lscScaledMass_posDef`, `lscSchurApprox`, `oseenPrecondM3`
- `ker_transpose_le_ker_lscSchurApprox`, `lscSchurApprox_smul_eq`,
  `isUnit_lscMiddle_of_coercive`, `isUnit_lscSchurApprox_of_eq`, `isUnit_oseenPrecondM3_of_eq`

## Source correspondence

Corresponds to `two_level_pressure.tex` (`arXiv:2303.10233`):
- Section 3: `oseenMatrix`, `oseenResidual`, `norm_sq_oseenResidual`,
  `oseenBlockPrecond`, `oseenPrecondM1`, `oseenBlockPrecond_ideal_gmres_two_steps`.
- Section 3.1 (`\label{discrete-commutator1}`--`\label{twofield-pcd}`): `pcdCommutator`,
  `pcdBlockError_identity`,
  `twoFieldPcdSchur_exact_of_commutators_eq_zero`, `ker_twoFieldPcdSchur_eq_ker_oseenSchur`,
  `oseenFullMatrix`, `oseenReducedMatrix`.
- Proposition 4:
  `oseenFullResidual_intermediate_eq`, `twoStage_residual_bound`,
  `twoStage_residual_bound_of_norm_le`, `twoStage_residual_lower_bound`.
- Section 3.2:
  `invSqrtDiag`, `lscScaledMass`, `lscScaledMass_posDef`, `lscSchurApprox`, `oseenPrecondM3`,
  `ker_transpose_le_ker_lscSchurApprox`, `lscSchurApprox_smul_eq`,
  `isUnit_lscSchurApprox_of_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10233

open Matrix

/-! ### Private Linear-Algebra and Euclidean-Norm Helpers -/

section Helpers

private lemma isUnit_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

private lemma mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_smul_eq_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} (hα : α ≠ 0) {A : Matrix ι ι ℝ} (hA : IsUnit A) : (α • A)⁻¹ = α⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul,
    inv_mul_of_isUnit hA]

private lemma isUnit_mulVec_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (x : ι → ℝ) : A *ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    calc x = (1 : Matrix ι ι ℝ) *ᵥ x := (one_mulVec x).symm
      _ = (A⁻¹ * A) *ᵥ x := by rw [inv_mul_of_isUnit hA]
      _ = A⁻¹ *ᵥ (A *ᵥ x) := (mulVec_mulVec x A⁻¹ A).symm
      _ = A⁻¹ *ᵥ 0 := by rw [hx]
      _ = 0 := mulVec_zero _
  · rintro rfl
    exact mulVec_zero _

private lemma dotProduct_transpose_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₂ ι₁ ℝ) (v : ι₁ → ℝ) (q : ι₂ → ℝ) : v ⬝ᵥ (Bᵀ *ᵥ q) = (B *ᵥ v) ⬝ᵥ q := by
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

private lemma dotProduct_mulVec_eq_transpose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : Matrix ι₂ ι₁ ℝ) (q : ι₂ → ℝ) (v : ι₁ → ℝ) : q ⬝ᵥ (B *ᵥ v) = (Bᵀ *ᵥ q) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

private lemma isSymm_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x y : ι → ℝ) : x ⬝ᵥ (M *ᵥ y) = (M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq]

private lemma norm_sq_toLp_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (x : α → ℝ) (y : β → ℝ) :
    ‖WithLp.toLp 2 (Sum.elim x y)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa only [PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr] using
    (Fintype.sum_sum_type (fun k : α ⊕ β ↦ ‖Sum.elim x y k‖ ^ 2))

private lemma norm_sq_toLp_vec3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (x : α → ℝ) (y : β → ℝ) (z : γ → ℝ) :
    ‖WithLp.toLp 2 (Matrix.vec3 x y z)‖ ^ 2 =
      ‖WithLp.toLp 2 x‖ ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 + ‖WithLp.toLp 2 z‖ ^ 2 := by
  rw [Matrix.vec3_def, norm_sq_toLp_sumElim, norm_sq_toLp_sumElim]

private lemma norm_sq_toLp_neg {α : Type*} [Fintype α] (x : α → ℝ) :
    ‖WithLp.toLp 2 (-x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Pi.neg_apply, norm_neg]

end Helpers

/-! ### 1. Discrete Oseen System, Residual Norm, and Block-Triangular Preconditioners -/

section OseenSystem

/-- A strictly positive-real (coercive) real square matrix is invertible. -/
theorem isUnit_of_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Matrix ι ι ℝ} (hcoer : ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)) : IsUnit F := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hpos := hcoer (x - y) (sub_ne_zero.mpr hne)
  have hzero : F *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- A discrete convection-diffusion operator `ν • A + N` with `0 < ν`, symmetric positive definite
diffusion matrix `A`, and skew-symmetric convection matrix `N` is strictly positive-real. -/
theorem coercive_of_posDef_add_skew {ι : Type*} [Fintype ι]
    {ν : ℝ} {A N : Matrix ι ι ℝ} (hν : 0 < ν) (hA : A.PosDef) (hN : Nᵀ = -N) :
    ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((ν • A + N) *ᵥ v) := by
  intro v hv
  have hskew : v ⬝ᵥ (N *ᵥ v) = 0 := by
    have h1 : v ⬝ᵥ (N *ᵥ v) = -(v ⬝ᵥ (N *ᵥ v)) := by
      calc v ⬝ᵥ (N *ᵥ v) = (Nᵀ *ᵥ v) ⬝ᵥ v := dotProduct_mulVec_eq_transpose N v v
        _ = ((-N) *ᵥ v) ⬝ᵥ v := by rw [hN]
        _ = -(N *ᵥ v) ⬝ᵥ v := by rw [neg_mulVec]
        _ = -((N *ᵥ v) ⬝ᵥ v) := neg_dotProduct _ _
        _ = -(v ⬝ᵥ (N *ᵥ v)) := by rw [dotProduct_comm]
    linarith
  have hApos : 0 < v ⬝ᵥ (A *ᵥ v) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  have hdecomp : v ⬝ᵥ ((ν • A + N) *ᵥ v) = ν * (v ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (N *ᵥ v) := by
    rw [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hdecomp, hskew, add_zero]
  exact mul_pos hν hApos

section BlockDefs

variable {ι_u ι_p : Type*}

/-- Discrete Oseen saddle-point matrix `[[F, Bᵀ], [B, 0]]`. -/
def oseenMatrix (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  Matrix.fromBlocks F Bᵀ B 0

/-- Definitional unfolding of `oseenMatrix`. -/
theorem oseenMatrix_def (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    oseenMatrix F B = Matrix.fromBlocks F Bᵀ B 0 := by rfl

/-- Top-left block entry of `oseenMatrix`. -/
@[simp]
theorem oseenMatrix_apply_inl_inl (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (i j : ι_u) :
    oseenMatrix F B (Sum.inl i) (Sum.inl j) = F i j := by rfl

/-- Top-right block entry of `oseenMatrix`. -/
@[simp]
theorem oseenMatrix_apply_inl_inr (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i : ι_u) (j : ι_p) : oseenMatrix F B (Sum.inl i) (Sum.inr j) = B j i := by rfl

/-- Bottom-left block entry of `oseenMatrix`. -/
@[simp]
theorem oseenMatrix_apply_inr_inl (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i : ι_p) (j : ι_u) : oseenMatrix F B (Sum.inr i) (Sum.inl j) = B i j := by rfl

/-- Bottom-right block entry of `oseenMatrix`. -/
@[simp]
theorem oseenMatrix_apply_inr_inr (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (i j : ι_p) :
    oseenMatrix F B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Block upper-triangular Oseen preconditioner `[[M, Bᵀ], [0, -M_S]]`. -/
def oseenBlockPrecond (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  Matrix.fromBlocks M Bᵀ 0 (-M_S)

/-- Definitional unfolding of `oseenBlockPrecond`. -/
theorem oseenBlockPrecond_def (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_S : Matrix ι_p ι_p ℝ) :
    oseenBlockPrecond M B M_S = Matrix.fromBlocks M Bᵀ 0 (-M_S) := by rfl

/-- Top-left block entry of `oseenBlockPrecond`. -/
@[simp]
theorem oseenBlockPrecond_apply_inl_inl (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_S : Matrix ι_p ι_p ℝ) (i j : ι_u) :
    oseenBlockPrecond M B M_S (Sum.inl i) (Sum.inl j) = M i j := by rfl

/-- Top-right block entry of `oseenBlockPrecond`. -/
@[simp]
theorem oseenBlockPrecond_apply_inl_inr (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_S : Matrix ι_p ι_p ℝ) (i : ι_u) (j : ι_p) :
    oseenBlockPrecond M B M_S (Sum.inl i) (Sum.inr j) = B j i := by rfl

/-- Bottom-left block entry of `oseenBlockPrecond`. -/
@[simp]
theorem oseenBlockPrecond_apply_inr_inl (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_S : Matrix ι_p ι_p ℝ) (i : ι_p) (j : ι_u) :
    oseenBlockPrecond M B M_S (Sum.inr i) (Sum.inl j) = 0 := by rfl

/-- Bottom-right block entry of `oseenBlockPrecond`. -/
@[simp]
theorem oseenBlockPrecond_apply_inr_inr (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_S : Matrix ι_p ι_p ℝ) (i j : ι_p) :
    oseenBlockPrecond M B M_S (Sum.inr i) (Sum.inr j) = -M_S i j := by rfl

/-- Block-triangular Stokes-extension preconditioner `[[F, Bᵀ], [0, -(1 / ν) M_Q]]`. -/
noncomputable def oseenPrecondM1 (ν : ℝ) (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) : Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  oseenBlockPrecond F B ((1 / ν) • M_Q)

/-- Definitional unfolding of `oseenPrecondM1`. -/
theorem oseenPrecondM1_def (ν : ℝ) (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) :
    oseenPrecondM1 ν F B M_Q = oseenBlockPrecond F B ((1 / ν) • M_Q) := by rfl

/-- Top-left block entry of `oseenPrecondM1`. -/
@[simp]
theorem oseenPrecondM1_apply_inl_inl (ν : ℝ) (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) (i j : ι_u) :
    oseenPrecondM1 ν F B M_Q (Sum.inl i) (Sum.inl j) = F i j := by rfl

/-- Top-right block entry of `oseenPrecondM1`. -/
@[simp]
theorem oseenPrecondM1_apply_inl_inr (ν : ℝ) (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) (i : ι_u) (j : ι_p) :
    oseenPrecondM1 ν F B M_Q (Sum.inl i) (Sum.inr j) = B j i := by rfl

/-- Bottom-left block entry of `oseenPrecondM1`. -/
@[simp]
theorem oseenPrecondM1_apply_inr_inl (ν : ℝ) (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) (i : ι_p) (j : ι_u) :
    oseenPrecondM1 ν F B M_Q (Sum.inr i) (Sum.inl j) = 0 := by rfl

/-- Bottom-right block entry of `oseenPrecondM1`. -/
@[simp]
theorem oseenPrecondM1_apply_inr_inr (ν : ℝ) (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_Q : Matrix ι_p ι_p ℝ) (i j : ι_p) :
    oseenPrecondM1 ν F B M_Q (Sum.inr i) (Sum.inr j) = -(ν⁻¹ * M_Q i j) := by
  simp [oseenPrecondM1_def]

end BlockDefs

section Residual

variable {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p]

/-- Block matrix-vector action of `oseenMatrix` on `Sum.elim u p`. -/
@[simp]
theorem oseenMatrix_mulVec_sumElim (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (u : ι_u → ℝ) (p : ι_p → ℝ) :
    oseenMatrix F B *ᵥ Sum.elim u p = Sum.elim (F *ᵥ u + Bᵀ *ᵥ p) (B *ᵥ u) := by
  rw [oseenMatrix_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    add_zero]

/-- Action of `oseenBlockPrecond` on a block vector `Sum.elim u p`. -/
@[simp]
theorem oseenBlockPrecond_mulVec_sumElim (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_S : Matrix ι_p ι_p ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) :
    oseenBlockPrecond M B M_S *ᵥ Sum.elim u p = Sum.elim (M *ᵥ u + Bᵀ *ᵥ p) (-(M_S *ᵥ p)) := by
  rw [oseenBlockPrecond_def, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec,
    zero_add, neg_mulVec]

/-- Residual vector `[f; g] - [[F, Bᵀ], [B, 0]] [u; p]` of the discrete Oseen system. -/
def oseenResidual (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (f : ι_u → ℝ) (g : ι_p → ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) : ι_u ⊕ ι_p → ℝ :=
  Sum.elim f g - oseenMatrix F B *ᵥ Sum.elim u p

/-- Definitional unfolding of `oseenResidual`. -/
theorem oseenResidual_def (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (f : ι_u → ℝ) (g : ι_p → ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) :
    oseenResidual F B f g u p = Sum.elim f g - oseenMatrix F B *ᵥ Sum.elim u p := by rfl

/-- Componentwise block decomposition of the discrete Oseen residual. -/
theorem oseenResidual_eq_sumElim (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (f : ι_u → ℝ) (g : ι_p → ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) :
    oseenResidual F B f g u p = Sum.elim (f - F *ᵥ u - Bᵀ *ᵥ p) (g - B *ᵥ u) := by
  rw [oseenResidual_def, oseenMatrix_mulVec_sumElim]
  ext (i | j)
  · simp [sub_sub]
  · simp

/-- Velocity block entry of `oseenResidual`. -/
@[simp]
theorem oseenResidual_apply_inl (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (f : ι_u → ℝ) (g : ι_p → ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) (i : ι_u) :
    oseenResidual F B f g u p (Sum.inl i) = f i - (F *ᵥ u) i - (Bᵀ *ᵥ p) i := by
  rw [oseenResidual_eq_sumElim]; rfl

/-- Pressure block entry of `oseenResidual`. -/
@[simp]
theorem oseenResidual_apply_inr (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (f : ι_u → ℝ) (g : ι_p → ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) (j : ι_p) :
    oseenResidual F B f g u p (Sum.inr j) = g j - (B *ᵥ u) j := by
  rw [oseenResidual_eq_sumElim]; rfl

/-- Squared Euclidean residual norm splits into momentum and continuity block norms. -/
theorem norm_sq_oseenResidual (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (f : ι_u → ℝ) (g : ι_p → ℝ) (u : ι_u → ℝ) (p : ι_p → ℝ) :
    ‖WithLp.toLp 2 (oseenResidual F B f g u p)‖ ^ 2 =
      ‖WithLp.toLp 2 (f - F *ᵥ u - Bᵀ *ᵥ p)‖ ^ 2 + ‖WithLp.toLp 2 (g - B *ᵥ u)‖ ^ 2 := by
  rw [oseenResidual_eq_sumElim, norm_sq_toLp_sumElim]

end Residual

section IdealPrecond

variable {ι_u ι_p : Type*} [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_p] [DecidableEq ι_p]

/-- The block-triangular preconditioner `[[M, Bᵀ], [0, -M_S]]` is invertible if and only if both
diagonal blocks `M` and `M_S` are invertible. -/
theorem isUnit_oseenBlockPrecond_iff (M : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (M_S : Matrix ι_p ι_p ℝ) : IsUnit (oseenBlockPrecond M B M_S) ↔ IsUnit M ∧ IsUnit M_S := by
  rw [oseenBlockPrecond_def, Matrix.isUnit_fromBlocks_zero₂₁]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ neg_neg M_S ▸ h.neg, IsUnit.neg⟩

/-- Explicit block inverse of `[[M, Bᵀ], [0, -M_S]]` when `M` and `M_S` are invertible. -/
theorem oseenBlockPrecond_inv {M : Matrix ι_u ι_u ℝ} (B : Matrix ι_p ι_u ℝ)
    {M_S : Matrix ι_p ι_p ℝ} (hM : IsUnit M) (hS : IsUnit M_S) :
    (oseenBlockPrecond M B M_S)⁻¹ = Matrix.fromBlocks M⁻¹ (M⁻¹ * Bᵀ * M_S⁻¹) 0 (-M_S⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [oseenBlockPrecond_def, Matrix.fromBlocks_multiply]
  have h11 : M⁻¹ * M + M⁻¹ * Bᵀ * M_S⁻¹ * (0 : Matrix ι_p ι_u ℝ) = 1 := by
    rw [Matrix.mul_zero, add_zero, inv_mul_of_isUnit hM]
  have h12 : M⁻¹ * Bᵀ + M⁻¹ * Bᵀ * M_S⁻¹ * (-M_S) = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_assoc (M⁻¹ * Bᵀ) M_S⁻¹ M_S, inv_mul_of_isUnit hS,
      Matrix.mul_one, add_neg_cancel]
  have h21 : (0 : Matrix ι_p ι_u ℝ) * M + (-M_S⁻¹) * (0 : Matrix ι_p ι_u ℝ) = 0 := by
    rw [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have h22 : (0 : Matrix ι_p ι_u ℝ) * Bᵀ + (-M_S⁻¹) * (-M_S) = 1 := by
    rw [Matrix.zero_mul, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, inv_mul_of_isUnit hS]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- For the ideal block-triangular preconditioner `[[F, Bᵀ], [0, -S]]` with exact Schur complement
`S = B * F⁻¹ * Bᵀ`, the shifted preconditioned operator satisfies `(P⁻¹ * A - 1) ^ 2 = 0`. -/
theorem oseenBlockPrecond_ideal_inv_mul_sub_one_sq {F : Matrix ι_u ι_u ℝ} (B : Matrix ι_p ι_u ℝ)
    (hF : IsUnit F) (hS : IsUnit (B * F⁻¹ * Bᵀ)) :
    ((oseenBlockPrecond F B (B * F⁻¹ * Bᵀ))⁻¹ * oseenMatrix F B - 1) ^ 2 = 0 := by
  set S : Matrix ι_p ι_p ℝ := B * F⁻¹ * Bᵀ
  have hSS : S⁻¹ * S = 1 := inv_mul_of_isUnit hS
  have hE : (oseenBlockPrecond F B S)⁻¹ * oseenMatrix F B - 1 =
      Matrix.fromBlocks (F⁻¹ * Bᵀ * S⁻¹ * B) (F⁻¹ * Bᵀ) (-S⁻¹ * B) (-1) := by
    rw [oseenBlockPrecond_inv B hF hS, oseenMatrix_def, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp only [← sub_eq_add_neg]
    have h11 : F⁻¹ * F + F⁻¹ * Bᵀ * S⁻¹ * B - 1 = F⁻¹ * Bᵀ * S⁻¹ * B := by
      rw [inv_mul_of_isUnit hF, add_sub_cancel_left]
    have h12 : F⁻¹ * Bᵀ + F⁻¹ * Bᵀ * S⁻¹ * (0 : Matrix ι_p ι_p ℝ) - 0 = F⁻¹ * Bᵀ := by
      rw [Matrix.mul_zero, add_zero, sub_zero]
    have h21 : (0 : Matrix ι_p ι_u ℝ) * F + (-S⁻¹) * B - 0 = -S⁻¹ * B := by
      rw [Matrix.zero_mul, zero_add, sub_zero]
    have h22 : (0 : Matrix ι_p ι_u ℝ) * Bᵀ + (-S⁻¹) * (0 : Matrix ι_p ι_p ℝ) - 1 = -1 := by
      rw [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_sub]
    rw [h11, h12, h21, h22]
  rw [hE, sq, Matrix.fromBlocks_multiply]
  have h11 : F⁻¹ * Bᵀ * S⁻¹ * B * (F⁻¹ * Bᵀ * S⁻¹ * B) + F⁻¹ * Bᵀ * (-S⁻¹ * B) = 0 := by
    have hmul : F⁻¹ * Bᵀ * S⁻¹ * B * (F⁻¹ * Bᵀ * S⁻¹ * B) = F⁻¹ * Bᵀ * S⁻¹ * B := by
      calc F⁻¹ * Bᵀ * S⁻¹ * B * (F⁻¹ * Bᵀ * S⁻¹ * B)
          = F⁻¹ * Bᵀ * (S⁻¹ * (B * F⁻¹ * Bᵀ)) * S⁻¹ * B := by simp only [Matrix.mul_assoc]
        _ = F⁻¹ * Bᵀ * (1 : Matrix ι_p ι_p ℝ) * S⁻¹ * B := by rw [hSS]
        _ = F⁻¹ * Bᵀ * S⁻¹ * B := by rw [Matrix.mul_one]
    rw [hmul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc, add_neg_cancel]
  have h12 : F⁻¹ * Bᵀ * S⁻¹ * B * (F⁻¹ * Bᵀ) + F⁻¹ * Bᵀ * (-1 : Matrix ι_p ι_p ℝ) = 0 := by
    have hmul : F⁻¹ * Bᵀ * S⁻¹ * B * (F⁻¹ * Bᵀ) = F⁻¹ * Bᵀ := by
      calc F⁻¹ * Bᵀ * S⁻¹ * B * (F⁻¹ * Bᵀ)
          = F⁻¹ * Bᵀ * (S⁻¹ * (B * F⁻¹ * Bᵀ)) := by simp only [Matrix.mul_assoc]
        _ = F⁻¹ * Bᵀ * (1 : Matrix ι_p ι_p ℝ) := by rw [hSS]
        _ = F⁻¹ * Bᵀ := Matrix.mul_one _
    rw [hmul, Matrix.mul_neg, Matrix.mul_one, add_neg_cancel]
  have h21 : -S⁻¹ * B * (F⁻¹ * Bᵀ * S⁻¹ * B) + (-1 : Matrix ι_p ι_p ℝ) * (-S⁻¹ * B) = 0 := by
    have hmul : -S⁻¹ * B * (F⁻¹ * Bᵀ * S⁻¹ * B) = -(S⁻¹ * B) := by
      calc -S⁻¹ * B * (F⁻¹ * Bᵀ * S⁻¹ * B)
          = -(S⁻¹ * (B * F⁻¹ * Bᵀ) * S⁻¹ * B) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((1 : Matrix ι_p ι_p ℝ) * S⁻¹ * B) := by rw [hSS]
        _ = -(S⁻¹ * B) := by rw [Matrix.one_mul]
    rw [hmul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul,
      neg_add_cancel]
  have h22 : -S⁻¹ * B * (F⁻¹ * Bᵀ) + (-1 : Matrix ι_p ι_p ℝ) * (-1 : Matrix ι_p ι_p ℝ) = 0 := by
    have hmul : -S⁻¹ * B * (F⁻¹ * Bᵀ) = -1 := by
      calc -S⁻¹ * B * (F⁻¹ * Bᵀ)
          = -(S⁻¹ * (B * F⁻¹ * Bᵀ)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -1 := by rw [hSS]
    rw [hmul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, neg_add_cancel]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_zero]

/-- The ideal left-preconditioned Oseen operator `P_ideal⁻¹ * A` is invertible whenever `F` and
`B * F⁻¹ * Bᵀ` are invertible. -/
theorem isUnit_oseenBlockPrecond_ideal_inv_mul {F : Matrix ι_u ι_u ℝ} (B : Matrix ι_p ι_u ℝ)
    (hF : IsUnit F) (hS : IsUnit (B * F⁻¹ * Bᵀ)) :
    IsUnit ((oseenBlockPrecond F B (B * F⁻¹ * Bᵀ))⁻¹ * oseenMatrix F B) := by
  set T := (oseenBlockPrecond F B (B * F⁻¹ * Bᵀ))⁻¹ * oseenMatrix F B
  have hsq : (T - 1) ^ 2 = 0 := oseenBlockPrecond_ideal_inv_mul_sub_one_sq B hF hS
  have h2 : T * T - T - T + 1 = 0 := by
    have h1 : (T - 1) * (T - 1) = 0 := by rwa [← sq]
    calc T * T - T - T + 1 = (T - 1) * (T - 1) := by
          rw [sub_mul, mul_sub, mul_one, one_mul, sub_sub_eq_add_sub, add_sub_assoc]
          abel
      _ = 0 := h1
  have hleft : (2 - T) * T = 1 := by
    calc (2 - T) * T = (1 + 1 - T) * T := by rw [one_add_one_eq_two]
      _ = T + T - T * T := by rw [sub_mul, add_mul, one_mul]
      _ = 1 - (T * T - T - T + 1) := by abel
      _ = 1 := by rw [h2, sub_zero]
  have hright : T * (2 - T) = 1 := by
    calc T * (2 - T) = T * (1 + 1 - T) := by rw [one_add_one_eq_two]
      _ = T + T - T * T := by rw [mul_sub, mul_add, mul_one]
      _ = 1 - (T * T - T - T + 1) := by abel
      _ = 1 := by rw [h2, sub_zero]
  exact ⟨⟨T, 2 - T, hright, hleft⟩, rfl⟩

/-- GMRES applied to the ideal block-triangular preconditioned Oseen operator converges to the exact
solution in at most two iterations. -/
theorem oseenBlockPrecond_ideal_gmres_two_steps {F : Matrix ι_u ι_u ℝ} (B : Matrix ι_p ι_u ℝ)
    (hF : IsUnit F) (hS : IsUnit (B * F⁻¹ * Bᵀ)) (b x₀ : EuclideanSpace ℝ (ι_u ⊕ ι_p)) :
    let T := (oseenBlockPrecond F B (B * F⁻¹ * Bᵀ))⁻¹ * oseenMatrix F B
    b - T.toEuclideanLin (T.gmresIterate b x₀ 2) = 0 ∧
      T.gmresIterate b x₀ 2 = T⁻¹.toEuclideanLin b :=
  Matrix.gmresIterate_two_eq_inv_of_sub_one_sq_eq_zero
    (isUnit_oseenBlockPrecond_ideal_inv_mul B hF hS)
    (oseenBlockPrecond_ideal_inv_mul_sub_one_sq B hF hS) b x₀

end IdealPrecond

end OseenSystem

/-! ### 2. Two-Field PCD Schur Complement Approximation and Nullspace Equality -/

section TwoFieldPCD

section Commutator

variable {ι_q ι_u ι_p : Type*} [Fintype ι_q] [DecidableEq ι_q] [Fintype ι_u] [DecidableEq ι_u]

/-- Discrete pressure convection-diffusion commutator
`(Q⁻¹ * B_q) * (M⁻¹ * F) - (Q⁻¹ * F_p) * (Q⁻¹ * B_q)`. -/
noncomputable def pcdCommutator (Q F_p : Matrix ι_q ι_q ℝ) (B_q : Matrix ι_q ι_u ℝ)
    (M F : Matrix ι_u ι_u ℝ) : Matrix ι_q ι_u ℝ :=
  (Q⁻¹ * B_q) * (M⁻¹ * F) - (Q⁻¹ * F_p) * (Q⁻¹ * B_q)

/-- Definitional unfolding of `pcdCommutator`. -/
theorem pcdCommutator_def (Q F_p : Matrix ι_q ι_q ℝ) (B_q : Matrix ι_q ι_u ℝ)
    (M F : Matrix ι_u ι_u ℝ) :
    pcdCommutator Q F_p B_q M F = (Q⁻¹ * B_q) * (M⁻¹ * F) - (Q⁻¹ * F_p) * (Q⁻¹ * B_q) := by rfl

/-- Exact algebraic identity relating the discrete PCD commutator to the difference between the
PCD Schur complement block approximation `Q * F_p⁻¹ * (B_q * M⁻¹ * Bᵀ)` and the true Schur
complement block `B_q * F⁻¹ * Bᵀ`. -/
theorem pcdBlockError_identity {Q F_p : Matrix ι_q ι_q ℝ} (B_q : Matrix ι_q ι_u ℝ)
    (M : Matrix ι_u ι_u ℝ) {F : Matrix ι_u ι_u ℝ} (B : Matrix ι_p ι_u ℝ)
    (hQ : IsUnit Q) (hFp : IsUnit F_p) (hF : IsUnit F) :
    Q * F_p⁻¹ * Q * pcdCommutator Q F_p B_q M F * F⁻¹ * Bᵀ =
      Q * F_p⁻¹ * (B_q * M⁻¹ * Bᵀ) - B_q * F⁻¹ * Bᵀ := by
  have hQQ : Q * Q⁻¹ = 1 := mul_inv_of_isUnit hQ
  have hFF : F * F⁻¹ = 1 := mul_inv_of_isUnit hF
  have hFpFp : F_p⁻¹ * F_p = 1 := inv_mul_of_isUnit hFp
  rw [pcdCommutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
  have hterm1 :
      Q * F_p⁻¹ * Q * ((Q⁻¹ * B_q) * (M⁻¹ * F)) * F⁻¹ * Bᵀ = Q * F_p⁻¹ * (B_q * M⁻¹ * Bᵀ) := by
    calc Q * F_p⁻¹ * Q * ((Q⁻¹ * B_q) * (M⁻¹ * F)) * F⁻¹ * Bᵀ
        = Q * F_p⁻¹ * (Q * Q⁻¹) * B_q * M⁻¹ * (F * F⁻¹) * Bᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * F_p⁻¹ * (1 : Matrix ι_q ι_q ℝ) * B_q * M⁻¹ * (1 : Matrix ι_u ι_u ℝ) * Bᵀ := by
            rw [hQQ, hFF]
      _ = Q * F_p⁻¹ * (B_q * M⁻¹ * Bᵀ) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hterm2 :
      Q * F_p⁻¹ * Q * ((Q⁻¹ * F_p) * (Q⁻¹ * B_q)) * F⁻¹ * Bᵀ = B_q * F⁻¹ * Bᵀ := by
    calc Q * F_p⁻¹ * Q * ((Q⁻¹ * F_p) * (Q⁻¹ * B_q)) * F⁻¹ * Bᵀ
        = Q * (F_p⁻¹ * ((Q * Q⁻¹) * F_p)) * Q⁻¹ * B_q * F⁻¹ * Bᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (F_p⁻¹ * ((1 : Matrix ι_q ι_q ℝ) * F_p)) * Q⁻¹ * B_q * F⁻¹ * Bᵀ := by rw [hQQ]
      _ = Q * (1 : Matrix ι_q ι_q ℝ) * Q⁻¹ * B_q * F⁻¹ * Bᵀ := by rw [Matrix.one_mul, hFpFp]
      _ = (Q * Q⁻¹) * B_q * F⁻¹ * Bᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = B_q * F⁻¹ * Bᵀ := by rw [hQQ, Matrix.one_mul]
  rw [hterm1, hterm2]

/-- If the discrete PCD commutator vanishes, the PCD Schur complement block approximation is
exact: `B_q * F⁻¹ * Bᵀ = Q * F_p⁻¹ * (B_q * M⁻¹ * Bᵀ)`. -/
theorem pcdBlock_exact_of_commutator_eq_zero {Q F_p : Matrix ι_q ι_q ℝ} {B_q : Matrix ι_q ι_u ℝ}
    {M F : Matrix ι_u ι_u ℝ} (B : Matrix ι_p ι_u ℝ)
    (hQ : IsUnit Q) (hFp : IsUnit F_p) (hF : IsUnit F)
    (hcomm : pcdCommutator Q F_p B_q M F = 0) :
    B_q * F⁻¹ * Bᵀ = Q * F_p⁻¹ * (B_q * M⁻¹ * Bᵀ) := by
  have hid := pcdBlockError_identity B_q M B hQ hFp hF
  rw [hcomm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at hid
  exact (sub_eq_zero.mp hid.symm).symm

end Commutator

section OseenSchurKer

variable {ι_u ι_p : Type*} [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_p]

/-- The nullspace of `Bᵀ` is always contained in the nullspace of the Oseen Schur complement
`B * F⁻¹ * Bᵀ`. -/
theorem ker_transpose_le_ker_oseenSchur (F : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    LinearMap.ker Bᵀ.mulVecLin ≤ LinearMap.ker (B * F⁻¹ * Bᵀ).mulVecLin := by
  intro q hq
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hq ⊢
  rw [← mulVec_mulVec, hq, mulVec_zero]

/-- For a strictly positive-real (coercive) velocity operator `F`, the Oseen Schur complement
`B * F⁻¹ * Bᵀ` has the same nullspace as `Bᵀ`. -/
theorem ker_oseenSchur_eq_ker_transpose {F : Matrix ι_u ι_u ℝ} (B : Matrix ι_p ι_u ℝ)
    (hcoer : ∀ v : ι_u → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)) :
    LinearMap.ker (B * F⁻¹ * Bᵀ).mulVecLin = LinearMap.ker Bᵀ.mulVecLin := by
  have hF : IsUnit F := isUnit_of_coercive hcoer
  apply le_antisymm _ (ker_transpose_le_ker_oseenSchur F B)
  intro q hq
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hq ⊢
  set v : ι_u → ℝ := F⁻¹ *ᵥ (Bᵀ *ᵥ q)
  have hFv : F *ᵥ v = Bᵀ *ᵥ q := by rw [mulVec_mulVec, mul_inv_of_isUnit hF, one_mulVec]
  have hquad : v ⬝ᵥ (F *ᵥ v) = 0 := by
    calc v ⬝ᵥ (F *ᵥ v) = v ⬝ᵥ (Bᵀ *ᵥ q) := by rw [hFv]
      _ = (B *ᵥ v) ⬝ᵥ q := dotProduct_transpose_mulVec B v q
      _ = ((B * F⁻¹ * Bᵀ) *ᵥ q) ⬝ᵥ q := by rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 ⬝ᵥ q := by rw [hq]
      _ = 0 := zero_dotProduct q
  have hv0 : v = 0 := by
    by_contra hne
    exact lt_irrefl 0 (hquad ▸ hcoer v hne)
  rw [← hFv, hv0, mulVec_zero]

end OseenSchurKer

section TwoField

variable {ι_k ι₀ ι_u : Type*} [Fintype ι_k] [DecidableEq ι_k] [Fintype ι₀] [DecidableEq ι₀]
  [Fintype ι_u] [DecidableEq ι_u]

/-- Two-field PCD Schur complement approximation
`diag(Q₁, Q₀) * diag(F₁⁻¹, F₀⁻¹) * (B * M⁻¹ * Bᵀ)` for `B = fromRows B₁ B₀`. -/
noncomputable def twoFieldPcdSchur (Q₁ F₁ : Matrix ι_k ι_k ℝ) (Q₀ F₀ : Matrix ι₀ ι₀ ℝ)
    (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) (M : Matrix ι_u ι_u ℝ) :
    Matrix (ι_k ⊕ ι₀) (ι_k ⊕ ι₀) ℝ :=
  Matrix.fromBlocks Q₁ 0 0 Q₀ * Matrix.fromBlocks F₁⁻¹ 0 0 F₀⁻¹ *
    (Matrix.fromRows B₁ B₀ * M⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ)

/-- Definitional unfolding of `twoFieldPcdSchur`. -/
theorem twoFieldPcdSchur_def (Q₁ F₁ : Matrix ι_k ι_k ℝ) (Q₀ F₀ : Matrix ι₀ ι₀ ℝ)
    (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) (M : Matrix ι_u ι_u ℝ) :
    twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M =
      Matrix.fromBlocks Q₁ 0 0 Q₀ * Matrix.fromBlocks F₁⁻¹ 0 0 F₀⁻¹ *
        (Matrix.fromRows B₁ B₀ * M⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ) := by rfl

/-- Row-block form of the two-field PCD Schur complement approximation. -/
theorem twoFieldPcdSchur_eq_fromRows (Q₁ F₁ : Matrix ι_k ι_k ℝ) (Q₀ F₀ : Matrix ι₀ ι₀ ℝ)
    (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) (M : Matrix ι_u ι_u ℝ) :
    twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M =
      Matrix.fromRows
        (Q₁ * F₁⁻¹ * (B₁ * M⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ))
        (Q₀ * F₀⁻¹ * (B₀ * M⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ)) := by
  rw [twoFieldPcdSchur_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [Matrix.fromRows_mul, Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul, add_zero, zero_add]

/-- Two-field PCD block-triangular preconditioner `[[F, Bᵀ], [0, -M_S]]` with `M_S` given by
`twoFieldPcdSchur`. -/
noncomputable def oseenPrecondM2 (F : Matrix ι_u ι_u ℝ) (Q₁ F₁ : Matrix ι_k ι_k ℝ)
    (Q₀ F₀ : Matrix ι₀ ι₀ ℝ) (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ)
    (M : Matrix ι_u ι_u ℝ) : Matrix (ι_u ⊕ (ι_k ⊕ ι₀)) (ι_u ⊕ (ι_k ⊕ ι₀)) ℝ :=
  oseenBlockPrecond F (Matrix.fromRows B₁ B₀) (twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M)

/-- Definitional unfolding of `oseenPrecondM2`. -/
theorem oseenPrecondM2_def (F : Matrix ι_u ι_u ℝ) (Q₁ F₁ : Matrix ι_k ι_k ℝ)
    (Q₀ F₀ : Matrix ι₀ ι₀ ℝ) (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ)
    (M : Matrix ι_u ι_u ℝ) :
    oseenPrecondM2 F Q₁ F₁ Q₀ F₀ B₁ B₀ M =
      oseenBlockPrecond F (Matrix.fromRows B₁ B₀) (twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M) := by rfl

/-- If both discrete PCD commutators vanish, the two-field PCD Schur complement approximation
equals the exact Oseen Schur complement `B * F⁻¹ * Bᵀ`. -/
theorem twoFieldPcdSchur_exact_of_commutators_eq_zero
    {Q₁ F₁ : Matrix ι_k ι_k ℝ} {Q₀ F₀ : Matrix ι₀ ι₀ ℝ}
    {B₁ : Matrix ι_k ι_u ℝ} {B₀ : Matrix ι₀ ι_u ℝ} {M F : Matrix ι_u ι_u ℝ}
    (hQ₁ : IsUnit Q₁) (hF₁ : IsUnit F₁) (hQ₀ : IsUnit Q₀) (hF₀ : IsUnit F₀) (hF : IsUnit F)
    (hcomm₁ : pcdCommutator Q₁ F₁ B₁ M F = 0)
    (hcomm₀ : pcdCommutator Q₀ F₀ B₀ M F = 0) :
    Matrix.fromRows B₁ B₀ * F⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ =
      twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M := by
  rw [twoFieldPcdSchur_eq_fromRows, Matrix.fromRows_mul, Matrix.fromRows_mul]
  congr 1
  · exact pcdBlock_exact_of_commutator_eq_zero (Matrix.fromRows B₁ B₀) hQ₁ hF₁ hF hcomm₁
  · exact pcdBlock_exact_of_commutator_eq_zero (Matrix.fromRows B₁ B₀) hQ₀ hF₀ hF hcomm₀

/-- When `Q₁, F₁, Q₀, F₀` are invertible and `M` is positive definite, the two-field PCD Schur
complement approximation `M_S` has the same nullspace as `Bᵀ`. -/
theorem ker_twoFieldPcdSchur_eq_ker_transpose
    {Q₁ F₁ : Matrix ι_k ι_k ℝ} {Q₀ F₀ : Matrix ι₀ ι₀ ℝ}
    (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) {M : Matrix ι_u ι_u ℝ}
    (hQ₁ : IsUnit Q₁) (hF₁ : IsUnit F₁) (hQ₀ : IsUnit Q₀) (hF₀ : IsUnit F₀) (hM : M.PosDef) :
    LinearMap.ker (twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M).mulVecLin =
      LinearMap.ker (Matrix.fromRows B₁ B₀)ᵀ.mulVecLin := by
  set P := Matrix.fromBlocks Q₁ 0 0 Q₀ * Matrix.fromBlocks F₁⁻¹ 0 0 F₀⁻¹
  set B := Matrix.fromRows B₁ B₀
  have hP : IsUnit P := (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hQ₁, hQ₀⟩).mul
    (Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_inv_of_isUnit hF₁, isUnit_inv_of_isUnit hF₀⟩)
  have hMcoer : ∀ v : ι_u → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := fun v hv ↦ by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv
  rw [← ker_oseenSchur_eq_ker_transpose B hMcoer]
  ext q
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  rw [twoFieldPcdSchur_def, ← mulVec_mulVec]
  exact isUnit_mulVec_eq_zero_iff hP ((B * M⁻¹ * Bᵀ) *ᵥ q)

/-- Without coercivity on `F`, the nullspace of the two-field PCD Schur complement approximation is
contained in the nullspace of `B * F⁻¹ * Bᵀ`. -/
theorem ker_twoFieldPcdSchur_le_ker_oseenSchur
    {Q₁ F₁ : Matrix ι_k ι_k ℝ} {Q₀ F₀ : Matrix ι₀ ι₀ ℝ}
    (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) {M : Matrix ι_u ι_u ℝ} (F : Matrix ι_u ι_u ℝ)
    (hQ₁ : IsUnit Q₁) (hF₁ : IsUnit F₁) (hQ₀ : IsUnit Q₀) (hF₀ : IsUnit F₀) (hM : M.PosDef) :
    LinearMap.ker (twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M).mulVecLin ≤
      LinearMap.ker (Matrix.fromRows B₁ B₀ * F⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ).mulVecLin := by
  rw [ker_twoFieldPcdSchur_eq_ker_transpose B₁ B₀ hQ₁ hF₁ hQ₀ hF₀ hM]
  exact ker_transpose_le_ker_oseenSchur F (Matrix.fromRows B₁ B₀)

/-- Nullspace equality between the two-field PCD approximation `M_S` and the exact Oseen Schur
complement `B * F⁻¹ * Bᵀ` for any positive-definite `M` and strictly positive-real `F`. -/
theorem ker_twoFieldPcdSchur_eq_ker_oseenSchur
    {Q₁ F₁ : Matrix ι_k ι_k ℝ} {Q₀ F₀ : Matrix ι₀ ι₀ ℝ}
    (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) {M F : Matrix ι_u ι_u ℝ}
    (hQ₁ : IsUnit Q₁) (hF₁ : IsUnit F₁) (hQ₀ : IsUnit Q₀) (hF₀ : IsUnit F₀)
    (hM : M.PosDef) (hcoer : ∀ v : ι_u → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)) :
    LinearMap.ker (twoFieldPcdSchur Q₁ F₁ Q₀ F₀ B₁ B₀ M).mulVecLin =
      LinearMap.ker (Matrix.fromRows B₁ B₀ * F⁻¹ * (Matrix.fromRows B₁ B₀)ᵀ).mulVecLin := by
  rw [ker_twoFieldPcdSchur_eq_ker_transpose B₁ B₀ hQ₁ hF₁ hQ₀ hF₀ hM,
    ker_oseenSchur_eq_ker_transpose (Matrix.fromRows B₁ B₀) hcoer]

end TwoField

end TwoFieldPCD

/-! ### 3. Two-Stage Refined PCD and Intermediate Residual Bound -/

section TwoStagePCD

section StageMatrices

variable {ι_u ι_k ι₀ : Type*}

/-- Three-block augmented Oseen matrix `[[F, B₁ᵀ, B₀ᵀ], [B₁, 0, 0], [B₀, 0, 0]]`. -/
def oseenFullMatrix (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) :
    Matrix ((ι_u ⊕ ι_k) ⊕ ι₀) ((ι_u ⊕ ι_k) ⊕ ι₀) ℝ :=
  Matrix.fromBlocks3 F B₁ᵀ B₀ᵀ B₁ 0 0 B₀ 0 0

/-- Definitional unfolding of `oseenFullMatrix`. -/
theorem oseenFullMatrix_def (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) :
    oseenFullMatrix F B₁ B₀ = Matrix.fromBlocks3 F B₁ᵀ B₀ᵀ B₁ 0 0 B₀ 0 0 := by rfl

/-- Reduced unaugmented Taylor-Hood Oseen matrix `[[F, B₁ᵀ], [B₁, 0]]`. -/
def oseenReducedMatrix (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ) :
    Matrix (ι_u ⊕ ι_k) (ι_u ⊕ ι_k) ℝ :=
  oseenMatrix F B₁

/-- Definitional unfolding of `oseenReducedMatrix`. -/
theorem oseenReducedMatrix_def (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ) :
    oseenReducedMatrix F B₁ = oseenMatrix F B₁ := by rfl

/-- Top-left block entry of `oseenReducedMatrix`. -/
@[simp]
theorem oseenReducedMatrix_apply_inl_inl (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (i j : ι_u) : oseenReducedMatrix F B₁ (Sum.inl i) (Sum.inl j) = F i j := by rfl

/-- Top-right block entry of `oseenReducedMatrix`. -/
@[simp]
theorem oseenReducedMatrix_apply_inl_inr (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (i : ι_u) (j : ι_k) : oseenReducedMatrix F B₁ (Sum.inl i) (Sum.inr j) = B₁ j i := by rfl

/-- Bottom-left block entry of `oseenReducedMatrix`. -/
@[simp]
theorem oseenReducedMatrix_apply_inr_inl (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (i : ι_k) (j : ι_u) : oseenReducedMatrix F B₁ (Sum.inr i) (Sum.inl j) = B₁ i j := by rfl

/-- Bottom-right block entry of `oseenReducedMatrix`. -/
@[simp]
theorem oseenReducedMatrix_apply_inr_inr (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (i j : ι_k) : oseenReducedMatrix F B₁ (Sum.inr i) (Sum.inr j) = 0 := by rfl

end StageMatrices

section ReducedStage

variable {ι_u ι_k : Type*} [Fintype ι_u] [Fintype ι_k]

/-- Block matrix-vector action of `oseenReducedMatrix`. -/
@[simp]
theorem oseenReducedMatrix_mulVec_sumElim (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (u : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    oseenReducedMatrix F B₁ *ᵥ Sum.elim u q₁ = Sum.elim (F *ᵥ u + B₁ᵀ *ᵥ q₁) (B₁ *ᵥ u) :=
  oseenMatrix_mulVec_sumElim F B₁ u q₁

/-- Residual vector `[f; 0] - [[F, B₁ᵀ], [B₁, 0]] [u₁; q₁]` of the reduced Taylor-Hood system. -/
def oseenReducedResidual (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (f : ι_u → ℝ) (u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) : ι_u ⊕ ι_k → ℝ :=
  oseenResidual F B₁ f 0 u₁ q₁

/-- Definitional unfolding of `oseenReducedResidual`. -/
theorem oseenReducedResidual_def (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (f : ι_u → ℝ) (u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    oseenReducedResidual F B₁ f u₁ q₁ = oseenResidual F B₁ f 0 u₁ q₁ := by rfl

/-- Two-component decomposition of `oseenReducedResidual`. -/
theorem oseenReducedResidual_eq_sumElim (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    oseenReducedResidual F B₁ f u₁ q₁ = Sum.elim (f - F *ᵥ u₁ - B₁ᵀ *ᵥ q₁) (-(B₁ *ᵥ u₁)) := by
  rw [oseenReducedResidual_def, oseenResidual_eq_sumElim, zero_sub]

/-- Velocity block entry of `oseenReducedResidual`. -/
@[simp]
theorem oseenReducedResidual_apply_inl (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) (i : ι_u) :
    oseenReducedResidual F B₁ f u₁ q₁ (Sum.inl i) = f i - (F *ᵥ u₁) i - (B₁ᵀ *ᵥ q₁) i := by
  rw [oseenReducedResidual_def, oseenResidual_apply_inl]

/-- Pressure block entry of `oseenReducedResidual`. -/
@[simp]
theorem oseenReducedResidual_apply_inr (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) (j : ι_k) :
    oseenReducedResidual F B₁ f u₁ q₁ (Sum.inr j) = -(B₁ *ᵥ u₁) j := by
  rw [oseenReducedResidual_def, oseenResidual_apply_inr, Pi.zero_apply, zero_sub]

/-- Squared Euclidean norm of the reduced Taylor-Hood residual. -/
theorem norm_sq_oseenReducedResidual (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖ ^ 2 =
      ‖WithLp.toLp 2 (f - F *ᵥ u₁ - B₁ᵀ *ᵥ q₁)‖ ^ 2 + ‖WithLp.toLp 2 (B₁ *ᵥ u₁)‖ ^ 2 := by
  rw [oseenReducedResidual_eq_sumElim, norm_sq_toLp_sumElim, norm_sq_toLp_neg]

/-- At the zero initial vector, the reduced Taylor-Hood residual norm equals `‖f‖`. -/
theorem norm_oseenReducedResidual_zero (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (f : ι_u → ℝ) : ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f 0 0)‖ = ‖WithLp.toLp 2 f‖ := by
  have hsq : ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f 0 0)‖ ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 := by
    rw [norm_sq_oseenReducedResidual, mulVec_zero, mulVec_zero, mulVec_zero, sub_zero, sub_zero]
    have hzero : ‖WithLp.toLp 2 (0 : ι_k → ℝ)‖ = 0 := by
      simpa only [WithLp.toLp_zero] using norm_zero
    rw [hzero]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end ReducedStage

section FullStage

variable {ι_u ι_k ι₀ : Type*} [Fintype ι_u] [Fintype ι_k] [Fintype ι₀]

/-- Action of `oseenFullMatrix` on a three-component block vector `vec3 u p₁ p₀`. -/
@[simp]
theorem oseenFullMatrix_mulVec_vec3 (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (u : ι_u → ℝ) (p₁ : ι_k → ℝ) (p₀ : ι₀ → ℝ) :
    oseenFullMatrix F B₁ B₀ *ᵥ Matrix.vec3 u p₁ p₀ =
      Matrix.vec3 (F *ᵥ u + B₁ᵀ *ᵥ p₁ + B₀ᵀ *ᵥ p₀) (B₁ *ᵥ u) (B₀ *ᵥ u) := by
  rw [oseenFullMatrix_def, Matrix.fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, add_zero]

/-- Residual vector `[f; 0; 0] - oseenFullMatrix F B₁ B₀ *ᵥ [u; p₁; p₀]` of the full augmented
Oseen system. -/
def oseenFullResidual (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ)
    (f : ι_u → ℝ) (u : ι_u → ℝ) (p₁ : ι_k → ℝ) (p₀ : ι₀ → ℝ) : (ι_u ⊕ ι_k) ⊕ ι₀ → ℝ :=
  Matrix.vec3 f 0 0 - oseenFullMatrix F B₁ B₀ *ᵥ Matrix.vec3 u p₁ p₀

/-- Definitional unfolding of `oseenFullResidual`. -/
theorem oseenFullResidual_def (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f : ι_u → ℝ) (u : ι_u → ℝ) (p₁ : ι_k → ℝ) (p₀ : ι₀ → ℝ) :
    oseenFullResidual F B₁ B₀ f u p₁ p₀ =
      Matrix.vec3 f 0 0 - oseenFullMatrix F B₁ B₀ *ᵥ Matrix.vec3 u p₁ p₀ := by rfl

/-- Three-component decomposition of `oseenFullResidual`. -/
theorem oseenFullResidual_eq_vec3 (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u : ι_u → ℝ) (p₁ : ι_k → ℝ) (p₀ : ι₀ → ℝ) :
    oseenFullResidual F B₁ B₀ f u p₁ p₀ =
      Matrix.vec3 (f - F *ᵥ u - B₁ᵀ *ᵥ p₁ - B₀ᵀ *ᵥ p₀) (-(B₁ *ᵥ u)) (-(B₀ *ᵥ u)) := by
  rw [oseenFullResidual_def, oseenFullMatrix_mulVec_vec3, Matrix.vec3_sub]
  simp only [zero_sub, sub_add_eq_sub_sub]

/-- Velocity block entry of `oseenFullResidual`. -/
@[simp]
theorem oseenFullResidual_apply_inl_inl (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u : ι_u → ℝ) (p₁ : ι_k → ℝ) (p₀ : ι₀ → ℝ) (i : ι_u) :
    oseenFullResidual F B₁ B₀ f u p₁ p₀ (Sum.inl (Sum.inl i)) =
      f i - (F *ᵥ u) i - (B₁ᵀ *ᵥ p₁) i - (B₀ᵀ *ᵥ p₀) i := by
  rw [oseenFullResidual_eq_vec3, Matrix.vec3_inl_inl]; rfl

/-- Continuous-pressure block entry of `oseenFullResidual`. -/
@[simp]
theorem oseenFullResidual_apply_inl_inr (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u : ι_u → ℝ) (p₁ : ι_k → ℝ) (p₀ : ι₀ → ℝ) (j : ι_k) :
    oseenFullResidual F B₁ B₀ f u p₁ p₀ (Sum.inl (Sum.inr j)) = -(B₁ *ᵥ u) j := by
  rw [oseenFullResidual_eq_vec3, Matrix.vec3_inl_inr]; rfl

/-- Piecewise-constant pressure block entry of `oseenFullResidual`. -/
@[simp]
theorem oseenFullResidual_apply_inr (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u : ι_u → ℝ) (p₁ : ι_k → ℝ) (p₀ : ι₀ → ℝ) (k : ι₀) :
    oseenFullResidual F B₁ B₀ f u p₁ p₀ (Sum.inr k) = -(B₀ *ᵥ u) k := by
  rw [oseenFullResidual_eq_vec3, Matrix.vec3_inr]; rfl

/-- Three-component form of the full-system residual evaluated at the intermediate two-stage iterate
`[u₁, q₁, 0]`. -/
theorem oseenFullResidual_intermediate_eq (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    oseenFullResidual F B₁ B₀ f u₁ q₁ 0 =
      Matrix.vec3 (f - F *ᵥ u₁ - B₁ᵀ *ᵥ q₁) (-(B₁ *ᵥ u₁)) (-(B₀ *ᵥ u₁)) := by
  rw [oseenFullResidual_eq_vec3, mulVec_zero, sub_zero]

/-- Squared Euclidean norm of the full-system residual at `[u₁, q₁, 0]` as a sum of three block
squared norms. -/
theorem norm_sq_oseenFullResidual_intermediate (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ q₁ 0)‖ ^ 2 =
      ‖WithLp.toLp 2 (f - F *ᵥ u₁ - B₁ᵀ *ᵥ q₁)‖ ^ 2 +
        ‖WithLp.toLp 2 (B₁ *ᵥ u₁)‖ ^ 2 + ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 := by
  rw [oseenFullResidual_intermediate_eq, norm_sq_toLp_vec3, norm_sq_toLp_neg, norm_sq_toLp_neg]

/-- Squared Euclidean norm of the full-system residual at `[u₁, q₁, 0]` equals the squared reduced
Taylor-Hood residual norm plus the squared piecewise-constant divergence error `‖B₀ u₁‖²`. -/
theorem norm_sq_oseenFullResidual_intermediate_eq_reduced_add (F : Matrix ι_u ι_u ℝ)
    (B₁ : Matrix ι_k ι_u ℝ) (B₀ : Matrix ι₀ ι_u ℝ) (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ q₁ 0)‖ ^ 2 =
      ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖ ^ 2 +
        ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 := by
  rw [norm_sq_oseenFullResidual_intermediate, norm_sq_oseenReducedResidual]

/-- At the zero initial vector, the full augmented Oseen residual norm equals `‖f‖`. -/
theorem norm_oseenFullResidual_zero (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f : ι_u → ℝ) :
    ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f 0 0 0)‖ = ‖WithLp.toLp 2 f‖ := by
  have hsq : ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f 0 0 0)‖ ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 := by
    rw [norm_sq_oseenFullResidual_intermediate_eq_reduced_add, norm_oseenReducedResidual_zero,
      mulVec_zero]
    have hzero : ‖WithLp.toLp 2 (0 : ι₀ → ℝ)‖ = 0 := by
      simpa only [WithLp.toLp_zero] using norm_zero
    rw [hzero]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Two-stage refined PCD intermediate residual bound: if the reduced Taylor-Hood residual satisfies
the squared stopping criterion `‖r_red‖² ≤ c² η² ‖f‖²`, then the full augmented Oseen residual at
the intermediate iterate `[u₁, q₁, 0]` satisfies `‖z*‖² ≤ c² η² ‖f‖² + ‖B₀ u₁‖²`. -/
theorem twoStage_residual_bound (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) {c η : ℝ}
    (hstop : ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖ ^ 2 ≤
      c ^ 2 * η ^ 2 * ‖WithLp.toLp 2 f‖ ^ 2) :
    ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ q₁ 0)‖ ^ 2 ≤
      c ^ 2 * η ^ 2 * ‖WithLp.toLp 2 f‖ ^ 2 + ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 := by
  rw [norm_sq_oseenFullResidual_intermediate_eq_reduced_add]
  linarith

/-- Two-stage refined PCD intermediate residual bound from the direct Euclidean norm stopping
criterion `‖r_red‖ ≤ c η ‖f‖`. -/
theorem twoStage_residual_bound_of_norm_le (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) {c η : ℝ}
    (hstop : ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖ ≤
      c * η * ‖WithLp.toLp 2 f‖) :
    ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ q₁ 0)‖ ^ 2 ≤
      c ^ 2 * η ^ 2 * ‖WithLp.toLp 2 f‖ ^ 2 + ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 := by
  have hsq : ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖ ^ 2 ≤
      c ^ 2 * η ^ 2 * ‖WithLp.toLp 2 f‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖ := norm_nonneg _
    have hmul : ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖ ^ 2 ≤
        (c * η * ‖WithLp.toLp 2 f‖) ^ 2 := by nlinarith
    linarith [show (c * η * ‖WithLp.toLp 2 f‖) ^ 2 = c ^ 2 * η ^ 2 * ‖WithLp.toLp 2 f‖ ^ 2 by
      ring]
  exact twoStage_residual_bound F B₁ B₀ f u₁ q₁ hsq

/-- Saturation lower bound: the squared piecewise-constant divergence error `‖B₀ u₁‖²` bounds the
squared full-system residual at the intermediate iterate `[u₁, q₁, 0]` from below. -/
theorem twoStage_residual_lower_bound (F : Matrix ι_u ι_u ℝ) (B₁ : Matrix ι_k ι_u ℝ)
    (B₀ : Matrix ι₀ ι_u ℝ) (f u₁ : ι_u → ℝ) (q₁ : ι_k → ℝ) :
    ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (oseenFullResidual F B₁ B₀ f u₁ q₁ 0)‖ ^ 2 := by
  rw [norm_sq_oseenFullResidual_intermediate_eq_reduced_add]
  linarith [sq_nonneg ‖WithLp.toLp 2 (oseenReducedResidual F B₁ f u₁ q₁)‖]

end FullStage

/-- Coordinate sum formula for the squared local divergence error `‖B₀ u₁‖²`. -/
theorem norm_sq_localDivError {ι_u ι₀ : Type*} [Fintype ι_u] [Fintype ι₀]
    (B₀ : Matrix ι₀ ι_u ℝ) (u₁ : ι_u → ℝ) :
    ‖WithLp.toLp 2 (B₀ *ᵥ u₁)‖ ^ 2 = ∑ j : ι₀, (B₀ *ᵥ u₁) j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

end TwoStagePCD

/-! ### 4. Least-Squares Commutator (LSC) Schur Complement Approximation -/

section LSC

section DiagScaling

variable {ι_u : Type*} [DecidableEq ι_u]

/-- Inverse square-root diagonal matrix `D⁻¹/²` extracted from the diagonal entries of `D`. -/
noncomputable def invSqrtDiag (D : Matrix ι_u ι_u ℝ) : Matrix ι_u ι_u ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (D i i))⁻¹)

/-- Definitional unfolding of `invSqrtDiag`. -/
theorem invSqrtDiag_def (D : Matrix ι_u ι_u ℝ) :
    invSqrtDiag D = Matrix.diagonal (fun i ↦ (Real.sqrt (D i i))⁻¹) := by rfl

/-- Diagonal entry of `invSqrtDiag`. -/
@[simp]
theorem invSqrtDiag_apply_same (D : Matrix ι_u ι_u ℝ) (i : ι_u) :
    invSqrtDiag D i i = (Real.sqrt (D i i))⁻¹ := by
  rw [invSqrtDiag_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entry of `invSqrtDiag`. -/
@[simp]
theorem invSqrtDiag_apply_ne (D : Matrix ι_u ι_u ℝ) {i j : ι_u} (h : i ≠ j) :
    invSqrtDiag D i j = 0 := by
  rw [invSqrtDiag_def, Matrix.diagonal_apply_ne _ h]

/-- The inverse square-root diagonal matrix `D⁻¹/²` is symmetric. -/
theorem invSqrtDiag_isSymm (D : Matrix ι_u ι_u ℝ) : (invSqrtDiag D).IsSymm := by
  rw [invSqrtDiag_def, Matrix.IsSymm, Matrix.diagonal_transpose]

variable [Fintype ι_u]

/-- If every diagonal entry of `D` is positive, then `invSqrtDiag D` is invertible. -/
theorem isUnit_invSqrtDiag {D : Matrix ι_u ι_u ℝ} (hD : ∀ i, 0 < D i i) :
    IsUnit (invSqrtDiag D) := by
  set S : Matrix ι_u ι_u ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (D i i))
  have hmul : invSqrtDiag D * S = 1 := by
    rw [invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
    have hfn : (fun i ↦ (Real.sqrt (D i i))⁻¹ * Real.sqrt (D i i)) = fun _ ↦ (1 : ℝ) := by
      ext i; exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hD i)))
    rw [hfn, Matrix.diagonal_one]
  have hmul' : S * invSqrtDiag D = 1 := by
    rw [invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
    have hfn : (fun i ↦ Real.sqrt (D i i) * (Real.sqrt (D i i))⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i; exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hD i)))
    rw [hfn, Matrix.diagonal_one]
  exact ⟨⟨invSqrtDiag D, S, hmul, hmul'⟩, rfl⟩

/-- Squaring `invSqrtDiag D` recovers the diagonal inverse when all diagonal entries of `D` are
nonnegative. -/
theorem invSqrtDiag_mul_invSqrtDiag {D : Matrix ι_u ι_u ℝ} (hD : ∀ i, 0 ≤ D i i) :
    invSqrtDiag D * invSqrtDiag D = Matrix.diagonal (fun i ↦ (D i i)⁻¹) := by
  rw [invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  rw [← mul_inv, Real.mul_self_sqrt (hD i)]

/-- Boundary-scaled velocity mass matrix `H = D⁻¹/² * M * D⁻¹/²` used in LSC preconditioning. -/
noncomputable def lscScaledMass (D M : Matrix ι_u ι_u ℝ) : Matrix ι_u ι_u ℝ :=
  invSqrtDiag D * M * invSqrtDiag D

/-- Definitional unfolding of `lscScaledMass`. -/
theorem lscScaledMass_def (D M : Matrix ι_u ι_u ℝ) :
    lscScaledMass D M = invSqrtDiag D * M * invSqrtDiag D := by rfl

/-- Symmetry of the boundary-scaled velocity mass matrix `H = D⁻¹/² * M * D⁻¹/²`. -/
theorem lscScaledMass_isSymm (D : Matrix ι_u ι_u ℝ) {M : Matrix ι_u ι_u ℝ} (hM : M.IsSymm) :
    (lscScaledMass D M).IsSymm := by
  rw [lscScaledMass_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (invSqrtDiag_isSymm D).eq, hM.eq, Matrix.mul_assoc]

/-- Positive definiteness of `H = D⁻¹/² * M * D⁻¹/²` whenever `M` is positive definite and `D` has
strictly positive diagonal entries. -/
theorem lscScaledMass_posDef {D M : Matrix ι_u ι_u ℝ} (hM : M.PosDef) (hD : ∀ i, 0 < D i i) :
    (lscScaledMass D M).PosDef := by
  have hMsym : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hDsym : (invSqrtDiag D).IsSymm := invSqrtDiag_isSymm D
  have hDunit : IsUnit (invSqrtDiag D) := isUnit_invSqrtDiag hD
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (lscScaledMass_isSymm D hMsym), fun x hx ↦ ?_⟩
  set y : ι_u → ℝ := invSqrtDiag D *ᵥ x
  have hy : y ≠ 0 := fun hy0 ↦ hx ((isUnit_mulVec_eq_zero_iff hDunit x).mp hy0)
  have hquad : star x ⬝ᵥ (lscScaledMass D M *ᵥ x) = y ⬝ᵥ (M *ᵥ y) := by
    simp only [star_trivial, lscScaledMass_def]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, isSymm_dotProduct_mulVec hDsym]
  rw [hquad]
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hy

end DiagScaling

section LSCApprox

variable {ι_u ι_p : Type*} [Fintype ι_u] [DecidableEq ι_u] [Fintype ι_p] [DecidableEq ι_p]

/-- Algebraic least-squares commutator (LSC) Schur complement approximation
`(B * H⁻¹ * Bᵀ) * (B * M⁻¹ * F * H⁻¹ * Bᵀ)⁻¹ * (B * M⁻¹ * Bᵀ)`. -/
noncomputable def lscSchurApprox (F M H : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix ι_p ι_p ℝ :=
  (B * H⁻¹ * Bᵀ) * (B * M⁻¹ * F * H⁻¹ * Bᵀ)⁻¹ * (B * M⁻¹ * Bᵀ)

/-- Definitional unfolding of `lscSchurApprox`. -/
theorem lscSchurApprox_def (F M H : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    lscSchurApprox F M H B = (B * H⁻¹ * Bᵀ) * (B * M⁻¹ * F * H⁻¹ * Bᵀ)⁻¹ * (B * M⁻¹ * Bᵀ) := by
  rfl

/-- Block-triangular LSC Oseen preconditioner `[[F, Bᵀ], [0, -M_S]]` with `M_S` given by
`lscSchurApprox`. -/
noncomputable def oseenPrecondM3 (F M H : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  oseenBlockPrecond F B (lscSchurApprox F M H B)

/-- Definitional unfolding of `oseenPrecondM3`. -/
theorem oseenPrecondM3_def (F M H : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    oseenPrecondM3 F M H B = oseenBlockPrecond F B (lscSchurApprox F M H B) := by rfl

/-- The nullspace of `Bᵀ` is always contained in the nullspace of the LSC Schur complement
approximation. -/
theorem ker_transpose_le_ker_lscSchurApprox (F M H : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    LinearMap.ker Bᵀ.mulVecLin ≤ LinearMap.ker (lscSchurApprox F M H B).mulVecLin := by
  intro q hq
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hq ⊢
  have h1 : (B * M⁻¹ * Bᵀ) *ᵥ q = 0 := by rw [← mulVec_mulVec, hq, mulVec_zero]
  rw [lscSchurApprox_def, ← mulVec_mulVec, h1, mulVec_zero]

/-- For a nonzero scalar multiple `F = α • M` of an invertible matrix `M`, positive-definite `H`,
and full-row-rank `B`, the LSC Schur complement approximation recovers the exact Schur complement
`B * (α • M)⁻¹ * Bᵀ`. -/
theorem lscSchurApprox_smul_eq {α : ℝ} {M H : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hα : α ≠ 0) (hH : H.PosDef) (hM : IsUnit M) (hB : B.HasFullRowRank) :
    lscSchurApprox (α • M) M H B = B * (α • M)⁻¹ * Bᵀ := by
  set S_H : Matrix ι_p ι_p ℝ := B * H⁻¹ * Bᵀ
  have hSH : IsUnit S_H := (hB.posDef_mul_inv_mul_transpose hH).isUnit
  have hmid : B * M⁻¹ * (α • M) * H⁻¹ * Bᵀ = α • S_H := by
    calc B * M⁻¹ * (α • M) * H⁻¹ * Bᵀ
        = α • (B * (M⁻¹ * M) * H⁻¹ * Bᵀ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = α • (B * (1 : Matrix ι_u ι_u ℝ) * H⁻¹ * Bᵀ) := by rw [inv_mul_of_isUnit hM]
      _ = α • S_H := by rw [Matrix.mul_one]
  rw [lscSchurApprox_def, hmid, inv_smul_eq_of_isUnit hα hSH, inv_smul_eq_of_isUnit hα hM]
  calc S_H * (α⁻¹ • S_H⁻¹) * (B * M⁻¹ * Bᵀ)
      = α⁻¹ • ((S_H * S_H⁻¹) * (B * M⁻¹ * Bᵀ)) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = α⁻¹ • (B * M⁻¹ * Bᵀ) := by rw [mul_inv_of_isUnit hSH, Matrix.one_mul]
    _ = B * (α⁻¹ • M⁻¹) * Bᵀ := by simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- When `M` is positive definite, `B` has full row rank, and `F` is coercive, the middle LSC
matrix `B * M⁻¹ * F * M⁻¹ * Bᵀ` is coercive and hence invertible. -/
theorem isUnit_lscMiddle_of_coercive {F M : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hM : M.PosDef) (hB : B.HasFullRowRank)
    (hcoer : ∀ v : ι_u → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)) :
    IsUnit (B * M⁻¹ * F * M⁻¹ * Bᵀ) := by
  apply isUnit_of_coercive
  intro q hq
  set v : ι_u → ℝ := M⁻¹ *ᵥ (Bᵀ *ᵥ q)
  have hMunit : IsUnit M := hM.isUnit
  have hMinvSym : M⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian
  have hv : v ≠ 0 := by
    intro hv0
    have hBtq : Bᵀ *ᵥ q = 0 := by
      calc Bᵀ *ᵥ q = (1 : Matrix ι_u ι_u ℝ) *ᵥ (Bᵀ *ᵥ q) := (one_mulVec _).symm
        _ = (M * M⁻¹) *ᵥ (Bᵀ *ᵥ q) := by rw [mul_inv_of_isUnit hMunit]
        _ = M *ᵥ v := (mulVec_mulVec _ M M⁻¹).symm
        _ = 0 := by rw [hv0, mulVec_zero]
    exact hq (hB.transpose_mulVec_eq_zero_iff.mp hBtq)
  have hquad : q ⬝ᵥ ((B * M⁻¹ * F * M⁻¹ * Bᵀ) *ᵥ q) = v ⬝ᵥ (F *ᵥ v) := by
    calc q ⬝ᵥ ((B * M⁻¹ * F * M⁻¹ * Bᵀ) *ᵥ q)
        = q ⬝ᵥ (B *ᵥ (M⁻¹ *ᵥ (F *ᵥ v))) := by simp only [v, mulVec_mulVec, Matrix.mul_assoc]
      _ = (Bᵀ *ᵥ q) ⬝ᵥ (M⁻¹ *ᵥ (F *ᵥ v)) := dotProduct_mulVec_eq_transpose B q _
      _ = (M⁻¹ *ᵥ (Bᵀ *ᵥ q)) ⬝ᵥ (F *ᵥ v) := isSymm_dotProduct_mulVec hMinvSym _ _
      _ = v ⬝ᵥ (F *ᵥ v) := rfl
  rw [hquad]
  exact hcoer v hv

/-- When `H = M` is positive definite, `B` has full row rank, and `F` is coercive, both the middle
LSC matrix `B * M⁻¹ * F * M⁻¹ * Bᵀ` and the LSC Schur complement approximation
`lscSchurApprox F M M B` are invertible. -/
theorem isUnit_lscSchurApprox_of_eq {F M : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hM : M.PosDef) (hB : B.HasFullRowRank)
    (hcoer : ∀ v : ι_u → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)) :
    IsUnit (B * M⁻¹ * F * M⁻¹ * Bᵀ) ∧ IsUnit (lscSchurApprox F M M B) := by
  have hmid : IsUnit (B * M⁻¹ * F * M⁻¹ * Bᵀ) := isUnit_lscMiddle_of_coercive hM hB hcoer
  have hS : IsUnit (B * M⁻¹ * Bᵀ) := (hB.posDef_mul_inv_mul_transpose hM).isUnit
  refine ⟨hmid, ?_⟩
  rw [lscSchurApprox_def]
  exact (hS.mul (isUnit_inv_of_isUnit hmid)).mul hS

/-- When `H = M` is positive definite, `B` has full row rank, and `F` is coercive, the
block-triangular LSC preconditioner `oseenPrecondM3 F M M B` is invertible. -/
theorem isUnit_oseenPrecondM3_of_eq {F M : Matrix ι_u ι_u ℝ} {B : Matrix ι_p ι_u ℝ}
    (hM : M.PosDef) (hB : B.HasFullRowRank)
    (hcoer : ∀ v : ι_u → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (F *ᵥ v)) :
    IsUnit (oseenPrecondM3 F M M B) := by
  rw [oseenPrecondM3_def, isUnit_oseenBlockPrecond_iff]
  exact ⟨isUnit_of_coercive hcoer, (isUnit_lscSchurApprox_of_eq hM hB hcoer).2⟩

end LSCApprox

end LSC

end Papers.arxiv_2303_10233
