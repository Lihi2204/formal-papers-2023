module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.PosSemidef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.NumericalRange

/-!
# Shifted Skew-Symmetric Matrices, Preconditioning, and the Normal-Family Embedding

This module formalizes Section 1 (definition, normality, quadratic forms, invertibility, CFD
small- and large-Reynolds preconditioning, and linear-programming diagonal scaling) and the
Section 2 Faber--Manteuffel normal-family remark of R. Idema and C. Vuik, *A comparison of Krylov
methods for Shifted Skew-Symmetric Systems* (`arXiv:2304.04092`).

## Main declarations

- `IsSkewSymm`, `isSkewSymm_def`, `isSkewSymm_iff`: skew-symmetric real matrices `Sᵀ = -S`,
  vanishing quadratic form (`IsSkewSymm.dotProduct_mulVec_self_eq_zero`,
  `IsSkewSymm.inner_toEuclideanLin_self_eq_zero`), and congruence preservation
  (`IsSkewSymm.conjTranspose_mul_mul`).
- `isSkewSymm_skewPart`: skew-symmetry of the canonical `Matrix.skewPart` splitting component
  for the Hermitian decomposition `B = Matrix.symPart B + Matrix.skewPart B`.
- `IsShiftedSkewSymm`, `isShiftedSkewSymm_def`, `isShiftedSkewSymm_iff`,
  `isShiftedSkewSymm_iff_sub_isSkewSymm`: shifted skew-symmetric matrices $A = \alpha I + S$,
  normality (`IsShiftedSkewSymm.mul_transpose_eq_transpose_mul`, `IsShiftedSkewSymm.isStarNormal`),
  quadratic form (`IsShiftedSkewSymm.dotProduct_mulVec_self_eq`,
  `IsShiftedSkewSymm.inner_toEuclideanLin_self_eq`), positive-definiteness of `Matrix.symPart A`
  for $\alpha > 0$ (`IsShiftedSkewSymm.posDef_symPart_of_pos`), and invertibility for
  $\alpha \neq 0$ (`IsShiftedSkewSymm.isUnit_of_ne_zero`).
- `cfd_small_reynolds_precond_eq`, `isShiftedSkewSymm_cfd_small_reynolds_precond`,
  `cfd_small_reynolds_mulVec_iff`: CFD small-Reynolds $H^{-1/2}$ congruence preconditioning.
- `golub_vanderstraeten_mulVec`, `golub_vanderstraeten_two_solves`,
  `golub_vanderstraeten_exists_two_solves`: CFD large-Reynolds Golub--Vanderstraeten
  preconditioner reduction to two shifted skew-symmetric linear solves.
- `linopt_diagonal_scaling_mulVec_iff`, `isShiftedSkewSymm_linopt_diagonal_scaling`:
  interior-point linear-programming diagonal scaling to a shifted skew-symmetric system with
  unit shift.
- `faber_manteuffel_sss_eq`, `isHermitian_neg_I_smul_map_ofReal`: complex normal-family embedding
  $A = e^{i\pi/2}((-i\alpha)I + (-iS))$.
- `Fin 2` and `Fin 3` witnesses for $\alpha = 0$ (invertible and singular), $\alpha \neq 0$,
  non-SSS matrices (both non-normal and normal diagonal), and positive-definite symmetric-part
  advection--diffusion preconditioning.

## Source correspondence

Corresponds to `mrs3paper.tex`:
- Section 1, `\eqref{eq:sss_system}`, `\eqref{eq:sss_matrix}`:
  `IsSkewSymm`, `IsShiftedSkewSymm`, `IsShiftedSkewSymm.mul_transpose_eq_transpose_mul`,
  `IsShiftedSkewSymm.isStarNormal`, `IsShiftedSkewSymm.isUnit_of_ne_zero`,
  `IsShiftedSkewSymm.posDef_symPart_of_pos`.
- Section 1 Hermitian splitting and `\eqref{eq:precond_to_sss}`:
  `Matrix.symPart`, `Matrix.skewPart`, `Matrix.symPart_add_skewPart`,
  `cfd_small_reynolds_precond_eq`, `isShiftedSkewSymm_cfd_small_reynolds_precond`,
  `cfd_small_reynolds_mulVec_iff`.
- Section 1 Golub--Vanderstraeten large-Reynolds preconditioner:
  `golub_vanderstraeten_mulVec`, `golub_vanderstraeten_two_solves`,
  `golub_vanderstraeten_exists_two_solves`.
- Section 1 `\eqref{sys:linopt_solveA}` and `\eqref{sys:linopt_solveB}`:
  `linopt_diagonal_scaling_mulVec_iff`, `isShiftedSkewSymm_linopt_diagonal_scaling`.
- Section 2 Faber--Manteuffel normal-family remark:
  `faber_manteuffel_sss_eq`, `isHermitian_neg_I_smul_map_ofReal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2304_04092

/-! ### Skew-Symmetric Matrices -/

section SkewSymm

variable {I J : Type*}

/-- A square real matrix `S` is skew-symmetric if `Sᵀ = -S`. -/
def IsSkewSymm (S : Matrix I I ℝ) : Prop :=
  Sᵀ = -S

/-- Definitional expansion of `IsSkewSymm`. -/
theorem isSkewSymm_def (S : Matrix I I ℝ) : IsSkewSymm S = (Sᵀ = -S) := rfl

/-- Characterization of `IsSkewSymm` as `Sᵀ = -S`. -/
@[simp, grind =]
theorem isSkewSymm_iff {S : Matrix I I ℝ} : IsSkewSymm S ↔ Sᵀ = -S := Iff.rfl

/-- Transpose identity for a skew-symmetric matrix. -/
theorem IsSkewSymm.transpose_eq {S : Matrix I I ℝ} (hS : IsSkewSymm S) : Sᵀ = -S := hS

/-- Every diagonal entry of a skew-symmetric real matrix vanishes. -/
theorem IsSkewSymm.diag_eq_zero {S : Matrix I I ℝ} (hS : IsSkewSymm S) (i : I) : S i i = 0 := by
  have h := congr_fun (congr_fun hS i) i
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

/-- The zero matrix is skew-symmetric. -/
theorem IsSkewSymm.zero : IsSkewSymm (0 : Matrix I I ℝ) := by
  simp [IsSkewSymm]

/-- The negation of a skew-symmetric matrix is skew-symmetric. -/
theorem IsSkewSymm.neg {S : Matrix I I ℝ} (hS : IsSkewSymm S) : IsSkewSymm (-S) := by
  simp [IsSkewSymm, hS.transpose_eq]

/-- The sum of two skew-symmetric matrices is skew-symmetric. -/
theorem IsSkewSymm.add {S₁ S₂ : Matrix I I ℝ} (h₁ : IsSkewSymm S₁) (h₂ : IsSkewSymm S₂) :
    IsSkewSymm (S₁ + S₂) := by
  simp only [IsSkewSymm, transpose_add, h₁.transpose_eq, h₂.transpose_eq, neg_add]

/-- The difference of two skew-symmetric matrices is skew-symmetric. -/
theorem IsSkewSymm.sub {S₁ S₂ : Matrix I I ℝ} (h₁ : IsSkewSymm S₁) (h₂ : IsSkewSymm S₂) :
    IsSkewSymm (S₁ - S₂) := by
  simp only [IsSkewSymm, transpose_sub, h₁.transpose_eq, h₂.transpose_eq]
  abel

/-- Any scalar multiple of a skew-symmetric matrix is skew-symmetric. -/
theorem IsSkewSymm.smul {S : Matrix I I ℝ} (c : ℝ) (hS : IsSkewSymm S) :
    IsSkewSymm (c • S) := by
  simp [IsSkewSymm, hS.transpose_eq]

/-- For a real skew-symmetric matrix `S`, the quadratic form `v ⬝ᵥ (S *ᵥ v)` vanishes for every
vector `v`. -/
theorem IsSkewSymm.dotProduct_mulVec_self_eq_zero [Fintype I] {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) (v : I → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (S *ᵥ v) = -(v ⬝ᵥ (S *ᵥ v)) := by
    calc
      v ⬝ᵥ (S *ᵥ v) = (v ᵥ* S) ⬝ᵥ v := dotProduct_mulVec v S v
      _ = (-(S *ᵥ v)) ⬝ᵥ v := by rw [← mulVec_transpose, hS.transpose_eq, neg_mulVec]
      _ = -(v ⬝ᵥ (S *ᵥ v)) := by rw [neg_dotProduct, dotProduct_comm]
  linarith

/-- For a real skew-symmetric matrix `S`, `⟪x, S.toEuclideanLin x⟫_ℝ = 0` for all
`x : EuclideanSpace ℝ I`. -/
theorem IsSkewSymm.inner_toEuclideanLin_self_eq_zero [Fintype I] [DecidableEq I]
    {S : Matrix I I ℝ} (hS : IsSkewSymm S) (x : EuclideanSpace ℝ I) :
    ⟪x, S.toEuclideanLin x⟫_ℝ = 0 := by
  have hinner : ⟪x, S.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, hS.dotProduct_mulVec_self_eq_zero]

/-- Skew-symmetry is preserved under congruence `Pᵀ * S * P`. -/
theorem IsSkewSymm.conjTranspose_mul_mul [Fintype I] {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (P : Matrix I J ℝ) : IsSkewSymm (Pᵀ * S * P) := by
  rw [isSkewSymm_iff, transpose_mul, transpose_mul, transpose_transpose, hS.transpose_eq,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

end SkewSymm

/-! ### Symmetric and Skew-Symmetric Splitting -/

section Splitting

variable {I : Type*}

private lemma symPart_apply (B : Matrix I I ℝ) (i j : I) :
    Matrix.symPart B i j = (1 / 2 : ℝ) * (B i j + B j i) := rfl

private lemma skewPart_apply (B : Matrix I I ℝ) (i j : I) :
    Matrix.skewPart B i j = (1 / 2 : ℝ) * (B i j - B j i) := rfl

/-- The skew-symmetric part `Matrix.skewPart B` is skew-symmetric. -/
theorem isSkewSymm_skewPart (B : Matrix I I ℝ) : IsSkewSymm (Matrix.skewPart B) :=
  Matrix.skewPart_transpose B

end Splitting

/-! ### Shifted Skew-Symmetric Matrices -/

section ShiftedSkewSymm

variable {I : Type*}

/-- A square real matrix `A` is shifted skew-symmetric with shift `α` if `A = α • 1 + S` for
some skew-symmetric matrix `S`. -/
def IsShiftedSkewSymm [DecidableEq I] (A : Matrix I I ℝ) (α : ℝ) : Prop :=
  ∃ S : Matrix I I ℝ, IsSkewSymm S ∧ A = α • 1 + S

/-- Definitional expansion of `IsShiftedSkewSymm`. -/
theorem isShiftedSkewSymm_def [DecidableEq I] (A : Matrix I I ℝ) (α : ℝ) :
    IsShiftedSkewSymm A α = ∃ S : Matrix I I ℝ, IsSkewSymm S ∧ A = α • 1 + S := rfl

/-- Characterization of `IsShiftedSkewSymm`. -/
@[simp, grind =]
theorem isShiftedSkewSymm_iff [DecidableEq I] {A : Matrix I I ℝ} {α : ℝ} :
    IsShiftedSkewSymm A α ↔ ∃ S : Matrix I I ℝ, IsSkewSymm S ∧ A = α • 1 + S := Iff.rfl

/-- `A` is shifted skew-symmetric with shift `α` if and only if `A - α • 1` is skew-symmetric. -/
theorem isShiftedSkewSymm_iff_sub_isSkewSymm [DecidableEq I] {A : Matrix I I ℝ} {α : ℝ} :
    IsShiftedSkewSymm A α ↔ IsSkewSymm (A - α • 1) := by
  refine ⟨fun ⟨S, hS, hA⟩ ↦ ?_, fun h ↦ ⟨A - α • 1, h, (add_sub_cancel _ _).symm⟩⟩
  simpa [hA] using hS

/-- Any matrix of the form `α • 1 + S` with `S` skew-symmetric is shifted skew-symmetric with
shift `α`. -/
theorem isShiftedSkewSymm_smul_one_add [DecidableEq I] (α : ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) : IsShiftedSkewSymm (α • 1 + S) α :=
  ⟨S, hS, rfl⟩

/-- Negating a shifted skew-symmetric matrix negates its shift. -/
theorem IsShiftedSkewSymm.neg [DecidableEq I] {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) : IsShiftedSkewSymm (-A) (-α) := by
  rcases hA with ⟨S, hS, rfl⟩
  refine ⟨-S, hS.neg, ?_⟩
  rw [neg_add, neg_smul]

/-- The transpose of a shifted skew-symmetric matrix is shifted skew-symmetric with the same
shift. -/
theorem IsShiftedSkewSymm.transpose [DecidableEq I] {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) : IsShiftedSkewSymm Aᵀ α := by
  rcases hA with ⟨S, hS, rfl⟩
  exact ⟨-S, hS.neg, by simp [hS.transpose_eq]⟩

/-- The symmetric part `Matrix.symPart A` of a shifted skew-symmetric matrix `A` with shift `α` is
`α • 1`. -/
theorem IsShiftedSkewSymm.symPart_eq [DecidableEq I] {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) : Matrix.symPart A = α • 1 := by
  rcases hA with ⟨S, hS, rfl⟩
  ext i j
  have hij : S j i = -S i j := congr_fun (congr_fun hS i) j
  rw [symPart_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, hij]
  by_cases hji : j = i
  · subst hji; ring
  · have hij' : i ≠ j := fun h ↦ hji h.symm
    simp [Matrix.one_apply_ne hji, Matrix.one_apply_ne hij']

/-- The skew-symmetric part `Matrix.skewPart A` of a shifted skew-symmetric matrix `A` with shift
`α` is `A - α • 1`. -/
theorem IsShiftedSkewSymm.skewPart_eq [DecidableEq I] {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) : Matrix.skewPart A = A - α • 1 := by
  have h := Matrix.symPart_add_skewPart A
  rw [hA.symPart_eq] at h
  exact eq_sub_of_add_eq' h

/-- Every shifted skew-symmetric matrix commutes with its transpose: `A * Aᵀ = Aᵀ * A`. -/
theorem IsShiftedSkewSymm.mul_transpose_eq_transpose_mul [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) : A * Aᵀ = Aᵀ * A := by
  rcases hA with ⟨S, hS, rfl⟩
  have hT : (α • (1 : Matrix I I ℝ) + S)ᵀ = α • 1 - S := by
    rw [transpose_add, transpose_smul, transpose_one, hS.transpose_eq, sub_eq_add_neg]
  rw [hT]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul]
  abel

/-- Every shifted skew-symmetric matrix is normal (`IsStarNormal A`). -/
theorem IsShiftedSkewSymm.isStarNormal [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) : IsStarNormal A :=
  ⟨by
    rw [commute_iff_eq, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact hA.mul_transpose_eq_transpose_mul.symm⟩

/-- For a shifted skew-symmetric matrix `A` with shift `α`, `v ⬝ᵥ (A *ᵥ v) = α * (v ⬝ᵥ v)`. -/
theorem IsShiftedSkewSymm.dotProduct_mulVec_self_eq [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (v : I → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = α * (v ⬝ᵥ v) := by
  rcases hA with ⟨S, hS, rfl⟩
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
    hS.dotProduct_mulVec_self_eq_zero v, add_zero]

/-- For a shifted skew-symmetric matrix `A` with shift `α`,
`⟪x, A.toEuclideanLin x⟫_ℝ = α * ‖x‖ ^ 2`. -/
theorem IsShiftedSkewSymm.inner_toEuclideanLin_self_eq [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (x : EuclideanSpace ℝ I) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = α * ‖x‖ ^ 2 := by
  rcases hA with ⟨S, hS, rfl⟩
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, hS.inner_toEuclideanLin_self_eq_zero x, add_zero]
  have h1 : (1 : Matrix I I ℝ).toEuclideanLin x = x := by ext i; simp
  rw [h1, real_inner_self_eq_norm_sq]

/-- If `A` is shifted skew-symmetric with `0 < α`, then `Matrix.symPart A` is positive definite.
-/
theorem IsShiftedSkewSymm.posDef_symPart_of_pos [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α) :
    (Matrix.symPart A).PosDef := by
  rw [hA.symPart_eq]
  exact Matrix.PosDef.one.smul hα

private theorem isStrictlyAccretive_of_isShiftedSkewSymm_pos [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α) :
    A.IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff]
  intro x hx
  rw [RCLike.re_to_real, hA.inner_toEuclideanLin_self_eq x]
  exact mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- Any shifted skew-symmetric matrix with nonzero shift `α ≠ 0` is invertible (`IsUnit A`). -/
theorem IsShiftedSkewSymm.isUnit_of_ne_zero [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) : IsUnit A := by
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hunit : IsUnit (-A) :=
      (isStrictlyAccretive_of_isShiftedSkewSymm_pos hA.neg (neg_pos.mpr hneg)).isUnit
    simpa only [neg_neg] using hunit.neg
  · exact (isStrictlyAccretive_of_isShiftedSkewSymm_pos hA hpos).isUnit

end ShiftedSkewSymm

/-! ### Preconditioning and Applications -/

section Preconditioning

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma isUnit_cfcSqrt_of_posDef {H : Matrix I I ℝ} (hH : H.PosDef) :
    IsUnit (CFC.sqrt H) :=
  hH.isStrictlyPositive.isUnit_cfcSqrt _

private lemma isSymm_inv_cfcSqrt_of_posDef {H : Matrix I I ℝ} (_hH : H.PosDef) :
    ((CFC.sqrt H)⁻¹)ᵀ = (CFC.sqrt H)⁻¹ := by
  have hsqrt_symm : (CFC.sqrt H)ᵀ = CFC.sqrt H := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg H)).isHermitian.eq]
  rw [Matrix.transpose_nonsing_inv, hsqrt_symm]

private lemma inv_cfcSqrt_mul_self_mul_inv_cfcSqrt {H : Matrix I I ℝ} (hH : H.PosDef) :
    (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹ = 1 := by
  have hunit : IsUnit (CFC.sqrt H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hH)
  have hsq : CFC.sqrt H * CFC.sqrt H = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  calc
    (CFC.sqrt H)⁻¹ * H * (CFC.sqrt H)⁻¹
        = (CFC.sqrt H)⁻¹ * (CFC.sqrt H * CFC.sqrt H) * (CFC.sqrt H)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt H)⁻¹ * CFC.sqrt H) * (CFC.sqrt H * (CFC.sqrt H)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.mul_nonsing_inv _ hunit]
    _ = 1 := Matrix.mul_one 1

/-- **CFD small-Reynolds congruence preconditioning**: if `B` has positive-definite symmetric part
`H := Matrix.symPart B` and skew-symmetric part `S := Matrix.skewPart B`, then
`H⁻¹/² * B * H⁻¹/² = 1 + H⁻¹/² * S * H⁻¹/²`. -/
theorem cfd_small_reynolds_precond_eq {B : Matrix I I ℝ} (hB : (Matrix.symPart B).PosDef) :
    (CFC.sqrt (Matrix.symPart B))⁻¹ * B * (CFC.sqrt (Matrix.symPart B))⁻¹ =
      1 + (CFC.sqrt (Matrix.symPart B))⁻¹ * Matrix.skewPart B *
        (CFC.sqrt (Matrix.symPart B))⁻¹ := by
  set H := Matrix.symPart B
  set S := Matrix.skewPart B
  set H_inv_sqrt := (CFC.sqrt H)⁻¹
  have hsplit : B = H + S := (Matrix.symPart_add_skewPart B).symm
  calc
    H_inv_sqrt * B * H_inv_sqrt
        = H_inv_sqrt * (H + S) * H_inv_sqrt := by rw [hsplit]
    _ = H_inv_sqrt * H * H_inv_sqrt + H_inv_sqrt * S * H_inv_sqrt := by
          rw [Matrix.mul_add, Matrix.add_mul]
    _ = 1 + H_inv_sqrt * S * H_inv_sqrt := by
          rw [inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hB]

/-- The CFD small-Reynolds preconditioned matrix `1 + H⁻¹/² * S * H⁻¹/²` is shifted
skew-symmetric with shift `1`. -/
theorem isShiftedSkewSymm_one_add_cfd_small_reynolds {B : Matrix I I ℝ}
    (hB : (Matrix.symPart B).PosDef) :
    IsShiftedSkewSymm
      (1 + (CFC.sqrt (Matrix.symPart B))⁻¹ * Matrix.skewPart B * (CFC.sqrt (Matrix.symPart B))⁻¹)
      1 := by
  refine ⟨(CFC.sqrt (Matrix.symPart B))⁻¹ * Matrix.skewPart B * (CFC.sqrt (Matrix.symPart B))⁻¹,
    ?_, by simp⟩
  have hsymm : ((CFC.sqrt (Matrix.symPart B))⁻¹)ᵀ = (CFC.sqrt (Matrix.symPart B))⁻¹ :=
    isSymm_inv_cfcSqrt_of_posDef hB
  simpa only [hsymm] using
    (isSkewSymm_skewPart B).conjTranspose_mul_mul (CFC.sqrt (Matrix.symPart B))⁻¹

/-- The CFD small-Reynolds preconditioned matrix `H⁻¹/² * B * H⁻¹/²` is shifted skew-symmetric
with shift `1`. -/
theorem isShiftedSkewSymm_cfd_small_reynolds_precond {B : Matrix I I ℝ}
    (hB : (Matrix.symPart B).PosDef) :
    IsShiftedSkewSymm
      ((CFC.sqrt (Matrix.symPart B))⁻¹ * B * (CFC.sqrt (Matrix.symPart B))⁻¹) 1 := by
  rw [cfd_small_reynolds_precond_eq hB]
  exact isShiftedSkewSymm_one_add_cfd_small_reynolds hB

/-- Equivalence of the original system `B *ᵥ x = b` and the symmetrically preconditioned
shifted skew-symmetric system `(H⁻¹/² * B * H⁻¹/²) *ᵥ (H¹/² *ᵥ x) = H⁻¹/² *ᵥ b`. -/
theorem cfd_small_reynolds_mulVec_iff {B : Matrix I I ℝ} (hB : (Matrix.symPart B).PosDef)
    (x b : I → ℝ) :
    B *ᵥ x = b ↔
      ((CFC.sqrt (Matrix.symPart B))⁻¹ * B * (CFC.sqrt (Matrix.symPart B))⁻¹) *ᵥ
          (CFC.sqrt (Matrix.symPart B) *ᵥ x) =
        (CFC.sqrt (Matrix.symPart B))⁻¹ *ᵥ b := by
  set H := Matrix.symPart B
  set H_sqrt := CFC.sqrt H
  set H_inv_sqrt := H_sqrt⁻¹
  have hdet : IsUnit H_sqrt.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt_of_posDef hB)
  have hlhs :
      (H_inv_sqrt * B * H_inv_sqrt) *ᵥ (H_sqrt *ᵥ x) = H_inv_sqrt *ᵥ (B *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (H_inv_sqrt * B) H_inv_sqrt H_sqrt,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [hlhs]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  calc
    B *ᵥ x = (H_sqrt * H_inv_sqrt) *ᵥ (B *ᵥ x) := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    _ = H_sqrt *ᵥ (H_inv_sqrt *ᵥ (B *ᵥ x)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = H_sqrt *ᵥ (H_inv_sqrt *ᵥ b) := by rw [h]
    _ = (H_sqrt * H_inv_sqrt) *ᵥ b := Matrix.mulVec_mulVec _ _ _
    _ = b := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Equivalence of `B *ᵥ x = b` with the explicit SSS form
`(1 + H⁻¹/² * S * H⁻¹/²) *ᵥ (H¹/² *ᵥ x) = H⁻¹/² *ᵥ b`. -/
theorem cfd_small_reynolds_sss_mulVec_iff {B : Matrix I I ℝ} (hB : (Matrix.symPart B).PosDef)
    (x b : I → ℝ) :
    B *ᵥ x = b ↔
      (1 + (CFC.sqrt (Matrix.symPart B))⁻¹ * Matrix.skewPart B *
          (CFC.sqrt (Matrix.symPart B))⁻¹) *ᵥ
        (CFC.sqrt (Matrix.symPart B) *ᵥ x) =
        (CFC.sqrt (Matrix.symPart B))⁻¹ *ᵥ b := by
  rw [← cfd_small_reynolds_precond_eq hB]
  exact cfd_small_reynolds_mulVec_iff hB x b

/-- **CFD large-Reynolds Golub--Vanderstraeten preconditioner identity**:
applying `(1 - (α • 1 + S)⁻¹ * (H - α • 1)) * (α • 1 + S)⁻¹` to `w` factors through two
applications of `(α • 1 + S)⁻¹`. -/
theorem golub_vanderstraeten_mulVec (H S : Matrix I I ℝ) (α : ℝ) (w : I → ℝ) :
    ((1 - (α • 1 + S)⁻¹ * (H - α • 1)) * (α • 1 + S)⁻¹) *ᵥ w =
      (α • 1 + S)⁻¹ *ᵥ w - (α • 1 + S)⁻¹ *ᵥ ((H - α • 1) *ᵥ ((α • 1 + S)⁻¹ *ᵥ w)) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- When `α ≠ 0` and `S` is skew-symmetric, applying the Golub--Vanderstraeten preconditioner
`(1 - (α • 1 + S)⁻¹ * (H - α • 1)) * (α • 1 + S)⁻¹` to `w` equals `v₁ - v₂`, where `v₁` and
`v₂` solve the two shifted skew-symmetric systems `(α • 1 + S) *ᵥ v₁ = w` and
`(α • 1 + S) *ᵥ v₂ = (H - α • 1) *ᵥ v₁`. -/
theorem golub_vanderstraeten_two_solves (H : Matrix I I ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) {α : ℝ} (hα : α ≠ 0) (w v₁ v₂ : I → ℝ)
    (hv₁ : (α • 1 + S) *ᵥ v₁ = w) (hv₂ : (α • 1 + S) *ᵥ v₂ = (H - α • 1) *ᵥ v₁) :
    ((1 - (α • 1 + S)⁻¹ * (H - α • 1)) * (α • 1 + S)⁻¹) *ᵥ w = v₁ - v₂ := by
  have hunit : IsUnit (α • 1 + S) :=
    (isShiftedSkewSymm_smul_one_add α hS).isUnit_of_ne_zero hα
  have hdet : IsUnit (α • 1 + S).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv₁ : (α • 1 + S)⁻¹ *ᵥ w = v₁ := by
    rw [← hv₁, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hinv₂ : (α • 1 + S)⁻¹ *ᵥ ((H - α • 1) *ᵥ v₁) = v₂ := by
    rw [← hv₂, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [golub_vanderstraeten_mulVec, hinv₁, hinv₂]

/-- Existence of the two shifted skew-symmetric solves computing the Golub--Vanderstraeten
preconditioned vector when `α ≠ 0` and `IsSkewSymm S`. -/
theorem golub_vanderstraeten_exists_two_solves (H : Matrix I I ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) {α : ℝ} (hα : α ≠ 0) (w : I → ℝ) :
    ∃ v₁ v₂ : I → ℝ,
      (α • 1 + S) *ᵥ v₁ = w ∧
      (α • 1 + S) *ᵥ v₂ = (H - α • 1) *ᵥ v₁ ∧
      ((1 - (α • 1 + S)⁻¹ * (H - α • 1)) * (α • 1 + S)⁻¹) *ᵥ w = v₁ - v₂ := by
  have hunit : IsUnit (α • 1 + S) :=
    (isShiftedSkewSymm_smul_one_add α hS).isUnit_of_ne_zero hα
  have hdet : IsUnit (α • 1 + S).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨(α • 1 + S)⁻¹ *ᵥ w, (α • 1 + S)⁻¹ *ᵥ ((H - α • 1) *ᵥ ((α • 1 + S)⁻¹ *ᵥ w)),
    ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [golub_vanderstraeten_mulVec]

/-- **Linear-programming interior-point diagonal scaling**: for strictly positive `d`
(`∀ i, 0 < d i`), `(diagonal d + S) *ᵥ Δx = b` is equivalent to the symmetrically scaled system
`(1 + D⁻¹/² * S * D⁻¹/²) *ᵥ (D¹/² *ᵥ Δx) = D⁻¹/² *ᵥ b`. -/
theorem linopt_diagonal_scaling_mulVec_iff {d : I → ℝ} (hd : ∀ i, 0 < d i)
    (S : Matrix I I ℝ) (Δx b : I → ℝ) :
    (diagonal d + S) *ᵥ Δx = b ↔
      (1 + diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * S *
          diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) *ᵥ
        (diagonal (fun i ↦ Real.sqrt (d i)) *ᵥ Δx) =
      diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) *ᵥ b := by
  set D_half := diagonal (fun i ↦ Real.sqrt (d i))
  set D_inv_half := diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)
  have hsqrt_ne : ∀ i, Real.sqrt (d i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hd i)).ne'
  have hmul_lr : D_inv_half * D_half = 1 := by
    dsimp only [D_inv_half, D_half]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact inv_mul_cancel₀ (hsqrt_ne i)
  have hmul_rl : D_half * D_inv_half = 1 := by
    dsimp only [D_inv_half, D_half]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (hsqrt_ne i)
  have hdiag : D_inv_half * diagonal d * D_inv_half = 1 := by
    dsimp only [D_inv_half]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd i).le
    field_simp [hsqrt_ne i]
    nlinarith [hsq]
  have hlhs :
      (1 + D_inv_half * S * D_inv_half) *ᵥ (D_half *ᵥ Δx) =
        D_inv_half *ᵥ ((diagonal d + S) *ᵥ Δx) := by
    calc
      (1 + D_inv_half * S * D_inv_half) *ᵥ (D_half *ᵥ Δx)
          = (D_inv_half * diagonal d * D_inv_half + D_inv_half * S * D_inv_half) *ᵥ
              (D_half *ᵥ Δx) := by rw [hdiag]
      _ = (D_inv_half * (diagonal d + S) * D_inv_half) *ᵥ (D_half *ᵥ Δx) := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = D_inv_half *ᵥ ((diagonal d + S) *ᵥ ((D_inv_half * D_half) *ᵥ Δx)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = D_inv_half *ᵥ ((diagonal d + S) *ᵥ Δx) := by rw [hmul_lr, Matrix.one_mulVec]
  rw [hlhs]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  calc
    (diagonal d + S) *ᵥ Δx = (D_half * D_inv_half) *ᵥ ((diagonal d + S) *ᵥ Δx) := by
      rw [hmul_rl, Matrix.one_mulVec]
    _ = D_half *ᵥ (D_inv_half *ᵥ ((diagonal d + S) *ᵥ Δx)) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = D_half *ᵥ (D_inv_half *ᵥ b) := by rw [h]
    _ = (D_half * D_inv_half) *ᵥ b := Matrix.mulVec_mulVec _ _ _
    _ = b := by rw [hmul_rl, Matrix.one_mulVec]

/-- The diagonally scaled interior-point matrix `1 + D⁻¹/² * S * D⁻¹/²` is shifted
skew-symmetric with shift `1`. -/
theorem isShiftedSkewSymm_linopt_diagonal_scaling (d : I → ℝ) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) :
    IsShiftedSkewSymm
      (1 + diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * S *
        diagonal (fun i ↦ (Real.sqrt (d i))⁻¹)) 1 := by
  refine ⟨diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * S *
    diagonal (fun i ↦ (Real.sqrt (d i))⁻¹), ?_, by simp⟩
  have hdiag : (diagonal (fun i ↦ (Real.sqrt (d i))⁻¹))ᵀ =
      diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) :=
    Matrix.diagonal_transpose _
  simpa only [hdiag] using hS.conjTranspose_mul_mul (diagonal (fun i ↦ (Real.sqrt (d i))⁻¹))

end Preconditioning

/-! ### Faber--Manteuffel Normal-Family Embedding -/

section FaberManteuffel

variable {I : Type*}

/-- **Faber--Manteuffel normal-family representation**: over `ℂ`, taking `θ = π / 2`,
`σ = -i * α`, and `T = -i * S` yields the complexified shifted skew-symmetric matrix
`(α • 1 + S).map Complex.ofReal`. -/
theorem faber_manteuffel_sss_eq [DecidableEq I] (S : Matrix I I ℝ) (α : ℝ) :
    Complex.exp (Complex.I * (Real.pi / 2)) •
        ((-Complex.I * α) • (1 : Matrix I I ℂ) + (-Complex.I) • S.map Complex.ofReal) =
      (α • 1 + S).map Complex.ofReal := by
  have hexp : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  rw [hexp, smul_add, smul_smul, smul_smul]
  have h1 : Complex.I * (-Complex.I * (α : ℂ)) = (α : ℂ) := by
    calc
      Complex.I * (-Complex.I * (α : ℂ))
          = -(Complex.I * Complex.I) * (α : ℂ) := by ring
      _ = -(-1 : ℂ) * (α : ℂ) := by rw [Complex.I_mul_I]
      _ = (α : ℂ) := by ring
  have h2 : Complex.I * (-Complex.I) = (1 : ℂ) := by
    calc
      Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
      _ = -(-1 : ℂ) := by rw [Complex.I_mul_I]
      _ = 1 := by ring
  rw [h1, h2, one_smul]
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, h]

/-- When `S` is real skew-symmetric, `(-Complex.I) • S.map Complex.ofReal` is Hermitian. -/
theorem isHermitian_neg_I_smul_map_ofReal {S : Matrix I I ℝ} (hS : IsSkewSymm S) :
    ((-Complex.I) • S.map Complex.ofReal).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  have hij : S j i = -S i j := congr_fun (congr_fun hS i) j
  simp [Matrix.conjTranspose_apply, hij]

end FaberManteuffel

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Canonical nonzero `2 × 2` real skew-symmetric matrix `![![0, -1], ![1, 0]]`. -/
def finTwoSkewWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional expansion of `finTwoSkewWitness`. -/
theorem finTwoSkewWitness_def :
    finTwoSkewWitness = Matrix.of ![![0, -1], ![1, 0]] := rfl

/-- Entrywise evaluation formula for `finTwoSkewWitness`. -/
@[simp, grind =]
theorem finTwoSkewWitness_apply (i j : Fin 2) :
    finTwoSkewWitness i j = ![![0, -1], ![1, 0]] i j := rfl

theorem isSkewSymm_finTwoSkewWitness : IsSkewSymm finTwoSkewWitness := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem isShiftedSkewSymm_finTwoSkewWitness_zero : IsShiftedSkewSymm finTwoSkewWitness 0 :=
  ⟨finTwoSkewWitness, isSkewSymm_finTwoSkewWitness, by simp⟩

theorem finTwoSkewWitness_ne_zero : finTwoSkewWitness ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp at h01

/-- Canonical nonzero singular `3 × 3` real skew-symmetric matrix (showing `α = 0` SSS matrices
need not be invertible). -/
def finThreeSingularSSSWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

theorem isSkewSymm_finThreeSingularSSSWitness : IsSkewSymm finThreeSingularSSSWitness := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [finThreeSingularSSSWitness]

theorem isShiftedSkewSymm_finThreeSingularSSSWitness_zero :
    IsShiftedSkewSymm finThreeSingularSSSWitness 0 :=
  ⟨finThreeSingularSSSWitness, isSkewSymm_finThreeSingularSSSWitness, by simp⟩

theorem finThreeSingularSSSWitness_ne_zero : finThreeSingularSSSWitness ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [finThreeSingularSSSWitness] at h01

theorem not_isUnit_finThreeSingularSSSWitness : ¬ IsUnit finThreeSingularSSSWitness := by
  intro hu
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  apply hdet
  simp [finThreeSingularSSSWitness, Matrix.det_fin_three]

/-- Shifted skew-symmetric `2 × 2` witness with positive shift `α = 2`. -/
def finTwoShiftedWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • 1 + finTwoSkewWitness

/-- Definitional expansion of `finTwoShiftedWitness`. -/
theorem finTwoShiftedWitness_def :
    finTwoShiftedWitness = (2 : ℝ) • 1 + finTwoSkewWitness := rfl

/-- Entrywise evaluation formula for `finTwoShiftedWitness`. -/
@[simp, grind =]
theorem finTwoShiftedWitness_apply (i j : Fin 2) :
    finTwoShiftedWitness i j = ((2 : ℝ) • 1 + finTwoSkewWitness) i j := rfl

theorem isShiftedSkewSymm_finTwoShiftedWitness : IsShiftedSkewSymm finTwoShiftedWitness 2 :=
  isShiftedSkewSymm_smul_one_add 2 isSkewSymm_finTwoSkewWitness

theorem isUnit_finTwoShiftedWitness : IsUnit finTwoShiftedWitness :=
  isShiftedSkewSymm_finTwoShiftedWitness.isUnit_of_ne_zero (by norm_num)

theorem posDef_symPart_finTwoShiftedWitness : (Matrix.symPart finTwoShiftedWitness).PosDef :=
  isShiftedSkewSymm_finTwoShiftedWitness.posDef_symPart_of_pos (by norm_num)

theorem isStarNormal_finTwoShiftedWitness : IsStarNormal finTwoShiftedWitness :=
  isShiftedSkewSymm_finTwoShiftedWitness.isStarNormal

/-- Non-normal upper-triangular `2 × 2` witness that is not shifted skew-symmetric for any
shift `α`. -/
def finTwoNotSSSWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1], ![0, 1]]

theorem not_isShiftedSkewSymm_finTwoNotSSSWitness :
    ∀ α : ℝ, ¬ IsShiftedSkewSymm finTwoNotSSSWitness α := by
  intro α h
  rw [isShiftedSkewSymm_iff_sub_isSkewSymm] at h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [finTwoNotSSSWitness] at h01

/-- Normal diagonal `2 × 2` witness `diag(1, 2)` separating shifted skew-symmetric matrices from
general real normal matrices. -/
def finTwoDiagNotSSSWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 2]]

theorem isStarNormal_finTwoDiagNotSSSWitness : IsStarNormal finTwoDiagNotSSSWitness :=
  ⟨by
    rw [commute_iff_eq, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [finTwoDiagNotSSSWitness, Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem not_isShiftedSkewSymm_finTwoDiagNotSSSWitness :
    ∀ α : ℝ, ¬ IsShiftedSkewSymm finTwoDiagNotSSSWitness α := by
  intro α h
  rw [isShiftedSkewSymm_iff_sub_isSkewSymm] at h
  have h00 := h.diag_eq_zero 0
  have h11 := h.diag_eq_zero 1
  simp [finTwoDiagNotSSSWitness] at h00 h11
  linarith

/-- Non-symmetric `2 × 2` advection--diffusion witness `![![1, 2], ![-1, 4]]` whose symmetric part
is positive definite and whose skew part is nonzero. -/
def finTwoAdvDiffWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 2], ![-1, 4]]

theorem skewPart_finTwoAdvDiffWitness_ne_zero : Matrix.skewPart finTwoAdvDiffWitness ≠ 0 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [finTwoAdvDiffWitness, skewPart_apply] at h01
  norm_num at h01

theorem posDef_symPart_finTwoAdvDiffWitness : (Matrix.symPart finTwoAdvDiffWitness).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_symPart finTwoAdvDiffWitness, fun x hx ↦ ?_⟩
  have hxsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (by ext i; fin_cases i <;> assumption)
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, symPart_apply,
    finTwoAdvDiffWitness, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 + x 1 / 2)]

theorem isShiftedSkewSymm_cfd_small_reynolds_finTwoAdvDiffWitness :
    IsShiftedSkewSymm
      ((CFC.sqrt (Matrix.symPart finTwoAdvDiffWitness))⁻¹ * finTwoAdvDiffWitness *
        (CFC.sqrt (Matrix.symPart finTwoAdvDiffWitness))⁻¹) 1 :=
  isShiftedSkewSymm_cfd_small_reynolds_precond posDef_symPart_finTwoAdvDiffWitness

theorem isShiftedSkewSymm_linopt_finTwo_witness :
    IsShiftedSkewSymm
      (1 + diagonal (fun i : Fin 2 ↦ (Real.sqrt ((![(1 : ℝ), 4] : Fin 2 → ℝ) i))⁻¹) *
        finTwoSkewWitness *
        diagonal (fun i : Fin 2 ↦ (Real.sqrt ((![(1 : ℝ), 4] : Fin 2 → ℝ) i))⁻¹)) 1 :=
  isShiftedSkewSymm_linopt_diagonal_scaling ![1, 4] isSkewSymm_finTwoSkewWitness

end Witnesses

end Papers.arxiv_2304_04092
