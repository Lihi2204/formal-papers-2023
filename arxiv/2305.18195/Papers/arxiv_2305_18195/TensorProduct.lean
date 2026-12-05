module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Lundquist, Andrew Winters, and Jan
   Nordström, "Encapsulated generalized summation-by-parts formulations for curvilinear and
   non-conforming meshes", arXiv:2305.18195 (v1), https://arxiv.org/abs/2305.18195v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_18195.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 2D Tensor-Product Encapsulated Generalized SBP Operators

Formalization of Section 3.1.1 (`\label{eq:SBP_tensor}`–`\label{eq:tensor_boun_2}`) of Lundquist,
Winters, and Nordström, *Encapsulated generalized summation-by-parts formulations for curvilinear
and non-conforming meshes* (`arXiv:2305.18195v1`), inside `namespace Papers.arxiv_2305_18195`:

1. **Kronecker-product volume quadrature and derivative/stiffness operators on `[0, 1]^2`**:
   `tensorVolWeights`, `tensorDiffXi`, `tensorDiffEta`, `tensorStiffnessXi`, `tensorStiffnessEta`,
   factorizations `diagonal_tensorVolWeights_mul_tensorDiffXi` and
   `diagonal_tensorVolWeights_mul_tensorDiffEta`, and commutativity `tensorDiff_comm`.
2. **Four-face boundary projection, surface weights, and outward unit normals**:
   `sum_tensorFace`, `tensorBoundaryProj`, `tensorSurfWeights`, `tensorNormalXi`, and
   `tensorNormalEta`.
3. **2D tensor-product generalized SBP and constant-consistency theorems**:
   `tensorStiffnessXi_sbp`, `tensorStiffnessEta_sbp`, `isGeneralizedSBPOp_tensorXi`,
   `isGeneralizedSBPOp_tensorEta`, `tensorStiffnessXi_mulVec_one`, `tensorStiffnessEta_mulVec_one`,
   and `tensorBoundaryProj_mulVec_one`.
-/

public section

namespace Papers.arxiv_2305_18195

open scoped Matrix Kronecker

section TensorProductSBP

/-- Sum over all boundary nodes of `TensorFace ιξ ιη` decomposes into the four faces
East, West, North, and South. -/
theorem sum_tensorFace {ιξ ιη M : Type*} [Fintype ιξ] [Fintype ιη] [AddCommMonoid M]
    (f : TensorFace ιξ ιη → M) :
    ∑ s : TensorFace ιξ ιη, f s =
      (∑ j : ιη, f (.east j)) + (∑ j : ιη, f (.west j)) +
        (∑ i : ιξ, f (.north i)) + (∑ i : ιξ, f (.south i)) := by
  rw [← Equiv.sum_comp (tensorFaceEquiv ιξ ιη).symm]
  simp only [Fintype.sum_sum_type, tensorFaceEquiv_symm_inl_inl, tensorFaceEquiv_symm_inl_inr,
    tensorFaceEquiv_symm_inr_inl, tensorFaceEquiv_symm_inr_inr]
  abel

/-- 2D tensor-product volume quadrature weights `(p_ξ ⊗ p_η)(i, j) = p_ξ i * p_η j`. -/
@[expose] def tensorVolWeights {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) : ιξ × ιη → ℝ :=
  fun x ↦ pξ x.1 * pη x.2

theorem tensorVolWeights_def {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) :
    tensorVolWeights pξ pη = fun x ↦ pξ x.1 * pη x.2 := rfl

@[simp, grind =]
theorem tensorVolWeights_apply {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) (i : ιξ) (j : ιη) :
    tensorVolWeights pξ pη (i, j) = pξ i * pη j := rfl

/-- Tensor-product diagonal volume weight matrix equals the Kronecker product
`diag(pξ) ⊗ₖ diag(pη)`. -/
theorem diagonal_tensorVolWeights {ιξ ιη : Type*} [DecidableEq ιξ] [DecidableEq ιη]
    (pξ : ιξ → ℝ) (pη : ιη → ℝ) :
    Matrix.diagonal (tensorVolWeights pξ pη) = Matrix.diagonal pξ ⊗ₖ Matrix.diagonal pη := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
    simp [Matrix.diagonal, Matrix.kroneckerMap_apply, tensorVolWeights_apply, hi, hj]

/-- 2D tensor-product `ξ`-derivative operator `D_ξ ⊗ I_η`. -/
@[expose] def tensorDiffXi {ιξ ιη : Type*} [DecidableEq ιη] (Dξ : Matrix ιξ ιξ ℝ) :
    Matrix (ιξ × ιη) (ιξ × ιη) ℝ :=
  Dξ ⊗ₖ (1 : Matrix ιη ιη ℝ)

theorem tensorDiffXi_def {ιξ ιη : Type*} [DecidableEq ιη] (Dξ : Matrix ιξ ιξ ℝ) :
    tensorDiffXi (ιη := ιη) Dξ = Dξ ⊗ₖ (1 : Matrix ιη ιη ℝ) := rfl

@[simp, grind =]
theorem tensorDiffXi_apply {ιξ ιη : Type*} [DecidableEq ιη] (Dξ : Matrix ιξ ιξ ℝ)
    (x y : ιξ × ιη) :
    tensorDiffXi Dξ x y = Dξ x.1 y.1 * (1 : Matrix ιη ιη ℝ) x.2 y.2 := rfl

/-- 2D tensor-product `η`-derivative operator `I_ξ ⊗ D_η`. -/
@[expose] def tensorDiffEta {ιξ ιη : Type*} [DecidableEq ιξ] (Dη : Matrix ιη ιη ℝ) :
    Matrix (ιξ × ιη) (ιξ × ιη) ℝ :=
  (1 : Matrix ιξ ιξ ℝ) ⊗ₖ Dη

theorem tensorDiffEta_def {ιξ ιη : Type*} [DecidableEq ιξ] (Dη : Matrix ιη ιη ℝ) :
    tensorDiffEta (ιξ := ιξ) Dη = (1 : Matrix ιξ ιξ ℝ) ⊗ₖ Dη := rfl

@[simp, grind =]
theorem tensorDiffEta_apply {ιξ ιη : Type*} [DecidableEq ιξ] (Dη : Matrix ιη ιη ℝ)
    (x y : ιξ × ιη) :
    tensorDiffEta Dη x y = (1 : Matrix ιξ ιξ ℝ) x.1 y.1 * Dη x.2 y.2 := rfl

/-- 2D tensor-product `ξ`-stiffness matrix `Q_ξ ⊗ P_η`. -/
@[expose] def tensorStiffnessXi {ιξ ιη : Type*} [DecidableEq ιη] (Qξ : Matrix ιξ ιξ ℝ)
    (pη : ιη → ℝ) : Matrix (ιξ × ιη) (ιξ × ιη) ℝ :=
  Qξ ⊗ₖ Matrix.diagonal pη

theorem tensorStiffnessXi_def {ιξ ιη : Type*} [DecidableEq ιη] (Qξ : Matrix ιξ ιξ ℝ)
    (pη : ιη → ℝ) :
    tensorStiffnessXi Qξ pη = Qξ ⊗ₖ Matrix.diagonal pη := rfl

@[simp, grind =]
theorem tensorStiffnessXi_apply {ιξ ιη : Type*} [DecidableEq ιη] (Qξ : Matrix ιξ ιξ ℝ)
    (pη : ιη → ℝ) (x y : ιξ × ιη) :
    tensorStiffnessXi Qξ pη x y = Qξ x.1 y.1 * Matrix.diagonal pη x.2 y.2 := rfl

/-- 2D tensor-product `η`-stiffness matrix `P_ξ ⊗ Q_η`. -/
@[expose] def tensorStiffnessEta {ιξ ιη : Type*} [DecidableEq ιξ] (pξ : ιξ → ℝ)
    (Qη : Matrix ιη ιη ℝ) : Matrix (ιξ × ιη) (ιξ × ιη) ℝ :=
  Matrix.diagonal pξ ⊗ₖ Qη

theorem tensorStiffnessEta_def {ιξ ιη : Type*} [DecidableEq ιξ] (pξ : ιξ → ℝ)
    (Qη : Matrix ιη ιη ℝ) :
    tensorStiffnessEta pξ Qη = Matrix.diagonal pξ ⊗ₖ Qη := rfl

@[simp, grind =]
theorem tensorStiffnessEta_apply {ιξ ιη : Type*} [DecidableEq ιξ] (pξ : ιξ → ℝ)
    (Qη : Matrix ιη ιη ℝ) (x y : ιξ × ιη) :
    tensorStiffnessEta pξ Qη x y = Matrix.diagonal pξ x.1 y.1 * Qη x.2 y.2 := rfl

/-- Factorization `diag(p_ξ ⊗ p_η) * (D_ξ ⊗ I_η) = (diag(p_ξ) * D_ξ) ⊗ diag(p_η)`. -/
theorem diagonal_tensorVolWeights_mul_tensorDiffXi {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    (pξ : ιξ → ℝ) (pη : ιη → ℝ) (Dξ : Matrix ιξ ιξ ℝ) :
    Matrix.diagonal (tensorVolWeights pξ pη) * tensorDiffXi Dξ =
      tensorStiffnessXi (Matrix.diagonal pξ * Dξ) pη := by
  rw [diagonal_tensorVolWeights, tensorDiffXi_def, tensorStiffnessXi_def,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Factorization `diag(p_ξ ⊗ p_η) * (I_ξ ⊗ D_η) = diag(p_ξ) ⊗ (diag(p_η) * D_η)`. -/
theorem diagonal_tensorVolWeights_mul_tensorDiffEta {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    (pξ : ιξ → ℝ) (pη : ιη → ℝ) (Dη : Matrix ιη ιη ℝ) :
    Matrix.diagonal (tensorVolWeights pξ pη) * tensorDiffEta Dη =
      tensorStiffnessEta pξ (Matrix.diagonal pη * Dη) := by
  rw [diagonal_tensorVolWeights, tensorDiffEta_def, tensorStiffnessEta_def,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Commutativity of the 2D tensor-product derivative operators:
`(D_ξ ⊗ I_η) * (I_ξ ⊗ D_η) = (I_ξ ⊗ D_η) * (D_ξ ⊗ I_η)`. -/
theorem tensorDiff_comm {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    (Dξ : Matrix ιξ ιξ ℝ) (Dη : Matrix ιη ιη ℝ) :
    tensorDiffXi Dξ * tensorDiffEta Dη = tensorDiffEta Dη * tensorDiffXi Dξ := by
  rw [tensorDiffXi_def, tensorDiffEta_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Four-face boundary projection matrix `E` for the 2D reference unit square `[0, 1]^2`:
East (`e_{ξ=1}ᵀ ⊗ I_η`), West (`e_{ξ=0}ᵀ ⊗ I_η`), North (`I_ξ ⊗ e_{η=1}ᵀ`), and
South (`I_ξ ⊗ e_{η=0}ᵀ`). -/
@[expose] def tensorBoundaryProj {ιξ ιη : Type*} [DecidableEq ιξ] [DecidableEq ιη]
    (eξ0 eξ1 : ιξ → ℝ) (eη0 eη1 : ιη → ℝ) :
    Matrix (TensorFace ιξ ιη) (ιξ × ιη) ℝ :=
  Matrix.of fun s x ↦
    match s with
    | .east j => if j = x.2 then eξ1 x.1 else 0
    | .west j => if j = x.2 then eξ0 x.1 else 0
    | .north i => if i = x.1 then eη1 x.2 else 0
    | .south i => if i = x.1 then eη0 x.2 else 0

theorem tensorBoundaryProj_def {ιξ ιη : Type*} [DecidableEq ιξ] [DecidableEq ιη]
    (eξ0 eξ1 : ιξ → ℝ) (eη0 eη1 : ιη → ℝ) :
    tensorBoundaryProj eξ0 eξ1 eη0 eη1 =
      Matrix.of fun s x ↦
        match s with
        | .east j => if j = x.2 then eξ1 x.1 else 0
        | .west j => if j = x.2 then eξ0 x.1 else 0
        | .north i => if i = x.1 then eη1 x.2 else 0
        | .south i => if i = x.1 then eη0 x.2 else 0 := rfl

@[simp, grind =]
theorem tensorBoundaryProj_east {ιξ ιη : Type*} [DecidableEq ιξ] [DecidableEq ιη]
    (eξ0 eξ1 : ιξ → ℝ) (eη0 eη1 : ιη → ℝ) (j : ιη) (x : ιξ × ιη) :
    tensorBoundaryProj eξ0 eξ1 eη0 eη1 (.east j) x = if j = x.2 then eξ1 x.1 else 0 := rfl

@[simp, grind =]
theorem tensorBoundaryProj_west {ιξ ιη : Type*} [DecidableEq ιξ] [DecidableEq ιη]
    (eξ0 eξ1 : ιξ → ℝ) (eη0 eη1 : ιη → ℝ) (j : ιη) (x : ιξ × ιη) :
    tensorBoundaryProj eξ0 eξ1 eη0 eη1 (.west j) x = if j = x.2 then eξ0 x.1 else 0 := rfl

@[simp, grind =]
theorem tensorBoundaryProj_north {ιξ ιη : Type*} [DecidableEq ιξ] [DecidableEq ιη]
    (eξ0 eξ1 : ιξ → ℝ) (eη0 eη1 : ιη → ℝ) (i : ιξ) (x : ιξ × ιη) :
    tensorBoundaryProj eξ0 eξ1 eη0 eη1 (.north i) x = if i = x.1 then eη1 x.2 else 0 := rfl

@[simp, grind =]
theorem tensorBoundaryProj_south {ιξ ιη : Type*} [DecidableEq ιξ] [DecidableEq ιη]
    (eξ0 eξ1 : ιξ → ℝ) (eη0 eη1 : ιη → ℝ) (i : ιξ) (x : ιξ × ιη) :
    tensorBoundaryProj eξ0 eξ1 eη0 eη1 (.south i) x = if i = x.1 then eη0 x.2 else 0 := rfl

/-- Reference surface quadrature weights `\hat{P}` on the four faces of `[0, 1]^2`:
`pη` on East/West and `pξ` on North/South. -/
@[expose] def tensorSurfWeights {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) :
    TensorFace ιξ ιη → ℝ
  | .east j => pη j
  | .west j => pη j
  | .north i => pξ i
  | .south i => pξ i

@[simp, grind =]
theorem tensorSurfWeights_east {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) (j : ιη) :
    tensorSurfWeights pξ pη (.east j) = pη j := rfl

@[simp, grind =]
theorem tensorSurfWeights_west {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) (j : ιη) :
    tensorSurfWeights pξ pη (.west j) = pη j := rfl

@[simp, grind =]
theorem tensorSurfWeights_north {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) (i : ιξ) :
    tensorSurfWeights pξ pη (.north i) = pξ i := rfl

@[simp, grind =]
theorem tensorSurfWeights_south {ιξ ιη : Type*} (pξ : ιξ → ℝ) (pη : ιη → ℝ) (i : ιξ) :
    tensorSurfWeights pξ pη (.south i) = pξ i := rfl

/-- Reference outward unit normal `ξ`-component `N_ξ` on `[0, 1]^2`:
`+1` on East, `-1` on West, and `0` on North/South. -/
@[expose] def tensorNormalXi {ιξ ιη : Type*} : TensorFace ιξ ιη → ℝ
  | .east _ => 1
  | .west _ => -1
  | .north _ => 0
  | .south _ => 0

@[simp, grind =] theorem tensorNormalXi_east {ιξ ιη : Type*} (j : ιη) :
    tensorNormalXi (ιξ := ιξ) (.east j) = 1 := rfl
@[simp, grind =] theorem tensorNormalXi_west {ιξ ιη : Type*} (j : ιη) :
    tensorNormalXi (ιξ := ιξ) (.west j) = -1 := rfl
@[simp, grind =] theorem tensorNormalXi_north {ιξ ιη : Type*} (i : ιξ) :
    tensorNormalXi (ιη := ιη) (.north i) = 0 := rfl
@[simp, grind =] theorem tensorNormalXi_south {ιξ ιη : Type*} (i : ιξ) :
    tensorNormalXi (ιη := ιη) (.south i) = 0 := rfl

/-- Reference outward unit normal `η`-component `N_η` on `[0, 1]^2`:
`0` on East/West, `+1` on North, and `-1` on South. -/
@[expose] def tensorNormalEta {ιξ ιη : Type*} : TensorFace ιξ ιη → ℝ
  | .east _ => 0
  | .west _ => 0
  | .north _ => 1
  | .south _ => -1

@[simp, grind =] theorem tensorNormalEta_east {ιξ ιη : Type*} (j : ιη) :
    tensorNormalEta (ιξ := ιξ) (.east j) = 0 := rfl
@[simp, grind =] theorem tensorNormalEta_west {ιξ ιη : Type*} (j : ιη) :
    tensorNormalEta (ιξ := ιξ) (.west j) = 0 := rfl
@[simp, grind =] theorem tensorNormalEta_north {ιξ ιη : Type*} (i : ιξ) :
    tensorNormalEta (ιη := ιη) (.north i) = 1 := rfl
@[simp, grind =] theorem tensorNormalEta_south {ιξ ιη : Type*} (i : ιξ) :
    tensorNormalEta (ιη := ιη) (.south i) = -1 := rfl

/-- **2D tensor-product generalized SBP identity in `ξ`**: if `Qξ` satisfies 1D generalized SBP
with boundary projections `eξ0`, `eξ1`, then `Q_ξ ⊗ P_η` satisfies the 2D encapsulated generalized
SBP identity with respect to `tensorBoundaryProj`, `tensorSurfWeights`, and `tensorNormalXi`. -/
theorem tensorStiffnessXi_sbp {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    {Qξ : Matrix ιξ ιξ ℝ} {eξ0 eξ1 : ιξ → ℝ} (hξ : IsGeneralizedSBP1D Qξ eξ0 eξ1)
    (eη0 eη1 : ιη → ℝ) (pξ : ιξ → ℝ) (pη : ιη → ℝ) :
    IsGeneralizedSBP (tensorStiffnessXi Qξ pη) (tensorBoundaryProj eξ0 eξ1 eη0 eη1)
      (tensorSurfWeights pξ pη) tensorNormalXi := by
  rw [isGeneralizedSBP_iff]
  rw [isGeneralizedSBP1D_iff_eq] at hξ
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hξ_entry : Qξ i₁ i₂ + Qξ i₂ i₁ = eξ1 i₁ * eξ1 i₂ - eξ0 i₁ * eξ0 i₂ := by
    have h := congrFun (congrFun hξ i₁) i₂
    simpa only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply] using h
  simp only [Matrix.add_apply, Matrix.transpose_apply, tensorStiffnessXi_apply,
    Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  rw [Matrix.mul_apply, sum_tensorFace]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, tensorBoundaryProj_east,
    tensorBoundaryProj_west, tensorBoundaryProj_north, tensorBoundaryProj_south,
    tensorSurfWeights_east, tensorSurfWeights_west, tensorSurfWeights_north,
    tensorSurfWeights_south, tensorNormalXi_east, tensorNormalXi_west, tensorNormalXi_north,
    tensorNormalXi_south, mul_one, mul_neg, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  by_cases hj : j₁ = j₂
  · subst hj
    have hE : ∑ j : ιη, (if j = j₁ then eξ1 i₁ else 0) * (pη j * if j = j₁ then eξ1 i₂ else 0) =
        eξ1 i₁ * (pη j₁ * eξ1 i₂) := by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ j₁)).elim
    have hW : ∑ j : ιη, (if j = j₁ then eξ0 i₁ else 0) * (-(pη j) * if j = j₁ then eξ0 i₂ else 0) =
        eξ0 i₁ * (-(pη j₁) * eξ0 i₂) := by
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ j₁)).elim
    rw [hE, hW, Matrix.diagonal_apply_eq]
    calc
      Qξ i₁ i₂ * pη j₁ + Qξ i₂ i₁ * pη j₁ = (Qξ i₁ i₂ + Qξ i₂ i₁) * pη j₁ := by ring
      _ = (eξ1 i₁ * eξ1 i₂ - eξ0 i₁ * eξ0 i₂) * pη j₁ := by rw [hξ_entry]
      _ = eξ1 i₁ * (pη j₁ * eξ1 i₂) + eξ0 i₁ * (-(pη j₁) * eξ0 i₂) := by ring
  · have hE : ∑ j : ιη, (if j = j₁ then eξ1 i₁ else 0) * (pη j * if j = j₂ then eξ1 i₂ else 0) =
        0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases h1 : j = j₁
      · subst h1; simp [hj]
      · simp [h1]
    have hW : ∑ j : ιη, (if j = j₁ then eξ0 i₁ else 0) *
        (-(pη j) * if j = j₂ then eξ0 i₂ else 0) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases h1 : j = j₁
      · subst h1; simp [hj]
      · simp [h1]
    rw [hE, hW, Matrix.diagonal_apply_ne _ hj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    ring

/-- **2D tensor-product generalized SBP identity in `η`**: if `Qη` satisfies 1D generalized SBP
with boundary projections `eη0`, `eη1`, then `P_ξ ⊗ Q_η` satisfies the 2D encapsulated generalized
SBP identity with respect to `tensorBoundaryProj`, `tensorSurfWeights`, and `tensorNormalEta`. -/
theorem tensorStiffnessEta_sbp {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    {Qη : Matrix ιη ιη ℝ} {eη0 eη1 : ιη → ℝ} (hη : IsGeneralizedSBP1D Qη eη0 eη1)
    (eξ0 eξ1 : ιξ → ℝ) (pξ : ιξ → ℝ) (pη : ιη → ℝ) :
    IsGeneralizedSBP (tensorStiffnessEta pξ Qη) (tensorBoundaryProj eξ0 eξ1 eη0 eη1)
      (tensorSurfWeights pξ pη) tensorNormalEta := by
  rw [isGeneralizedSBP_iff]
  rw [isGeneralizedSBP1D_iff_eq] at hη
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hη_entry : Qη j₁ j₂ + Qη j₂ j₁ = eη1 j₁ * eη1 j₂ - eη0 j₁ * eη0 j₂ := by
    have h := congrFun (congrFun hη j₁) j₂
    simpa only [Matrix.add_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply] using h
  simp only [Matrix.add_apply, Matrix.transpose_apply, tensorStiffnessEta_apply,
    Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  rw [Matrix.mul_apply, sum_tensorFace]
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, tensorBoundaryProj_east,
    tensorBoundaryProj_west, tensorBoundaryProj_north, tensorBoundaryProj_south,
    tensorSurfWeights_east, tensorSurfWeights_west, tensorSurfWeights_north,
    tensorSurfWeights_south, tensorNormalEta_east, tensorNormalEta_west, tensorNormalEta_north,
    tensorNormalEta_south, mul_one, mul_neg, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  by_cases hi : i₁ = i₂
  · subst hi
    have hN : ∑ i : ιξ, (if i = i₁ then eη1 j₁ else 0) * (pξ i * if i = i₁ then eη1 j₂ else 0) =
        eη1 j₁ * (pξ i₁ * eη1 j₂) := by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ i₁)).elim
    have hS : ∑ i : ιξ, (if i = i₁ then eη0 j₁ else 0) * (-(pξ i) * if i = i₁ then eη0 j₂ else 0) =
        eη0 j₁ * (-(pξ i₁) * eη0 j₂) := by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ i₁)).elim
    rw [hN, hS, Matrix.diagonal_apply_eq]
    calc
      pξ i₁ * Qη j₁ j₂ + pξ i₁ * Qη j₂ j₁ = pξ i₁ * (Qη j₁ j₂ + Qη j₂ j₁) := by ring
      _ = pξ i₁ * (eη1 j₁ * eη1 j₂ - eη0 j₁ * eη0 j₂) := by rw [hη_entry]
      _ = eη1 j₁ * (pξ i₁ * eη1 j₂) + eη0 j₁ * (-(pξ i₁) * eη0 j₂) := by ring
  · have hN : ∑ i : ιξ, (if i = i₁ then eη1 j₁ else 0) * (pξ i * if i = i₂ then eη1 j₂ else 0) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases h1 : i = i₁
      · subst h1; simp [hi]
      · simp [h1]
    have hS : ∑ i : ιξ, (if i = i₁ then eη0 j₁ else 0) *
        (-(pξ i) * if i = i₂ then eη0 j₂ else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      by_cases h1 : i = i₁
      · subst h1; simp [hi]
      · simp [h1]
    rw [hN, hS, Matrix.diagonal_apply_ne _ hi, Matrix.diagonal_apply_ne _ (Ne.symm hi)]
    ring

/-- Full diagonal-norm 2D tensor-product generalized SBP operator in `ξ` on `[0, 1]^2`. -/
theorem isGeneralizedSBPOp_tensorXi {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    {pξ : ιξ → ℝ} {Dξ : Matrix ιξ ιξ ℝ} {eξ0 eξ1 : ιξ → ℝ}
    {pη : ιη → ℝ} (eη0 eη1 : ιη → ℝ)
    (hpξ : ∀ i, 0 < pξ i) (hpη : ∀ j, 0 < pη j)
    (hξ : IsGeneralizedSBP1D (Matrix.diagonal pξ * Dξ) eξ0 eξ1) :
    IsGeneralizedSBPOp (tensorVolWeights pξ pη) (tensorDiffXi Dξ)
      (tensorBoundaryProj eξ0 eξ1 eη0 eη1) (tensorSurfWeights pξ pη) tensorNormalXi := by
  refine ⟨fun x ↦ mul_pos (hpξ x.1) (hpη x.2), fun s ↦ ?_, ?_⟩
  · cases s <;> simp [tensorSurfWeights, hpξ, hpη]
  · rw [diagonal_tensorVolWeights_mul_tensorDiffXi]
    exact tensorStiffnessXi_sbp hξ eη0 eη1 pξ pη

/-- Full diagonal-norm 2D tensor-product generalized SBP operator in `η` on `[0, 1]^2`. -/
theorem isGeneralizedSBPOp_tensorEta {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    {pξ : ιξ → ℝ} (eξ0 eξ1 : ιξ → ℝ)
    {pη : ιη → ℝ} {Dη : Matrix ιη ιη ℝ} {eη0 eη1 : ιη → ℝ}
    (hpξ : ∀ i, 0 < pξ i) (hpη : ∀ j, 0 < pη j)
    (hη : IsGeneralizedSBP1D (Matrix.diagonal pη * Dη) eη0 eη1) :
    IsGeneralizedSBPOp (tensorVolWeights pξ pη) (tensorDiffEta Dη)
      (tensorBoundaryProj eξ0 eξ1 eη0 eη1) (tensorSurfWeights pξ pη) tensorNormalEta := by
  refine ⟨fun x ↦ mul_pos (hpξ x.1) (hpη x.2), fun s ↦ ?_, ?_⟩
  · cases s <;> simp [tensorSurfWeights, hpξ, hpη]
  · rw [diagonal_tensorVolWeights_mul_tensorDiffEta]
    exact tensorStiffnessEta_sbp hη eξ0 eξ1 pξ pη

/-- Inheritance of constant-vector consistency for `tensorStiffnessXi`: if `Qξ *ᵥ 1 = 0`, then
`(Q_ξ ⊗ P_η) *ᵥ 1 = 0`. -/
theorem tensorStiffnessXi_mulVec_one {ιξ ιη : Type*}
    [Fintype ιξ] [Fintype ιη] [DecidableEq ιη]
    {Qξ : Matrix ιξ ιξ ℝ} (hQξ : Qξ *ᵥ (fun _ ↦ 1) = 0) (pη : ιη → ℝ) :
    tensorStiffnessXi Qξ pη *ᵥ (fun _ ↦ 1) = 0 := by
  ext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Pi.zero_apply]
  rw [Finset.sum_eq_single j]
  · simp only [tensorStiffnessXi_apply, Matrix.diagonal_apply_eq, mul_one]
    have hrow : ∑ k : ιξ, Qξ i k = 0 := by
      have h := congrFun hQξ i
      simpa [Matrix.mulVec, dotProduct] using h
    calc
      ∑ k : ιξ, Qξ i k * pη j = (∑ k : ιξ, Qξ i k) * pη j := by rw [Finset.sum_mul]
      _ = 0 := by rw [hrow, zero_mul]
  · intro l _ hlj
    exact Finset.sum_eq_zero fun k _ ↦ by
      simp [tensorStiffnessXi_apply, Matrix.diagonal_apply_ne _ (Ne.symm hlj)]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Inheritance of constant-vector consistency for `tensorStiffnessEta`: if `Qη *ᵥ 1 = 0`, then
`(P_ξ ⊗ Q_η) *ᵥ 1 = 0`. -/
theorem tensorStiffnessEta_mulVec_one {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη]
    (pξ : ιξ → ℝ) {Qη : Matrix ιη ιη ℝ} (hQη : Qη *ᵥ (fun _ ↦ 1) = 0) :
    tensorStiffnessEta pξ Qη *ᵥ (fun _ ↦ 1) = 0 := by
  ext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
  rw [Finset.sum_eq_single i]
  · simp only [tensorStiffnessEta_apply, Matrix.diagonal_apply_eq, mul_one]
    have hrow : ∑ l : ιη, Qη j l = 0 := by
      have h := congrFun hQη j
      simpa [Matrix.mulVec, dotProduct] using h
    calc
      ∑ l : ιη, pξ i * Qη j l = pξ i * ∑ l : ιη, Qη j l := by rw [Finset.mul_sum]
      _ = 0 := by rw [hrow, mul_zero]
  · intro k _ hki
    exact Finset.sum_eq_zero fun l _ ↦ by
      simp [tensorStiffnessEta_apply, Matrix.diagonal_apply_ne _ (Ne.symm hki)]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Inheritance of constant-vector consistency for `tensorBoundaryProj`: if the 1D boundary
projections sum to `1`, then `E *ᵥ 1 = 1` on all four faces of `[0, 1]^2`. -/
theorem tensorBoundaryProj_mulVec_one {ιξ ιη : Type*}
    [Fintype ιξ] [DecidableEq ιξ] [Fintype ιη] [DecidableEq ιη]
    {eξ0 eξ1 : ιξ → ℝ} {eη0 eη1 : ιη → ℝ}
    (hξ0 : ∑ i, eξ0 i = 1) (hξ1 : ∑ i, eξ1 i = 1)
    (hη0 : ∑ j, eη0 j = 1) (hη1 : ∑ j, eη1 j = 1) :
    tensorBoundaryProj eξ0 eξ1 eη0 eη1 *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext s
  cases s with
  | east j =>
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single j]
    · simpa [tensorBoundaryProj_east] using hξ1
    · intro l _ hlj; exact Finset.sum_eq_zero fun i _ ↦ by
        simp [tensorBoundaryProj_east, Ne.symm hlj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  | west j =>
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single j]
    · simpa [tensorBoundaryProj_west] using hξ0
    · intro l _ hlj; exact Finset.sum_eq_zero fun i _ ↦ by
        simp [tensorBoundaryProj_west, Ne.symm hlj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  | north i =>
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simpa [tensorBoundaryProj_north] using hη1
    · intro k _ hki; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [tensorBoundaryProj_north, Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  | south i =>
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simpa [tensorBoundaryProj_south] using hη0
    · intro k _ hki; exact Finset.sum_eq_zero fun j _ ↦ by
        simp [tensorBoundaryProj_south, Ne.symm hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

end TensorProductSBP

end Papers.arxiv_2305_18195
