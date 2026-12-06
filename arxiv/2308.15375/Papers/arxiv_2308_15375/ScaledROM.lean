/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15375.MultiCellWellPosedness
public import Papers.arxiv_2308_15375.IndependentGridROM

/-!
# Opacity-Scaled NBTE System and Multi-Cell Scaled ROM Witness

This module formalizes in Lean with standard Lean axioms the opacity-scaled normalized Boltzmann
transport equation (NBTE) system, Petrov–Galerkin projection, coupled consistent- and
independent-grid scaled ROM time steps, and a non-degenerate $2 \times 2$ multi-cell witness of
Coale and Anistratov (`arXiv:2308.15375v1`, Sections 5, 6, and 8):

1. **Opacity-Scaled NBTE System & Petrov–Galerkin Projection**:
   diagonal opacity scaling `opacityScaleMatrix`, scaled operators `scaledNbteTimeMatrix`,
   `scaledNbteTimePrevMatrix`, `scaledNbteTransportMatrix`, `scaledNbteSourceVec`, and residual
   `scaledNbteResidual`, cornerwise equivalence
   `scaledNbteResidual_eq_zero_iff_satisfiesScaledNormSCB`, unconditional invertibility
   `isUnit_scaledNbteTimeMatrix_add_transportMatrix` and
   `isUnit_scaledNbteTimeMatrix_add_transportMatrix_rect`, transformed SPD metric optimality
   `existsUnique_projectedScaledNBTE` and `existsUnique_projectedScaledNBTE_rect`, coupled scaled
   ROM predicates `SatisfiesScaledROMTimeStep` and `SatisfiesScaledROMTimeStepWithPhi` (with
   consistent-grid reduction `satisfiesScaledROMTimeStepWithPhi_eq_consistent`), and exact FOM–ROM
   reproduction theorems `scaledRom_reproduces_fom_of_mem_podRange` and
   `scaledRomWithPhi_reproduces_fom_of_mem_podRange`.
2. **Non-Degenerate $2 \times 2$ Multi-Cell Scaled ROM Witness**: constructs an explicit rank-`1`
   `W`-orthonormal POD basis `U_k`, coupled zeroth-moment snapshot matrix `Φ`, and positive discrete
   solution on `rectCornerCellMesh 2 2 (3 / 10) (3 / 10)` satisfying `SatisfiesFOMTimeStep`,
   `SatisfiesScaledROMTimeStep`, and `SatisfiesROMTimeStep` simultaneously with exact FOM–ROM
   reproduction (`exists_nontrivial_scaledROM_rect`).

## Main declarations

- Opacity-scaled operators & residual equivalence:
  `Papers.arxiv_2308_15375.opacityScaleMatrix`,
  `Papers.arxiv_2308_15375.scaledNbteTimeMatrix`,
  `Papers.arxiv_2308_15375.scaledNbteTimePrevMatrix`,
  `Papers.arxiv_2308_15375.scaledNbteTransportMatrix`,
  `Papers.arxiv_2308_15375.scaledNbteSourceVec`,
  `Papers.arxiv_2308_15375.scaledNbteResidual`,
  `Papers.arxiv_2308_15375.scaledNbteResidual_eq_mulVec`,
  `Papers.arxiv_2308_15375.SatisfiesScaledNormSCBScheme`,
  `Papers.arxiv_2308_15375.scaledNbteResidual_eq_zero_iff_satisfiesScaledNormSCB`.
- Invertibility & Petrov–Galerkin well-posedness:
  `Papers.arxiv_2308_15375.isUnit_opacityScaleMatrix`,
  `Papers.arxiv_2308_15375.posDef_opacityScaleMatrix_conj`,
  `Papers.arxiv_2308_15375.isUnit_scaledNbteTimeMatrix_add_transportMatrix`,
  `Papers.arxiv_2308_15375.isUnit_scaledNbteTimeMatrix_add_transportMatrix_rect`,
  `Papers.arxiv_2308_15375.pgTestMatrix_scaled_eq_mul`,
  `Papers.arxiv_2308_15375.qNormSq_scaledNbteResidual_eq_transformed`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_scaled_iff_transformedWeight`,
  `Papers.arxiv_2308_15375.existsUnique_projectedScaledNBTE`,
  `Papers.arxiv_2308_15375.existsUnique_projectedScaledNBTE_rect`.
- Coupled scaled ROM & FOM–ROM reproduction:
  `Papers.arxiv_2308_15375.SatisfiesScaledROMTimeStep`,
  `Papers.arxiv_2308_15375.scaledRom_reproduces_fom_of_mem_podRange`,
  `Papers.arxiv_2308_15375.SatisfiesScaledROMTimeStepWithPhi`,
  `Papers.arxiv_2308_15375.satisfiesScaledROMTimeStepWithPhi_eq_consistent`,
  `Papers.arxiv_2308_15375.scaledRomWithPhi_reproduces_fom_of_mem_podRange`.
- Non-degenerate $2 \times 2$ witness:
  `Papers.arxiv_2308_15375.exists_nontrivial_scaledROM_rect`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 5 (lines 844–856): opacity-scaled
    discrete NBTE system obtained by left-multiplying Eq. (60) by `1 / \varkappa_{g,i}^n`.
  - Section 6 (lines 987–1084): Petrov–Galerkin projection of the
    opacity-scaled NBTE and independent-grid zeroth-moment normalization `\boldsymbol{\phi}_{ho}`.
  - Section 8 (lines 1181–1205): POD closure expansions and exact reproduction
    of discrete Eddington tensors and boundary factors on `\mathrm{range}(\mathbf{U}_k)`.

## Source notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15375

open scoped InnerProductSpace Matrix

/-! ### 1. Opacity-Scaled NBTE System and Petrov–Galerkin Projection -/

section OpacityScaledNBTE

variable {G M X C : ℕ}

/-- Diagonal cellwise opacity scaling matrix `\mathrm{diag}(1 / \varkappa_{g,i}^n)` matching
Eq. (66) (Section 5, lines 844–856). -/
noncomputable def opacityScaleMatrix (κ : Fin G → Fin X → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  Matrix.diagonal fun p ↦ (κ p.1 p.2.2.1)⁻¹

theorem opacityScaleMatrix_def (κ : Fin G → Fin X → ℝ) :
    opacityScaleMatrix (M := M) (C := C) κ = Matrix.diagonal fun p ↦ (κ p.1 p.2.2.1)⁻¹ := by rfl

@[simp, grind =]
theorem opacityScaleMatrix_mulVec (κ : Fin G → Fin X → ℝ)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    (opacityScaleMatrix (M := M) (C := C) κ *ᵥ v) p = (κ p.1 p.2.2.1)⁻¹ * v p := by
  simp [opacityScaleMatrix, Matrix.mulVec_diagonal]

theorem isUnit_opacityScaleMatrix {κ : Fin G → Fin X → ℝ} (hκ : ∀ g i, κ g i ≠ 0) :
    IsUnit (opacityScaleMatrix (M := M) (C := C) κ) :=
  Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr fun p ↦ isUnit_iff_ne_zero.mpr (inv_ne_zero (hκ p.1 p.2.2.1)))

/-- Positivity preservation of the opacity-transformed SPD weight metric
`(opacityScaleMatrix κ)ᵀ * W * opacityScaleMatrix κ`. -/
theorem posDef_opacityScaleMatrix_conj
    {W : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ}
    (hW : W.PosDef) {κ : Fin G → Fin X → ℝ} (hκ : ∀ g i, κ g i ≠ 0) :
    ((opacityScaleMatrix (M := M) (C := C) κ)ᵀ * W *
      opacityScaleMatrix (M := M) (C := C) κ).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hW.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_opacityScaleMatrix hκ))

/-- Opacity-scaled NBTE current-step time matrix `S_κ * \mathcal{T}_h^n`. -/
noncomputable def scaledNbteTimeMatrix (mesh : CornerCellMesh X C) (c dt : ℝ)
    (κ : Fin G → Fin X → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  opacityScaleMatrix (M := M) (C := C) κ * scbTimeMatrix mesh c dt

theorem scaledNbteTimeMatrix_def (mesh : CornerCellMesh X C) (c dt : ℝ) (κ : Fin G → Fin X → ℝ) :
    scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ =
      opacityScaleMatrix (M := M) (C := C) κ * scbTimeMatrix mesh c dt := by rfl

@[simp, grind =]
theorem scaledNbteTimeMatrix_mulVec (mesh : CornerCellMesh X C) (c dt : ℝ)
    (κ : Fin G → Fin X → ℝ) (v : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (p : Fin G × Fin M × Fin X × Fin C) :
    (scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ *ᵥ v) p =
      (mesh.area p.2.2.1 p.2.2.2 / (c * dt * κ p.1 p.2.2.1)) * v p := by
  rw [scaledNbteTimeMatrix_def, ← Matrix.mulVec_mulVec, opacityScaleMatrix_mulVec,
    scbTimeMatrix_mulVec]; ring

/-- Opacity-scaled NBTE previous-step time matrix `S_κ * \bar{\mathcal{T}}_h^n`. -/
noncomputable def scaledNbteTimePrevMatrix (mesh : CornerCellMesh X C) (c dt : ℝ)
    (κ φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  opacityScaleMatrix (M := M) (C := C) κ * nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr

theorem scaledNbteTimePrevMatrix_def (mesh : CornerCellMesh X C) (c dt : ℝ)
    (κ φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ) :
    scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ φ_cell_prev φ_cell_curr =
      opacityScaleMatrix (M := M) (C := C) κ *
        nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr := by rfl

@[simp, grind =]
theorem scaledNbteTimePrevMatrix_mulVec (mesh : CornerCellMesh X C) (c dt : ℝ)
    (κ φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    (scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ φ_cell_prev φ_cell_curr *ᵥ v) p =
      (mesh.area p.2.2.1 p.2.2.2 / (c * dt * κ p.1 p.2.2.1)) *
        (φ_cell_prev p.1 p.2.2.1 / φ_cell_curr p.1 p.2.2.1) * v p := by
  rw [scaledNbteTimePrevMatrix_def, ← Matrix.mulVec_mulVec, opacityScaleMatrix_mulVec,
    nbteTimePrevMatrix_mulVec]; ring

/-- Opacity-scaled NBTE transport operator matrix `S_κ * \bar{\mathcal{L}}_h`. -/
noncomputable def scaledNbteTransportMatrix (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell_curr : Fin G → Fin X → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  opacityScaleMatrix (M := M) (C := C) κ * nbteTransportMatrix mesh Ω₂ κ φ_cell_curr

theorem scaledNbteTransportMatrix_def (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell_curr : Fin G → Fin X → ℝ) :
    scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr =
      opacityScaleMatrix (M := M) (C := C) κ * nbteTransportMatrix mesh Ω₂ κ φ_cell_curr := by rfl

@[simp, grind =]
theorem scaledNbteTransportMatrix_mulVec (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell_curr : Fin G → Fin X → ℝ)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    (scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr *ᵥ v) p =
      (κ p.1 p.2.2.1)⁻¹ * (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr *ᵥ v) p := by
  rw [scaledNbteTransportMatrix_def mesh, ← Matrix.mulVec_mulVec, opacityScaleMatrix_mulVec]

/-- Opacity-scaled NBTE right-hand side source vector `S_κ *ᵥ \bar{\mathbf{Q}}_h^n`. -/
noncomputable def scaledNbteSourceVec (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ) :
    (Fin G × Fin M × Fin X × Fin C) → ℝ :=
  opacityScaleMatrix (M := M) (C := C) κ *ᵥ
    nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus

theorem scaledNbteSourceVec_def (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ) :
    scaledNbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus =
      opacityScaleMatrix (M := M) (C := C) κ *ᵥ
        nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus := by rfl

@[simp, grind =]
theorem scaledNbteSourceVec_apply (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    scaledNbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus p =
      (κ p.1 p.2.2.1)⁻¹ *
        nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus p := by
  rw [scaledNbteSourceVec_def mesh, opacityScaleMatrix_mulVec]

/-- Opacity-scaled discrete NBTE residual vector corresponding to Eq. (66). -/
noncomputable def scaledNbteResidual (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    (Fin G × Fin M × Fin X × Fin C) → ℝ :=
  nbteResidual (scaledNbteTimeMatrix mesh c dt κ)
    (scaledNbteTimePrevMatrix mesh c dt κ φ_cell_prev φ_cell_curr)
    (scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr)
    (scaledNbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus)
    Ibar_prev Ibar_curr

theorem scaledNbteResidual_def (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus
        Ibar_prev Ibar_curr =
      nbteResidual (scaledNbteTimeMatrix mesh c dt κ)
        (scaledNbteTimePrevMatrix mesh c dt κ φ_cell_prev φ_cell_curr)
        (scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr)
        (scaledNbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus)
        Ibar_prev Ibar_curr := by rfl

/-- Exact scaling identity relating `scaledNbteResidual` to `opacityScaleMatrix κ *ᵥ
nbteResidual ...`. -/
theorem scaledNbteResidual_eq_mulVec (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus
        Ibar_prev Ibar_curr =
      opacityScaleMatrix (M := M) (C := C) κ *ᵥ
        nbteResidual (scbTimeMatrix mesh c dt)
          (nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr)
          (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr)
          (nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus)
          Ibar_prev Ibar_curr := by
  ext p
  simp only [scaledNbteResidual_def, nbteResidual_apply, scaledNbteTimeMatrix_mulVec,
    scaledNbteTimePrevMatrix_mulVec, scaledNbteTransportMatrix_mulVec, scaledNbteSourceVec_apply,
    opacityScaleMatrix_mulVec, scbTimeMatrix_mulVec, nbteTimePrevMatrix_mulVec]
  ring

/-- Full phase-space cornerwise opacity-scaled normalized SCB scheme (Eq. (66) with
Eq. (61)). -/
def SatisfiesScaledNormSCBScheme (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) : Prop :=
  ∀ g m i α,
    SatisfiesScaledNormSCBCornerEq mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
      (fun g m i α ↦ Ibar_prev (g, m, i, α)) (fun g m i α ↦ Ibar_curr (g, m, i, α))
      (normSCBUpstreamPlus mesh Ω₂ φ_cell_curr φ_face I_inPlus Ibar_curr)
      (normSCBUpstreamMinus mesh Ω₂ φ_cell_curr φ_face I_inMinus Ibar_curr)
      (scbInternalHalfPlus mesh Ibar_curr) (scbInternalHalfMinus mesh Ibar_curr) g m i α

/-- **Vanishing of `scaledNbteResidual` is equivalent to `SatisfiesScaledNormSCBScheme`**
(Eq. (66)) for every everywhere-nonzero face-moment normalization `φ_face`,
whenever `κ g i ≠ 0` and `φ_cell_curr g i ≠ 0`. -/
theorem scaledNbteResidual_eq_zero_iff_satisfiesScaledNormSCB (mesh : CornerCellMesh X C)
    (c dt : ℝ) (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2))
    (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (hκ : ∀ g i, κ g i ≠ 0) (hφ : ∀ g i, φ_cell_curr g i ≠ 0)
    (hφf : ∀ g i α, φ_face g i α ≠ 0) :
    scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus
        Ibar_prev Ibar_curr = 0 ↔
      SatisfiesScaledNormSCBScheme mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
        φ_face I_inPlus I_inMinus Ibar_prev Ibar_curr := by
  have hunit : IsUnit (opacityScaleMatrix (M := M) (C := C) κ) := isUnit_opacityScaleMatrix hκ
  rw [scaledNbteResidual_eq_mulVec, ← Matrix.mulVec_zero (opacityScaleMatrix (M := M) (C := C) κ),
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit).eq_iff, nbteResidual_scb_eq_zero_iff,
    ← satisfiesNormSCBScheme_iff_satisfiesDiscreteNBTEOp mesh c dt Ω₂ κ B_bar φ_cell_prev
      φ_cell_curr φ_face I_inPlus I_inMinus Ibar_prev Ibar_curr hφ hφf,
    satisfiesNormSCBScheme_iff, SatisfiesScaledNormSCBScheme]
  exact forall₄_congr fun g m i α ↦
    (satisfiesScaledNormSCBCornerEq_iff mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
      φ_face _ _ _ _ _ _ g m i α (hκ g i)).symm

/-- **Unconditional Invertibility of the Opacity-Scaled NBTE Operator** on any well-formed
conforming polygonal mesh (`0 < c`, `0 < dt`, `0 < κ g i`, `φ_cell_curr g i ≠ 0`). -/
theorem isUnit_scaledNbteTimeMatrix_add_transportMatrix
    (mesh : CornerCellMesh X C) (hw_mesh : mesh.IsWellFormed)
    (hconf : mesh.HasConformingInterfaces) {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) (hκ : ∀ g i, 0 < κ g i)
    (φ_cell_curr : Fin G → Fin X → ℝ) (hφ : ∀ g i, φ_cell_curr g i ≠ 0) :
    IsUnit (scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ +
      scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr) := by
  have hfac : scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ +
      scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr =
      opacityScaleMatrix (M := M) (C := C) κ *
        (scbTimeMatrix (G := G) (M :=
          M) mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell_curr) := by
    rw [scaledNbteTimeMatrix_def, scaledNbteTransportMatrix_def, Matrix.mul_add]
  rw [hfac]
  exact (isUnit_opacityScaleMatrix fun g i ↦ (hκ g i).ne').mul
    (isUnit_scbTimeMatrix_add_nbteTransportMatrix mesh hw_mesh hconf hc hdt Ω₂
      κ (fun g i ↦ (hκ g i).le) φ_cell_curr hφ)

/-- **Unconditional Invertibility of the Opacity-Scaled NBTE Operator on $N_x \times N_y$
Rectangular Meshes**. -/
theorem isUnit_scaledNbteTimeMatrix_add_transportMatrix_rect (Nx Ny : ℕ) {dx dy c dt : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin (Nx * Ny) → ℝ)
    (hκ : ∀ g i, 0 < κ g i) (φ_cell_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (hφ : ∀ g i, φ_cell_curr g i ≠ 0) :
    IsUnit (scaledNbteTimeMatrix (G := G) (M := M) (rectCornerCellMesh Nx Ny dx dy) c dt κ +
      scaledNbteTransportMatrix (rectCornerCellMesh Nx Ny dx dy) Ω₂ κ φ_cell_curr) :=
  isUnit_scaledNbteTimeMatrix_add_transportMatrix (rectCornerCellMesh Nx Ny dx dy)
    (isWellFormed_rectCornerCellMesh Nx Ny hdx hdy)
    (hasConformingInterfaces_rectCornerCellMesh Nx Ny dx dy) hc hdt Ω₂ κ hκ φ_cell_curr hφ

/-- Factorization of the opacity-scaled Petrov–Galerkin test basis matrix:
`pgTestMatrix T_scaled Lbar_scaled U_k = opacityScaleMatrix κ * pgTestMatrix T_h Lbar_h U_k`. -/
theorem pgTestMatrix_scaled_eq_mul {k : ℕ} (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell_curr : Fin G → Fin X → ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) :
    pgTestMatrix (scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ)
        (scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr) U_k =
      opacityScaleMatrix (M := M) (C := C) κ *
        pgTestMatrix (scbTimeMatrix (G := G) (M := M) mesh c dt)
          (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr) U_k := by
  rw [pgTestMatrix_def, pgTestMatrix_def, scaledNbteTimeMatrix_def, scaledNbteTransportMatrix_def,
    ← Matrix.mul_add, Matrix.mul_assoc]

/-- Identity equating the `W`-norm of `scaledNbteResidual` with the transformed `W_κ`-norm of the
unscaled `nbteResidual`, where `W_κ = (opacityScaleMatrix κ)ᵀ * W * opacityScaleMatrix κ`. -/
theorem qNormSq_scaledNbteResidual_eq_transformed
    (W : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ)
    (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev v : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    Matrix.qNormSq W
        (scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
          I_inPlus I_inMinus Ibar_prev v) =
      Matrix.qNormSq
        ((opacityScaleMatrix (M := M) (C := C) κ)ᵀ * W * opacityScaleMatrix (M := M) (C := C) κ)
        (nbteResidual (scbTimeMatrix mesh c dt)
          (nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr)
          (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr)
          (nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus) Ibar_prev v) := by
  rw [scaledNbteResidual_eq_mulVec, Matrix.qNormSq_def, Matrix.qNormSq_def, Matrix.qInner_def,
    Matrix.qInner_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Equivalence between projected opacity-scaled NBTE in metric `W` and projected unscaled NBTE in
the opacity-weighted SPD metric `W_κ = (opacityScaleMatrix κ)ᵀ * W * opacityScaleMatrix κ`. -/
theorem satisfiesProjectedNBTE_scaled_iff_transformedWeight {k : ℕ}
    (W : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ)
    (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ : Fin k → ℝ) :
    let T_sc := scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ
    let Tbar_sc := scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ φ_cell_prev φ_cell_curr
    let Lbar_sc := scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr
    let Qbar_sc := scaledNbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
    let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
    let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
    let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
    let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
    let W_κ := (opacityScaleMatrix (M := M) (C := C) κ)ᵀ * W *
      opacityScaleMatrix (M := M) (C := C) κ
    SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k)
        T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ ↔
      SatisfiesProjectedNBTE W_κ (pgTestMatrix T_h Lbar_h U_k)
        T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ := by
  intro T_sc Tbar_sc Lbar_sc Qbar_sc T_h Tbar_h Lbar_h Qbar_h W_κ
  rw [satisfiesProjectedNBTE_iff, satisfiesProjectedNBTE_iff]
  have hvec : ((pgTestMatrix T_sc Lbar_sc U_k)ᵀ * W) *ᵥ
      nbteResidual T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev (U_k *ᵥ Λ) =
      ((pgTestMatrix T_h Lbar_h U_k)ᵀ * W_κ) *ᵥ
        nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ) := by
    have hres : nbteResidual T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev (U_k *ᵥ Λ) =
        opacityScaleMatrix (M := M) (C := C) κ *ᵥ
          nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ) :=
      scaledNbteResidual_eq_mulVec mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
        I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ)
    rw [pgTestMatrix_scaled_eq_mul, hres, Matrix.transpose_mul, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [hvec]

/-- **Well-Posedness and Transformed SPD Optimality of the Opacity-Scaled Projected NBTE**: on any
well-formed conforming mesh with `0 < c`, `0 < dt`, `0 < κ g i`, and `φ_cell_curr g i ≠ 0`, the
opacity-scaled projected NBTE admits a unique solution `Λ` minimizing both the `W`-norm of the
scaled residual and the transformed `W_κ`-norm (`W_κ = (opacityScaleMatrix κ)ᵀ * W *
opacityScaleMatrix κ`) of the unscaled NBTE residual. -/
theorem existsUnique_projectedScaledNBTE {G M X C k : ℕ}
    (mesh : CornerCellMesh X C) (hw_mesh : mesh.IsWellFormed)
    (hconf : mesh.HasConformingInterfaces)
    {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) (hκ : ∀ g i, 0 < κ g i)
    (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ) (hφ : ∀ g i, φ_cell_curr g i ≠ 0)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    {W : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ}
    (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k) :
    (let T_sc := scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ
      let Tbar_sc := scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ φ_cell_prev φ_cell_curr
      let Lbar_sc := scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_sc := scaledNbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let Ψ_sc := pgTestMatrix T_sc Lbar_sc U_k
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let W_κ := (opacityScaleMatrix (M := M) (C := C) κ)ᵀ * W *
        opacityScaleMatrix (M := M) (C := C) κ
      W_κ.PosDef ∧ (pgReducedMatrix W Ψ_sc T_sc Lbar_sc U_k).PosDef ∧
        IsUnit (pgReducedMatrix W Ψ_sc T_sc Lbar_sc U_k) ∧
        ∃! Λ : Fin k → ℝ,
          SatisfiesProjectedNBTE W Ψ_sc T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ ∧
          (∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W
                (scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
                  I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W
                (scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
                  I_inPlus I_inMinus Ibar_prev (U_k *ᵥ ζ))) ∧
          (∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W_κ
                (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W_κ
                (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ)))) := by
  intro T_sc Tbar_sc Lbar_sc Qbar_sc Ψ_sc T_h Tbar_h Lbar_h Qbar_h W_κ
  have hW_κ : W_κ.PosDef := posDef_opacityScaleMatrix_conj hW fun g i ↦ (hκ g i).ne'
  have hTL_sc : IsUnit (T_sc + Lbar_sc) :=
    isUnit_scaledNbteTimeMatrix_add_transportMatrix mesh hw_mesh hconf hc hdt Ω₂ κ hκ
      φ_cell_curr hφ
  have hGpd : (pgReducedMatrix W Ψ_sc T_sc Lbar_sc U_k).PosDef :=
    posDef_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL_sc hU
  obtain ⟨Λ₀, hΛ₀, huniq⟩ :=
    existsUnique_satisfiesProjectedNBTE Tbar_sc Qbar_sc Ibar_prev hW hTL_sc hU
  have hmin_sc : ∀ ζ : Fin k → ℝ,
      Matrix.qNormSq W
          (scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
            I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ₀)) ≤
        Matrix.qNormSq W
          (scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
            I_inPlus I_inMinus Ibar_prev (U_k *ᵥ ζ)) :=
    (satisfiesProjectedNBTE_iff_forall_qNormSq_le hW T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k
      Λ₀).mp hΛ₀
  have hmin_tr : ∀ ζ : Fin k → ℝ,
      Matrix.qNormSq W_κ (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ₀)) ≤
        Matrix.qNormSq W_κ (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ)) := by
    intro ζ
    rw [← qNormSq_scaledNbteResidual_eq_transformed, ← qNormSq_scaledNbteResidual_eq_transformed]
    exact hmin_sc ζ
  exact ⟨hW_κ, hGpd, hGpd.isUnit, Λ₀, ⟨hΛ₀, hmin_sc, hmin_tr⟩, fun Λ hΛ ↦ huniq Λ hΛ.1⟩

/-- **Rectangular $N_x \times N_y$ Opacity-Scaled Projected NBTE Well-Posedness**: specializes
`existsUnique_projectedScaledNBTE` to `rectCornerCellMesh Nx Ny dx dy`. -/
theorem existsUnique_projectedScaledNBTE_rect {G M Nx Ny k : ℕ}
    {dx dy c dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin (Nx * Ny) → ℝ)
    (hκ : ∀ g i, 0 < κ g i) (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (hφ : ∀ g i, φ_cell_curr g i ≠ 0)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ}
    (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k) :
    (let mesh : CornerCellMesh (Nx * Ny) 4 := rectCornerCellMesh Nx Ny dx dy
      let T_sc := scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ
      let Tbar_sc := scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ
        φ_cell_prev φ_cell_curr
      let Lbar_sc := scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_sc := scaledNbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let Ψ_sc := pgTestMatrix T_sc Lbar_sc U_k
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let W_κ := (opacityScaleMatrix (M := M) (C := 4) κ)ᵀ * W *
        opacityScaleMatrix (M := M) (C := 4) κ
      W_κ.PosDef ∧ (pgReducedMatrix W Ψ_sc T_sc Lbar_sc U_k).PosDef ∧
        IsUnit (pgReducedMatrix W Ψ_sc T_sc Lbar_sc U_k) ∧
        ∃! Λ : Fin k → ℝ,
          SatisfiesProjectedNBTE W Ψ_sc T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ ∧
          (∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W
                (scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
                  I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W
                (scaledNbteResidual mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
                  I_inPlus I_inMinus Ibar_prev (U_k *ᵥ ζ))) ∧
          (∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W_κ
                (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W_κ
                (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ)))) :=
  existsUnique_projectedScaledNBTE (rectCornerCellMesh Nx Ny dx dy)
    (isWellFormed_rectCornerCellMesh Nx Ny hdx hdy)
    (hasConformingInterfaces_rectCornerCellMesh Nx Ny dx dy)
    hc hdt Ω₂ κ hκ B_bar φ_cell_prev φ_cell_curr hφ I_inPlus I_inMinus Ibar_prev hW hU

/-- Full coupled opacity-scaled discrete ROM time-step hierarchy on a 2D `Nx × Ny` rectangular
`4`-corner SCB/FV grid (Eq. (66) + Eq. (97)–Eq. (104)). -/
structure SatisfiesScaledROMTimeStep {G M Nx Ny k : ℕ} (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (Λ : Fin k → ℝ) : Prop where
  /-- Opacity-scaled Petrov–Galerkin projected NBTE evaluated at `T_curr` and `c E_fv`. -/
  scaled_nbte_proj :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let φ_cell_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
    let φ_cell_curr := fun g i ↦ c * (U_fv_curr g i).energyCell
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_sc := scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ
    let Tbar_sc := scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ φ_cell_prev φ_cell_curr
    let Lbar_sc := scaledNbteTransportMatrix mesh Ω₂ κ φ_cell_curr
    let Qbar_sc :=
      scaledNbteSourceVec mesh Ω₂ κ (normCellPlanck φ_cell_curr B) φ_cell_curr I_inPlus I_inMinus
    SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k) T_sc Tbar_sc Lbar_sc Qbar_sc
      Ibar_prev U_k Λ
  /-- Coupled low-order 2D FV multilevel system closed by POD Eddington & boundary expansions. -/
  lowOrder :
    SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε

/-- **Exact FOM–ROM Consistency and Uniqueness for the Opacity-Scaled ROM on `range(U_k)`**:
when a FOM solution `Ibar_curr` lies in the column space of a `W`-orthonormal basis `U_k`
(`Ibar_curr = U_k *ᵥ Λ`) with `W.PosDef` and invertible opacity-scaled NBTE operator
`T_sc + Lbar_sc`, `Λ` is the unique opacity-scaled ROM solution, gives zero opacity-scaled NBTE
residual, and reproduces the exact discrete Eddington tensor and boundary factor. -/
theorem scaledRom_reproduces_fom_of_mem_podRange {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) {c aR dt dx dy : ℝ} {w : Fin M → ℝ}
    {Ω : Fin M → EuclideanSpace ℝ (Fin 3)} (nΓ : Fin (Nx * Ny) → Fin 4 → EuclideanSpace ℝ (Fin 3))
    {κ_fn B_fn : Fin G → ℝ → ℝ}
    {I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ}
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ}
    (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k)
    {Ibar_prev Ibar_curr : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ}
    {T_prev T_curr : Fin (Nx * Ny) → ℝ} {ε : ℝ → ℝ}
    {U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns}
    (hTL_sc : IsUnit (scaledNbteTimeMatrix (G := G) (M := M) mesh c dt
      (fun g i ↦ κ_fn g (T_curr i)) +
      scaledNbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (T_curr i)) (fun g i ↦ c * (U_fv_curr g i).energyCell)))
    (hfom : SatisfiesFOMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus
      Ibar_prev Ibar_curr T_prev T_curr ε U_fv_prev U_fv_curr)
    {Λ : Fin k → ℝ} (hmem : Ibar_curr = U_k *ᵥ Λ) :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let φ_prev := fun g i ↦ c * (U_fv_prev g i).energyCell
    let φ_curr := fun g i ↦ c * (U_fv_curr g i).energyCell
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_sc := scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ
    let Tbar_sc := scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ φ_prev φ_curr
    let Lbar_sc := scaledNbteTransportMatrix mesh Ω₂ κ φ_curr
    let Qbar_sc :=
      scaledNbteSourceVec mesh Ω₂ κ (normCellPlanck φ_curr B) φ_curr I_inPlus I_inMinus
    SatisfiesScaledROMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev T_prev T_curr ε U_fv_prev U_fv_curr Λ ∧
      scaledNbteResidual mesh c dt Ω₂ κ (normCellPlanck φ_curr B) φ_prev φ_curr
        I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ) = 0 ∧
      (∀ g i α, podEddingtonExpansion w Ω U_k Λ g i α =
        discreteEddingtonOp w Ω Ibar_curr g i α) ∧
      (∀ g i α, podBoundaryExpansion w Ω nΓ U_k Λ g i α =
        discreteBoundaryFactorOp w Ω nΓ Ibar_curr g i α) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k)
          T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ' → Λ' = Λ) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesScaledROMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
          Ibar_prev T_prev T_curr ε U_fv_prev U_fv_curr Λ' → Λ' = Λ) := by
  intro κ B φ_prev φ_curr Ω₂ T_sc Tbar_sc Lbar_sc Qbar_sc
  have hres0_unsc :
      nbteResidual (scbTimeMatrix (G := G) (M := M) mesh c dt)
        (nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_prev φ_curr)
        (nbteTransportMatrix mesh Ω₂ κ φ_curr)
        (nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_curr B) φ_curr I_inPlus I_inMinus)
        Ibar_prev (U_k *ᵥ Λ) = 0 := by
    rw [← hmem, nbteResidual_scb_eq_zero_iff]; exact hfom.nbte_fom
  have hres0_sc :
      scaledNbteResidual mesh c dt Ω₂ κ (normCellPlanck φ_curr B) φ_prev φ_curr
        I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ) = 0 := by
    rw [scaledNbteResidual_eq_mulVec, hres0_unsc, Matrix.mulVec_zero]
  have hproj : SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k)
      T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ := by
    rw [satisfiesProjectedNBTE_iff]
    change ((pgTestMatrix T_sc Lbar_sc U_k)ᵀ * W) *ᵥ
      scaledNbteResidual mesh c dt Ω₂ κ (normCellPlanck φ_curr B) φ_prev φ_curr
        I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ) = 0
    rw [hres0_sc, Matrix.mulVec_zero]
  have hlo : SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε := by
    have hed_eq :
        fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α) =
          fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α) :=
      congrArg fvEddingtonGridOfCorner
        (funext fun g ↦ funext fun i ↦ funext fun α ↦
          (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).1)
    have hbf_eq := fvBoundaryGridOfPod_eq_fvBoundaryGridOfHo_of_mem_range w Ω U_k hmem
    rw [hed_eq, hbf_eq]
    exact hfom.lowOrder
  have huniq_proj : ∀ Λ' : Fin k → ℝ,
      SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k)
        T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ' → Λ' = Λ := fun Λ' hΛ' ↦
    ((existsUnique_satisfiesProjectedNBTE Tbar_sc Qbar_sc Ibar_prev hW hTL_sc hU).unique hΛ' hproj)
  refine ⟨⟨hproj, hlo⟩, hres0_sc,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).1,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).2,
    huniq_proj, fun Λ' hΛ' ↦ huniq_proj Λ' hΛ'.scaled_nbte_proj⟩

/-- Coupled opacity-scaled discrete ROM time-step hierarchy with independent-grid zeroth-moment
normalization `\boldsymbol{\phi}_{ho}` (`φ_nbte_prev`, `φ_nbte_curr`, Section 6, lines 1062–1084)
in the opacity-scaled NBTE and low-order FV unknowns `(U_fv_prev, U_fv_curr)` in the
multigroup/grey LOQD + MEB system. -/
structure SatisfiesScaledROMTimeStepWithPhi {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4)
    (c aR dt dx dy : ℝ) (w : Fin M → ℝ) (Ω : Fin M → EuclideanSpace ℝ (Fin 3))
    (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (φ_nbte_prev φ_nbte_curr : Fin G → Fin (Nx * Ny) → ℝ)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (Λ : Fin k → ℝ) : Prop where
  /-- Opacity-scaled Petrov–Galerkin projected NBTE normalized by `φ_nbte_prev`, `φ_nbte_curr` and
  evaluated at `T_curr`. -/
  scaled_nbte_proj :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_sc := scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ
    let Tbar_sc := scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ
      φ_nbte_prev φ_nbte_curr
    let Lbar_sc := scaledNbteTransportMatrix mesh Ω₂ κ φ_nbte_curr
    let Qbar_sc := scaledNbteSourceVec mesh Ω₂ κ (normCellPlanck φ_nbte_curr B)
      φ_nbte_curr I_inPlus I_inMinus
    SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k) T_sc Tbar_sc Lbar_sc Qbar_sc
      Ibar_prev U_k Λ
  /-- Coupled low-order 2D FV multilevel system closed by POD Eddington & boundary expansions. -/
  lowOrder :
    SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε

/-- **Consistent-Grid Reduction (`\boldsymbol{\phi}_{ho} = \boldsymbol{\phi}_{lo}`) for the
Opacity-Scaled ROM**: when the NBTE normalization moments equal `c * (U_fv_prev g i).energyCell`
and `c * (U_fv_curr g i).energyCell`, `SatisfiesScaledROMTimeStepWithPhi` coincides with
`SatisfiesScaledROMTimeStep`. -/
theorem satisfiesScaledROMTimeStepWithPhi_eq_consistent {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) (c aR dt dx dy : ℝ) (w : Fin M → ℝ)
    (Ω : Fin M → EuclideanSpace ℝ (Fin 3)) (κ_fn B_fn : Fin G → ℝ → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ)
    (W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ)
    (T_prev T_curr : Fin (Nx * Ny) → ℝ) (ε : ℝ → ℝ)
    (U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (Λ : Fin k → ℝ) :
    SatisfiesScaledROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev (fun g i ↦ c * (U_fv_prev g i).energyCell)
        (fun g i ↦ c * (U_fv_curr g i).energyCell)
        T_prev T_curr ε U_fv_prev U_fv_curr Λ ↔
      SatisfiesScaledROMTimeStep mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev T_prev T_curr ε U_fv_prev U_fv_curr Λ :=
  ⟨fun h ↦ ⟨h.scaled_nbte_proj, h.lowOrder⟩, fun h ↦ ⟨h.scaled_nbte_proj, h.lowOrder⟩⟩

/-- **Independent-Grid FOM–ROM Exactness and Uniqueness for the Opacity-Scaled ROM on
`range(U_k)`**: even when `c * (U_fv g i).energyCell` differs from `(φ_nbte_prev, φ_nbte_curr)`,
if the FOM satisfies the discrete NBTE with `(φ_nbte_prev, φ_nbte_curr)` and the low-order FV
hierarchy with `(U_fv_prev, U_fv_curr)`, and `Ibar_curr = U_k *ᵥ Λ`, then `Λ` is the unique
solution of `SatisfiesScaledROMTimeStepWithPhi`, gives zero opacity-scaled NBTE residual, and
reproduces the exact Eddington tensor and boundary factor. -/
theorem scaledRomWithPhi_reproduces_fom_of_mem_podRange {G M Nx Ny k : ℕ}
    (mesh : CornerCellMesh (Nx * Ny) 4) {c aR dt dx dy : ℝ} {w : Fin M → ℝ}
    {Ω : Fin M → EuclideanSpace ℝ (Fin 3)} (nΓ : Fin (Nx * Ny) → Fin 4 → EuclideanSpace ℝ (Fin 3))
    {κ_fn B_fn : Fin G → ℝ → ℝ}
    {I_inPlus I_inMinus : Fin G → Fin M → Fin (Nx * Ny) → Fin 4 → ℝ}
    {W : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4)
      (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) ℝ}
    (hW : W.PosDef)
    {U_k : Matrix (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) (Fin k) ℝ}
    (hU : Matrix.IsQOrthonormal W U_k)
    {Ibar_prev Ibar_curr : (Fin G × Fin M × Fin (Nx * Ny) × Fin 4) → ℝ}
    {φ_nbte_prev φ_nbte_curr : Fin G → Fin (Nx * Ny) → ℝ}
    {T_prev T_curr : Fin (Nx * Ny) → ℝ} {ε : ℝ → ℝ}
    {U_fv_prev U_fv_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns}
    (hTL_sc : IsUnit (scaledNbteTimeMatrix (G := G) (M := M) mesh c dt
      (fun g i ↦ κ_fn g (T_curr i)) +
      scaledNbteTransportMatrix mesh (fun m ↦ projDir2D (Ω m))
        (fun g i ↦ κ_fn g (T_curr i)) φ_nbte_curr))
    (hfom_nbte : SatisfiesDiscreteNBTEOp mesh c dt (fun m ↦ projDir2D (Ω m))
      (fun g i ↦ κ_fn g (T_curr i))
      (normCellPlanck φ_nbte_curr (fun g i ↦ B_fn g (T_curr i)))
      φ_nbte_prev φ_nbte_curr I_inPlus I_inMinus Ibar_prev Ibar_curr)
    (hfom_lo : SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α))
      (fvBoundaryGridOfHo w Ω Ibar_curr) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε)
    {Λ : Fin k → ℝ} (hmem : Ibar_curr = U_k *ᵥ Λ) :
    let κ := fun g i ↦ κ_fn g (T_curr i)
    let B := fun g i ↦ B_fn g (T_curr i)
    let Ω₂ := fun m ↦ projDir2D (Ω m)
    let T_sc := scaledNbteTimeMatrix (G := G) (M := M) mesh c dt κ
    let Tbar_sc := scaledNbteTimePrevMatrix (G := G) (M := M) mesh c dt κ
      φ_nbte_prev φ_nbte_curr
    let Lbar_sc := scaledNbteTransportMatrix mesh Ω₂ κ φ_nbte_curr
    let Qbar_sc := scaledNbteSourceVec mesh Ω₂ κ (normCellPlanck φ_nbte_curr B)
      φ_nbte_curr I_inPlus I_inMinus
    SatisfiesScaledROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus W U_k
        Ibar_prev φ_nbte_prev φ_nbte_curr T_prev T_curr ε U_fv_prev U_fv_curr Λ ∧
      scaledNbteResidual mesh c dt Ω₂ κ (normCellPlanck φ_nbte_curr B) φ_nbte_prev φ_nbte_curr
        I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ) = 0 ∧
      (∀ g i α, podEddingtonExpansion w Ω U_k Λ g i α =
        discreteEddingtonOp w Ω Ibar_curr g i α) ∧
      (∀ g i α, podBoundaryExpansion w Ω nΓ U_k Λ g i α =
        discreteBoundaryFactorOp w Ω nΓ Ibar_curr g i α) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k)
          T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ' → Λ' = Λ) ∧
      (∀ Λ' : Fin k → ℝ,
        SatisfiesScaledROMTimeStepWithPhi mesh c aR dt dx dy w Ω κ_fn B_fn I_inPlus I_inMinus
          W U_k Ibar_prev φ_nbte_prev φ_nbte_curr T_prev T_curr ε U_fv_prev U_fv_curr Λ' →
          Λ' = Λ) := by
  intro κ B Ω₂ T_sc Tbar_sc Lbar_sc Qbar_sc
  have hres0_unsc :
      nbteResidual (scbTimeMatrix (G := G) (M := M) mesh c dt)
        (nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_nbte_prev φ_nbte_curr)
        (nbteTransportMatrix mesh Ω₂ κ φ_nbte_curr)
        (nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_nbte_curr B) φ_nbte_curr I_inPlus I_inMinus)
        Ibar_prev (U_k *ᵥ Λ) = 0 := by
    rw [← hmem, nbteResidual_scb_eq_zero_iff]; exact hfom_nbte
  have hres0_sc :
      scaledNbteResidual mesh c dt Ω₂ κ (normCellPlanck φ_nbte_curr B) φ_nbte_prev φ_nbte_curr
        I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ) = 0 := by
    rw [scaledNbteResidual_eq_mulVec, hres0_unsc, Matrix.mulVec_zero]
  have hproj : SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k)
      T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ := by
    rw [satisfiesProjectedNBTE_iff]
    change ((pgTestMatrix T_sc Lbar_sc U_k)ᵀ * W) *ᵥ
      scaledNbteResidual mesh c dt Ω₂ κ (normCellPlanck φ_nbte_curr B) φ_nbte_prev φ_nbte_curr
        I_inPlus I_inMinus Ibar_prev (U_k *ᵥ Λ) = 0
    rw [hres0_sc, Matrix.mulVec_zero]
  have hlo : SatisfiesLowOrderFVStep c aR dt dx dy κ_fn B_fn U_fv_prev U_fv_curr
      (fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α))
      (fvBoundaryGridOfPod w Ω U_k Λ) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus)
      T_prev T_curr ε := by
    have hed_eq :
        fvEddingtonGridOfCorner (fun g i α ↦ podEddingtonExpansion w Ω U_k Λ g i α) =
          fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar_curr g i α) :=
      congrArg fvEddingtonGridOfCorner
        (funext fun g ↦ funext fun i ↦ funext fun α ↦
          (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).1)
    have hbf_eq := fvBoundaryGridOfPod_eq_fvBoundaryGridOfHo_of_mem_range w Ω U_k hmem
    rw [hed_eq, hbf_eq]
    exact hfom_lo
  have huniq_proj : ∀ Λ' : Fin k → ℝ,
      SatisfiesProjectedNBTE W (pgTestMatrix T_sc Lbar_sc U_k)
        T_sc Tbar_sc Lbar_sc Qbar_sc Ibar_prev U_k Λ' → Λ' = Λ := fun Λ' hΛ' ↦
    ((existsUnique_satisfiesProjectedNBTE Tbar_sc Qbar_sc Ibar_prev hW hTL_sc hU).unique hΛ' hproj)
  refine ⟨⟨hproj, hlo⟩, hres0_sc,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).1,
    fun g i α ↦ (podClosure_exact_of_mem_range w Ω nΓ U_k hmem g i α).2,
    huniq_proj, fun Λ' hΛ' ↦ huniq_proj Λ' hΛ'.scaled_nbte_proj⟩

end OpacityScaledNBTE

/-! ### 2. Non-Degenerate $2 \times 2$ Multi-Cell Scaled ROM Witness -/

section MultiCellScaledWitness

/-- **Non-degenerate $2 \times 2$ multi-cell opacity-scaled ROM witness**: on the conforming
$2 \times 2$ rectangular mesh `rectCornerCellMesh 2 2 (3 / 10) (3 / 10)` (`4` cells, `16` corners,
`16` interior interfaces) with `G = 2` frequency groups, `M = 4` discrete directions, distinct
positive opacities `κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0)`, nonzero zeroth-moment snapshot matrix `Φ`,
and a `W`-orthonormal rank-`1` POD basis `U_k`, there exists `Λ ≠ 0` solving `SatisfiesFOMTimeStep`,
`SatisfiesScaledROMTimeStep`, and `SatisfiesROMTimeStep` simultaneously with exact FOM–ROM
reproduction. -/
theorem exists_nontrivial_scaledROM_rect :
    ∃ (w : Fin 4 → ℝ) (Ω : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (nΓPlus nΓMinus : Fin (2 * 2) → Fin 4 → EuclideanSpace ℝ (Fin 3))
      (κ_fn B_fn : Fin 2 → ℝ → ℝ) (I_inPlus I_inMinus : Fin 2 → Fin 4 → Fin (2 * 2) → Fin 4 → ℝ)
      (Ibar : (Fin 2 × Fin 4 × Fin (2 * 2) × Fin 4) → ℝ) (T₀ : Fin (2 * 2) → ℝ) (ε : ℝ → ℝ)
      (U_k : Matrix (Fin 2 × Fin 4 × Fin (2 * 2) × Fin 4) (Fin 1) ℝ)
      (Φ : Matrix (Fin (2 * (2 * 2 + 12))) (Fin 1) ℝ)
      (U_fv : Fin 2 → Fin (2 * 2) → FVCellUnknowns) (Λ : Fin 1 → ℝ),
      let mesh := rectCornerCellMesh 2 2 (3 / 10) (3 / 10)
      let W := scbWeightMatrix 2 w mesh.area
      (∀ m, 0 < w m) ∧ (∑ m, w m = 4 * Real.pi) ∧ (∀ m, ‖Ω m‖ = 1) ∧
      κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0) ∧ B_fn 0 (T₀ 0) ≠ B_fn 1 (T₀ 0) ∧
      (∀ g i, 0 < κ_fn g (T₀ i)) ∧ (∀ p, 0 < Ibar p) ∧
      (∀ i α, ‖nΓPlus i α‖ = 1) ∧ (∀ i α, ‖nΓMinus i α‖ = 1) ∧ (∀ r n, 0 < Φ r n) ∧
      (∀ g i n, Φ (finProdFinEquiv (g, Fin.castAdd 12 i)) n = 1 * (U_fv g i).energyCell) ∧
      Matrix.IsQOrthonormal W U_k ∧ Λ ≠ 0 ∧ Ibar = U_k *ᵥ Λ ∧
      SatisfiesFOMTimeStep mesh 1 (4 * Real.pi) 1 (3 / 10) (3 / 10) w Ω κ_fn B_fn
        I_inPlus I_inMinus Ibar Ibar T₀ T₀ ε U_fv U_fv ∧
      SatisfiesScaledROMTimeStep mesh 1 (4 * Real.pi) 1 (3 / 10) (3 / 10) w Ω κ_fn B_fn
        I_inPlus I_inMinus W U_k Ibar T₀ T₀ ε U_fv U_fv Λ ∧
      SatisfiesROMTimeStep mesh 1 (4 * Real.pi) 1 (3 / 10) (3 / 10) w Ω κ_fn B_fn
        I_inPlus I_inMinus W U_k Ibar T₀ T₀ ε U_fv U_fv Λ ∧
      (∀ g i α, podEddingtonExpansion w Ω U_k Λ g i α =
        discreteEddingtonOp w Ω Ibar g i α) ∧
      (∀ g i α, podBoundaryExpansion w Ω nΓPlus U_k Λ g i α =
        discreteBoundaryFactorOp w Ω nΓPlus Ibar g i α) ∧
      (∀ g i α, podBoundaryExpansion w Ω nΓMinus U_k Λ g i α =
        discreteBoundaryFactorOp w Ω nΓMinus Ibar g i α) := by
  let c₀ : ℝ := (4 * Real.pi)⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hc₀ : 0 < c₀ := inv_pos.mpr h4pi
  have hdx : (0 : ℝ) < 3 / 10 := by norm_num
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let w : Fin 4 → ℝ := fun _ ↦ Real.pi
  let Ω : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e0, -e0, e1, -e1]
  let nΓPlus : Fin (2 * 2) → Fin 4 → EuclideanSpace ℝ (Fin 3) := rectNormalPlus3D
  let nΓMinus : Fin (2 * 2) → Fin 4 → EuclideanSpace ℝ (Fin 3) := rectNormalMinus3D
  let κ_fn : Fin 2 → ℝ → ℝ := fun g _ ↦ (g : ℝ) + 1
  let B_fn : Fin 2 → ℝ → ℝ := fun g θ ↦ (((g : ℝ) + 1) / 3) * θ ^ 4
  let T₀ : Fin (2 * 2) → ℝ := fun _ ↦ (3 : ℝ) ^ (1 / 4 : ℝ)
  have hT4 : ∀ i : Fin (2 * 2), T₀ i ^ 4 = 3 := fun _ ↦ by
    dsimp [T₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  let κ : Fin 2 → Fin (2 * 2) → ℝ := fun g i ↦ κ_fn g (T₀ i)
  let B : Fin 2 → Fin (2 * 2) → ℝ := fun g i ↦ B_fn g (T₀ i)
  have hB_eval : ∀ g i, B g i = (g : ℝ) + 1 := fun g i ↦ by
    dsimp [B, B_fn]; rw [hT4 i]; ring
  let φ : Fin 2 → Fin (2 * 2) → ℝ := fun g _ ↦ 4 * Real.pi * ((g : ℝ) + 1)
  let I_inPlus : Fin 2 → Fin 4 → Fin (2 * 2) → Fin 4 → ℝ := fun g _ _ _ ↦ (g : ℝ) + 1
  let I_inMinus : Fin 2 → Fin 4 → Fin (2 * 2) → Fin 4 → ℝ := fun g _ _ _ ↦ (g : ℝ) + 1
  let Ibar : (Fin 2 × Fin 4 × Fin (2 * 2) × Fin 4) → ℝ := fun _ ↦ c₀
  let ε : ℝ → ℝ := fun θ ↦ θ
  let dt_snap : Fin 1 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin (2 * 4 * (2 * 2) * 4)) (Fin 1) ℝ := fun _ _ ↦ c₀
  let edIso : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun μ ν : Fin 3 ↦ if μ = ν ∧ μ.1 < 2 then (1 / 2 : ℝ) else 0
  let U_fv : Fin 2 → Fin (2 * 2) → FVCellUnknowns := fun g _ ↦
    { energyCell := 4 * Real.pi * ((g : ℝ) + 1), energyL := 4 * Real.pi * ((g : ℝ) + 1),
      energyR := 4 * Real.pi * ((g : ℝ) + 1), energyB := 4 * Real.pi * ((g : ℝ) + 1),
      energyT := 4 * Real.pi * ((g : ℝ) + 1), fluxXL := 0, fluxXR := 0, fluxYB := 0, fluxYT := 0 }
  let φ_hist : Fin 1 → Fin (2 * (2 * 2 + 12)) → ℝ := fun _ r ↦
    4 * Real.pi * ((((finProdFinEquiv (m := 2) (n := 2 * 2 + 12)).symm r).1 : ℝ) + 1)
  let mesh := rectCornerCellMesh 2 2 (3 / 10) (3 / 10)
  have hw_mesh : mesh.IsWellFormed := isWellFormed_rectCornerCellMesh 2 2 hdx hdx
  have hw_pos : ∀ m : Fin 4, 0 < w m := fun _ ↦ hpi
  have hw_sum : ∑ m : Fin 4, w m = 4 * Real.pi := by simp [w]
  have hΩ_norm : ∀ m : Fin 4, ‖Ω m‖ = 1 := fun m ↦ by fin_cases m <;> simp [Ω, e0, e1]
  have hnΓPlus_norm : ∀ i : Fin (2 * 2), ∀ α : Fin 4, ‖nΓPlus i α‖ = 1 := fun _ α ↦ by
    fin_cases α
    · change ‖fvUnitX‖ = 1; rw [fvUnitX_def]; simp
    · change ‖fvUnitY‖ = 1; rw [fvUnitY_def]; simp
    · change ‖-fvUnitX‖ = 1; rw [fvUnitX_def]; simp
    · change ‖-fvUnitY‖ = 1; rw [fvUnitY_def]; simp
  have hnΓMinus_norm : ∀ i : Fin (2 * 2), ∀ α : Fin 4, ‖nΓMinus i α‖ = 1 := fun _ α ↦ by
    fin_cases α
    · change ‖-fvUnitY‖ = 1; rw [fvUnitY_def]; simp
    · change ‖fvUnitX‖ = 1; rw [fvUnitX_def]; simp
    · change ‖fvUnitY‖ = 1; rw [fvUnitY_def]; simp
    · change ‖-fvUnitX‖ = 1; rw [fvUnitX_def]; simp
  have hκ_ne : κ_fn 0 (T₀ 0) ≠ κ_fn 1 (T₀ 0) := by simp [κ_fn]
  have hB_ne : B_fn 0 (T₀ 0) ≠ B_fn 1 (T₀ 0) := by dsimp [B_fn]; rw [hT4 0]; norm_num
  have hκ_pos : ∀ g i, 0 < κ g i := fun g _ ↦ by fin_cases g <;> simp [κ, κ_fn]
  have hκ_nn : ∀ g i, 0 ≤ κ g i := fun g i ↦ (hκ_pos g i).le
  have hIbar_pos : ∀ p, 0 < Ibar p := fun _ ↦ hc₀
  let off := computeOfflineRom (G := 2) w mesh.area Ω nΓPlus nΓMinus dt_snap A φ_hist 0
  obtain ⟨hthin, hU_off_orth, _, hΦ_eq, _, _, _⟩ :=
    computeOfflineRom_spec (G := 2) hw_pos hw_mesh.area_pos Ω nΓPlus nΓMinus dt_snap A φ_hist 0
  have hrank1 : off.rank = 1 := by
    have hle1 : off.rank ≤ 1 := off.rank_le.trans (min_le_right _ _)
    have hpos1 : 0 < off.rank := by
      by_contra h0; have hrz : off.rank = 0 := Nat.eq_zero_of_not_pos h0
      have herr := podRelFrobErrorSq_minimalPodRank_le off.svd.s 0
      change podRelFrobErrorSq off.svd.s off.rank ≤ 0 ^ 2 at herr
      rw [hrz, zero_pow two_ne_zero] at herr
      have hAhat_eq := ((Matrix.CompactSVD.isCompactSVD_def off.svd
        (weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A)).mp
        ((Matrix.CompactSVD.isOrderedThinSVD_iff off.svd
          (weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A)).mp hthin).1).2.2.2
      have hnz : ∃ l, off.svd.s l ≠ 0 := by
        by_contra h_all; push Not at h_all
        have hAz : weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A = 0 := by
          rw [hAhat_eq, Matrix.CompactSVD.eval_def]
          have hdz : Matrix.diagonal off.svd.s = 0 := by
            ext a b; by_cases hab : a = b <;> simp [hab, h_all]
          rw [hdz, Matrix.mul_zero, Matrix.zero_mul]
        have hpos0 :
            0 < weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A 0 0 := by
          rw [weightedSnapshotMatrix_apply, scbWeightDiagFlat_apply, scbWeightDiag_apply]
          let p₀ := (phaseFinEquiv 2 4 (2 * 2) 4).symm 0
          exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (hw_pos p₀.2.1)
            (hw_mesh.area_pos p₀.2.2.1 p₀.2.2.2))) hc₀) (Real.sqrt_pos.mpr zero_lt_one)
        rw [hAz, Matrix.zero_apply] at hpos0; exact lt_irrefl 0 hpos0
      rw [podRelFrobErrorSq_zero hnz] at herr; linarith
    omega
  let U_k : Matrix (Fin 2 × Fin 4 × Fin (2 * 2) × Fin 4) (Fin 1) ℝ :=
    off.basis.submatrix id (finCongr hrank1.symm)
  let W := scbWeightMatrix 2 w mesh.area
  have hU_orth : Matrix.IsQOrthonormal W U_k := by
    rw [Matrix.isQOrthonormal_def] at hU_off_orth ⊢
    ext a b
    have h := congrFun (congrFun hU_off_orth (finCongr hrank1.symm a)) (finCongr hrank1.symm b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, finCongr_apply,
      Fin.cast_inj] at h
    simpa only [U_k, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, finCongr_apply] using h
  have hI_mem : ∃ Λ : Fin 1 → ℝ, Ibar = U_k *ᵥ Λ := by
    have hsvd := ((Matrix.CompactSVD.isOrderedThinSVD_iff off.svd
      (weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A)).mp hthin).1
    have hAhat_eq := ((Matrix.CompactSVD.isCompactSVD_def off.svd
      (weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A)).mp hsvd).2.2.2
    let Λ : Fin 1 → ℝ :=
      fun l ↦ (Matrix.diagonal off.svd.s * off.svd.Vᵀ)
        (Fin.castLE off.rank_le (finCongr hrank1.symm l)) 0
    refine ⟨Λ, ?_⟩
    ext idx
    let p := phaseFinEquiv 2 4 (2 * 2) 4 idx
    have hdx_pos : 0 < w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2 :=
      mul_pos (hw_pos idx.2.1) (hw_mesh.area_pos idx.2.2.1 idx.2.2.2)
    have hDU : ∑ l : Fin 1,
        off.svd.U p (Fin.castLE off.rank_le (finCongr hrank1.symm l)) * Λ l =
        weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A p 0 := by
      have hcol : weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A p 0 =
          ∑ q, off.svd.U p q * (Matrix.diagonal off.svd.s * off.svd.Vᵀ) q 0 := by
        rw [hAhat_eq, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, Matrix.mul_apply]
      rw [hcol]
      exact Finset.sum_bij (fun l _ ↦ Fin.castLE off.rank_le (finCongr hrank1.symm l))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ (finCongr hrank1.symm).injective (Fin.castLE_injective off.rank_le h))
        (fun q _ ↦ by
          have hq1 : q.1 < 1 := by omega
          exact ⟨⟨q.1, hq1⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hAhat_p : weightedSnapshotMatrix (scbWeightDiagFlat 2 w mesh.area) dt_snap A p 0 =
        Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2) * c₀ := by
      rw [weightedSnapshotMatrix_apply, scbWeightDiagFlat_phaseFinEquiv, scbWeightDiag_apply]
      simp [A, dt_snap]
    have hbasis_def : off.basis =
        scbPodBasisMatrix 2 w mesh.area (off.svd.U.submatrix id (Fin.castLE off.rank_le)) := rfl
    change c₀ = (U_k *ᵥ Λ) idx
    dsimp only [U_k]
    rw [hbasis_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, scbPodBasisMatrix_apply]
    have hassoc : (∑ x : Fin 1,
        (Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2))⁻¹ *
          off.svd.U p (Fin.castLE off.rank_le (finCongr hrank1.symm x)) * Λ x) =
        (Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2))⁻¹ *
          ∑ x : Fin 1, off.svd.U p (Fin.castLE off.rank_le (finCongr hrank1.symm x)) * Λ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
    rw [hassoc, hDU, hAhat_p, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hdx_pos).ne']
  obtain ⟨Λ, hΛ_mem⟩ := hI_mem
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by
    have h0' := congrFun hΛ_mem (0, 0, 0, 0)
    rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at h0'
    exact hc₀.ne' h0'
  have hΦ_pos : ∀ r n, 0 < off.phiSnapshots r n := fun r n ↦ by
    rw [hΦ_eq, phiSnapshotMatrix_apply]
    dsimp [φ_hist]
    positivity
  have hΦ_eq_fv : ∀ g i n, off.phiSnapshots (finProdFinEquiv (g, Fin.castAdd 12 i)) n =
      1 * (U_fv g i).energyCell := fun g i n ↦ by
    rw [hΦ_eq, phiSnapshotMatrix_apply]
    dsimp [φ_hist, U_fv]
    rw [(finProdFinEquiv (m := 2) (n := 2 * 2 + 12)).symm_apply_apply (g, Fin.castAdd 12 i)]
    ring
  have hφ_cell_eq : (fun g (i : Fin (2 * 2)) ↦ 1 * (U_fv g i).energyCell) = φ := by
    ext g i; simp [U_fv, φ]
  have hfom_nbte : SatisfiesDiscreteNBTEOp mesh 1 1 (fun m ↦ projDir2D (Ω m)) κ
      (normCellPlanck (fun g i ↦ 1 * (U_fv g i).energyCell) B)
      (fun g i ↦ 1 * (U_fv g i).energyCell) (fun g i ↦ 1 * (U_fv g i).energyCell)
      I_inPlus I_inMinus Ibar Ibar := by
    rw [hφ_cell_eq]
    let I_raw : (Fin 2 × Fin 4 × Fin (2 * 2) × Fin 4) → ℝ := fun p ↦ (p.1 : ℝ) + 1
    have hφ_ne : ∀ g i, φ g i ≠ 0 := fun g i ↦ by fin_cases g <;> simp [φ, hpi.ne']
    have hIeq : normCornerIntensity φ I_raw = Ibar := by
      ext ⟨g, m, i, α⟩; rw [normCornerIntensity_apply]
      have hg_ne : (g : ℝ) + 1 ≠ 0 := by positivity
      change ((g : ℝ) + 1) / (4 * Real.pi * ((g : ℝ) + 1)) = c₀
      dsimp [c₀]; field_simp [h4pi.ne', hg_ne]
    have hB_eq : B = (fun (g : Fin 2) (_ : Fin (2 * 2)) ↦ (g : ℝ) + 1) :=
      funext fun g ↦ funext fun i ↦ hB_eval g i
    rw [hB_eq, ← hIeq, satisfiesDiscreteNBTEOp_normCornerIntensity_iff_satisfiesSCBScheme mesh 1 1
      (fun m ↦ projDir2D (Ω m)) κ (fun (g : Fin 2) (_ : Fin (2 * 2)) ↦ (g : ℝ) + 1) φ φ
      I_inPlus I_inMinus I_raw I_raw hφ_ne hφ_ne, satisfiesSCBScheme_iff]
    intro g m i α
    have hup : scbUpstreamPlus mesh (fun m ↦ projDir2D (Ω m)) I_raw I_inPlus g m i α =
        (g : ℝ) + 1 := by
      rw [scbUpstreamPlus_def]; split_ifs
      · rfl
      · cases mesh.neighborPlus i α <;> rfl
    have hum : scbUpstreamMinus mesh (fun m ↦ projDir2D (Ω m)) I_raw I_inMinus g m i α =
        (g : ℝ) + 1 := by
      rw [scbUpstreamMinus_def]; split_ifs
      · rfl
      · cases mesh.neighborMinus i α <;> rfl
    rw [satisfiesSCBCornerEq_iff, hup, hum, scbInternalHalfPlus_def, scbInternalHalfMinus_def]
    simp only [I_raw, sub_self, mul_zero, zero_add]
    have hsum0 : ⟪projDir2D (Ω m), mesh.edgeVecPlus i α + mesh.edgeVecMinus i α +
        mesh.edgeVecHalfPlus i α + mesh.edgeVecHalfMinus i α⟫_ℝ = 0 := by
      rw [hw_mesh.edgeVec_sum_zero i α, inner_zero_right]
    simp only [inner_add_right] at hsum0; linarith [congrArg (· * ((g : ℝ) + 1)) hsum0]
  have hed_eq : discreteEddingtonOp w Ω Ibar = fun _ _ _ ↦ edIso := by
    ext g i α μ ν
    rw [discreteEddingtonOp_apply, Fin.sum_univ_four]
    fin_cases μ <;> fin_cases ν <;>
      simp [Ω, e0, e1, w, Ibar, c₀, edIso] <;> field_simp [hpi.ne'] <;> ring
  have hed_grid_eq : fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar g i α) =
      fun _ _ ↦
        { fxxCell := 1 / 2, fyyCell := 1 / 2, fxxL := 1 / 2, fxyL := 0,
          fxxR := 1 / 2, fxyR := 0, fyyB := 1 / 2, fxyB := 0, fyyT := 1 / 2, fxyT := 0 } := by
    rw [hed_eq]
    ext g i <;> rw [fvEddingtonGridOfCorner_def] <;> dsimp [edIso] <;>
      (try rw [Fin.sum_univ_four]) <;> norm_num
  have hbf_ho : ∀ (n_face : EuclideanSpace ℝ (Fin 3)) (h_n : n_face = fvUnitX ∨ n_face = -fvUnitX ∨
      n_face = fvUnitY ∨ n_face = -fvUnitY) (g : Fin 2) (i : Fin (2 * 2)) (α : Fin 4),
      discreteBoundaryFactorOp w Ω (fun _ _ ↦ n_face) Ibar g i α = 1 / 2 := by
    intro n_face hn g i α
    rw [discreteBoundaryFactorOp_def, Fin.sum_univ_four]
    rcases hn with rfl | rfl | rfl | rfl <;>
      simp [fvUnitX_def, fvUnitY_def, Ω, e0, e1, w, Ibar, c₀, EuclideanSpace.inner_single_left] <;>
      field_simp [hpi.ne'] <;> ring
  have hbf_grid_eq : fvBoundaryGridOfHo w Ω Ibar =
      fun _ _ ↦ { βL := 1 / 2, βR := 1 / 2, βB := 1 / 2, βT := 1 / 2 } := by
    ext g i <;> rw [fvBoundaryGridOfHo_def] <;> dsimp
    · rw [hbf_ho (-fvUnitX) (Or.inr (Or.inl rfl)),
        hbf_ho (-fvUnitX) (Or.inr (Or.inl rfl))]; norm_num
    · rw [hbf_ho fvUnitX (Or.inl rfl), hbf_ho fvUnitX (Or.inl rfl)]; norm_num
    · rw [hbf_ho (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl))),
        hbf_ho (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl)))]; norm_num
    · rw [hbf_ho fvUnitY (Or.inr (Or.inr (Or.inl rfl))),
        hbf_ho fvUnitY (Or.inr (Or.inr (Or.inl rfl)))]; norm_num
  have hin_op : ∀ (n_face : EuclideanSpace ℝ (Fin 3)) (h_n : n_face = fvUnitX ∨ n_face = -fvUnitX ∨
      n_face = fvUnitY ∨ n_face = -fvUnitY) (g : Fin 2) (i : Fin (2 * 2)) (α : Fin 4),
      discreteInflowFluxOp w Ω n_face I_inPlus g i α = -Real.pi * ((g : ℝ) + 1) := by
    intro n_face hn g i α
    rw [discreteInflowFluxOp_def, Fin.sum_univ_four]
    rcases hn with rfl | rfl | rfl | rfl <;>
      simp [fvUnitX_def, fvUnitY_def, Ω, e0, e1, w, I_inPlus, EuclideanSpace.inner_single_left]
  have hin_grid_eq : fvInflowGridOfCorner w Ω I_inPlus I_inMinus =
      fun g _ ↦
        { inL := -Real.pi * ((g : ℝ) + 1), inR := -Real.pi * ((g : ℝ) + 1),
          inB := -Real.pi * ((g : ℝ) + 1), inT := -Real.pi * ((g : ℝ) + 1) } := by
    have hI_eq : I_inMinus = I_inPlus := rfl
    rw [hI_eq]
    ext g i <;> rw [fvInflowGridOfCorner_def] <;> dsimp
    · rw [hin_op (-fvUnitX) (Or.inr (Or.inl rfl)),
        hin_op (-fvUnitX) (Or.inr (Or.inl rfl))]; ring
    · rw [hin_op fvUnitX (Or.inl rfl), hin_op fvUnitX (Or.inl rfl)]; ring
    · rw [hin_op (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl))),
        hin_op (-fvUnitY) (Or.inr (Or.inr (Or.inr rfl)))]; ring
    · rw [hin_op fvUnitY (Or.inr (Or.inr (Or.inl rfl))),
        hin_op fvUnitY (Or.inr (Or.inr (Or.inl rfl)))]; ring
  have hfv_mloqd : SatisfiesMultigroupFVLOQD 2 2 1 1 (3 / 10) (3 / 10) κ B U_fv U_fv
      (fvEddingtonGridOfCorner (fun g i α ↦ discreteEddingtonOp w Ω Ibar g i α))
      (fvBoundaryGridOfHo w Ω Ibar) (fvInflowGridOfCorner w Ω I_inPlus I_inMinus) := by
    rw [hed_grid_eq, hbf_grid_eq, hin_grid_eq]
    refine ⟨fun g i ↦ ?_, fun _ ↦ ⟨fun _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩,
      fun g ix iy ↦ ?_⟩
    · dsimp [U_fv]; rw [hB_eval g i]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
    · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> dsimp [U_fv] <;> ring
  have hEc_eq : ∀ i : Fin (2 * 2), (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyCell =
    12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyCell = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hEL_eq : ∀ i : Fin (2 * 2), (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyL = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyL = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hER_eq : ∀ i : Fin (2 * 2), (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyR = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyR = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hEB_eq : ∀ i : Fin (2 * 2), (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyB = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyB = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hET_eq : ∀ i : Fin (2 * 2), (sumFVCellUnknowns (fun g ↦ U_fv g i)).energyT = 12 * Real.pi :=
    fun i ↦ by
      change ∑ g : Fin 2, (U_fv g i).energyT = 12 * Real.pi
      rw [Fin.sum_univ_two]; dsimp [U_fv]; ring
  have hplanck_sb : ∀ i : Fin (2 * 2),
      4 * Real.pi * ∑ g : Fin 2, B_fn g (T₀ i) = 1 * (4 * Real.pi) * T₀ i ^ 4 := fun i ↦ by
    rw [Fin.sum_univ_two, hT4 i]; dsimp [B_fn]; rw [hT4 i]; ring
  have hmeb : SatisfiesDiscreteGreyMEBOp 1 (fun T i ↦ ε (T i))
      (fun φ i ↦ 1 * fvGreyOpacityE κ U_fv i * φ (i, 0))
      (fun i ↦ -(1 * fvGreyOpacityB κ B i * (4 * Real.pi) * T₀ i ^ 4))
      T₀ T₀ (fvMomentState (fun i ↦ sumFVCellUnknowns (fun g ↦ U_fv g i))) := by
    ext i
    have hκE_eq : fvGreyOpacityE κ U_fv i = 5 / 3 := by
      rw [fvGreyOpacityE_def, hEc_eq i, Fin.sum_univ_two]; dsimp [U_fv, κ, κ_fn]
      field_simp [hpi.ne']; ring
    have hκB_eq : fvGreyOpacityB κ B i = 5 / 3 := by
      rw [fvGreyOpacityB_def, Fin.sum_univ_two, Fin.sum_univ_two, hB_eval 0 i, hB_eval 1 i]
      dsimp [κ, κ_fn]; norm_num
    simp only [Pi.smul_apply, smul_eq_mul, sub_self, Pi.zero_apply, Pi.add_apply,
      fvMomentState_zero, hT4 i, hκE_eq, hκB_eq, hEc_eq i]
    ring
  have hfom : SatisfiesFOMTimeStep mesh 1 (4 * Real.pi) 1 (3 / 10) (3 / 10) w Ω κ_fn B_fn
      I_inPlus I_inMinus Ibar Ibar T₀ T₀ ε U_fv U_fv := by
    refine ⟨hfom_nbte, ⟨hplanck_sb, hfv_mloqd, ?_, hmeb⟩⟩
    exact satisfiesGreyFVLOQD_of_multigroup hfv_mloqd
      (fun i ↦ by rw [hEc_eq i]; positivity) (fun i ↦ by rw [hEL_eq i]; positivity)
      (fun i ↦ by rw [hER_eq i]; positivity) (fun i ↦ by rw [hEB_eq i]; positivity)
      (fun i ↦ by rw [hET_eq i]; positivity)
      (fun i ↦ by rw [Fin.sum_univ_two, hB_eval 0 i, hB_eval 1 i]; norm_num) _ _ _ _
  have hW : W.PosDef := posDef_scbWeightMatrix 2 hw_pos hw_mesh.area_pos
  have hφ_fv_ne : ∀ g (i : Fin (2 * 2)), (1 : ℝ) * (U_fv g i).energyCell ≠ 0 := fun g i ↦ by
    fin_cases g <;> simp [U_fv, hpi.ne']
  have hTL_sc := isUnit_scaledNbteTimeMatrix_add_transportMatrix_rect 2 2 hdx hdx
    zero_lt_one zero_lt_one (fun m ↦ projDir2D (Ω m)) κ hκ_pos
    (fun g i ↦ 1 * (U_fv g i).energyCell) hφ_fv_ne
  have hTL_unsc := isUnit_scbTimeMatrix_add_nbteTransportMatrix_rect 2 2 hdx hdx
    zero_lt_one zero_lt_one (fun m ↦ projDir2D (Ω m)) κ hκ_nn
    (fun g i ↦ 1 * (U_fv g i).energyCell) hφ_fv_ne
  obtain ⟨hscaled, _, hed_rep, hbf_repPlus, _, _⟩ :=
    scaledRom_reproduces_fom_of_mem_podRange mesh nΓPlus hW hU_orth hTL_sc hfom hΛ_mem
  have hbf_repMinus : ∀ g i α, podBoundaryExpansion w Ω nΓMinus U_k Λ g i α =
      discreteBoundaryFactorOp w Ω nΓMinus Ibar g i α := fun g i α ↦
    (podClosure_exact_of_mem_range w Ω nΓMinus U_k hΛ_mem g i α).2
  obtain ⟨hrom, _, _, _, _, _⟩ :=
    rom_reproduces_fom_of_mem_podRange mesh nΓPlus hW hU_orth hTL_unsc hfom hΛ_mem
  exact ⟨w, Ω, nΓPlus, nΓMinus, κ_fn, B_fn, I_inPlus, I_inMinus, Ibar, T₀, ε, U_k,
    off.phiSnapshots, U_fv, Λ, hw_pos, hw_sum, hΩ_norm, hκ_ne, hB_ne, hκ_pos, hIbar_pos,
    hnΓPlus_norm, hnΓMinus_norm, hΦ_pos, hΦ_eq_fv, hU_orth, hΛ_ne, hΛ_mem, hfom, hscaled, hrom,
    hed_rep, hbf_repPlus, hbf_repMinus⟩

end MultiCellScaledWitness

attribute [nolint defsWithUnderscore] opacityScaleMatrix scaledNbteTimeMatrix
  scaledNbteTimePrevMatrix scaledNbteTransportMatrix scaledNbteSourceVec scaledNbteResidual
  SatisfiesScaledNormSCBScheme

end Papers.arxiv_2308_15375
