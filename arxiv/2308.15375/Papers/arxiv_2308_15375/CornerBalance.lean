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

public import Papers.arxiv_2308_15375.CornerBalanceMesh

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Normalized Simple Corner Balance Discretization and Consistent Moment/LOQD Equations

This module formalizes under standard Lean axioms the normalized simple corner balance (SCB)
discretization of the normalized Boltzmann transport equation (NBTE), algebraic consistency with the
unnormalized SCB scheme, opacity scaling, unconditional single-cell invertibility, discrete angular
quadrature projection consistency, and 2D finite-volume low-order quasidiffusion (LOQD)
multigroup-to-grey consistency from Joseph M. Coale and Dmitriy Y. Anistratov, *A Reduced-Order
Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and POD-Petrov-Galerkin
Projection of the Normalized Boltzmann Transport Equation* (`arXiv:2308.15375v1`, Sections 5–7).

## Main declarations

- **Normalized SCB scheme, algebraic consistency, scaling, and invertibility
  (Eq. (51)–Eq. (66))**:
  `Papers.arxiv_2308_15375.cellAvgZerothMoment`, `Papers.arxiv_2308_15375.faceAvgZerothMoment`,
  `Papers.arxiv_2308_15375.normCornerIntensity`, `Papers.arxiv_2308_15375.normCellPlanck`,
  `Papers.arxiv_2308_15375.cellAvg_normCornerIntensity_eq_one`,
  `Papers.arxiv_2308_15375.SatisfiesNormSCBCornerEq`,
  `Papers.arxiv_2308_15375.SatisfiesNormSCBAux`,
  `Papers.arxiv_2308_15375.SatisfiesNormSCBScheme`,
  `Papers.arxiv_2308_15375.SatisfiesNormSCBReducedOutIn`,
  `Papers.arxiv_2308_15375.SatisfiesNormSCBReducedInOut`,
  `Papers.arxiv_2308_15375.SatisfiesScaledNormSCBCornerEq`,
  `Papers.arxiv_2308_15375.nbteTimePrevMatrix`,
  `Papers.arxiv_2308_15375.nbteTransportMatrix`, `Papers.arxiv_2308_15375.nbteSourceVec`,
  `Papers.arxiv_2308_15375.SatisfiesDiscreteNBTEOp`,
  `Papers.arxiv_2308_15375.satisfiesNormSCBAux_canonical`,
  `Papers.arxiv_2308_15375.satisfiesNormSCBReducedOutIn_iff`,
  `Papers.arxiv_2308_15375.satisfiesNormSCBReducedInOut_iff`,
  `Papers.arxiv_2308_15375.satisfiesScaledNormSCBCornerEq_iff`,
  `Papers.arxiv_2308_15375.satisfiesNormSCBScheme_iff_satisfiesSCBScheme`,
  `Papers.arxiv_2308_15375.satisfiesNormSCBScheme_iff_satisfiesDiscreteNBTEOp`,
  `Papers.arxiv_2308_15375.satisfiesDiscreteNBTEOp_normCornerIntensity_iff_satisfiesSCBScheme`,
  `Papers.arxiv_2308_15375.dotProduct_scbTimeMatrix_add_nbteTransportMatrix_singleCell`,
  `Papers.arxiv_2308_15375.isUnit_scbTimeMatrix_add_nbteTransportMatrix_singleCell`,
  `Papers.arxiv_2308_15375.isUnit_scbTimeMatrix_add_nbteTransportMatrix_rectSingleCell`.
- **Quadrature projection & 2D FV LOQD consistency**:
  `Papers.arxiv_2308_15375.discreteQuadSumOp`, `Papers.arxiv_2308_15375.discreteFluxSumOp`,
  `Papers.arxiv_2308_15375.corner_moment_lo_eq_ho_of_scb`,
  `Papers.arxiv_2308_15375.cell_moment_lo_eq_ho_of_scb`,
  `Papers.arxiv_2308_15375.FVCellUnknowns`, `Papers.arxiv_2308_15375.FVEddingtonGrid`,
  `Papers.arxiv_2308_15375.FVBoundaryGrid`, `Papers.arxiv_2308_15375.FVInflowGrid`,
  `Papers.arxiv_2308_15375.SatisfiesMultigroupFVLOQDCellEqs`,
  `Papers.arxiv_2308_15375.SatisfiesGreyFVFaceContinuity`,
  `Papers.arxiv_2308_15375.SatisfiesFVFaceContinuity`,
  `Papers.arxiv_2308_15375.SatisfiesGreyFVBoundaryBC`,
  `Papers.arxiv_2308_15375.SatisfiesMultigroupFVBoundaryBC`,
  `Papers.arxiv_2308_15375.SatisfiesMultigroupFVLOQD`,
  `Papers.arxiv_2308_15375.sumFVCellUnknowns`,
  `Papers.arxiv_2308_15375.SatisfiesGreyFVLOQDCellEqs`,
  `Papers.arxiv_2308_15375.SatisfiesGreyFVLOQD`,
  `Papers.arxiv_2308_15375.fvGreyOpacityE`, `Papers.arxiv_2308_15375.fvGreyOpacityB`,
  `Papers.arxiv_2308_15375.fvGreyOpacityFlux`, `Papers.arxiv_2308_15375.fvGreyCompensation`,
  `Papers.arxiv_2308_15375.fvGreyEddingtonGrid`, `Papers.arxiv_2308_15375.fvGreyBoundaryGrid`,
  `Papers.arxiv_2308_15375.fvGreyInflowGrid`,
  `Papers.arxiv_2308_15375.satisfiesGreyFVLOQD_of_multigroup`,
  `Papers.arxiv_2308_15375.satisfiesFVBoundaryCond_grey_of_multigroup`,
  `Papers.arxiv_2308_15375.satisfiesGreyFVMEB_of_multigroup`.

## Source correspondence

Corresponds to `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
- Section 5: Eq. (51)–Eq. (66).
- Section 6: Eq. (67) and `\mathcal{K}_h` consistency.
- Section 7: Figure 2, multigroup-to-grey FV LOQD.
Foundational meshes and unnormalized SCB definitions reside in `CornerBalanceMesh`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2308_15375

open scoped InnerProductSpace Matrix

/-! ### 4. Normalized SCB Scheme, Algebraic Consistency, Opacity Scaling, and Invertibility -/

section NormalizedSCB

variable {G M X C : ℕ}

/-- Cell-average zeroth intensity moment `\phi_{g,i,c}^n` (Section 5, line 741). -/
noncomputable def cellAvgZerothMoment (mesh : CornerCellMesh X C) (w : Fin M → ℝ)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) : ℝ :=
  (1 / mesh.cellArea i) * ∑ α : Fin C, mesh.area i α * ∑ m : Fin M, I (g, m, i, α) * w m

theorem cellAvgZerothMoment_def (mesh : CornerCellMesh X C) (w : Fin M → ℝ)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X) :
    cellAvgZerothMoment mesh w I g i =
      (1 / mesh.cellArea i) * ∑ α : Fin C, mesh.area i α * ∑ m : Fin M, I (g, m, i, α) * w m :=
  by rfl

/-- Face-average zeroth intensity moment `\phi_{g,i,\alpha}^n` (Section 5, line 745). -/
noncomputable def faceAvgZerothMoment (mesh : CornerCellMesh X C) (w : Fin M → ℝ)
    (I_plus I_minus : Fin G → Fin M → Fin X → Fin C → ℝ) (g : Fin G) (i : Fin X) (α : Fin C) :
    ℝ := (1 / 2 : ℝ) * ∑ m : Fin M, (I_plus g m i α + I_minus g m i (mesh.nextCorner α)) * w m

/-- Normalized corner intensity `\bar{I}_{g,m,i,\alpha}^n = I_{g,m,i,\alpha}^n / \phi_{g,i,c}^n`
(Eq. (51)). -/
noncomputable def normCornerIntensity (φ_cell : Fin G → Fin X → ℝ)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) : (Fin G × Fin M × Fin X × Fin C) → ℝ :=
  fun p ↦ I p / φ_cell p.1 p.2.2.1

@[simp, grind =]
theorem normCornerIntensity_apply (φ_cell : Fin G → Fin X → ℝ)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    normCornerIntensity φ_cell I (g, m, i, α) = I (g, m, i, α) / φ_cell g i := by rfl

/-- Normalized cell-average Planckian `\bar{B}_{g,i}^n = B_{g,i}^n / \phi_{g,i,c}^n`. -/
@[expose] noncomputable def normCellPlanck (φ_cell B : Fin G → Fin X → ℝ) (g : Fin G) (i : Fin X) :
    ℝ := B g i / φ_cell g i

/-- Cell-average zeroth moment of `normCornerIntensity` equals `1` when `\phi_{g,i,c}^n ≠ 0`
and `S_{i,c} ≠ 0`. -/
theorem cellAvg_normCornerIntensity_eq_one (mesh : CornerCellMesh X C) (w : Fin M → ℝ)
    (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) (g : Fin G) (i : Fin X)
    (harea : mesh.cellArea i ≠ 0) (hφ : cellAvgZerothMoment mesh w I g i ≠ 0) :
    cellAvgZerothMoment mesh w (normCornerIntensity (cellAvgZerothMoment mesh w I) I) g i = 1 := by
  let Ssum := ∑ α : Fin C, mesh.area i α * ∑ m : Fin M, I (g, m, i, α) * w m
  have hSsum_ne : Ssum ≠ 0 := by
    intro hz; apply hφ; rw [cellAvgZerothMoment_def]
    change (1 / mesh.cellArea i) * Ssum = 0; rw [hz, mul_zero]
  have hinner :
      ∑ α : Fin C, mesh.area i α *
          ∑ m : Fin M, (I (g, m, i, α) / cellAvgZerothMoment mesh w I g i) * w m =
        Ssum / cellAvgZerothMoment mesh w I g i := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  rw [cellAvgZerothMoment_def]; simp only [normCornerIntensity_apply]
  rw [hinner, cellAvgZerothMoment_def]
  change (1 / mesh.cellArea i) * (Ssum / ((1 / mesh.cellArea i) * Ssum)) = 1
  field_simp [harea, hSsum_ne]

/-- Normalized SCB corner balance equation (Eq. (60)). -/
def SatisfiesNormSCBCornerEq (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr Ibar_plus Ibar_minus Ibar_half_plus Ibar_half_minus :
      Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) : Prop :=
  (mesh.area i α / (c * dt)) *
      (Ibar_curr g m i α - (φ_cell_prev g i / φ_cell_curr g i) * Ibar_prev g m i α) +
    (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (φ_face g i α / φ_cell_curr g i) * Ibar_plus g m i α +
      ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
        (φ_face g i (mesh.prevCorner α) / φ_cell_curr g i) * Ibar_minus g m i α +
      ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * Ibar_half_plus g m i α +
      ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * Ibar_half_minus g m i α) +
    κ g i * mesh.area i α * Ibar_curr g m i α = κ g i * B_bar g i * mesh.area i α

/-- Normalized SCB auxiliary relations (Eq. (61a) and Eq. (61e)). -/
def SatisfiesNormSCBAux (mesh : CornerCellMesh X C) (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2))
    (φ_cell : Fin G → Fin X → ℝ) (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_curr Ibar_plus Ibar_minus Ibar_half_plus Ibar_half_minus :
      Fin G → Fin M → Fin X → Fin C → ℝ) : Prop := ∀ g m i α,
    Ibar_half_plus g m i α =
      (1 / 2 : ℝ) * (Ibar_curr g m i α + Ibar_curr g m i (mesh.nextCorner α)) ∧
    Ibar_half_minus g m i α =
      (1 / 2 : ℝ) * (Ibar_curr g m i α + Ibar_curr g m i (mesh.prevCorner α)) ∧
    Ibar_plus g m i α =
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then (φ_cell g i / φ_face g i α) * Ibar_curr g m i α
        else match mesh.neighborPlus i α with
          | some (i', α') => (φ_cell g i' / φ_face g i α) * Ibar_curr g m i' α'
          | none => I_inPlus g m i α / φ_face g i α) ∧
    Ibar_minus g m i α =
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then
          (φ_cell g i / φ_face g i (mesh.prevCorner α)) * Ibar_curr g m i α
        else match mesh.neighborMinus i α with
          | some (i'', α'') =>
              (φ_cell g i'' / φ_face g i (mesh.prevCorner α)) * Ibar_curr g m i'' α''
          | none => I_inMinus g m i α / φ_face g i (mesh.prevCorner α))

/-- Canonical normalized `+` edge values induced by Eq. (61). -/
noncomputable def normSCBUpstreamPlus (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (φ_cell : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ) (I_inPlus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) : ℝ :=
  if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then (φ_cell g i / φ_face g i α) * Ibar_curr (g, m, i, α)
  else match mesh.neighborPlus i α with
    | some (i', α') => (φ_cell g i' / φ_face g i α) * Ibar_curr (g, m, i', α')
    | none => I_inPlus g m i α / φ_face g i α

/-- Canonical normalized `-` edge values induced by Eq. (61). -/
noncomputable def normSCBUpstreamMinus (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (φ_cell : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ) (I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) : ℝ :=
  if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then
    (φ_cell g i / φ_face g i (mesh.prevCorner α)) * Ibar_curr (g, m, i, α)
  else match mesh.neighborMinus i α with
    | some (i'', α'') =>
        (φ_cell g i'' / φ_face g i (mesh.prevCorner α)) * Ibar_curr (g, m, i'', α'')
    | none => I_inMinus g m i α / φ_face g i (mesh.prevCorner α)

/-- Canonical upstream and intra-cell half-edge closures satisfy `SatisfiesNormSCBAux`. -/
theorem satisfiesNormSCBAux_canonical (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2))
    (φ_cell : Fin G → Fin X → ℝ) (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    SatisfiesNormSCBAux mesh Ω₂ φ_cell φ_face I_inPlus I_inMinus
      (fun g m i α ↦ Ibar_curr (g, m, i, α))
      (normSCBUpstreamPlus mesh Ω₂ φ_cell φ_face I_inPlus Ibar_curr)
      (normSCBUpstreamMinus mesh Ω₂ φ_cell φ_face I_inMinus Ibar_curr)
      (scbInternalHalfPlus mesh Ibar_curr) (scbInternalHalfMinus mesh Ibar_curr) := by
  intro g m i α
  refine ⟨by simp [scbInternalHalfPlus_def], by simp [scbInternalHalfMinus_def], by rfl, by rfl⟩

/-- Full normalized SCB scheme (Eq. (60) with Eq. (61)). -/
def SatisfiesNormSCBScheme (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) : Prop := ∀ g m i α,
    SatisfiesNormSCBCornerEq mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
      (fun g m i α ↦ Ibar_prev (g, m, i, α)) (fun g m i α ↦ Ibar_curr (g, m, i, α))
      (normSCBUpstreamPlus mesh Ω₂ φ_cell_curr φ_face I_inPlus Ibar_curr)
      (normSCBUpstreamMinus mesh Ω₂ φ_cell_curr φ_face I_inMinus Ibar_curr)
      (scbInternalHalfPlus mesh Ibar_curr) (scbInternalHalfMinus mesh Ibar_curr) g m i α

@[simp, grind =]
theorem satisfiesNormSCBScheme_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    SatisfiesNormSCBScheme mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
        I_inPlus I_inMinus Ibar_prev Ibar_curr ↔
      ∀ g m i α,
        SatisfiesNormSCBCornerEq mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
          (fun g m i α ↦ Ibar_prev (g, m, i, α)) (fun g m i α ↦ Ibar_curr (g, m, i, α))
          (normSCBUpstreamPlus mesh Ω₂ φ_cell_curr φ_face I_inPlus Ibar_curr)
          (normSCBUpstreamMinus mesh Ω₂ φ_cell_curr φ_face I_inMinus Ibar_curr)
          (scbInternalHalfPlus mesh Ibar_curr) (scbInternalHalfMinus mesh Ibar_curr)
          g m i α := by rfl

/-- Reduced normalized SCB corner equation (Eq. (62d)) for `⟪Ω, n+⟫ > 0, ⟪Ω, n-⟫ < 0`.
-/
def SatisfiesNormSCBReducedOutIn (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) (i'' : Fin X) (α'' : Fin C) : Prop :=
  (mesh.area i α / (c * dt)) *
      (Ibar_curr (g, m, i, α) - (φ_cell_prev g i / φ_cell_curr g i) * Ibar_prev (g, m, i, α)) +
    (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * Ibar_curr (g, m, i, α) +
      ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
        ((φ_cell_curr g i'' / φ_cell_curr g i) * Ibar_curr (g, m, i'', α'')) +
      (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ *
        (Ibar_curr (g, m, i, α) + Ibar_curr (g, m, i, mesh.nextCorner α)) +
      (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ *
        (Ibar_curr (g, m, i, α) + Ibar_curr (g, m, i, mesh.prevCorner α))) +
    κ g i * mesh.area i α * Ibar_curr (g, m, i, α) = κ g i * B_bar g i * mesh.area i α

/-- Reduced normalized SCB corner equation (Eq. (62h)) for `⟪Ω, n+⟫ < 0, ⟪Ω, n-⟫ > 0`.
-/
def SatisfiesNormSCBReducedInOut (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) (i' : Fin X) (α' : Fin C) : Prop :=
  (mesh.area i α / (c * dt)) *
      (Ibar_curr (g, m, i, α) - (φ_cell_prev g i / φ_cell_curr g i) * Ibar_prev (g, m, i, α)) +
    (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ *
        ((φ_cell_curr g i' / φ_cell_curr g i) * Ibar_curr (g, m, i', α')) +
      ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * Ibar_curr (g, m, i, α) +
      (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ *
        (Ibar_curr (g, m, i, α) + Ibar_curr (g, m, i, mesh.nextCorner α)) +
      (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ *
        (Ibar_curr (g, m, i, α) + Ibar_curr (g, m, i, mesh.prevCorner α))) +
    κ g i * mesh.area i α * Ibar_curr (g, m, i, α) = κ g i * B_bar g i * mesh.area i α

/-- Face-moment cancellation (Eq. (62d)): `φ_face` cancels identically when
`⟪Ω, n+⟫ > 0`, `⟪Ω, n-⟫ < 0`, `neighborMinus i α = some (i'', α'')`, and `φ_cell_curr g i ≠ 0`. -/
theorem satisfiesNormSCBReducedOutIn_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    {g : Fin G} {m : Fin M} {i : Fin X} {α : Fin C} {i'' : Fin X} {α'' : Fin C}
    (hp : 0 < ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ) (hm : ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ < 0)
    (hnm : mesh.neighborMinus i α = some (i'', α'')) (hφc : φ_cell_curr g i ≠ 0)
    (hφp : φ_face g i α ≠ 0) (hφm : φ_face g i (mesh.prevCorner α) ≠ 0) :
    SatisfiesNormSCBCornerEq mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
        (fun g m i α ↦ Ibar_prev (g, m, i, α)) (fun g m i α ↦ Ibar_curr (g, m, i, α))
        (normSCBUpstreamPlus mesh Ω₂ φ_cell_curr φ_face I_inPlus Ibar_curr)
        (normSCBUpstreamMinus mesh Ω₂ φ_cell_curr φ_face I_inMinus Ibar_curr)
        (scbInternalHalfPlus mesh Ibar_curr) (scbInternalHalfMinus mesh Ibar_curr) g m i α ↔
      SatisfiesNormSCBReducedOutIn mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
        Ibar_prev Ibar_curr g m i α i'' α'' := by
  have hp0 : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ := hp.le
  have hm0 : ¬ 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ := not_le.mpr hm
  simp only [SatisfiesNormSCBCornerEq, SatisfiesNormSCBReducedOutIn,
    normSCBUpstreamPlus, normSCBUpstreamMinus, scbInternalHalfPlus_def, scbInternalHalfMinus_def,
    hp0, hm0, ↓reduceIte, hnm]
  have h1 : ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (φ_face g i α / φ_cell_curr g i) *
      ((φ_cell_curr g i / φ_face g i α) * Ibar_curr (g, m, i, α)) =
      ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * Ibar_curr (g, m, i, α) := by field_simp [hφp, hφc]
  have h2 : ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
      (φ_face g i (mesh.prevCorner α) / φ_cell_curr g i) *
      ((φ_cell_curr g i'' / φ_face g i (mesh.prevCorner α)) * Ibar_curr (g, m, i'', α'')) =
      ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
        ((φ_cell_curr g i'' / φ_cell_curr g i) * Ibar_curr (g, m, i'', α'')) := by
    field_simp [hφm, hφc]
  rw [h1, h2]; constructor <;> intro h <;> linarith

/-- Face-moment cancellation (Eq. (62h)): `φ_face` cancels identically when
`⟪Ω, n+⟫ < 0`, `⟪Ω, n-⟫ > 0`, `neighborPlus i α = some (i', α')`, and `φ_cell_curr g i ≠ 0`. -/
theorem satisfiesNormSCBReducedInOut_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    {g : Fin G} {m : Fin M} {i : Fin X} {α : Fin C} {i' : Fin X} {α' : Fin C}
    (hp : ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ < 0) (hm : 0 < ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ)
    (hnp : mesh.neighborPlus i α = some (i', α')) (hφc : φ_cell_curr g i ≠ 0)
    (hφp : φ_face g i α ≠ 0) (hφm : φ_face g i (mesh.prevCorner α) ≠ 0) :
    SatisfiesNormSCBCornerEq mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
        (fun g m i α ↦ Ibar_prev (g, m, i, α)) (fun g m i α ↦ Ibar_curr (g, m, i, α))
        (normSCBUpstreamPlus mesh Ω₂ φ_cell_curr φ_face I_inPlus Ibar_curr)
        (normSCBUpstreamMinus mesh Ω₂ φ_cell_curr φ_face I_inMinus Ibar_curr)
        (scbInternalHalfPlus mesh Ibar_curr) (scbInternalHalfMinus mesh Ibar_curr) g m i α ↔
      SatisfiesNormSCBReducedInOut mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
        Ibar_prev Ibar_curr g m i α i' α' := by
  have hp0 : ¬ 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ := not_le.mpr hp
  have hm0 : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ := hm.le
  simp only [SatisfiesNormSCBCornerEq, SatisfiesNormSCBReducedInOut,
    normSCBUpstreamPlus, normSCBUpstreamMinus, scbInternalHalfPlus_def, scbInternalHalfMinus_def,
    hp0, hm0, ↓reduceIte, hnp]
  have h1 : ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (φ_face g i α / φ_cell_curr g i) *
      ((φ_cell_curr g i' / φ_face g i α) * Ibar_curr (g, m, i', α')) =
      ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ *
        ((φ_cell_curr g i' / φ_cell_curr g i) * Ibar_curr (g, m, i', α')) := by
    field_simp [hφp, hφc]
  have h2 : ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
      (φ_face g i (mesh.prevCorner α) / φ_cell_curr g i) *
      ((φ_cell_curr g i / φ_face g i (mesh.prevCorner α)) * Ibar_curr (g, m, i, α)) =
      ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * Ibar_curr (g, m, i, α) := by field_simp [hφm, hφc]
  rw [h1, h2]; constructor <;> intro h <;> linarith

/-- Opacity-scaled normalized SCB corner equation (Eq. (66)). -/
def SatisfiesScaledNormSCBCornerEq (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr Ibar_plus Ibar_minus Ibar_half_plus Ibar_half_minus :
      Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) : Prop :=
  (mesh.area i α / (c * dt * κ g i)) *
      (Ibar_curr g m i α - (φ_cell_prev g i / φ_cell_curr g i) * Ibar_prev g m i α) +
    (1 / κ g i) *
      (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (φ_face g i α / φ_cell_curr g i) * Ibar_plus g m i α +
        ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
          (φ_face g i (mesh.prevCorner α) / φ_cell_curr g i) * Ibar_minus g m i α +
        ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * Ibar_half_plus g m i α +
        ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * Ibar_half_minus g m i α) +
    mesh.area i α * Ibar_curr g m i α = B_bar g i * mesh.area i α

/-- Opacity-scaled normalized SCB equation Eq. (66) is equivalent to
Eq. (60) whenever `\varkappa_{g,i}^n ≠ 0`. -/
theorem satisfiesScaledNormSCBCornerEq_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr Ibar_plus Ibar_minus Ibar_half_plus Ibar_half_minus :
      Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) (hκ : κ g i ≠ 0) :
    SatisfiesScaledNormSCBCornerEq mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
        Ibar_prev Ibar_curr Ibar_plus Ibar_minus Ibar_half_plus Ibar_half_minus g m i α ↔
      SatisfiesNormSCBCornerEq mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
        Ibar_prev Ibar_curr Ibar_plus Ibar_minus Ibar_half_plus Ibar_half_minus g m i α := by
  simp only [SatisfiesScaledNormSCBCornerEq, SatisfiesNormSCBCornerEq]
  let lhs0 :=
    (mesh.area i α / (c * dt)) *
        (Ibar_curr g m i α - (φ_cell_prev g i / φ_cell_curr g i) * Ibar_prev g m i α) +
      (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (φ_face g i α / φ_cell_curr g i) * Ibar_plus g m i α +
        ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
          (φ_face g i (mesh.prevCorner α) / φ_cell_curr g i) * Ibar_minus g m i α +
        ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * Ibar_half_plus g m i α +
        ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * Ibar_half_minus g m i α) +
      κ g i * mesh.area i α * Ibar_curr g m i α
  let lhsScaled :=
    (mesh.area i α / (c * dt * κ g i)) *
        (Ibar_curr g m i α - (φ_cell_prev g i / φ_cell_curr g i) * Ibar_prev g m i α) +
      (1 / κ g i) *
        (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (φ_face g i α / φ_cell_curr g i) * Ibar_plus g m i α +
          ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
            (φ_face g i (mesh.prevCorner α) / φ_cell_curr g i) * Ibar_minus g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * Ibar_half_plus g m i α +
          ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * Ibar_half_minus g m i α) +
      mesh.area i α * Ibar_curr g m i α
  have hrel : lhs0 = κ g i * lhsScaled := by dsimp only [lhs0, lhsScaled]; field_simp [hκ]
  change (lhsScaled = B_bar g i * mesh.area i α) ↔ (lhs0 = κ g i * B_bar g i * mesh.area i α)
  rw [hrel, show κ g i * B_bar g i * mesh.area i α = κ g i * (B_bar g i * mesh.area i α) by ring]
  constructor
  · intro h; rw [h]
  · intro h; exact (mul_right_inj' hκ).mp h

/-- Diagonal NBTE previous-step matrix `\bar{\mathcal{T}}_h^n` (Eq. (67)). -/
noncomputable def nbteTimePrevMatrix (mesh : CornerCellMesh X C) (c dt : ℝ)
    (φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  Matrix.diagonal fun p ↦
    (mesh.area p.2.2.1 p.2.2.2 / (c * dt)) * (φ_cell_prev p.1 p.2.2.1 / φ_cell_curr p.1 p.2.2.1)

@[simp, grind =]
theorem nbteTimePrevMatrix_mulVec (mesh : CornerCellMesh X C) (c dt : ℝ)
    (φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    (nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr *ᵥ v) p =
      (mesh.area p.2.2.1 p.2.2.2 / (c * dt)) *
        (φ_cell_prev p.1 p.2.2.1 / φ_cell_curr p.1 p.2.2.1) * v p := by
  simp [nbteTimePrevMatrix, Matrix.mulVec_diagonal]

/-- Discrete NBTE transport operator `\bar{\mathcal{L}}_h[\boldsymbol{\phi}_h^n]`
(Eq. (67)). -/
noncomputable def nbteTransportMatrix (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell_curr : Fin G → Fin X → ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin G × Fin M × Fin X × Fin C) ℝ :=
  Matrix.of fun r q ↦ let (g, m, i, α) := r
    transportRowWith mesh Ω₂ κ
      (fun g i α ↦ match mesh.neighborPlus i α with
        | some (i', _) => φ_cell_curr g i' / φ_cell_curr g i | none => 0)
      (fun g i α ↦ match mesh.neighborMinus i α with
        | some (i'', _) => φ_cell_curr g i'' / φ_cell_curr g i | none => 0)
      g m i α (Pi.single q (1 : ℝ))

@[simp, grind =]
theorem nbteTransportMatrix_mulVec (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell_curr : Fin G → Fin X → ℝ)
    (v : (Fin G × Fin M × Fin X × Fin C) → ℝ) (p : Fin G × Fin M × Fin X × Fin C) :
    (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr *ᵥ v) p =
      (if 0 ≤ ⟪Ω₂ p.2.1, mesh.normalPlus p.2.2.1 p.2.2.2⟫_ℝ then
          ⟪Ω₂ p.2.1, mesh.edgeVecPlus p.2.2.1 p.2.2.2⟫_ℝ * v p
        else match mesh.neighborPlus p.2.2.1 p.2.2.2 with
          | some (i', α') =>
              ⟪Ω₂ p.2.1, mesh.edgeVecPlus p.2.2.1 p.2.2.2⟫_ℝ *
                ((φ_cell_curr p.1 i' / φ_cell_curr p.1 p.2.2.1) * v (p.1, p.2.1, i', α'))
          | none => 0) +
      (if 0 ≤ ⟪Ω₂ p.2.1, mesh.normalMinus p.2.2.1 p.2.2.2⟫_ℝ then
          ⟪Ω₂ p.2.1, mesh.edgeVecMinus p.2.2.1 p.2.2.2⟫_ℝ * v p
        else match mesh.neighborMinus p.2.2.1 p.2.2.2 with
          | some (i'', α'') =>
              ⟪Ω₂ p.2.1, mesh.edgeVecMinus p.2.2.1 p.2.2.2⟫_ℝ *
                ((φ_cell_curr p.1 i'' / φ_cell_curr p.1 p.2.2.1) * v (p.1, p.2.1, i'', α''))
          | none => 0) +
      ⟪Ω₂ p.2.1, mesh.edgeVecHalfPlus p.2.2.1 p.2.2.2⟫_ℝ *
        scbInternalHalfPlus mesh v p.1 p.2.1 p.2.2.1 p.2.2.2 +
      ⟪Ω₂ p.2.1, mesh.edgeVecHalfMinus p.2.2.1 p.2.2.2⟫_ℝ *
        scbInternalHalfMinus mesh v p.1 p.2.1 p.2.2.1 p.2.2.2 +
      κ p.1 p.2.2.1 * mesh.area p.2.2.1 p.2.2.2 * v p := by
  rcases p with ⟨g, m, i, α⟩
  have hmul : (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr *ᵥ v) (g, m, i, α) =
      ∑ q, transportRowWith mesh Ω₂ κ
        (fun g i α ↦ match mesh.neighborPlus i α with
          | some (i', _) => φ_cell_curr g i' / φ_cell_curr g i | none => 0)
        (fun g i α ↦ match mesh.neighborMinus i α with
          | some (i'', _) => φ_cell_curr g i'' / φ_cell_curr g i | none => 0)
        g m i α (Pi.single q (1 : ℝ)) * v q := by
    simp [nbteTransportMatrix, Matrix.mulVec, dotProduct]
  rw [hmul, transportRowWith_eq_sum, transportRowWith_def, scbInternalHalfPlus_def,
    scbInternalHalfMinus_def]
  cases hnp : mesh.neighborPlus i α <;> cases hnm : mesh.neighborMinus i α <;> rfl

/-- Normalized discrete NBTE source vector `\bar{\mathbf{Q}}_h^n(\boldsymbol{\phi}^n)`
(Eq. (67)). -/
noncomputable def nbteSourceVec (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ) :
    (Fin G × Fin M × Fin X × Fin C) → ℝ := fun p ↦ let (g, m, i, α) := p
    κ g i * B_bar g i * mesh.area i α -
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then 0
       else match mesh.neighborPlus i α with
         | some _ => 0
         | none => ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (I_inPlus g m i α / φ_cell_curr g i)) -
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then 0
       else match mesh.neighborMinus i α with
         | some _ => 0
         | none => ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * (I_inMinus g m i α / φ_cell_curr g i))

@[simp, grind =]
theorem nbteSourceVec_apply (mesh : CornerCellMesh X C)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (g : Fin G) (m : Fin M) (i : Fin X) (α : Fin C) :
    nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus (g, m, i, α) =
      κ g i * B_bar g i * mesh.area i α -
        (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then 0
         else match mesh.neighborPlus i α with
           | some _ => 0
           | none => ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (I_inPlus g m i α / φ_cell_curr g i)) -
        (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then 0
         else match mesh.neighborMinus i α with
           | some _ => 0
           | none =>
               ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * (I_inMinus g m i α / φ_cell_curr g i)) := by rfl

/-- Operator form of the discretized NBTE (Eq. (67)). -/
def SatisfiesDiscreteNBTEOp (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) : Prop :=
  (scbTimeMatrix mesh c dt *ᵥ Ibar_curr -
      nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr *ᵥ Ibar_prev) +
    nbteTransportMatrix mesh Ω₂ κ φ_cell_curr *ᵥ Ibar_curr =
    nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus

@[simp, grind =]
theorem satisfiesDiscreteNBTEOp_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    SatisfiesDiscreteNBTEOp mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
        I_inPlus I_inMinus Ibar_prev Ibar_curr ↔
      (scbTimeMatrix mesh c dt *ᵥ Ibar_curr -
          nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr *ᵥ Ibar_prev) +
        nbteTransportMatrix mesh Ω₂ κ φ_cell_curr *ᵥ Ibar_curr =
        nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus := by rfl

private lemma norm_plus_cancel {mesh : CornerCellMesh X C} {Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ_cell : Fin G → Fin X → ℝ} {φ_face : Fin G → Fin X → Fin C → ℝ}
    {I_inPlus : Fin G → Fin M → Fin X → Fin C → ℝ} {Ibar : (Fin G × Fin M × Fin X × Fin C) → ℝ}
    {g : Fin G} {m : Fin M} {i : Fin X} {α : Fin C}
    (hc : φ_cell g i ≠ 0) (hf : φ_face g i α ≠ 0) :
    (φ_face g i α / φ_cell g i) *
        normSCBUpstreamPlus mesh Ω₂ φ_cell φ_face I_inPlus Ibar g m i α =
      if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then Ibar (g, m, i, α)
      else match mesh.neighborPlus i α with
        | some (i', α') => (φ_cell g i' / φ_cell g i) * Ibar (g, m, i', α')
        | none => I_inPlus g m i α / φ_cell g i := by
  simp only [normSCBUpstreamPlus]; split_ifs
  · field_simp [hc, hf]
  · cases mesh.neighborPlus i α <;> simp only <;> field_simp [hc, hf]

private lemma norm_minus_cancel {mesh : CornerCellMesh X C} {Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)}
    {φ_cell : Fin G → Fin X → ℝ} {φ_face : Fin G → Fin X → Fin C → ℝ}
    {I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ} {Ibar : (Fin G × Fin M × Fin X × Fin C) → ℝ}
    {g : Fin G} {m : Fin M} {i : Fin X} {α : Fin C}
    (hc : φ_cell g i ≠ 0) (hf : φ_face g i (mesh.prevCorner α) ≠ 0) :
    (φ_face g i (mesh.prevCorner α) / φ_cell g i) *
        normSCBUpstreamMinus mesh Ω₂ φ_cell φ_face I_inMinus Ibar g m i α =
      if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then Ibar (g, m, i, α)
      else match mesh.neighborMinus i α with
        | some (i'', α'') => (φ_cell g i'' / φ_cell g i) * Ibar (g, m, i'', α'')
        | none => I_inMinus g m i α / φ_cell g i := by
  simp only [normSCBUpstreamMinus]; split_ifs
  · field_simp [hc, hf]
  · cases mesh.neighborMinus i α <;> simp only <;> field_simp [hc, hf]

/-- **Algebraic Consistency (cornerwise NBTE ↔ cornerwise BTE)**: when cell and face zeroth
moments are everywhere nonzero, `I_prev, I_curr` solve `SatisfiesSCBScheme` iff the normalized
intensities solve `SatisfiesNormSCBScheme`. -/
theorem satisfiesNormSCBScheme_iff_satisfiesSCBScheme (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (hφc : ∀ g i, φ_cell_curr g i ≠ 0) (hφp : ∀ g i, φ_cell_prev g i ≠ 0)
    (hφf : ∀ g i α, φ_face g i α ≠ 0) :
    SatisfiesNormSCBScheme mesh c dt Ω₂ κ (normCellPlanck φ_cell_curr B)
        φ_cell_prev φ_cell_curr φ_face I_inPlus I_inMinus
        (normCornerIntensity φ_cell_prev I_prev) (normCornerIntensity φ_cell_curr I_curr) ↔
      SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr := by
  rw [satisfiesNormSCBScheme_iff, satisfiesSCBScheme_iff]
  refine forall₄_congr fun g m i α ↦ ?_
  have hc := hφc g i; have hp := hφp g i
  have hfp := hφf g i α; have hfm := hφf g i (mesh.prevCorner α)
  simp only [SatisfiesNormSCBCornerEq, satisfiesSCBCornerEq_iff, normCellPlanck,
    normCornerIntensity_apply, scbInternalHalfPlus_def, scbInternalHalfMinus_def,
    scbUpstreamPlus_def, scbUpstreamMinus_def]
  rw [mul_assoc ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ, norm_plus_cancel hc hfp,
    mul_assoc ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ, norm_minus_cancel hc hfm]
  have htime :
      I_curr (g, m, i, α) / φ_cell_curr g i -
          (φ_cell_prev g i / φ_cell_curr g i) * (I_prev (g, m, i, α) / φ_cell_prev g i) =
        (I_curr (g, m, i, α) - I_prev (g, m, i, α)) / φ_cell_curr g i := by field_simp [hc, hp]
  have hplus_div :
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then normCornerIntensity φ_cell_curr I_curr (g, m, i, α)
       else match mesh.neighborPlus i α with
         | some (i', α') =>
             (φ_cell_curr g i' / φ_cell_curr g i) *
               normCornerIntensity φ_cell_curr I_curr (g, m, i', α')
         | none => I_inPlus g m i α / φ_cell_curr g i) =
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then I_curr (g, m, i, α)
       else match mesh.neighborPlus i α with
         | some (i', α') => I_curr (g, m, i', α')
         | none => I_inPlus g m i α) / φ_cell_curr g i := by
    simp only [normCornerIntensity_apply]; split_ifs
    · rfl
    · cases hnp : mesh.neighborPlus i α with
      | none => rfl | some q => have hcq := hφc g q.1; simp only; field_simp [hc, hcq]
  have hminus_div :
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then
          normCornerIntensity φ_cell_curr I_curr (g, m, i, α)
       else match mesh.neighborMinus i α with
         | some (i'', α'') =>
             (φ_cell_curr g i'' / φ_cell_curr g i) *
               normCornerIntensity φ_cell_curr I_curr (g, m, i'', α'')
         | none => I_inMinus g m i α / φ_cell_curr g i) =
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then I_curr (g, m, i, α)
       else match mesh.neighborMinus i α with
         | some (i'', α'') => I_curr (g, m, i'', α'')
         | none => I_inMinus g m i α) / φ_cell_curr g i := by
    simp only [normCornerIntensity_apply]; split_ifs
    · rfl
    · cases hnm : mesh.neighborMinus i α with
      | none => rfl | some q => have hcq := hφc g q.1; simp only; field_simp [hc, hcq]
  rw [hplus_div, hminus_div, htime]
  let U_p := if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then I_curr (g, m, i, α)
    else match mesh.neighborPlus i α with
      | some (i', α') => I_curr (g, m, i', α') | none => I_inPlus g m i α
  let U_m := if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then I_curr (g, m, i, α)
    else match mesh.neighborMinus i α with
      | some (i'', α'') => I_curr (g, m, i'', α'') | none => I_inMinus g m i α
  let lhsN :=
    (mesh.area i α / (c * dt)) * ((I_curr (g, m, i, α) - I_prev (g, m, i, α)) / φ_cell_curr g i) +
      (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * (U_p / φ_cell_curr g i) +
        ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * (U_m / φ_cell_curr g i) +
        ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ *
          ((1 / 2 : ℝ) * (I_curr (g, m, i, α) / φ_cell_curr g i +
            I_curr (g, m, i, mesh.nextCorner α) / φ_cell_curr g i)) +
        ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ *
          ((1 / 2 : ℝ) * (I_curr (g, m, i, α) / φ_cell_curr g i +
            I_curr (g, m, i, mesh.prevCorner α) / φ_cell_curr g i))) +
      κ g i * mesh.area i α * (I_curr (g, m, i, α) / φ_cell_curr g i)
  let lhsB :=
    (mesh.area i α / (c * dt)) * (I_curr (g, m, i, α) - I_prev (g, m, i, α)) +
      (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * U_p + ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ * U_m +
        ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ *
          ((1 / 2 : ℝ) * (I_curr (g, m, i, α) + I_curr (g, m, i, mesh.nextCorner α))) +
        ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ *
          ((1 / 2 : ℝ) * (I_curr (g, m, i, α) + I_curr (g, m, i, mesh.prevCorner α)))) +
      κ g i * I_curr (g, m, i, α) * mesh.area i α
  have hrel : lhsN = lhsB / φ_cell_curr g i := by dsimp only [lhsN, lhsB]; field_simp [hc]
  change (lhsN = κ g i * (B g i / φ_cell_curr g i) * mesh.area i α) ↔
    (lhsB = κ g i * B g i * mesh.area i α)
  rw [hrel, show κ g i * (B g i / φ_cell_curr g i) * mesh.area i α =
      (κ g i * B g i * mesh.area i α) / φ_cell_curr g i by ring]
  constructor
  · intro h; exact (div_left_inj₀ hc).mp h
  · intro h; rw [h]

/-- Equivalence between `SatisfiesNormSCBScheme` and `SatisfiesDiscreteNBTEOp`
(Eq. (67)) when `φ_cell_curr` and `φ_face` are everywhere nonzero. -/
theorem satisfiesNormSCBScheme_iff_satisfiesDiscreteNBTEOp (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (φ_face : Fin G → Fin X → Fin C → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (hφc : ∀ g i, φ_cell_curr g i ≠ 0) (hφf : ∀ g i α, φ_face g i α ≠ 0) :
    SatisfiesNormSCBScheme mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr φ_face
        I_inPlus I_inMinus Ibar_prev Ibar_curr ↔
      SatisfiesDiscreteNBTEOp mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr
        I_inPlus I_inMinus Ibar_prev Ibar_curr := by
  rw [satisfiesNormSCBScheme_iff, satisfiesDiscreteNBTEOp_iff, funext_iff]
  constructor
  · intro h p; rcases p with ⟨g, m, i, α⟩; have hgm := h g m i α
    simp only [SatisfiesNormSCBCornerEq] at hgm
    rw [mul_assoc ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ, norm_plus_cancel (hφc g i) (hφf g i α),
      mul_assoc ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ,
      norm_minus_cancel (hφc g i) (hφf g i (mesh.prevCorner α))] at hgm
    simp only [Pi.add_apply, Pi.sub_apply, scbTimeMatrix_mulVec, nbteTimePrevMatrix_mulVec,
      nbteTransportMatrix_mulVec, nbteSourceVec_apply]
    by_cases hp : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ <;>
      by_cases hm : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ <;>
      cases hnp : mesh.neighborPlus i α <;> cases hnm : mesh.neighborMinus i α <;>
      simp only [hp, hm, ↓reduceIte, hnp, hnm] at hgm ⊢ <;> linarith
  · intro h g m i α; have hp := h (g, m, i, α)
    simp only [Pi.add_apply, Pi.sub_apply, scbTimeMatrix_mulVec, nbteTimePrevMatrix_mulVec,
      nbteTransportMatrix_mulVec, nbteSourceVec_apply] at hp
    simp only [SatisfiesNormSCBCornerEq]
    rw [mul_assoc ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ, norm_plus_cancel (hφc g i) (hφf g i α),
      mul_assoc ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ,
      norm_minus_cancel (hφc g i) (hφf g i (mesh.prevCorner α))]
    by_cases hpc : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ <;>
      by_cases hmc : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ <;>
      cases hnp : mesh.neighborPlus i α <;> cases hnm : mesh.neighborMinus i α <;>
      simp only [hpc, hmc, ↓reduceIte, hnp, hnm] at hp ⊢ <;> linarith

/-- Full algebraic consistency bridge (Eq. (50) ↔ Eq. (67)): when cell
zeroth moments `φ_cell_prev g i` and `φ_cell_curr g i` are everywhere nonzero, the normalized
intensities solve `SatisfiesDiscreteNBTEOp` iff `I_prev, I_curr` solve `SatisfiesSCBScheme`. -/
theorem satisfiesDiscreteNBTEOp_normCornerIntensity_iff_satisfiesSCBScheme
    (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (hφc : ∀ g i, φ_cell_curr g i ≠ 0) (hφp : ∀ g i, φ_cell_prev g i ≠ 0) :
    SatisfiesDiscreteNBTEOp mesh c dt Ω₂ κ (normCellPlanck φ_cell_curr B)
        φ_cell_prev φ_cell_curr I_inPlus I_inMinus
        (normCornerIntensity φ_cell_prev I_prev) (normCornerIntensity φ_cell_curr I_curr) ↔
      SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr := by
  have h1 : ∀ (g : Fin G) (i : Fin X) (α : Fin C), (1 : ℝ) ≠ 0 := fun _ _ _ ↦ one_ne_zero
  rw [← satisfiesNormSCBScheme_iff_satisfiesDiscreteNBTEOp mesh c dt Ω₂ κ
    (normCellPlanck φ_cell_curr B) φ_cell_prev φ_cell_curr (fun _ _ _ ↦ 1) I_inPlus I_inMinus
    (normCornerIntensity φ_cell_prev I_prev) (normCornerIntensity φ_cell_curr I_curr) hφc h1]
  exact satisfiesNormSCBScheme_iff_satisfiesSCBScheme mesh c dt Ω₂ κ B φ_cell_prev φ_cell_curr
    (fun _ _ _ ↦ 1) I_inPlus I_inMinus I_prev I_curr hφc hφp h1

/-- Coercive quadratic form identity on any single-cell well-formed mesh (`neighborPlus = none`,
`neighborMinus = none`). -/
theorem dotProduct_scbTimeMatrix_add_nbteTransportMatrix_singleCell
    (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ φ_cell : Fin G → Fin X → ℝ)
    (hnp : ∀ i α, mesh.neighborPlus i α = none) (hnm : ∀ i α, mesh.neighborMinus i α = none)
    (u : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    dotProduct u ((scbTimeMatrix mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell) *ᵥ u) =
      ∑ g : Fin G, ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C,
        (mesh.area i α / (c * dt) + κ g i * mesh.area i α +
          (1 / 2 : ℝ) * (|⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| +
            |⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ|)) * u (g, m, i, α) ^ 2 := by
  have hhalf : ∀ g m i,
      ∑ α : Fin C, u (g, m, i, α) *
          (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh u g m i α +
            ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh u g m i α) =
        ∑ α : Fin C, (1 / 2 : ℝ) *
          (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ) *
          u (g, m, i, α) ^ 2 := by
    intro g m i
    have hcross :
        ∑ α : Fin C,
            (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, α) * u (g, m, i, mesh.nextCorner α) +
              ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * u (g, m, i, α) *
                u (g, m, i, mesh.prevCorner α)) = 0 := by
      rw [Finset.sum_add_distrib]
      have hshift :
          ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * u (g, m, i, α) *
              u (g, m, i, mesh.prevCorner α) =
            ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfMinus i (mesh.nextCorner α)⟫_ℝ *
              u (g, m, i, mesh.nextCorner α) *
              u (g, m, i, mesh.prevCorner (mesh.nextCorner α)) :=
        (Equiv.sum_comp mesh.nextCorner
          (fun β ↦ ⟪Ω₂ m, mesh.edgeVecHalfMinus i β⟫_ℝ * u (g, m, i, β) *
            u (g, m, i, mesh.prevCorner β))).symm
      rw [hshift]
      simp only [hw.edgeVecHalfMinus_nextCorner, inner_neg_right, hw.prevCorner_eq_symm,
        Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
      have hcomm :
          ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, α) *
              u (g, m, i, mesh.nextCorner α) =
            ∑ α : Fin C, ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, mesh.nextCorner α) *
              u (g, m, i, α) := by refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
      rw [hcomm]; ring
    have hexp : ∀ α : Fin C,
        u (g, m, i, α) *
            (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh u g m i α +
              ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh u g m i α) =
          (1 / 2 : ℝ) *
              (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ) *
              u (g, m, i, α) ^ 2 +
            (1 / 2 : ℝ) *
              (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * u (g, m, i, α) *
                  u (g, m, i, mesh.nextCorner α) +
                ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * u (g, m, i, α) *
                  u (g, m, i, mesh.prevCorner α)) := by
      intro α; simp only [scbInternalHalfPlus_def, scbInternalHalfMinus_def]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  have hedge : ∀ m i α, ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ =
        - (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ) := by
    intro m i α
    have hin : ⟪Ω₂ m, mesh.edgeVecPlus i α + mesh.edgeVecMinus i α +
        mesh.edgeVecHalfPlus i α + mesh.edgeVecHalfMinus i α⟫_ℝ = 0 := by
      rw [hw.edgeVec_sum_zero i α, inner_zero_right]
    simp only [inner_add_right] at hin; linarith
  have hupw_abs : ∀ m i α,
      (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ else 0) -
          (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ =
        (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| := by
    intro m i α
    have hin_eq : ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ =
        mesh.lenPlus i α * ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ := by
      rw [CornerCellMesh.edgeVecPlus_def, inner_smul_right]
    have hlen := hw.lenPlus_pos i α; by_cases hsign : 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ
    · have hp : 0 ≤ ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ := by rw [hin_eq]; exact mul_nonneg hlen.le hsign
      simp only [hsign, ↓reduceIte, abs_of_nonneg hp]; ring
    · have hn : ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ < 0 := by
        rw [hin_eq]; exact mul_neg_of_pos_of_neg hlen (lt_of_not_ge hsign)
      simp only [hsign, ↓reduceIte, abs_of_neg hn]; ring
  have hupw_abs_m : ∀ m i α,
      (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ else 0) -
          (1 / 2 : ℝ) * ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ =
        (1 / 2 : ℝ) * |⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ| := by
    intro m i α
    have hin_eq : ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ =
        mesh.lenMinus i α * ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ := by
      rw [CornerCellMesh.edgeVecMinus_def, inner_smul_right]
    have hlen := hw.lenMinus_pos i α; by_cases hsign : 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ
    · have hp : 0 ≤ ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ := by
        rw [hin_eq]; exact mul_nonneg hlen.le hsign
      simp only [hsign, ↓reduceIte, abs_of_nonneg hp]; ring
    · have hn : ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ < 0 := by
        rw [hin_eq]; exact mul_neg_of_pos_of_neg hlen (lt_of_not_ge hsign)
      simp only [hsign, ↓reduceIte, abs_of_neg hn]; ring
  rw [Matrix.add_mulVec, dotProduct_add]
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsingle : ∀ α : Fin C,
      u (g, m, i, α) * (scbTimeMatrix mesh c dt *ᵥ u) (g, m, i, α) +
        u (g, m, i, α) * (nbteTransportMatrix mesh Ω₂ κ φ_cell *ᵥ u) (g, m, i, α) =
      (mesh.area i α / (c * dt) + κ g i * mesh.area i α +
          (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ else 0) +
          (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ else 0)) *
          u (g, m, i, α) ^ 2 +
        u (g, m, i, α) *
          (⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh u g m i α +
            ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh u g m i α) := by
    intro α; simp only [scbTimeMatrix_mulVec, nbteTransportMatrix_mulVec, hnp i α, hnm i α]
    split_ifs <;> ring
  rw [← Finset.sum_add_distrib]
  simp_rw [hsingle, Finset.sum_add_distrib, hhalf g m i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hedge m i α]
  have hlin :
      ((mesh.area i α / (c * dt) + κ g i * mesh.area i α +
          (if 0 ≤ ⟪Ω₂ m, mesh.normalPlus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ else 0) +
          (if 0 ≤ ⟪Ω₂ m, mesh.normalMinus i α⟫_ℝ then ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ else 0)) +
          (1 / 2 : ℝ) * (-(⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ + ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ))) =
        (mesh.area i α / (c * dt) + κ g i * mesh.area i α +
          (1 / 2 : ℝ) *
            (|⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| + |⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ|)) := by
    linarith [hupw_abs m i α, hupw_abs_m m i α]
  rw [← hlin]; ring

/-- **Single-Cell Unconditional SCB/NBTE Invertibility**: on any single-cell well-formed mesh
(`neighborPlus = none`, `neighborMinus = none`) with `0 < c`, `0 < dt`, `0 ≤ κ`,
`scbTimeMatrix mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell` is unconditionally invertible. -/
theorem isUnit_scbTimeMatrix_add_nbteTransportMatrix_singleCell
    (mesh : CornerCellMesh X C) (hw : mesh.IsWellFormed) {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) (hκ : ∀ g i, 0 ≤ κ g i)
    (φ_cell : Fin G → Fin X → ℝ)
    (hnp : ∀ i α, mesh.neighborPlus i α = none) (hnm : ∀ i α, mesh.neighborMinus i α = none) :
    IsUnit (scbTimeMatrix mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv; let d := u - v
  have hu : (scbTimeMatrix mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell) *ᵥ d = 0 := by
    change (scbTimeMatrix mesh c dt + nbteTransportMatrix mesh Ω₂ κ φ_cell) *ᵥ (u - v) = 0
    rw [Matrix.mulVec_sub, huv, sub_self]
  suffices hzero_d : d = 0 from sub_eq_zero.mp hzero_d
  ext p
  have hquad := dotProduct_scbTimeMatrix_add_nbteTransportMatrix_singleCell mesh hw c dt Ω₂ κ
    φ_cell hnp hnm d
  rw [hu, dotProduct_zero] at hquad
  let wcoef : Fin G → Fin M → Fin X → Fin C → ℝ := fun g m i α ↦
    mesh.area i α / (c * dt) + κ g i * mesh.area i α +
      (1 / 2 : ℝ) * (|⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ| + |⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ|)
  have hw_pos : ∀ g m i α, 0 < wcoef g m i α := by
    intro g m i α
    have harea := hw.area_pos i α; have hcdt := mul_pos hc hdt
    have hk := mul_nonneg (hκ g i) harea.le; dsimp only [wcoef]; positivity
  have hterm_nonneg : ∀ g m i α, 0 ≤ wcoef g m i α * d (g, m, i, α) ^ 2 := fun g m i α ↦
    mul_nonneg (hw_pos g m i α).le (sq_nonneg _)
  have hzero : ∀ g ∈ (Finset.univ : Finset (Fin G)),
      ∑ m : Fin M, ∑ i : Fin X, ∑ α : Fin C, wcoef g m i α * d (g, m, i, α) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun g _ ↦ Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun α _ ↦ hterm_nonneg g m i α)).mp hquad.symm
  rcases p with ⟨g, m, i, α⟩
  have hg : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      ∑ i : Fin X, ∑ α : Fin C, wcoef g m i α * d (g, m, i, α) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun α _ ↦ hterm_nonneg g m i α)).mp (hzero g (Finset.mem_univ g))
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin X)),
      ∑ α : Fin C, wcoef g m i α * d (g, m, i, α) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
      Finset.sum_nonneg fun α _ ↦ hterm_nonneg g m i α)).mp (hg m (Finset.mem_univ m))
  have hi : ∀ α ∈ (Finset.univ : Finset (Fin C)), wcoef g m i α * d (g, m, i, α) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun α _ ↦ hterm_nonneg g m i α)).mp
      (hm i (Finset.mem_univ i))
  rcases mul_eq_zero.mp (hi α (Finset.mem_univ α)) with hcoef | hdsq
  · exact False.elim ((hw_pos g m i α).ne' hcoef)
  · exact sq_eq_zero_iff.mp hdsq

/-- Concrete instantiation of unconditional invertibility on `rectCornerCellMesh 1 1 dx dy`. -/
theorem isUnit_scbTimeMatrix_add_nbteTransportMatrix_rectSingleCell
    {dx dy c dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin (1 * 1) → ℝ)
    (hκ : ∀ g i, 0 ≤ κ g i) (φ_cell : Fin G → Fin (1 * 1) → ℝ) :
    IsUnit (scbTimeMatrix (rectCornerCellMesh 1 1 dx dy) c dt +
      nbteTransportMatrix (rectCornerCellMesh 1 1 dx dy) Ω₂ κ φ_cell) := by
  refine isUnit_scbTimeMatrix_add_nbteTransportMatrix_singleCell (rectCornerCellMesh 1 1 dx dy)
    (isWellFormed_rectCornerCellMesh 1 1 hdx hdy) hc hdt Ω₂ κ hκ φ_cell ?_ ?_
  · intro i α; exact rectCornerCellMesh_neighborPlus_singleCell dx dy i α
  · intro i α; exact rectCornerCellMesh_neighborMinus_singleCell dx dy i α

end NormalizedSCB

/-! ### 5. Discrete Quadrature Projection and 2D Finite-Volume LOQD Consistency -/

section DiscreteLOQDConsistency

variable {G M X C : ℕ}

/-- Discrete angular quadrature summation operator `\mathcal{K}_h` (Section 6, line 1060). -/
def discreteQuadSumOp (w : Fin M → ℝ) (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    Fin G → Fin X → Fin C → ℝ := fun g i α ↦ ∑ m : Fin M, w m * I (g, m, i, α)

@[simp, grind =]
theorem discreteQuadSumOp_apply (w : Fin M → ℝ) (I : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (g : Fin G) (i : Fin X) (α : Fin C) :
    discreteQuadSumOp w I g i α = ∑ m : Fin M, w m * I (g, m, i, α) := by rfl

/-- Discrete first angular moment summation `\sum_{m=1}^M w_m \Omega_m I_{g,m,i,\alpha}`. -/
noncomputable def discreteFluxSumOp (w : Fin M → ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (I : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    Fin G → Fin X → Fin C → EuclideanSpace ℝ (Fin 2) :=
  fun g i α ↦ ∑ m : Fin M, (w m * I (g, m, i, α)) • Ω₂ m

/-- **Consistent Discrete Moment Projection (`\phi_{h,g}^{lo} = \phi_{h,g}^{ho}`)**: any `φ_lo`
solving the quadrature-summed discrete corner balance equation equals `discreteQuadSumOp w I_curr`
identically. -/
theorem corner_moment_lo_eq_ho_of_scb (mesh : CornerCellMesh X C) {c dt : ℝ}
    (w : Fin M → ℝ) (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (hscb : SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr)
    (φ_lo : Fin G → Fin X → Fin C → ℝ)
    (hlo : ∀ g i α,
      (mesh.area i α / (c * dt)) * (φ_lo g i α - discreteQuadSumOp w I_prev g i α) +
        (⟪∑ m : Fin M, (w m * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α) • Ω₂ m,
            mesh.edgeVecPlus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α) • Ω₂ m,
            mesh.edgeVecMinus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbInternalHalfPlus mesh I_curr g m i α) • Ω₂ m,
            mesh.edgeVecHalfPlus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbInternalHalfMinus mesh I_curr g m i α) • Ω₂ m,
            mesh.edgeVecHalfMinus i α⟫_ℝ) +
        κ g i * φ_lo g i α * mesh.area i α =
        κ g i * B g i * mesh.area i α * (∑ m : Fin M, w m))
    (hcoef : ∀ g i α, mesh.area i α / (c * dt) + κ g i * mesh.area i α ≠ 0) :
    φ_lo = discreteQuadSumOp w I_curr := by
  ext g i α; rw [satisfiesSCBScheme_iff] at hscb; simp_rw [satisfiesSCBCornerEq_iff] at hscb
  have hsum :
      ∑ m : Fin M, w m *
          ((mesh.area i α / (c * dt)) * (I_curr (g, m, i, α) - I_prev (g, m, i, α)) +
            (⟪Ω₂ m, mesh.edgeVecPlus i α⟫_ℝ * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α +
              ⟪Ω₂ m, mesh.edgeVecMinus i α⟫_ℝ *
                scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α +
              ⟪Ω₂ m, mesh.edgeVecHalfPlus i α⟫_ℝ * scbInternalHalfPlus mesh I_curr g m i α +
              ⟪Ω₂ m, mesh.edgeVecHalfMinus i α⟫_ℝ * scbInternalHalfMinus mesh I_curr g m i α) +
            κ g i * I_curr (g, m, i, α) * mesh.area i α) =
        ∑ m : Fin M, w m * (κ g i * B g i * mesh.area i α) :=
    Finset.sum_congr rfl fun m _ ↦ congrArg (w m * ·) (hscb g m i α)
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hinner_sum : ∀ (f : Fin M → ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ∑ m : Fin M, w m * (⟪Ω₂ m, v⟫_ℝ * f m) = ⟪∑ m : Fin M, (w m * f m) • Ω₂ m, v⟫_ℝ := by
    intro f v; rw [sum_inner]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]; ring
  have hho_eq :
      (mesh.area i α / (c * dt)) *
          (discreteQuadSumOp w I_curr g i α - discreteQuadSumOp w I_prev g i α) +
        (⟪∑ m : Fin M, (w m * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α) • Ω₂ m,
            mesh.edgeVecPlus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α) • Ω₂ m,
            mesh.edgeVecMinus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbInternalHalfPlus mesh I_curr g m i α) • Ω₂ m,
            mesh.edgeVecHalfPlus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbInternalHalfMinus mesh I_curr g m i α) • Ω₂ m,
            mesh.edgeVecHalfMinus i α⟫_ℝ) +
        κ g i * discreteQuadSumOp w I_curr g i α * mesh.area i α =
      κ g i * B g i * mesh.area i α * (∑ m : Fin M, w m) := by
    rw [← hinner_sum (fun m ↦ scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α),
      ← hinner_sum (fun m ↦ scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α),
      ← hinner_sum (fun m ↦ scbInternalHalfPlus mesh I_curr g m i α),
      ← hinner_sum (fun m ↦ scbInternalHalfMinus mesh I_curr g m i α)]
    have ht : (mesh.area i α / (c * dt)) *
        (discreteQuadSumOp w I_curr g i α - discreteQuadSumOp w I_prev g i α) =
        ∑ m : Fin M, w m * ((mesh.area i α / (c * dt)) *
          (I_curr (g, m, i, α) - I_prev (g, m, i, α))) := by
      simp only [discreteQuadSumOp_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hk : κ g i * discreteQuadSumOp w I_curr g i α * mesh.area i α =
        ∑ m : Fin M, w m * (κ g i * I_curr (g, m, i, α) * mesh.area i α) := by
      simp only [discreteQuadSumOp_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hr : κ g i * B g i * mesh.area i α * (∑ m : Fin M, w m) =
        ∑ m : Fin M, w m * (κ g i * B g i * mesh.area i α) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [ht, hk, hr]; exact hsum
  have hdiff : (mesh.area i α / (c * dt) + κ g i * mesh.area i α) *
      (φ_lo g i α - discreteQuadSumOp w I_curr g i α) = 0 := by linarith [hlo g i α, hho_eq]
  rcases mul_eq_zero.mp hdiff with hz | hsub
  · exact False.elim (hcoef g i α hz)
  · exact sub_eq_zero.mp hsub

/-- **Consistent Cell-Average Moment Identity**: any `φ_lo` solving the quadrature-summed discrete
corner balance equation alongside `SatisfiesSCBScheme` has cell-area-weighted average agreeing
identically with `cellAvgZerothMoment`. -/
theorem cell_moment_lo_eq_ho_of_scb (mesh : CornerCellMesh X C) {c dt : ℝ}
    (w : Fin M → ℝ) (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (hscb : SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr)
    (φ_lo : Fin G → Fin X → Fin C → ℝ)
    (hlo : ∀ g i α,
      (mesh.area i α / (c * dt)) * (φ_lo g i α - discreteQuadSumOp w I_prev g i α) +
        (⟪∑ m : Fin M, (w m * scbUpstreamPlus mesh Ω₂ I_curr I_inPlus g m i α) • Ω₂ m,
            mesh.edgeVecPlus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbUpstreamMinus mesh Ω₂ I_curr I_inMinus g m i α) • Ω₂ m,
            mesh.edgeVecMinus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbInternalHalfPlus mesh I_curr g m i α) • Ω₂ m,
            mesh.edgeVecHalfPlus i α⟫_ℝ +
          ⟪∑ m : Fin M, (w m * scbInternalHalfMinus mesh I_curr g m i α) • Ω₂ m,
            mesh.edgeVecHalfMinus i α⟫_ℝ) +
        κ g i * φ_lo g i α * mesh.area i α =
        κ g i * B g i * mesh.area i α * (∑ m : Fin M, w m))
    (hcoef : ∀ g i α, mesh.area i α / (c * dt) + κ g i * mesh.area i α ≠ 0)
    (g : Fin G) (i : Fin X) :
    (1 / mesh.cellArea i) * ∑ α : Fin C, mesh.area i α * φ_lo g i α =
      cellAvgZerothMoment mesh w I_curr g i := by
  have hφ := corner_moment_lo_eq_ho_of_scb mesh w Ω₂ κ B I_inPlus I_inMinus I_prev I_curr hscb
    φ_lo hlo hcoef
  rw [hφ, cellAvgZerothMoment_def]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_; congr 1
  simp only [discreteQuadSumOp_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

/-- Cell- and face-average grid unknowns of the 2D Cartesian 2nd-order FV LOQD scheme. -/
@[ext] structure FVCellUnknowns where
  /-- Cell-average radiation energy density `E_{i, c}`. -/
  energyCell : ℝ
  /-- Left-face average radiation energy density `E_{i, L}`. -/
  energyL : ℝ
  /-- Right-face average radiation energy density `E_{i, R}`. -/
  energyR : ℝ
  /-- Bottom-face average radiation energy density `E_{i, B}`. -/
  energyB : ℝ
  /-- Top-face average radiation energy density `E_{i, T}`. -/
  energyT : ℝ
  /-- Left-face average normal radiation flux `F_{x, i, L}`. -/
  fluxXL : ℝ
  /-- Right-face average normal radiation flux `F_{x, i, R}`. -/
  fluxXR : ℝ
  /-- Bottom-face average normal radiation flux `F_{y, i, B}`. -/
  fluxYB : ℝ
  /-- Top-face average normal radiation flux `F_{y, i, T}`. -/
  fluxYT : ℝ

/-- Grid functions of the Eddington tensor on the 2D Cartesian FV cell. -/
@[ext] structure FVEddingtonGrid where
  /-- Cell-average `xx` Eddington factor `f_{xx, i, c}`. -/
  fxxCell : ℝ
  /-- Cell-average `yy` Eddington factor `f_{yy, i, c}`. -/
  fyyCell : ℝ
  /-- Left-face average `xx` Eddington factor `f_{xx, i, L}`. -/
  fxxL : ℝ
  /-- Left-face average `xy` Eddington factor `f_{xy, i, L}`. -/
  fxyL : ℝ
  /-- Right-face average `xx` Eddington factor `f_{xx, i, R}`. -/
  fxxR : ℝ
  /-- Right-face average `xy` Eddington factor `f_{xy, i, R}`. -/
  fxyR : ℝ
  /-- Bottom-face average `yy` Eddington factor `f_{yy, i, B}`. -/
  fyyB : ℝ
  /-- Bottom-face average `xy` Eddington factor `f_{xy, i, B}`. -/
  fxyB : ℝ
  /-- Top-face average `yy` Eddington factor `f_{yy, i, T}`. -/
  fyyT : ℝ
  /-- Top-face average `xy` Eddington factor `f_{xy, i, T}`. -/
  fxyT : ℝ

/-- Face-average boundary factors `(\beta_L, \beta_R, \beta_B, \beta_T)` on a 2D Cartesian FV
cell. -/
@[ext] structure FVBoundaryGrid where
  /-- Left-face average boundary factor `\beta_{i, L}`. -/
  βL : ℝ
  /-- Right-face average boundary factor `\beta_{i, R}`. -/
  βR : ℝ
  /-- Bottom-face average boundary factor `\beta_{i, B}`. -/
  βB : ℝ
  /-- Top-face average boundary factor `\beta_{i, T}`. -/
  βT : ℝ

/-- Face-average incoming half-range boundary fluxes on a 2D Cartesian FV cell. -/
@[ext] structure FVInflowGrid where
  /-- Left-face incoming half-range flux `F_{i, L}^{\mathrm{in}}`. -/
  inL : ℝ
  /-- Right-face incoming half-range flux `F_{i, R}^{\mathrm{in}}`. -/
  inR : ℝ
  /-- Bottom-face incoming half-range flux `F_{i, B}^{\mathrm{in}}`. -/
  inB : ℝ
  /-- Top-face incoming half-range flux `F_{i, T}^{\mathrm{in}}`. -/
  inT : ℝ

/-- Cell-local balance and half-cell momentum equations of the 2nd-order 2D Cartesian multigroup
FV LOQD scheme (Section 7). -/
@[expose] def SatisfiesMultigroupFVLOQDCellEqs {G X : ℕ} (c dt dx dy : ℝ)
    (κ B : Fin G → Fin X → ℝ)
    (U_prev U_curr : Fin G → Fin X → FVCellUnknowns)
    (F_ed : Fin G → Fin X → FVEddingtonGrid) : Prop :=
  ∀ g i,
    (U_curr g i).energyCell - (U_prev g i).energyCell +
        dt * (((U_curr g i).fluxXR - (U_curr g i).fluxXL) / dx +
          ((U_curr g i).fluxYT - (U_curr g i).fluxYB) / dy) +
        c * dt * κ g i * (U_curr g i).energyCell = 4 * Real.pi * dt * κ g i * B g i ∧
    ((U_curr g i).fluxXR - (U_prev g i).fluxXR) / (c * dt) +
        c * (((F_ed g i).fxxR * (U_curr g i).energyR -
              (F_ed g i).fxxCell * (U_curr g i).energyCell) / (dx / 2) +
            ((F_ed g i).fxyT * (U_curr g i).energyT -
              (F_ed g i).fxyB * (U_curr g i).energyB) / dy) + κ g i * (U_curr g i).fluxXR = 0 ∧
    ((U_curr g i).fluxXL - (U_prev g i).fluxXL) / (c * dt) +
        c * (((F_ed g i).fxxCell * (U_curr g i).energyCell -
              (F_ed g i).fxxL * (U_curr g i).energyL) / (dx / 2) +
            ((F_ed g i).fxyT * (U_curr g i).energyT -
              (F_ed g i).fxyB * (U_curr g i).energyB) / dy) + κ g i * (U_curr g i).fluxXL = 0 ∧
    ((U_curr g i).fluxYT - (U_prev g i).fluxYT) / (c * dt) +
        c * (((F_ed g i).fxyR * (U_curr g i).energyR -
              (F_ed g i).fxyL * (U_curr g i).energyL) / dx +
            ((F_ed g i).fyyT * (U_curr g i).energyT -
              (F_ed g i).fyyCell * (U_curr g i).energyCell) / (dy / 2)) +
        κ g i * (U_curr g i).fluxYT = 0 ∧
    ((U_curr g i).fluxYB - (U_prev g i).fluxYB) / (c * dt) +
        c * (((F_ed g i).fxyR * (U_curr g i).energyR -
              (F_ed g i).fxyL * (U_curr g i).energyL) / dx +
            ((F_ed g i).fyyCell * (U_curr g i).energyCell -
              (F_ed g i).fyyB * (U_curr g i).energyB) / (dy / 2)) +
        κ g i * (U_curr g i).fluxYB = 0

/-- Interior inter-cell face continuity for face-averaged energies and normal fluxes on an
`Nx × Ny` 2D Cartesian FV mesh. -/
@[expose] def SatisfiesGreyFVFaceContinuity {Nx Ny : ℕ} (U : Fin (Nx * Ny) → FVCellUnknowns) :
    Prop :=
  (∀ (ix : Fin Nx) (iy : Fin Ny) (hx : ix.1 + 1 < Nx),
    let i := finProdFinEquiv (ix, iy)
    let iR := finProdFinEquiv (⟨ix.1 + 1, hx⟩, iy)
    (U i).energyR = (U iR).energyL ∧ (U i).fluxXR = (U iR).fluxXL) ∧
  (∀ (ix : Fin Nx) (iy : Fin Ny) (hy : iy.1 + 1 < Ny),
    let i := finProdFinEquiv (ix, iy)
    let iT := finProdFinEquiv (ix, ⟨iy.1 + 1, hy⟩)
    (U i).energyT = (U iT).energyB ∧ (U i).fluxYT = (U iT).fluxYB)

/-- Multigroup interior inter-cell face continuity on an `Nx × Ny` 2D Cartesian FV mesh. -/
@[expose] def SatisfiesFVFaceContinuity {G Nx Ny : ℕ} (U : Fin G → Fin (Nx * Ny) → FVCellUnknowns) :
    Prop :=
  ∀ g : Fin G, SatisfiesGreyFVFaceContinuity (U g)

/-- Miften–Larsen FV boundary conditions (`n_Γ · F = c β E + 2 F^{in}`) on all four exterior
sides of an `Nx × Ny` 2D Cartesian FV mesh. -/
@[expose] def SatisfiesGreyFVBoundaryBC {Nx Ny : ℕ} (c : ℝ) (U : Fin (Nx * Ny) → FVCellUnknowns)
    (β : Fin (Nx * Ny) → FVBoundaryGrid) (F_in : Fin (Nx * Ny) → FVInflowGrid) : Prop :=
  ∀ (ix : Fin Nx) (iy : Fin Ny),
    let i := finProdFinEquiv (ix, iy)
    (ix.1 = 0 → -(U i).fluxXL = c * (β i).βL * (U i).energyL + 2 * (F_in i).inL) ∧
    (ix.1 + 1 = Nx → (U i).fluxXR = c * (β i).βR * (U i).energyR + 2 * (F_in i).inR) ∧
    (iy.1 = 0 → -(U i).fluxYB = c * (β i).βB * (U i).energyB + 2 * (F_in i).inB) ∧
    (iy.1 + 1 = Ny → (U i).fluxYT = c * (β i).βT * (U i).energyT + 2 * (F_in i).inT)

/-- Multigroup Miften–Larsen FV boundary conditions on all four exterior sides of an `Nx × Ny`
2D Cartesian FV mesh. -/
@[expose] def SatisfiesMultigroupFVBoundaryBC {G Nx Ny : ℕ} (c : ℝ)
    (U : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (β : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in : Fin G → Fin (Nx * Ny) → FVInflowGrid) : Prop :=
  ∀ g : Fin G, SatisfiesGreyFVBoundaryBC c (U g) (β g) (F_in g)

/-- Complete multigroup 2nd-order 2D Cartesian FV LOQD discrete system on an `Nx × Ny` mesh
(Section 7): cell/half-cell equations, interior face continuity, and Miften–Larsen BCs. -/
@[expose] def SatisfiesMultigroupFVLOQD {G : ℕ} (Nx Ny : ℕ) (c dt dx dy : ℝ)
    (κ B : Fin G → Fin (Nx * Ny) → ℝ)
    (U_prev U_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed : Fin G → Fin (Nx * Ny) → FVEddingtonGrid)
    (β : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in : Fin G → Fin (Nx * Ny) → FVInflowGrid) : Prop :=
  SatisfiesMultigroupFVLOQDCellEqs c dt dx dy κ B U_prev U_curr F_ed ∧
    SatisfiesFVFaceContinuity U_curr ∧
    SatisfiesMultigroupFVBoundaryBC c U_curr β F_in

/-- Definitional expansion of `Papers.arxiv_2308_15375.SatisfiesMultigroupFVLOQD`. -/
theorem satisfiesMultigroupFVLOQD_def {G Nx Ny : ℕ} (c dt dx dy : ℝ)
    (κ B : Fin G → Fin (Nx * Ny) → ℝ)
    (U_prev U_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed : Fin G → Fin (Nx * Ny) → FVEddingtonGrid)
    (β : Fin G → Fin (Nx * Ny) → FVBoundaryGrid)
    (F_in : Fin G → Fin (Nx * Ny) → FVInflowGrid) :
    SatisfiesMultigroupFVLOQD Nx Ny c dt dx dy κ B U_prev U_curr F_ed β F_in ↔
      SatisfiesMultigroupFVLOQDCellEqs c dt dx dy κ B U_prev U_curr F_ed ∧
        SatisfiesFVFaceContinuity U_curr ∧
        SatisfiesMultigroupFVBoundaryBC c U_curr β F_in := Iff.rfl

/-- Group-summed (total grey) FV unknowns `U_grey = ∑ g, U g` on cell `i`. -/
@[expose] def sumFVCellUnknowns {G : ℕ} (U : Fin G → FVCellUnknowns) : FVCellUnknowns where
  energyCell := ∑ g : Fin G, (U g).energyCell
  energyL := ∑ g : Fin G, (U g).energyL
  energyR := ∑ g : Fin G, (U g).energyR
  energyB := ∑ g : Fin G, (U g).energyB
  energyT := ∑ g : Fin G, (U g).energyT
  fluxXL := ∑ g : Fin G, (U g).fluxXL
  fluxXR := ∑ g : Fin G, (U g).fluxXR
  fluxYB := ∑ g : Fin G, (U g).fluxYB
  fluxYT := ∑ g : Fin G, (U g).fluxYT

/-- Cell-local balance and half-cell momentum equations of the 2nd-order 2D Cartesian effective
grey FV LOQD scheme (Section 7). -/
@[expose] def SatisfiesGreyFVLOQDCellEqs {X : ℕ} (c dt dx dy : ℝ)
    (κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT : Fin X → ℝ)
    (U_prev U_curr : Fin X → FVCellUnknowns) (F_ed : Fin X → FVEddingtonGrid) (srcB : Fin X → ℝ) :
    Prop := ∀ i,
    (U_curr i).energyCell - (U_prev i).energyCell +
        dt * (((U_curr i).fluxXR - (U_curr i).fluxXL) / dx +
          ((U_curr i).fluxYT - (U_curr i).fluxYB) / dy) +
        c * dt * κE i * (U_curr i).energyCell = 4 * Real.pi * dt * κB i * srcB i ∧
    ((U_curr i).fluxXR - (U_prev i).fluxXR) / (c * dt) +
        c * (((F_ed i).fxxR * (U_curr i).energyR -
              (F_ed i).fxxCell * (U_curr i).energyCell) / (dx / 2) +
            ((F_ed i).fxyT * (U_curr i).energyT -
              (F_ed i).fxyB * (U_curr i).energyB) / dy) +
        κFxR i * (U_curr i).fluxXR + ηxR i * (U_curr i).energyCell = 0 ∧
    ((U_curr i).fluxXL - (U_prev i).fluxXL) / (c * dt) +
        c * (((F_ed i).fxxCell * (U_curr i).energyCell -
              (F_ed i).fxxL * (U_curr i).energyL) / (dx / 2) +
            ((F_ed i).fxyT * (U_curr i).energyT -
              (F_ed i).fxyB * (U_curr i).energyB) / dy) +
        κFxL i * (U_curr i).fluxXL + ηxL i * (U_curr i).energyCell = 0 ∧
    ((U_curr i).fluxYT - (U_prev i).fluxYT) / (c * dt) +
        c * (((F_ed i).fxyR * (U_curr i).energyR -
              (F_ed i).fxyL * (U_curr i).energyL) / dx +
            ((F_ed i).fyyT * (U_curr i).energyT -
              (F_ed i).fyyCell * (U_curr i).energyCell) / (dy / 2)) +
        κFyT i * (U_curr i).fluxYT + ηyT i * (U_curr i).energyCell = 0 ∧
    ((U_curr i).fluxYB - (U_prev i).fluxYB) / (c * dt) +
        c * (((F_ed i).fxyR * (U_curr i).energyR -
              (F_ed i).fxyL * (U_curr i).energyL) / dx +
            ((F_ed i).fyyCell * (U_curr i).energyCell -
              (F_ed i).fyyB * (U_curr i).energyB) / (dy / 2)) +
        κFyB i * (U_curr i).fluxYB + ηyB i * (U_curr i).energyCell = 0

/-- Complete effective grey 2nd-order 2D Cartesian FV LOQD discrete system on an `Nx × Ny` mesh
(Section 7): cell/half-cell equations, interior face continuity, and Miften–Larsen BCs. -/
@[expose] def SatisfiesGreyFVLOQD (Nx Ny : ℕ) (c dt dx dy : ℝ)
    (κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT : Fin (Nx * Ny) → ℝ)
    (U_prev U_curr : Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed : Fin (Nx * Ny) → FVEddingtonGrid)
    (β : Fin (Nx * Ny) → FVBoundaryGrid) (F_in : Fin (Nx * Ny) → FVInflowGrid)
    (srcB : Fin (Nx * Ny) → ℝ) : Prop :=
  SatisfiesGreyFVLOQDCellEqs c dt dx dy κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT
      U_prev U_curr F_ed srcB ∧
    SatisfiesGreyFVFaceContinuity U_curr ∧
    SatisfiesGreyFVBoundaryBC c U_curr β F_in

/-- Definitional expansion of `Papers.arxiv_2308_15375.SatisfiesGreyFVLOQD`. -/
theorem satisfiesGreyFVLOQD_def (Nx Ny : ℕ) (c dt dx dy : ℝ)
    (κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT : Fin (Nx * Ny) → ℝ)
    (U_prev U_curr : Fin (Nx * Ny) → FVCellUnknowns)
    (F_ed : Fin (Nx * Ny) → FVEddingtonGrid)
    (β : Fin (Nx * Ny) → FVBoundaryGrid) (F_in : Fin (Nx * Ny) → FVInflowGrid)
    (srcB : Fin (Nx * Ny) → ℝ) :
    SatisfiesGreyFVLOQD Nx Ny c dt dx dy κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT
        U_prev U_curr F_ed β F_in srcB ↔
      SatisfiesGreyFVLOQDCellEqs c dt dx dy κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT
          U_prev U_curr F_ed srcB ∧
        SatisfiesGreyFVFaceContinuity U_curr ∧
        SatisfiesGreyFVBoundaryBC c U_curr β F_in := Iff.rfl

/-- Energy-weighted effective grey FV absorption opacity `⟨ϰ⟩_E` on cell `i`. -/
noncomputable def fvGreyOpacityE {G X : ℕ} (κ : Fin G → Fin X → ℝ)
    (U : Fin G → Fin X → FVCellUnknowns) (i : Fin X) : ℝ :=
  (∑ g : Fin G, κ g i * (U g i).energyCell) / (sumFVCellUnknowns (fun g ↦ U g i)).energyCell

/-- Definitional expansion of `Papers.arxiv_2308_15375.fvGreyOpacityE`. -/
theorem fvGreyOpacityE_def {G X : ℕ} (κ : Fin G → Fin X → ℝ)
    (U : Fin G → Fin X → FVCellUnknowns) (i : Fin X) :
    fvGreyOpacityE κ U i =
      (∑ g : Fin G, κ g i * (U g i).energyCell) /
        (sumFVCellUnknowns (fun g ↦ U g i)).energyCell := by rfl

/-- Planck-weighted effective grey FV emission opacity `⟨ϰ⟩_B` on cell `i`. -/
noncomputable def fvGreyOpacityB {G X : ℕ} (κ B : Fin G → Fin X → ℝ) (i : Fin X) : ℝ :=
  (∑ g : Fin G, κ g i * B g i) / (∑ g : Fin G, B g i)

/-- Definitional expansion of `Papers.arxiv_2308_15375.fvGreyOpacityB`. -/
theorem fvGreyOpacityB_def {G X : ℕ} (κ B : Fin G → Fin X → ℝ) (i : Fin X) :
    fvGreyOpacityB κ B i = (∑ g : Fin G, κ g i * B g i) / (∑ g : Fin G, B g i) := by rfl

/-- Flux-weighted effective grey FV opacity `⟨ϰ⟩_F = (∑_g ϰ_g |F_g|) / (∑_g |F_g|)` on a face. -/
@[expose] noncomputable def fvGreyOpacityFlux {G X : ℕ} (κ fl : Fin G → Fin X → ℝ)
    (i : Fin X) : ℝ :=
  (∑ g : Fin G, κ g i * |fl g i|) / (∑ g : Fin G, |fl g i|)

/-- Effective grey FV momentum compensation coefficient `η̄` for face flux `fl`. -/
@[expose] noncomputable def fvGreyCompensation {G X : ℕ} (κ : Fin G → Fin X → ℝ) (κF : Fin X → ℝ)
    (fl : Fin G → Fin X → ℝ) (U : Fin G → Fin X → FVCellUnknowns) (i : Fin X) : ℝ :=
  (∑ g : Fin G, (κ g i - κF i) * fl g i) / (sumFVCellUnknowns (fun g ↦ U g i)).energyCell

/-- Spectrum-averaged effective grey FV Eddington tensor grid on cell `i`. -/
@[expose] noncomputable def fvGreyEddingtonGrid {G X : ℕ} (U : Fin G → Fin X → FVCellUnknowns)
    (F_ed : Fin G → Fin X → FVEddingtonGrid) (i : Fin X) : FVEddingtonGrid :=
  let Ug := sumFVCellUnknowns (fun g ↦ U g i)
  { fxxCell := (∑ g, (F_ed g i).fxxCell * (U g i).energyCell) / Ug.energyCell
    fyyCell := (∑ g, (F_ed g i).fyyCell * (U g i).energyCell) / Ug.energyCell
    fxxL := (∑ g, (F_ed g i).fxxL * (U g i).energyL) / Ug.energyL
    fxyL := (∑ g, (F_ed g i).fxyL * (U g i).energyL) / Ug.energyL
    fxxR := (∑ g, (F_ed g i).fxxR * (U g i).energyR) / Ug.energyR
    fxyR := (∑ g, (F_ed g i).fxyR * (U g i).energyR) / Ug.energyR
    fyyB := (∑ g, (F_ed g i).fyyB * (U g i).energyB) / Ug.energyB
    fxyB := (∑ g, (F_ed g i).fxyB * (U g i).energyB) / Ug.energyB
    fyyT := (∑ g, (F_ed g i).fyyT * (U g i).energyT) / Ug.energyT
    fxyT := (∑ g, (F_ed g i).fxyT * (U g i).energyT) / Ug.energyT }

/-- Energy-weighted effective grey FV boundary factors on cell `i`. -/
@[expose] noncomputable def fvGreyBoundaryGrid {G X : ℕ} (U : Fin G → Fin X → FVCellUnknowns)
    (β : Fin G → Fin X → FVBoundaryGrid) (i : Fin X) : FVBoundaryGrid :=
  let Ug := sumFVCellUnknowns (fun g ↦ U g i)
  { βL := (∑ g, (β g i).βL * (U g i).energyL) / Ug.energyL
    βR := (∑ g, (β g i).βR * (U g i).energyR) / Ug.energyR
    βB := (∑ g, (β g i).βB * (U g i).energyB) / Ug.energyB
    βT := (∑ g, (β g i).βT * (U g i).energyT) / Ug.energyT }

/-- Total spectrum-integrated incoming boundary flux grid on cell `i`. -/
@[expose] def fvGreyInflowGrid {G X : ℕ} (F_in : Fin G → Fin X → FVInflowGrid)
    (i : Fin X) : FVInflowGrid where
  inL := ∑ g : Fin G, (F_in g i).inL
  inR := ∑ g : Fin G, (F_in g i).inR
  inB := ∑ g : Fin G, (F_in g i).inB
  inT := ∑ g : Fin G, (F_in g i).inT

private lemma fvMomentumGreyHelper {G : ℕ} {c dt d₁ d₂ κF : ℝ}
    {Ec f₁ f₂ f₃ f₄ e₁ e₂ e₃ e₄ fl_c fl_p κg : Fin G → ℝ}
    (hEc : ∑ g, Ec g ≠ 0) (he1 : ∑ g, e₁ g ≠ 0) (he2 : ∑ g, e₂ g ≠ 0)
    (he3 : ∑ g, e₃ g ≠ 0) (he4 : ∑ g, e₄ g ≠ 0)
    (hsum : ∑ g, ((fl_c g - fl_p g) / (c * dt) +
      c * ((f₁ g * e₁ g - f₂ g * e₂ g) / d₁ + (f₃ g * e₃ g - f₄ g * e₄ g) / d₂) +
      κg g * fl_c g) = 0) :
    ((∑ g, fl_c g) - (∑ g, fl_p g)) / (c * dt) +
      c * ((((∑ g, f₁ g * e₁ g) / ∑ g, e₁ g) * (∑ g, e₁ g) -
            ((∑ g, f₂ g * e₂ g) / ∑ g, e₂ g) * (∑ g, e₂ g)) / d₁ +
           (((∑ g, f₃ g * e₃ g) / ∑ g, e₃ g) * (∑ g, e₃ g) -
            ((∑ g, f₄ g * e₄ g) / ∑ g, e₄ g) * (∑ g, e₄ g)) / d₂) +
      κF * (∑ g, fl_c g) +
      ((∑ g, (κg g - κF) * fl_c g) / ∑ g, Ec g) * (∑ g, Ec g) = 0 := by
  rw [div_mul_cancel₀ _ he1, div_mul_cancel₀ _ he2, div_mul_cancel₀ _ he3,
    div_mul_cancel₀ _ he4, div_mul_cancel₀ _ hEc]
  have hlin : κF * ∑ g, fl_c g + ∑ g, (κg g - κF) * fl_c g = ∑ g, κg g * fl_c g := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [add_assoc _ (κF * _), hlin]
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    using hsum

/-- **Discrete FV Boundary Condition Consistency**: summing multigroup boundary relations yields the
effective grey boundary relation. -/
theorem satisfiesFVBoundaryCond_grey_of_multigroup {G : ℕ} {c : ℝ}
    {F_bnd E_bnd F_in β : Fin G → ℝ}
    (hbc : ∀ g, F_bnd g = c * β g * E_bnd g + 2 * F_in g) (hE : ∑ g : Fin G, E_bnd g ≠ 0) :
    let β_eff := (∑ g : Fin G, β g * E_bnd g) / ∑ g : Fin G, E_bnd g
    ∑ g : Fin G, F_bnd g = c * β_eff * (∑ g : Fin G, E_bnd g) + 2 * ∑ g : Fin G, F_in g := by
  intro β_eff
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin G))) rfl fun g _ ↦ hbc g
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hβ : c * β_eff * ∑ g : Fin G, E_bnd g = ∑ g : Fin G, c * β g * E_bnd g := by
    dsimp only [β_eff]; rw [mul_assoc, div_mul_cancel₀ _ hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hβ]; exact hsum

/-- **Discrete FV Multigroup-to-Grey Consistency**: summing multigroup 2nd-order FV LOQD equations,
interior face continuity, and Miften–Larsen boundary conditions over `g : Fin G` yields the
complete discrete effective grey FV LOQD system. -/
theorem satisfiesGreyFVLOQD_of_multigroup {G Nx Ny : ℕ} {c dt dx dy : ℝ}
    {κ B : Fin G → Fin (Nx * Ny) → ℝ}
    {U_prev U_curr : Fin G → Fin (Nx * Ny) → FVCellUnknowns}
    {F_ed : Fin G → Fin (Nx * Ny) → FVEddingtonGrid}
    {β : Fin G → Fin (Nx * Ny) → FVBoundaryGrid}
    {F_in : Fin G → Fin (Nx * Ny) → FVInflowGrid}
    (hmg : SatisfiesMultigroupFVLOQD Nx Ny c dt dx dy κ B U_prev U_curr F_ed β F_in)
    (hEc : ∀ i, (sumFVCellUnknowns (fun g ↦ U_curr g i)).energyCell ≠ 0)
    (hEL : ∀ i, (sumFVCellUnknowns (fun g ↦ U_curr g i)).energyL ≠ 0)
    (hER : ∀ i, (sumFVCellUnknowns (fun g ↦ U_curr g i)).energyR ≠ 0)
    (hEB : ∀ i, (sumFVCellUnknowns (fun g ↦ U_curr g i)).energyB ≠ 0)
    (hET : ∀ i, (sumFVCellUnknowns (fun g ↦ U_curr g i)).energyT ≠ 0)
    (hB : ∀ i, ∑ g : Fin G, B g i ≠ 0) (κFxL κFxR κFyB κFyT : Fin (Nx * Ny) → ℝ) :
    let U_grey_prev := fun i ↦ sumFVCellUnknowns (fun g ↦ U_prev g i)
    let U_grey_curr := fun i ↦ sumFVCellUnknowns (fun g ↦ U_curr g i)
    let κE := fvGreyOpacityE κ U_curr
    let κB := fvGreyOpacityB κ B
    let F_grey := fvGreyEddingtonGrid U_curr F_ed
    let β_grey := fvGreyBoundaryGrid U_curr β
    let F_in_grey := fvGreyInflowGrid F_in
    let ηxL := fvGreyCompensation κ κFxL (fun g i ↦ (U_curr g i).fluxXL) U_curr
    let ηxR := fvGreyCompensation κ κFxR (fun g i ↦ (U_curr g i).fluxXR) U_curr
    let ηyB := fvGreyCompensation κ κFyB (fun g i ↦ (U_curr g i).fluxYB) U_curr
    let ηyT := fvGreyCompensation κ κFyT (fun g i ↦ (U_curr g i).fluxYT) U_curr
    SatisfiesGreyFVLOQD Nx Ny c dt dx dy κE κB κFxL κFxR κFyB κFyT ηxL ηxR ηyB ηyT
      U_grey_prev U_grey_curr F_grey β_grey F_in_grey (fun i ↦ ∑ g, B g i) := by
  intro U_grey_prev U_grey_curr κE κB F_grey β_grey F_in_grey ηxL ηxR ηyB ηyT
  refine ⟨fun i ↦ ?_, ⟨fun ix iy hx ↦ ?_, fun ix iy hy ↦ ?_⟩, fun ix iy ↦ ?_⟩
  · have hEc_i := hEc i; have hB_i := hB i
    have h0 : ∑ g : Fin G, ((U_curr g i).energyCell - (U_prev g i).energyCell +
          dt * (((U_curr g i).fluxXR - (U_curr g i).fluxXL) / dx +
            ((U_curr g i).fluxYT - (U_curr g i).fluxYB) / dy) +
          c * dt * κ g i * (U_curr g i).energyCell) =
        ∑ g : Fin G, 4 * Real.pi * dt * κ g i * B g i :=
      Finset.sum_congr rfl fun g _ ↦ (hmg.1 g i).1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_div] at h0
      dsimp only [U_grey_curr, U_grey_prev, sumFVCellUnknowns, κE, κB,
        fvGreyOpacityE, fvGreyOpacityB] at hEc_i hB_i ⊢
      have hc1 : c * dt * ((∑ g : Fin G, κ g i * (U_curr g i).energyCell) /
          ∑ g : Fin G, (U_curr g i).energyCell) * (∑ g : Fin G, (U_curr g i).energyCell) =
          ∑ g : Fin G, c * dt * κ g i * (U_curr g i).energyCell := by
        rw [mul_assoc (c * dt), div_mul_cancel₀ _ hEc_i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by ring
      have hc2 : 4 * Real.pi * dt * ((∑ g : Fin G, κ g i * B g i) / ∑ g : Fin G, B g i) *
          ∑ g : Fin G, B g i = ∑ g : Fin G, 4 * Real.pi * dt * κ g i * B g i := by
        rw [mul_assoc (4 * Real.pi * dt), div_mul_cancel₀ _ hB_i, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hc1, hc2]; simpa only [Finset.mul_sum, mul_assoc] using h0
    · exact fvMomentumGreyHelper hEc_i (hER i) hEc_i (hET i) (hEB i) (by
        simpa [U_grey_curr, U_grey_prev, sumFVCellUnknowns, F_grey, ηxR, fvGreyEddingtonGrid,
          fvGreyCompensation] using Finset.sum_congr rfl fun g _ ↦ (hmg.1 g i).2.1)
    · exact fvMomentumGreyHelper hEc_i hEc_i (hEL i) (hET i) (hEB i) (by
        simpa [U_grey_curr, U_grey_prev, sumFVCellUnknowns, F_grey, ηxL, fvGreyEddingtonGrid,
          fvGreyCompensation] using Finset.sum_congr rfl fun g _ ↦ (hmg.1 g i).2.2.1)
    · exact fvMomentumGreyHelper hEc_i (hER i) (hEL i) (hET i) hEc_i (by
        simpa [U_grey_curr, U_grey_prev, sumFVCellUnknowns, F_grey, ηyT, fvGreyEddingtonGrid,
          fvGreyCompensation] using Finset.sum_congr rfl fun g _ ↦ (hmg.1 g i).2.2.2.1)
    · exact fvMomentumGreyHelper hEc_i (hER i) (hEL i) hEc_i (hEB i) (by
        simpa [U_grey_curr, U_grey_prev, sumFVCellUnknowns, F_grey, ηyB, fvGreyEddingtonGrid,
          fvGreyCompensation] using Finset.sum_congr rfl fun g _ ↦ (hmg.1 g i).2.2.2.2)
  · dsimp only [U_grey_curr, sumFVCellUnknowns]
    exact ⟨Finset.sum_congr rfl fun g _ ↦ ((hmg.2.1 g).1 ix iy hx).1,
      Finset.sum_congr rfl fun g _ ↦ ((hmg.2.1 g).1 ix iy hx).2⟩
  · dsimp only [U_grey_curr, sumFVCellUnknowns]
    exact ⟨Finset.sum_congr rfl fun g _ ↦ ((hmg.2.1 g).2 ix iy hy).1,
      Finset.sum_congr rfl fun g _ ↦ ((hmg.2.1 g).2 ix iy hy).2⟩
  · refine ⟨fun hix ↦ ?_, fun hix ↦ ?_, fun hiy ↦ ?_, fun hiy ↦ ?_⟩
    · simpa [U_grey_curr, β_grey, F_in_grey, sumFVCellUnknowns, fvGreyBoundaryGrid,
        fvGreyInflowGrid, Finset.sum_neg_distrib] using satisfiesFVBoundaryCond_grey_of_multigroup
          (fun g ↦ (hmg.2.2 g ix iy).1 hix) (hEL (finProdFinEquiv (ix, iy)))
    · exact satisfiesFVBoundaryCond_grey_of_multigroup
        (fun g ↦ (hmg.2.2 g ix iy).2.1 hix) (hER (finProdFinEquiv (ix, iy)))
    · simpa [U_grey_curr, β_grey, F_in_grey, sumFVCellUnknowns, fvGreyBoundaryGrid,
        fvGreyInflowGrid, Finset.sum_neg_distrib] using satisfiesFVBoundaryCond_grey_of_multigroup
          (fun g ↦ (hmg.2.2 g ix iy).2.2.1 hiy) (hEB (finProdFinEquiv (ix, iy)))
    · exact satisfiesFVBoundaryCond_grey_of_multigroup
        (fun g ↦ (hmg.2.2 g ix iy).2.2.2 hiy) (hET (finProdFinEquiv (ix, iy)))

/-- **Discrete FV Material Energy Balance (MEB) Consistency**: summing multigroup energy exchange
source yields the grey MEB source. -/
theorem satisfiesGreyFVMEB_of_multigroup {G : ℕ} {c dt a_R : ℝ}
    {ε_curr ε_prev T_curr : ℝ} {κ E_cell B : Fin G → ℝ}
    (hmeb : (ε_curr - ε_prev) / dt = ∑ g : Fin G, κ g * (c * E_cell g - 4 * Real.pi * B g))
    (hE : ∑ g : Fin G, E_cell g ≠ 0) (hB : ∑ g : Fin G, B g ≠ 0)
    (hB_tot : 4 * Real.pi * ∑ g : Fin G, B g = c * a_R * T_curr ^ 4) :
    let κE := (∑ g : Fin G, κ g * E_cell g) / ∑ g : Fin G, E_cell g
    let κB := (∑ g : Fin G, κ g * B g) / ∑ g : Fin G, B g
    (ε_curr - ε_prev) / dt = c * (κE * (∑ g : Fin G, E_cell g) - κB * a_R * T_curr ^ 4) := by
  intro κE κB
  have h1 : c * (κE * ∑ g : Fin G, E_cell g) = ∑ g : Fin G, κ g * (c * E_cell g) := by
    dsimp only [κE]; rw [div_mul_cancel₀ _ hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  have h2 : c * (κB * a_R * T_curr ^ 4) = ∑ g : Fin G, κ g * (4 * Real.pi * B g) := by
    rw [show c * (κB * a_R * T_curr ^ 4) = κB * (c * a_R * T_curr ^ 4) by ring, ← hB_tot]
    dsimp only [κB]; field_simp [hB]; rw [mul_assoc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
  exact hmeb.trans (Finset.sum_congr rfl fun g _ ↦ by ring)

end DiscreteLOQDConsistency

attribute [nolint defsWithUnderscore] cellAvgZerothMoment faceAvgZerothMoment normCornerIntensity
  normCellPlanck SatisfiesNormSCBCornerEq SatisfiesNormSCBAux normSCBUpstreamPlus
  normSCBUpstreamMinus SatisfiesNormSCBScheme SatisfiesNormSCBReducedOutIn
  SatisfiesNormSCBReducedInOut SatisfiesScaledNormSCBCornerEq nbteTimePrevMatrix nbteTransportMatrix
  nbteSourceVec SatisfiesDiscreteNBTEOp discreteQuadSumOp discreteFluxSumOp
  FVCellUnknowns.energyCell FVCellUnknowns.energyL FVCellUnknowns.energyR FVCellUnknowns.energyB
  FVCellUnknowns.energyT FVCellUnknowns.fluxXL FVCellUnknowns.fluxXR FVCellUnknowns.fluxYB
  FVCellUnknowns.fluxYT FVEddingtonGrid.fxxCell FVEddingtonGrid.fyyCell FVEddingtonGrid.fxxL
  FVEddingtonGrid.fxyL FVEddingtonGrid.fxxR FVEddingtonGrid.fxyR FVEddingtonGrid.fyyB
  FVEddingtonGrid.fxyB FVEddingtonGrid.fyyT FVEddingtonGrid.fxyT FVBoundaryGrid.βL FVBoundaryGrid.βR
  FVBoundaryGrid.βB FVBoundaryGrid.βT FVInflowGrid.inL FVInflowGrid.inR FVInflowGrid.inB
  FVInflowGrid.inT SatisfiesMultigroupFVLOQDCellEqs SatisfiesGreyFVFaceContinuity
  SatisfiesFVFaceContinuity SatisfiesGreyFVBoundaryBC SatisfiesMultigroupFVBoundaryBC
  SatisfiesMultigroupFVLOQD sumFVCellUnknowns SatisfiesGreyFVLOQDCellEqs SatisfiesGreyFVLOQD
  fvGreyOpacityE fvGreyOpacityB fvGreyOpacityFlux fvGreyCompensation fvGreyEddingtonGrid
  fvGreyBoundaryGrid fvGreyInflowGrid

end Papers.arxiv_2308_15375
