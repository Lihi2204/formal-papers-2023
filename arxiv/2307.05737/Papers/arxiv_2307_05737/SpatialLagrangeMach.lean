module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios N. Zachos, "D'Alembert-Lagrange
   principle for point masses yields a system of weighted balancing unit vectors in the three
   dimensional Euclidean Space", arXiv:2307.05737 (v1), https://arxiv.org/abs/2307.05737v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2307_05737.Defs
public import Papers.arxiv_2307_05737.PlanarLagrangeMach
public import Papers.arxiv_2307_05737.WeightedFermat

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Spatial Lagrange-Mach Pulley Construction and D'Alembert-Lagrange Balancing in `ℝ³`

This module formalizes Section 3 (`main.tex:214–366`) of `arXiv:2307.05737v1`: the
three-dimensional Lagrange-Mach mechanical pulley construction in `EuclideanSpace ℝ (Fin 3)`,
the two-step orthogonal projection geometry (`A_{k, i0j}`, `A_{0'', (0k', i0j)}`,
`A_{0''', 0k'}`), the adapted spherical-coordinate proof of Theorem 3, the unconditional
spatial balancing theorem, its equivalence with the weighted Fermat-Torricelli solution, a
concrete regular-tetrahedron non-vacuity witness, and counterexamples for the Section 3
unsigned-angle and sign-branch discrepancies.

## Main declarations

* `planeSubspace`, `orthProjOntoPlane`, `spatialLineProj`, `spatialTwoStepProj`,
  `spatialTwoStepProj_eq`, `inner_unitVec_eq_cos_elevation_mul_cos_azimuth`:
  orthogonal projection onto the plane `△ Aᵢ A₀ Aⱼ`, the two-step projection trace `A_{0''', 0k'}`,
  and the exact cosine-product identity `⟪u(A₀, Aₖ), u(A₀, Aⱼ)⟫ = cos α_{k, i0j} * cos ω_{k, i0j}`.
* `spatialProjCoeff`, `spatialProjCoeff_eq_mul_inner`: repaired piecewise virtual-displacement
  projection coefficient `c_{i, j0k}` matching `δ * ⟪u(A₀, Aᵢ), u(A₀, Aⱼ)⟫`.
* `vecCross`, `adaptedAxis0`, `adaptedAxis1`, `adaptedAxis2`, `elevationAngle`, `azimuthAngle`,
  `adaptedFrame_orthonormal`, `adaptedFrame_axis0_coords`, `adaptedFrame_axis1_coords`,
  `orthonormal_triple_spherical_coords`, `unitVec_spherical_expansion`, `inner_spherical_eq`:
  adapted orthonormal frame in `ℝ³` placing `u(A₀, A_{j₁}) = (1, 0, 0)`,
  `u(A₀, A_{j₂}) = (cos α₁₀₂, sin α₁₀₂, 0)`, and arbitrary unit rays in signed spherical
  coordinates `(cos α cos ω, cos α sin ω, sin α)`.
* `sum_cos_cos_eq_zero_of_directional`, `sum_cos_sin_eq_zero_of_directional`,
  `sum_sin_elevation_eq_zero_of_directional`, `spherical_system_implies_balancing`,
  `dalembertLagrangeMach_spatial_of_noncoplanar`: full faithful spherical-coordinate derivation of
  the three scalar balancing equations and vector balancing.
* `dalembertLagrangeMach_spatial`, `dalembertLagrangeMach_spatial_of_projCoeff_sum`,
  `isDALEquilibrium_spatial_iff_balancing`, `isDALEquilibrium_spatial_iff_isWeightedFermatPoint`:
  unconditional Theorem 3 in `ℝ³` and full equivalence with weighted balancing and the weighted
  Fermat problem.
* `regularTetrahedron_spatial_witness`, `regularTetrahedron_unsigned_elevation_sum_sin_ne_zero`,
  `spatialProjCoeff_raw_neg_branch_ne_inner`: concrete regular-tetrahedron witness and Section 3
  counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2307.05737v1`), Section 3 (lines 214–366):
  projection traces `A_{k, i0j}`, `A_{0'', (0k', i0j)}`, `A_{0''', 0k'}` (lines 221–233),
  Theorem 3 (`main.tex:239–244`, Eq. (3.1)), spherical coordinate system (Eqs. (3.9)–(3.11)),
  and scalar equilibrium equations (Eqs. (3.7), (3.14), (3.15)).

## Formalization Notes

* In `main.tex:227, 353`, defining `α_{k, 102}` as the unsigned angle
  `∠ Aₖ A₀ A_{k, 102} ∈ [0, π/2]` makes `sin α_{k, 102} ≥ 0`, refuting Eq. (3.15) on the regular
  tetrahedron equilibrium (`regularTetrahedron_unsigned_elevation_sum_sin_ne_zero`). Replacing
  `α_{k, 102}` by the signed elevation angle `Real.arcsin ⟪u(A₀, Aₖ), e₂⟫ ∈ [-π/2, π/2]` repairs
  the spherical representation and Eq. (3.15).
* In `main.tex:231`, the negative-projection branch of `c_{i, j0k}` negates
  `cos ω_{i, j0k} cos α_{i, j0k}` without replacing `ω_{i, j0k}` by the reflected angle
  `π - ω_{i, j0k}`, yielding the opposite sign on obtuse angles
  (`spatialProjCoeff_raw_neg_branch_ne_inner`).
* In `main.tex:278, 300, 328, 334, 341, 353, 357–361`, the proof contains typographical index slips
  (`b_i` under `∑_{k=1}^m` and doubled `δ ξ_k`), and the spherical-coordinate cancellation requires
  non-collinearity of `A₀, A₁, A₂` and non-coplanarity of `A₀, A₁, A₂, A₃`; Theorem 3 itself holds
  unconditionally (`dalembertLagrangeMach_spatial`).
-/

public section

noncomputable section

open InnerProductGeometry Matrix
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2307_05737

/-! ### 1. Three-Dimensional Two-Step Orthogonal Projection Geometry -/

section SpatialProjection

section PlaneSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The linear subspace spanned by the two ray vectors `Aᵢ - A₀` and `Aⱼ - A₀` (direction space of
the plane `△ Aᵢ A₀ Aⱼ`). -/
@[nolint defsWithUnderscore]
def planeSubspace (A₀ Aᵢ Aⱼ : E) : Submodule ℝ E :=
  Submodule.span ℝ ({Aᵢ - A₀, Aⱼ - A₀} : Set E)

/-- Definitional unfolding of `planeSubspace`. -/
theorem planeSubspace_def (A₀ Aᵢ Aⱼ : E) :
    planeSubspace A₀ Aᵢ Aⱼ = Submodule.span ℝ ({Aᵢ - A₀, Aⱼ - A₀} : Set E) := by
  rw [planeSubspace]

/-- The first ray vector `Aᵢ - A₀` belongs to `planeSubspace A₀ Aᵢ Aⱼ`. -/
theorem sub_left_mem_planeSubspace (A₀ Aᵢ Aⱼ : E) : Aᵢ - A₀ ∈ planeSubspace A₀ Aᵢ Aⱼ := by
  rw [planeSubspace_def]
  exact Submodule.subset_span (by simp)

/-- The second ray vector `Aⱼ - A₀` belongs to `planeSubspace A₀ Aᵢ Aⱼ`. -/
theorem sub_right_mem_planeSubspace (A₀ Aᵢ Aⱼ : E) : Aⱼ - A₀ ∈ planeSubspace A₀ Aᵢ Aⱼ := by
  rw [planeSubspace_def]
  exact Submodule.subset_span (by simp)

end PlaneSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection trace `A_{k, i0j}` of a point `P` onto the plane through `A₀` spanned by
`Aᵢ - A₀` and `Aⱼ - A₀`. -/
@[nolint defsWithUnderscore]
def orthProjOntoPlane (A₀ Aᵢ Aⱼ P : E) : E :=
  A₀ + (planeSubspace A₀ Aᵢ Aⱼ).starProjection (P - A₀)

/-- Definitional unfolding of `orthProjOntoPlane`. -/
theorem orthProjOntoPlane_def (A₀ Aᵢ Aⱼ P : E) :
    orthProjOntoPlane A₀ Aᵢ Aⱼ P = A₀ + (planeSubspace A₀ Aᵢ Aⱼ).starProjection (P - A₀) := by
  rw [orthProjOntoPlane]

/-- Displacement from `A₀` to `orthProjOntoPlane A₀ Aᵢ Aⱼ P`. -/
@[simp]
theorem orthProjOntoPlane_sub (A₀ Aᵢ Aⱼ P : E) :
    orthProjOntoPlane A₀ Aᵢ Aⱼ P - A₀ = (planeSubspace A₀ Aᵢ Aⱼ).starProjection (P - A₀) := by
  rw [orthProjOntoPlane_def, add_sub_cancel_left]

/-- The projected displacement lies in `planeSubspace A₀ Aᵢ Aⱼ`. -/
theorem orthProjOntoPlane_sub_mem (A₀ Aᵢ Aⱼ P : E) :
    orthProjOntoPlane A₀ Aᵢ Aⱼ P - A₀ ∈ planeSubspace A₀ Aᵢ Aⱼ := by
  rw [orthProjOntoPlane_sub]
  exact Submodule.starProjection_apply_mem _ _

/-- The residual `P - orthProjOntoPlane A₀ Aᵢ Aⱼ P` is orthogonal to every vector in
`planeSubspace A₀ Aᵢ Aⱼ`. -/
theorem inner_sub_orthProjOntoPlane_eq_zero {A₀ Aᵢ Aⱼ P w : E} (hw : w ∈ planeSubspace A₀ Aᵢ Aⱼ) :
    ⟪P - orthProjOntoPlane A₀ Aᵢ Aⱼ P, w⟫ = 0 := by
  have hsub : P - orthProjOntoPlane A₀ Aᵢ Aⱼ P =
      (P - A₀) - (planeSubspace A₀ Aᵢ Aⱼ).starProjection (P - A₀) := by
    rw [orthProjOntoPlane_def]
    abel
  rw [hsub]
  exact Submodule.starProjection_inner_eq_zero _ _ hw

/-- Projecting `P` onto `planeSubspace A₀ Aᵢ Aⱼ` preserves inner products with `Aⱼ - A₀`. -/
theorem inner_orthProjOntoPlane_sub_right (A₀ Aᵢ Aⱼ P : E) :
    ⟪orthProjOntoPlane A₀ Aᵢ Aⱼ P - A₀, Aⱼ - A₀⟫ = ⟪P - A₀, Aⱼ - A₀⟫ := by
  have h0 := inner_sub_orthProjOntoPlane_eq_zero (P := P) (sub_right_mem_planeSubspace A₀ Aᵢ Aⱼ)
  have hsplit : P - orthProjOntoPlane A₀ Aᵢ Aⱼ P =
      (P - A₀) - (orthProjOntoPlane A₀ Aᵢ Aⱼ P - A₀) := by abel
  rw [hsplit, inner_sub_left, sub_eq_zero] at h0
  exact h0.symm

/-- First step of the Section 3 projection chain (`A_{0'', (0k', i0j)}`): orthogonal projection of
`virtualStep A₀ Aⱼ δ` onto the line through `A₀` and the reflection of
`orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ` across `A₀`. -/
@[nolint defsWithUnderscore]
def spatialLineProj (A₀ Aᵢ Aⱼ Aₖ : E) (δ : ℝ) : E :=
  orthProjOntoLine A₀ (reflectPoint A₀ (orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ)) (virtualStep A₀ Aⱼ δ)

/-- Definitional unfolding of `spatialLineProj`. -/
theorem spatialLineProj_def (A₀ Aᵢ Aⱼ Aₖ : E) (δ : ℝ) :
    spatialLineProj A₀ Aᵢ Aⱼ Aₖ δ =
      orthProjOntoLine A₀ (reflectPoint A₀ (orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ))
        (virtualStep A₀ Aⱼ δ) := by
  rw [spatialLineProj]

/-- Second step of the Section 3 projection chain (`A_{0''', 0k'}`): orthogonal projection of
`spatialLineProj A₀ Aᵢ Aⱼ Aₖ δ` onto the line through `A₀` and `reflectPoint A₀ Aₖ`. -/
@[nolint defsWithUnderscore]
def spatialTwoStepProj (A₀ Aᵢ Aⱼ Aₖ : E) (δ : ℝ) : E :=
  orthProjOntoLine A₀ (reflectPoint A₀ Aₖ) (spatialLineProj A₀ Aᵢ Aⱼ Aₖ δ)

/-- Definitional unfolding of `spatialTwoStepProj`. -/
theorem spatialTwoStepProj_def (A₀ Aᵢ Aⱼ Aₖ : E) (δ : ℝ) :
    spatialTwoStepProj A₀ Aᵢ Aⱼ Aₖ δ =
      orthProjOntoLine A₀ (reflectPoint A₀ Aₖ) (spatialLineProj A₀ Aᵢ Aⱼ Aₖ δ) := by
  rw [spatialTwoStepProj]

/-- **Cosine product identity (`main.tex:227–233, 296`).**
Whenever the projection `A_{k, i0j} = orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ` does not coincide with `A₀`,
the product of the cosines of the elevation angle `∠ Aₖ A₀ A_{k, i0j}` and azimuthal angle
`∠ A_{k, i0j} A₀ Aⱼ` equals `⟪unitVec A₀ Aₖ, unitVec A₀ Aⱼ⟫`. -/
theorem inner_unitVec_eq_cos_elevation_mul_cos_azimuth {A₀ Aᵢ Aⱼ Aₖ : E}
    (hAⱼ : Aⱼ ≠ A₀) (hAₖ : Aₖ ≠ A₀) (hp : orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ ≠ A₀) :
    ⟪unitVec A₀ Aₖ, unitVec A₀ Aⱼ⟫ =
      Real.cos (angle (Aₖ - A₀) (orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ - A₀)) *
      Real.cos (angle (orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ - A₀) (Aⱼ - A₀)) := by
  set p : E := orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ - A₀
  have hp0 : p ≠ 0 := sub_ne_zero.mpr hp
  have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
  have hnj : ‖Aⱼ - A₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAⱼ)
  have hnk : ‖Aₖ - A₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAₖ)
  have hinner_kp : ⟪Aₖ - A₀, p⟫ = ‖p‖ ^ 2 := by
    have h0 := inner_sub_orthProjOntoPlane_eq_zero (P := Aₖ) (orthProjOntoPlane_sub_mem A₀ Aᵢ Aⱼ Aₖ)
    have hsplit : Aₖ - orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ = (Aₖ - A₀) - p := by dsimp only [p]; abel
    rw [hsplit, inner_sub_left, sub_eq_zero] at h0
    rw [h0, real_inner_self_eq_norm_sq]
  have hinner_pj : ⟪p, Aⱼ - A₀⟫ = ⟪Aₖ - A₀, Aⱼ - A₀⟫ :=
    inner_orthProjOntoPlane_sub_right A₀ Aᵢ Aⱼ Aₖ
  rw [cos_angle, cos_angle, hinner_kp, hinner_pj, unitVec_def, unitVec_def,
    real_inner_smul_left, real_inner_smul_right]
  field_simp [hnp, hnj, hnk]

/-- **Exact two-step projection theorem (`main.tex:221–233`).**
Projecting `virtualStep A₀ Aⱼ δ` first onto line `A₀ A_{k', i0j}` and then onto line `A₀ A_{k'}`
produces `A₀ + (δ * ⟪unitVec A₀ Aⱼ, unitVec A₀ Aₖ⟫) • unitVec A₀ Aₖ`. -/
theorem spatialTwoStepProj_eq {A₀ Aᵢ Aⱼ Aₖ : E} (hAⱼ : Aⱼ ≠ A₀) (hAₖ : Aₖ ≠ A₀) (δ : ℝ) :
    spatialTwoStepProj A₀ Aᵢ Aⱼ Aₖ δ =
      A₀ + (δ * ⟪unitVec A₀ Aⱼ, unitVec A₀ Aₖ⟫) • unitVec A₀ Aₖ := by
  set P : E := orthProjOntoPlane A₀ Aᵢ Aⱼ Aₖ
  set p : E := P - A₀
  rw [spatialTwoStepProj_def, spatialLineProj_def, orthProjOntoLine_def, orthProjOntoLine_sub,
    virtualStep_sub, unitVec_reflectPoint, unitVec_reflectPoint, real_inner_smul_left,
    inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, real_inner_smul_left,
    neg_mul, neg_smul, smul_neg, neg_neg]
  congr 1
  rw [mul_assoc]
  congr 2
  change ⟪unitVec A₀ Aⱼ, unitVec A₀ P⟫ * ⟪unitVec A₀ P, unitVec A₀ Aₖ⟫ =
    ⟪unitVec A₀ Aⱼ, unitVec A₀ Aₖ⟫
  by_cases hp : P = A₀
  · have hp0 : p = 0 := sub_eq_zero.mpr hp
    have hinner0 : ⟪Aₖ - A₀, Aⱼ - A₀⟫ = 0 := by
      rw [← inner_orthProjOntoPlane_sub_right A₀ Aᵢ Aⱼ Aₖ]
      change ⟪p, Aⱼ - A₀⟫ = 0
      rw [hp0, inner_zero_left]
    have huv0 : ⟪unitVec A₀ Aⱼ, unitVec A₀ Aₖ⟫ = 0 := by
      rw [unitVec_def, unitVec_def, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm, hinner0, mul_zero, mul_zero]
    rw [hp, unitVec_self, inner_zero_right, zero_mul, huv0]
  · have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
    have hnk : ‖Aₖ - A₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAₖ)
    have hnj : ‖Aⱼ - A₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAⱼ)
    have hinner_kp : ⟪Aₖ - A₀, p⟫ = ‖p‖ ^ 2 := by
      have h0 := inner_sub_orthProjOntoPlane_eq_zero (P := Aₖ)
        (orthProjOntoPlane_sub_mem A₀ Aᵢ Aⱼ Aₖ)
      have hsplit : Aₖ - P = (Aₖ - A₀) - p := by dsimp only [p]; abel
      rw [hsplit, inner_sub_left, sub_eq_zero] at h0
      rw [h0, real_inner_self_eq_norm_sq]
    have hinner_pj : ⟪p, Aⱼ - A₀⟫ = ⟪Aₖ - A₀, Aⱼ - A₀⟫ :=
      inner_orthProjOntoPlane_sub_right A₀ Aᵢ Aⱼ Aₖ
    have h1 : ⟪unitVec A₀ Aⱼ, unitVec A₀ P⟫ = ⟪Aₖ - A₀, Aⱼ - A₀⟫ / (‖Aⱼ - A₀‖ * ‖p‖) := by
      rw [unitVec_def, unitVec_def, real_inner_smul_left, real_inner_smul_right]
      change ‖Aⱼ - A₀‖⁻¹ * (‖p‖⁻¹ * ⟪Aⱼ - A₀, p⟫) = _
      rw [real_inner_comm p (Aⱼ - A₀), hinner_pj]
      field_simp [hnj, hnp]
    have h2 : ⟪unitVec A₀ P, unitVec A₀ Aₖ⟫ = ‖p‖ / ‖Aₖ - A₀‖ := by
      rw [unitVec_def, unitVec_def, real_inner_smul_left, real_inner_smul_right]
      change ‖p‖⁻¹ * (‖Aₖ - A₀‖⁻¹ * ⟪p, Aₖ - A₀⟫) = _
      rw [real_inner_comm (Aₖ - A₀) p, hinner_kp]
      field_simp [hnp, hnk]
    have h3 : ⟪unitVec A₀ Aⱼ, unitVec A₀ Aₖ⟫ = ⟪Aₖ - A₀, Aⱼ - A₀⟫ / (‖Aⱼ - A₀‖ * ‖Aₖ - A₀‖) := by
      rw [unitVec_def, unitVec_def, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm (Aⱼ - A₀) (Aₖ - A₀)]
      field_simp [hnj, hnk]
    rw [h1, h2, h3]
    field_simp [hnp, hnj, hnk]

/-- Repaired piecewise 3D virtual-displacement projection coefficient `c_{i, j0k}`
(`main.tex:231–233`): when `spatialTwoStepProj A₀ Aₖ Aⱼ Aᵢ δ ∉ segment ℝ A₀ Aᵢ`, the azimuth
angle is taken to the reflected projected ray `reflectPoint A₀ (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ)`
with a leading minus sign; otherwise the direct azimuth angle is used. -/
@[nolint defsWithUnderscore]
def spatialProjCoeff (A₀ Aᵢ Aⱼ Aₖ : E) (δ : ℝ) : ℝ :=
  @ite ℝ (spatialTwoStepProj A₀ Aₖ Aⱼ Aᵢ δ ∈ segment ℝ A₀ Aᵢ)
    (Classical.propDecidable _)
    (δ * Real.cos (angle (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀) (Aⱼ - A₀)) *
      Real.cos (angle (Aᵢ - A₀) (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀)))
    (-δ * Real.cos (angle (reflectPoint A₀ (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ) - A₀) (Aⱼ - A₀)) *
      Real.cos (angle (Aᵢ - A₀) (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀)))

/-- Definitional unfolding of `spatialProjCoeff`. -/
theorem spatialProjCoeff_def (A₀ Aᵢ Aⱼ Aₖ : E) (δ : ℝ) :
    spatialProjCoeff A₀ Aᵢ Aⱼ Aₖ δ =
      @ite ℝ (spatialTwoStepProj A₀ Aₖ Aⱼ Aᵢ δ ∈ segment ℝ A₀ Aᵢ)
        (Classical.propDecidable _)
        (δ * Real.cos (angle (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀) (Aⱼ - A₀)) *
          Real.cos (angle (Aᵢ - A₀) (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀)))
        (-δ * Real.cos (angle (reflectPoint A₀ (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ) - A₀) (Aⱼ - A₀)) *
          Real.cos (angle (Aᵢ - A₀) (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀))) := by
  rw [spatialProjCoeff]

/-- Both branches of `spatialProjCoeff` collapse to the signed virtual-work product
`δ * ⟪unitVec A₀ Aᵢ, unitVec A₀ Aⱼ⟫` whenever `Aᵢ, Aⱼ ≠ A₀`. -/
theorem spatialProjCoeff_eq_mul_inner {A₀ Aᵢ Aⱼ Aₖ : E} (hAᵢ : Aᵢ ≠ A₀) (hAⱼ : Aⱼ ≠ A₀) (δ : ℝ) :
    spatialProjCoeff A₀ Aᵢ Aⱼ Aₖ δ = δ * ⟪unitVec A₀ Aᵢ, unitVec A₀ Aⱼ⟫ := by
  have hboth :
      spatialProjCoeff A₀ Aᵢ Aⱼ Aₖ δ =
        δ * Real.cos (angle (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀) (Aⱼ - A₀)) *
          Real.cos (angle (Aᵢ - A₀) (orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀)) := by
    rw [spatialProjCoeff_def]
    split_ifs
    · rfl
    · rw [reflectPoint_sub, angle_neg_left, Real.cos_pi_sub]
      ring
  rw [hboth]
  by_cases hp : orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ = A₀
  · have hsub0 : orthProjOntoPlane A₀ Aₖ Aⱼ Aᵢ - A₀ = 0 := sub_eq_zero.mpr hp
    have hinner0 : ⟪Aᵢ - A₀, Aⱼ - A₀⟫ = 0 := by
      rw [← inner_orthProjOntoPlane_sub_right A₀ Aₖ Aⱼ Aᵢ, hsub0, inner_zero_left]
    have huv0 : ⟪unitVec A₀ Aᵢ, unitVec A₀ Aⱼ⟫ = 0 := by
      rw [unitVec_def, unitVec_def, real_inner_smul_left, real_inner_smul_right,
        hinner0, mul_zero, mul_zero]
    rw [hsub0, angle_zero_right, Real.cos_pi_div_two, mul_zero, huv0, mul_zero]
  · rw [inner_unitVec_eq_cos_elevation_mul_cos_azimuth (Aᵢ := Aₖ) hAⱼ hAᵢ hp]
    ring

end SpatialProjection

/-! ### 2. Adapted Orthonormal Frame and Spherical Coordinates in `ℝ³` -/

section AdaptedSphericalFrame

/-- Three-dimensional Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`, wrapping
`Matrix.crossProduct`. -/
@[nolint defsWithUnderscore]
def vecCross (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

/-- Definitional unfolding of `vecCross`. -/
theorem vecCross_def (u v : EuclideanSpace ℝ (Fin 3)) :
    vecCross u v = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  rw [vecCross]

/-- `vecCross u v` is orthogonal to `u`. -/
@[simp]
theorem inner_left_vecCross (u v : EuclideanSpace ℝ (Fin 3)) : ⟪u, vecCross u v⟫ = 0 := by
  rw [vecCross_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- `vecCross u v` is orthogonal to `v`. -/
@[simp]
theorem inner_right_vecCross (u v : EuclideanSpace ℝ (Fin 3)) : ⟪v, vecCross u v⟫ = 0 := by
  rw [vecCross_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- Lagrange's identity `‖vecCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2` in `ℝ³`. -/
theorem norm_sq_vecCross (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖vecCross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [vecCross_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

/-- The cross product of two orthogonal unit vectors in `ℝ³` has norm `1`. -/
theorem norm_vecCross_of_orthonormal {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ‖vecCross u v‖ = 1 := by
  have hsq : ‖vecCross u v‖ ^ 2 = 1 := by
    rw [norm_sq_vecCross, hu, hv, huv]
    ring
  nlinarith [norm_nonneg (vecCross u v)]

/-- First basis vector `e₀ = u₁` of the orthonormal frame adapted to two non-collinear unit
vectors `u₁, u₂` in `ℝ³`. -/
@[nolint defsWithUnderscore]
def adaptedAxis0 (u₁ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  u₁

/-- Definitional unfolding of `adaptedAxis0`. -/
theorem adaptedAxis0_def (u₁ : EuclideanSpace ℝ (Fin 3)) : adaptedAxis0 u₁ = u₁ := by
  rw [adaptedAxis0]

/-- Second basis vector `e₁` obtained by Gram-Schmidt orthogonalization of `u₂` against `u₁`. -/
@[nolint defsWithUnderscore]
def adaptedAxis1 (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖u₂ - ⟪u₂, u₁⟫ • u₁‖⁻¹ • (u₂ - ⟪u₂, u₁⟫ • u₁)

/-- Definitional unfolding of `adaptedAxis1`. -/
theorem adaptedAxis1_def (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    adaptedAxis1 u₁ u₂ = ‖u₂ - ⟪u₂, u₁⟫ • u₁‖⁻¹ • (u₂ - ⟪u₂, u₁⟫ • u₁) := by
  rw [adaptedAxis1]

/-- Third basis vector `e₂ = e₀ × e₁` normal to the plane spanned by `u₁` and `u₂`. -/
@[nolint defsWithUnderscore]
def adaptedAxis2 (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vecCross (adaptedAxis0 u₁) (adaptedAxis1 u₁ u₂)

/-- Definitional unfolding of `adaptedAxis2`. -/
theorem adaptedAxis2_def (u₁ u₂ : EuclideanSpace ℝ (Fin 3)) :
    adaptedAxis2 u₁ u₂ = vecCross (adaptedAxis0 u₁) (adaptedAxis1 u₁ u₂) := by
  rw [adaptedAxis2]

/-- Signed elevation angle `α ∈ [-π/2, π/2]` of a unit vector `u` relative to the plane with unit
normal `e₂`. -/
@[nolint defsWithUnderscore]
def elevationAngle (e₂ u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin ⟪u, e₂⟫

/-- Definitional unfolding of `elevationAngle`. -/
theorem elevationAngle_def (e₂ u : EuclideanSpace ℝ (Fin 3)) :
    elevationAngle e₂ u = Real.arcsin ⟪u, e₂⟫ := by
  rw [elevationAngle]

/-- Oriented azimuthal angle `ω ∈ (-π, π]` of the orthogonal projection of `u` onto the plane
spanned by `(e₀, e₁)`. -/
@[nolint defsWithUnderscore]
def azimuthAngle (e₀ e₁ u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ⟨⟪u, e₀⟫, ⟪u, e₁⟫⟩

/-- Definitional unfolding of `azimuthAngle`. -/
theorem azimuthAngle_def (e₀ e₁ u : EuclideanSpace ℝ (Fin 3)) :
    azimuthAngle e₀ e₁ u = Complex.arg ⟨⟪u, e₀⟫, ⟪u, e₁⟫⟩ := by
  rw [azimuthAngle]

/-- The three adapted axes `(e₀, e₁, e₂)` form an orthonormal triple in `ℝ³` whenever `‖u₁‖ = 1`
and `u₂` is not collinear with `u₁`. -/
theorem adaptedFrame_orthonormal {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : ‖u₁‖ = 1) (hnc : u₂ - ⟪u₂, u₁⟫ • u₁ ≠ 0) :
    ‖adaptedAxis0 u₁‖ = 1 ∧ ‖adaptedAxis1 u₁ u₂‖ = 1 ∧ ‖adaptedAxis2 u₁ u₂‖ = 1 ∧
    ⟪adaptedAxis0 u₁, adaptedAxis1 u₁ u₂⟫ = 0 ∧
    ⟪adaptedAxis0 u₁, adaptedAxis2 u₁ u₂⟫ = 0 ∧
    ⟪adaptedAxis1 u₁ u₂, adaptedAxis2 u₁ u₂⟫ = 0 := by
  have he0 : ‖adaptedAxis0 u₁‖ = 1 := by rw [adaptedAxis0_def]; exact hu₁
  have hnorm_pos : 0 < ‖u₂ - ⟪u₂, u₁⟫ • u₁‖ := norm_pos_iff.mpr hnc
  have he1 : ‖adaptedAxis1 u₁ u₂‖ = 1 := by
    rw [adaptedAxis1_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have h01 : ⟪adaptedAxis0 u₁, adaptedAxis1 u₁ u₂⟫ = 0 := by
    rw [adaptedAxis0_def, adaptedAxis1_def, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one,
      real_inner_comm u₁ u₂, sub_self, mul_zero]
  have he2 : ‖adaptedAxis2 u₁ u₂‖ = 1 := by
    rw [adaptedAxis2_def]
    exact norm_vecCross_of_orthonormal he0 he1 h01
  have h02 : ⟪adaptedAxis0 u₁, adaptedAxis2 u₁ u₂⟫ = 0 := by
    rw [adaptedAxis2_def]
    exact inner_left_vecCross _ _
  have h12 : ⟪adaptedAxis1 u₁ u₂, adaptedAxis2 u₁ u₂⟫ = 0 := by
    rw [adaptedAxis2_def]
    exact inner_right_vecCross _ _
  exact ⟨he0, he1, he2, h01, h02, h12⟩

/-- Any orthonormal triple `(e₀, e₁, e₂)` in `ℝ³` yields an exact orthonormal expansion for every
vector `v`. -/
theorem orthonormal_triple_decomp {e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    v = ⟪v, e₀⟫ • e₀ + ⟪v, e₁⟫ • e₁ + ⟪v, e₂⟫ • e₂ := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁, e₂]
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, he0, he1, he2, h01, h02, h12, real_inner_comm]
  have hli : LinearIndependent ℝ f := horth.linearIndependent
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, finrank_euclideanSpace_fin, Fintype.card_fin])
  have hv_mem : v ∈ Submodule.span ℝ (Set.range f) := by rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  rw [Fin.sum_univ_three] at hc
  have hf0 : f 0 = e₀ := rfl
  have hf1 : f 1 = e₁ := rfl
  have hf2 : f 2 = e₂ := rfl
  rw [hf0, hf1, hf2] at hc
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪e₂, e₀⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h0 : ⟪v, e₀⟫ = c 0 := by
    rw [← hc, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he0, h10, h20]
    ring
  have h1 : ⟪v, e₁⟫ = c 1 := by
    rw [← hc, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, h01, real_inner_self_eq_norm_sq, he1, h21]
    ring
  have h2 : ⟪v, e₂⟫ = c 2 := by
    rw [← hc, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, h02, h12, real_inner_self_eq_norm_sq, he2]
    ring
  rw [h0, h1, h2, hc]

/-- Inner product of two vectors in an orthonormal triple `(e₀, e₁, e₂)` equals the coordinate
dot product. -/
theorem orthonormal_triple_inner {e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = ⟪u, e₀⟫ * ⟪v, e₀⟫ + ⟪u, e₁⟫ * ⟪v, e₁⟫ + ⟪u, e₂⟫ * ⟪v, e₂⟫ := by
  conv_lhs => rw [orthonormal_triple_decomp he0 he1 he2 h01 h02 h12 u]
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm e₀ v, real_inner_comm e₁ v, real_inner_comm e₂ v]

/-- Parseval identity `⟪u, e₀⟫ ^ 2 + ⟪u, e₁⟫ ^ 2 + ⟪u, e₂⟫ ^ 2 = ‖u‖ ^ 2` for an orthonormal
triple. -/
theorem orthonormal_triple_norm_sq {e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, e₀⟫ ^ 2 + ⟪u, e₁⟫ ^ 2 + ⟪u, e₂⟫ ^ 2 = ‖u‖ ^ 2 := by
  have h := orthonormal_triple_inner he0 he1 he2 h01 h02 h12 u u
  rw [real_inner_self_eq_norm_sq] at h
  linarith

/-- In the adapted frame, `u₁` has coordinates `(1, 0, 0)`. -/
theorem adaptedFrame_axis0_coords {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : ‖u₁‖ = 1) (hnc : u₂ - ⟪u₂, u₁⟫ • u₁ ≠ 0) :
    ⟪u₁, adaptedAxis0 u₁⟫ = 1 ∧ ⟪u₁, adaptedAxis1 u₁ u₂⟫ = 0 ∧ ⟪u₁, adaptedAxis2 u₁ u₂⟫ = 0 := by
  obtain ⟨he0, _, _, h01, h02, _⟩ := adaptedFrame_orthonormal hu₁ hnc
  refine ⟨?_, ?_, ?_⟩
  · rw [adaptedAxis0_def, real_inner_self_eq_norm_sq, hu₁, one_pow]
  · simpa [adaptedAxis0_def] using h01
  · simpa [adaptedAxis0_def] using h02

/-- In the adapted frame, `u₂` has coordinates `(cos α₁₀₂, sin α₁₀₂, 0)` where
`α₁₀₂ = angle u₁ u₂`. -/
theorem adaptedFrame_axis1_coords {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hnc : u₂ - ⟪u₂, u₁⟫ • u₁ ≠ 0) :
    ⟪u₂, adaptedAxis0 u₁⟫ = Real.cos (angle u₁ u₂) ∧
    ⟪u₂, adaptedAxis1 u₁ u₂⟫ = Real.sin (angle u₁ u₂) ∧
    ⟪u₂, adaptedAxis2 u₁ u₂⟫ = 0 := by
  have hcos : ⟪u₂, adaptedAxis0 u₁⟫ = Real.cos (angle u₁ u₂) := by
    rw [adaptedAxis0_def, cos_angle, hu₁, hu₂, mul_one, div_one, real_inner_comm]
  have hnorm_pos : 0 < ‖u₂ - ⟪u₂, u₁⟫ • u₁‖ := norm_pos_iff.mpr hnc
  have hres_sq : ‖u₂ - ⟪u₂, u₁⟫ • u₁‖ ^ 2 = 1 - ⟪u₂, u₁⟫ ^ 2 := by
    rw [norm_sub_sq_real, hu₂, norm_smul, Real.norm_eq_abs, hu₁, mul_one, sq_abs,
      real_inner_smul_right]
    ring
  have hsin_eq : ‖u₂ - ⟪u₂, u₁⟫ • u₁‖ = Real.sin (angle u₁ u₂) := by
    have hsq : ‖u₂ - ⟪u₂, u₁⟫ • u₁‖ ^ 2 = Real.sin (angle u₁ u₂) ^ 2 := by
      have hc : ⟪u₂, u₁⟫ = Real.cos (angle u₁ u₂) := by simpa [adaptedAxis0_def] using hcos
      rw [hres_sq, hc]
      linarith [Real.sin_sq_add_cos_sq (angle u₁ u₂)]
    have hnn : 0 ≤ Real.sin (angle u₁ u₂) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
    nlinarith [hnorm_pos.le, hnn]
  have he1 : ⟪u₂, adaptedAxis1 u₁ u₂⟫ = Real.sin (angle u₁ u₂) := by
    rw [adaptedAxis1_def, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₂, one_pow, ← sq, ← hres_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hnorm_pos.ne', one_mul, hsin_eq]
  have he2 : ⟪u₂, adaptedAxis2 u₁ u₂⟫ = 0 := by
    set e₁ := adaptedAxis1 u₁ u₂
    have hlin : u₂ = ⟪u₂, u₁⟫ • u₁ + ‖u₂ - ⟪u₂, u₁⟫ • u₁‖ • e₁ := by
      dsimp only [e₁]
      rw [adaptedAxis1_def, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      abel
    have h1 : ⟪u₁, vecCross u₁ e₁⟫ = 0 := inner_left_vecCross u₁ e₁
    have h2 : ⟪e₁, vecCross u₁ e₁⟫ = 0 := inner_right_vecCross u₁ e₁
    rw [adaptedAxis2_def, adaptedAxis0_def]
    change ⟪u₂, vecCross u₁ e₁⟫ = 0
    rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2, mul_zero,
      mul_zero, add_zero]
  exact ⟨hcos, he1, he2⟩

/-- **Spherical coordinates of a unit vector in an orthonormal frame.**
For any unit vector `u` (`‖u‖ = 1`), writing `α = elevationAngle e₂ u` and
`ω = azimuthAngle e₀ e₁ u`, its frame coordinates are
`(cos α * cos ω, cos α * sin ω, sin α)`. -/
theorem orthonormal_triple_spherical_coords {e₀ e₁ e₂ u : EuclideanSpace ℝ (Fin 3)}
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    (hu : ‖u‖ = 1) :
    ⟪u, e₀⟫ = Real.cos (elevationAngle e₂ u) * Real.cos (azimuthAngle e₀ e₁ u) ∧
    ⟪u, e₁⟫ = Real.cos (elevationAngle e₂ u) * Real.sin (azimuthAngle e₀ e₁ u) ∧
    ⟪u, e₂⟫ = Real.sin (elevationAngle e₂ u) := by
  have hparseval : ⟪u, e₀⟫ ^ 2 + ⟪u, e₁⟫ ^ 2 + ⟪u, e₂⟫ ^ 2 = 1 := by
    rw [orthonormal_triple_norm_sq he0 he1 he2 h01 h02 h12 u, hu, one_pow]
  have hz_sq : ⟪u, e₂⟫ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ⟪u, e₀⟫, sq_nonneg ⟪u, e₁⟫]
  have hz_ge : -1 ≤ ⟪u, e₂⟫ := by nlinarith
  have hz_le : ⟪u, e₂⟫ ≤ 1 := by nlinarith
  have hsin_eq : Real.sin (elevationAngle e₂ u) = ⟪u, e₂⟫ := by
    rw [elevationAngle_def]
    exact Real.sin_arcsin hz_ge hz_le
  set z : ℂ := ⟨⟪u, e₀⟫, ⟪u, e₁⟫⟩
  have hz_norm : ‖z‖ = Real.cos (elevationAngle e₂ u) := by
    rw [elevationAngle_def, Real.cos_arcsin, Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp only [z]
    nlinarith
  have hx : ⟪u, e₀⟫ = Real.cos (elevationAngle e₂ u) * Real.cos (azimuthAngle e₀ e₁ u) := by
    rw [azimuthAngle_def]
    by_cases hz0 : z = 0
    · have h0 : ⟪u, e₀⟫ = 0 := by simpa [z] using congrArg Complex.re hz0
      have hnorm0 : ‖z‖ = 0 := by rw [hz0, norm_zero]
      rw [h0, ← hz_norm, hnorm0, zero_mul]
    · rw [← hz_norm, Complex.cos_arg hz0, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]
  have hy : ⟪u, e₁⟫ = Real.cos (elevationAngle e₂ u) * Real.sin (azimuthAngle e₀ e₁ u) := by
    rw [azimuthAngle_def]
    by_cases hz0 : z = 0
    · have h0 : ⟪u, e₁⟫ = 0 := by simpa [z] using congrArg Complex.im hz0
      have hnorm0 : ‖z‖ = 0 := by rw [hz0, norm_zero]
      rw [h0, ← hz_norm, hnorm0, zero_mul]
    · rw [← hz_norm, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz0)]
  exact ⟨hx, hy, hsin_eq.symm⟩

/-- Vector expansion of a unit vector `u` in spherical coordinates. -/
theorem unitVec_spherical_expansion {e₀ e₁ e₂ u : EuclideanSpace ℝ (Fin 3)}
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    (hu : ‖u‖ = 1) :
    u = (Real.cos (elevationAngle e₂ u) * Real.cos (azimuthAngle e₀ e₁ u)) • e₀ +
        (Real.cos (elevationAngle e₂ u) * Real.sin (azimuthAngle e₀ e₁ u)) • e₁ +
        Real.sin (elevationAngle e₂ u) • e₂ := by
  obtain ⟨hx, hy, hz⟩ := orthonormal_triple_spherical_coords he0 he1 he2 h01 h02 h12 hu
  conv_lhs => rw [orthonormal_triple_decomp he0 he1 he2 h01 h02 h12 u]
  rw [hx, hy, hz]

/-- Spherical-coordinate inner product formula (`main.tex:337, 348`). -/
theorem inner_spherical_eq {e₀ e₁ e₂ u v : EuclideanSpace ℝ (Fin 3)}
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u, v⟫ =
      (Real.cos (elevationAngle e₂ u) * Real.cos (azimuthAngle e₀ e₁ u)) *
        (Real.cos (elevationAngle e₂ v) * Real.cos (azimuthAngle e₀ e₁ v)) +
      (Real.cos (elevationAngle e₂ u) * Real.sin (azimuthAngle e₀ e₁ u)) *
        (Real.cos (elevationAngle e₂ v) * Real.sin (azimuthAngle e₀ e₁ v)) +
      Real.sin (elevationAngle e₂ u) * Real.sin (elevationAngle e₂ v) := by
  obtain ⟨hux, huy, huz⟩ := orthonormal_triple_spherical_coords he0 he1 he2 h01 h02 h12 hu
  obtain ⟨hvx, hvy, hvz⟩ := orthonormal_triple_spherical_coords he0 he1 he2 h01 h02 h12 hv
  rw [orthonormal_triple_inner he0 he1 he2 h01 h02 h12 u v, hux, huy, huz, hvx, hvy, hvz]

end AdaptedSphericalFrame

/-! ### 3. Spherical-Coordinate Derivation and Unconditional Theorem 3 in `ℝ³` -/

section SpatialMain

variable {ι : Type*}

/-- First scalar equilibrium equation (Eq. (3.7), `main.tex:288, 357`): evaluating the
directional virtual-work equation at `j₁` yields `∑ k ∈ s, b k * (cos α_k * cos ω_k) = 0`. -/
theorem sum_cos_cos_eq_zero_of_directional {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)} {j₁ j₂ : ι}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hj₁ : j₁ ∈ s)
    (hnc12 : unitVec A₀ (A j₂) - ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ • unitVec A₀ (A j₁) ≠ 0)
    (hdir : IsDirectionalWorkEquilibrium s b A A₀) :
    let e₀ := adaptedAxis0 (unitVec A₀ (A j₁))
    let e₁ := adaptedAxis1 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))
    let e₂ := adaptedAxis2 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))
    ∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
      Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k)))) = 0 := by
  intro e₀ e₁ e₂
  have hu₁ : ‖unitVec A₀ (A j₁)‖ = 1 := norm_unitVec (hsep j₁ hj₁).symm
  obtain ⟨he0, he1, he2, h01, h02, h12⟩ := adaptedFrame_orthonormal hu₁ hnc12
  have h1 := (isDirectionalWorkEquilibrium_def s b A A₀).mp hdir j₁ hj₁
  rw [← h1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have huk : ‖unitVec A₀ (A k)‖ = 1 := norm_unitVec (hsep k hk).symm
  obtain ⟨hkx, _, _⟩ := orthonormal_triple_spherical_coords he0 he1 he2 h01 h02 h12 huk
  rw [← hkx, adaptedAxis0_def]

/-- Second scalar equilibrium equation (Eq. (3.14), `main.tex:340, 359`): substituting
the spherical inner product with `u(A₀, A_{j₂})` and cancelling `sin α₁₀₂ ≠ 0` yields
`∑ k ∈ s, b k * (cos α_k * sin ω_k) = 0`. -/
theorem sum_cos_sin_eq_zero_of_directional {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)} {j₁ j₂ : ι}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hj₁ : j₁ ∈ s) (hj₂ : j₂ ∈ s)
    (hnc12 : unitVec A₀ (A j₂) - ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ • unitVec A₀ (A j₁) ≠ 0)
    (hdir : IsDirectionalWorkEquilibrium s b A A₀) :
    let e₀ := adaptedAxis0 (unitVec A₀ (A j₁))
    let e₁ := adaptedAxis1 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))
    let e₂ := adaptedAxis2 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))
    ∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
      Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A k)))) = 0 := by
  intro e₀ e₁ e₂
  have hu₁ : ‖unitVec A₀ (A j₁)‖ = 1 := norm_unitVec (hsep j₁ hj₁).symm
  have hu₂ : ‖unitVec A₀ (A j₂)‖ = 1 := norm_unitVec (hsep j₂ hj₂).symm
  obtain ⟨he0, he1, he2, h01, h02, h12⟩ := adaptedFrame_orthonormal hu₁ hnc12
  obtain ⟨h2x, h2y, h2z⟩ := adaptedFrame_axis1_coords hu₁ hu₂ hnc12
  have hsum_x : ∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
      Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k)))) = 0 :=
    sum_cos_cos_eq_zero_of_directional hsep hj₁ hnc12 hdir
  have h2 := (isDirectionalWorkEquilibrium_def s b A A₀).mp hdir j₂ hj₂
  have hexpand :
      ∑ k ∈ s, b k * ⟪unitVec A₀ (A k), unitVec A₀ (A j₂)⟫ =
        Real.cos (angle (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))) *
          (∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
            Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) +
        Real.sin (angle (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))) *
          (∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
            Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have huk : ‖unitVec A₀ (A k)‖ = 1 := norm_unitVec (hsep k hk).symm
    obtain ⟨hkx, hky, _⟩ := orthonormal_triple_spherical_coords he0 he1 he2 h01 h02 h12 huk
    rw [orthonormal_triple_inner he0 he1 he2 h01 h02 h12 (unitVec A₀ (A k)) (unitVec A₀ (A j₂)),
      hkx, hky, h2x, h2y, h2z]
    ring
  rw [h2, hsum_x, mul_zero, zero_add] at hexpand
  have hsin_pos : 0 < Real.sin (angle (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))) := by
    have hnorm_pos : 0 < ‖unitVec A₀ (A j₂) -
        ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ • unitVec A₀ (A j₁)‖ := norm_pos_iff.mpr hnc12
    have hres_sq : ‖unitVec A₀ (A j₂) -
        ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ • unitVec A₀ (A j₁)‖ ^ 2 =
        1 - ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ ^ 2 := by
      rw [norm_sub_sq_real, hu₂, norm_smul, Real.norm_eq_abs, hu₁, mul_one, sq_abs,
        real_inner_smul_right]
      ring
    have hcos_eq : ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ =
        Real.cos (angle (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))) := by
      simpa [adaptedAxis0_def] using h2x
    have hsin_sq : 0 < Real.sin (angle (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (angle (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂)))
      have hpos_sq : 0 < ‖unitVec A₀ (A j₂) -
          ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ • unitVec A₀ (A j₁)‖ ^ 2 := sq_pos_of_pos hnorm_pos
      rw [hres_sq, hcos_eq] at hpos_sq
      linarith
    have hnn : 0 ≤ Real.sin (angle (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
    nlinarith
  exact (mul_eq_zero.mp hexpand.symm).resolve_left hsin_pos.ne'

/-- Third scalar equilibrium equation (Eq. (3.15), `main.tex:352, 361`): substituting the
spherical inner product with an out-of-plane ray `u(A₀, A_{j₃})` (`sin α₃ ≠ 0`) and the first two
scalar equations yields `∑ k ∈ s, b k * sin α_k = 0`. -/
theorem sum_sin_elevation_eq_zero_of_directional {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)} {j₁ j₂ j₃ : ι}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hj₁ : j₁ ∈ s) (hj₂ : j₂ ∈ s) (hj₃ : j₃ ∈ s)
    (hnc12 : unitVec A₀ (A j₂) - ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ • unitVec A₀ (A j₁) ≠ 0)
    (hnc3 : Real.sin (elevationAngle (adaptedAxis2 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂)))
      (unitVec A₀ (A j₃))) ≠ 0)
    (hdir : IsDirectionalWorkEquilibrium s b A A₀) :
    let e₂ := adaptedAxis2 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))
    ∑ k ∈ s, b k * Real.sin (elevationAngle e₂ (unitVec A₀ (A k))) = 0 := by
  intro e₂
  let e₀ := adaptedAxis0 (unitVec A₀ (A j₁))
  let e₁ := adaptedAxis1 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂))
  have hu₁ : ‖unitVec A₀ (A j₁)‖ = 1 := norm_unitVec (hsep j₁ hj₁).symm
  have hu₃ : ‖unitVec A₀ (A j₃)‖ = 1 := norm_unitVec (hsep j₃ hj₃).symm
  obtain ⟨he0, he1, he2, h01, h02, h12⟩ := adaptedFrame_orthonormal hu₁ hnc12
  have hsum_x : ∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
      Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k)))) = 0 :=
    sum_cos_cos_eq_zero_of_directional hsep hj₁ hnc12 hdir
  have hsum_y : ∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
      Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A k)))) = 0 :=
    sum_cos_sin_eq_zero_of_directional hsep hj₁ hj₂ hnc12 hdir
  have h3 := (isDirectionalWorkEquilibrium_def s b A A₀).mp hdir j₃ hj₃
  have hexpand :
      ∑ k ∈ s, b k * ⟪unitVec A₀ (A k), unitVec A₀ (A j₃)⟫ =
        (Real.cos (elevationAngle e₂ (unitVec A₀ (A j₃))) *
          Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A j₃)))) *
          (∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
            Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) +
        (Real.cos (elevationAngle e₂ (unitVec A₀ (A j₃))) *
          Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A j₃)))) *
          (∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
            Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) +
        Real.sin (elevationAngle e₂ (unitVec A₀ (A j₃))) *
          (∑ k ∈ s, b k * Real.sin (elevationAngle e₂ (unitVec A₀ (A k)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have huk : ‖unitVec A₀ (A k)‖ = 1 := norm_unitVec (hsep k hk).symm
    rw [inner_spherical_eq he0 he1 he2 h01 h02 h12 huk hu₃]
    ring
  rw [h3, hsum_x, hsum_y, mul_zero, mul_zero, add_zero, zero_add] at hexpand
  exact (mul_eq_zero.mp hexpand.symm).resolve_left hnc3

/-- The three spherical scalar equilibrium equations (`main.tex:357, 359, 361`) directly imply the
vector weighted balancing condition `∑ k ∈ s, b k • unitVec A₀ (A k) = 0`. -/
theorem spherical_system_implies_balancing {e₀ e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h02 : ⟪e₀, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0)
    {s : Finset ι} {b : ι → ℝ} {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)}
    (hsep : ∀ k ∈ s, A₀ ≠ A k)
    (hsum_x : ∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
      Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k)))) = 0)
    (hsum_y : ∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
      Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A k)))) = 0)
    (hsum_z : ∑ k ∈ s, b k * Real.sin (elevationAngle e₂ (unitVec A₀ (A k))) = 0) :
    ∑ k ∈ s, b k • unitVec A₀ (A k) = 0 := by
  calc ∑ k ∈ s, b k • unitVec A₀ (A k)
      = ∑ k ∈ s,
          ((b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
              Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) • e₀ +
           (b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
              Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) • e₁ +
           (b k * Real.sin (elevationAngle e₂ (unitVec A₀ (A k)))) • e₂) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have huk : ‖unitVec A₀ (A k)‖ = 1 := norm_unitVec (hsep k hk).symm
        conv_lhs => rw [unitVec_spherical_expansion he0 he1 he2 h01 h02 h12 huk]
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    _ = (∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
            Real.cos (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) • e₀ +
        (∑ k ∈ s, b k * (Real.cos (elevationAngle e₂ (unitVec A₀ (A k))) *
            Real.sin (azimuthAngle e₀ e₁ (unitVec A₀ (A k))))) • e₁ +
        (∑ k ∈ s, b k * Real.sin (elevationAngle e₂ (unitVec A₀ (A k)))) • e₂ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul]
    _ = 0 := by rw [hsum_x, hsum_y, hsum_z, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- **Spherical-coordinate proof of Theorem 3 (`main.tex:247–366`)**
when three rays `j₁, j₂, j₃ ∈ s` are non-coplanar with `A₀`. -/
theorem dalembertLagrangeMach_spatial_of_noncoplanar {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)} {j₁ j₂ j₃ : ι}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hj₁ : j₁ ∈ s) (hj₂ : j₂ ∈ s) (hj₃ : j₃ ∈ s)
    (hnc12 : unitVec A₀ (A j₂) - ⟪unitVec A₀ (A j₂), unitVec A₀ (A j₁)⟫ • unitVec A₀ (A j₁) ≠ 0)
    (hnc3 : Real.sin (elevationAngle (adaptedAxis2 (unitVec A₀ (A j₁)) (unitVec A₀ (A j₂)))
      (unitVec A₀ (A j₃))) ≠ 0)
    (heq : IsDALEquilibrium s b A A₀) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 := by
  have hu₁ : ‖unitVec A₀ (A j₁)‖ = 1 := norm_unitVec (hsep j₁ hj₁).symm
  obtain ⟨he0, he1, he2, h01, h02, h12⟩ := adaptedFrame_orthonormal hu₁ hnc12
  have hdir := heq.isDirectionalWorkEquilibrium hsep
  exact spherical_system_implies_balancing he0 he1 he2 h01 h02 h12 hsep
    (sum_cos_cos_eq_zero_of_directional hsep hj₁ hnc12 hdir)
    (sum_cos_sin_eq_zero_of_directional hsep hj₁ hj₂ hnc12 hdir)
    (sum_sin_elevation_eq_zero_of_directional hsep hj₁ hj₂ hj₃ hnc12 hnc3 hdir)

/-- **Unconditional Theorem 3 in `ℝ³` (`main.tex:239–244`).**
D'Alembert-Lagrange static equilibrium for the three-dimensional Lagrange-Mach pulley construction
implies `∑ i ∈ s, b i • unitVec A₀ (A i) = 0` for every configuration avoiding the anchor points,
reducing to the spherical-coordinate proof in the non-coplanar case and holding equally in
coplanar and collinear configurations. -/
theorem dalembertLagrangeMach_spatial {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (heq : IsDALEquilibrium s b A A₀) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 :=
  sum_smul_unitVec_eq_zero_of_isDALEquilibrium hsep heq

/-- Spatial balancing theorem directly from the repaired 3D projection-coefficient virtual-work
equations `∑ i, b i * spatialProjCoeff A₀ (A i) (A j) (A k) (δξ j) = 0` for nonzero virtual
displacements `δξ j ≠ 0`. -/
theorem dalembertLagrangeMach_spatial_of_projCoeff_sum {m : ℕ} {b : Fin m → ℝ}
    {A : Fin m → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)}
    {δξ : Fin m → ℝ} (k : Fin m → Fin m)
    (hsep : ∀ i, A₀ ≠ A i) (hδ : ∀ j, δξ j ≠ 0)
    (hproj : ∀ j, ∑ i, b i * spatialProjCoeff A₀ (A i) (A j) (A (k j)) (δξ j) = 0) :
    ∑ i, b i • unitVec A₀ (A i) = 0 := by
  refine sum_smul_unitVec_eq_zero_of_isDirectionalWorkEquilibrium ?_
  rw [isDirectionalWorkEquilibrium_def]
  intro j _
  have hj := hproj j
  have hfac : δξ j * ∑ i : Fin m, b i * ⟪unitVec A₀ (A i), unitVec A₀ (A j)⟫ = 0 := by
    rw [Finset.mul_sum]
    calc ∑ i : Fin m, δξ j * (b i * ⟪unitVec A₀ (A i), unitVec A₀ (A j)⟫)
        = ∑ i : Fin m, b i * spatialProjCoeff A₀ (A i) (A j) (A (k j)) (δξ j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [spatialProjCoeff_eq_mul_inner (hsep i).symm (hsep j).symm]
          ring
      _ = 0 := hj
  exact (mul_eq_zero.mp hfac).resolve_left (hδ j)

/-- Equivalence of three-dimensional D'Alembert-Lagrange equilibrium and the weighted balancing
condition away from the pulley anchor points. -/
theorem isDALEquilibrium_spatial_iff_balancing {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    IsDALEquilibrium s b A A₀ ↔ ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 :=
  isDALEquilibrium_iff_sum_smul_unitVec_eq_zero hsep

/-- Full equivalence in `ℝ³` between D'Alembert-Lagrange equilibrium and the weighted
Fermat-Torricelli solution away from the anchor points for nonnegative weights. -/
theorem isDALEquilibrium_spatial_iff_isWeightedFermatPoint {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 3)} {A₀ : EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ i ∈ s, 0 ≤ b i) (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    IsDALEquilibrium s b A A₀ ↔ IsWeightedFermatPoint s b A A₀ :=
  (isDALEquilibrium_spatial_iff_balancing hsep).trans
    (isWeightedFermatPoint_iff_sum_smul_unitVec_eq_zero_of_ne hb hsep).symm

end SpatialMain

/-! ### 4. Regular Tetrahedron Witness and Section 3 Errata Counterexamples -/

section SpatialWitnessAndErrata

private theorem tet_norm (i : Fin 4) : ‖regularTetrahedronVertex i‖ = √3 := by
  fin_cases i <;>
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] <;>
    norm_num

private theorem tet_ne_zero (i : Fin 4) :
    (0 : EuclideanSpace ℝ (Fin 3)) ≠ regularTetrahedronVertex i := by
  intro h
  have hn := tet_norm i
  rw [← h, norm_zero] at hn
  have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private theorem tet_inner_ne {i j : Fin 4} (hij : i ≠ j) :
    ⟪regularTetrahedronVertex i, regularTetrahedronVertex j⟫ = -1 := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | simp [EuclideanSpace.inner_eq_star_dotProduct]

private theorem tet_unitVec_inner_ne {i j : Fin 4} (hij : i ≠ j) :
    ⟪unitVec 0 (regularTetrahedronVertex i), unitVec 0 (regularTetrahedronVertex j)⟫ =
      -(1 / 3 : ℝ) := by
  rw [unitVec_def, unitVec_def, sub_zero, sub_zero, real_inner_smul_left, real_inner_smul_right,
    tet_norm i, tet_norm j, tet_inner_ne hij]
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hpos.ne']
  linarith

private theorem tet_nc01 :
    unitVec 0 (regularTetrahedronVertex 1) -
      ⟪unitVec 0 (regularTetrahedronVertex 1), unitVec 0 (regularTetrahedronVertex 0)⟫ •
        unitVec 0 (regularTetrahedronVertex 0) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  rw [tet_unitVec_inner_ne (by decide : (1 : Fin 4) ≠ 0), unitVec_def, unitVec_def,
    sub_zero, sub_zero, tet_norm 1, tet_norm 0] at h0
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    regularTetrahedronVertex_zero, regularTetrahedronVertex_one,
    Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  have hpos : (0 : ℝ) < (√3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  nlinarith

private theorem tet_not_mem_span01 :
    regularTetrahedronVertex 2 ∉
      Submodule.span ℝ ({regularTetrahedronVertex 0, regularTetrahedronVertex 1} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hmem
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hab
  have c1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hab
  have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hab
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    regularTetrahedronVertex_zero, regularTetrahedronVertex_one, regularTetrahedronVertex_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  linarith

private theorem tet_e2_inner_two :
    ⟪unitVec 0 (regularTetrahedronVertex 2),
      adaptedAxis2 (unitVec 0 (regularTetrahedronVertex 0))
        (unitVec 0 (regularTetrahedronVertex 1))⟫ ≠ 0 := by
  intro h0
  set u₀ := unitVec 0 (regularTetrahedronVertex 0)
  set u₁ := unitVec 0 (regularTetrahedronVertex 1)
  set u₂ := unitVec 0 (regularTetrahedronVertex 2)
  have hu₀ : ‖u₀‖ = 1 := norm_unitVec (tet_ne_zero 0).symm
  have hu₁ : ‖u₁‖ = 1 := norm_unitVec (tet_ne_zero 1).symm
  obtain ⟨he0, he1, he2, h01, h02, h12⟩ := adaptedFrame_orthonormal hu₀ tet_nc01
  have hdecomp := orthonormal_triple_decomp he0 he1 he2 h01 h02 h12 u₂
  rw [h0, zero_smul, add_zero] at hdecomp
  have hu₀_mem : u₀ ∈ Submodule.span ℝ ({u₀, u₁} : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.subset_span (Set.mem_insert u₀ {u₁})
  have hu₁_mem : u₁ ∈ Submodule.span ℝ ({u₀, u₁} : Set (EuclideanSpace ℝ (Fin 3))) :=
    Submodule.subset_span (Set.mem_insert_of_mem u₀ (Set.mem_singleton u₁))
  have hu₂_span : u₂ ∈ Submodule.span ℝ ({u₀, u₁} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ ?_
    · rw [adaptedAxis0_def]
      exact Submodule.smul_mem _ _ hu₀_mem
    · rw [adaptedAxis1_def, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hu₁_mem (Submodule.smul_mem _ _ hu₀_mem))
  rw [Submodule.mem_span_pair] at hu₂_span
  obtain ⟨a, b, hab⟩ := hu₂_span
  have hscale : ∀ i : Fin 4, (√3) • unitVec 0 (regularTetrahedronVertex i) =
      regularTetrahedronVertex i := fun i ↦ by
    rw [unitVec_def, sub_zero, tet_norm i, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_smul]
  have hs0 : (√3) • u₀ = regularTetrahedronVertex 0 := hscale 0
  have hs1 : (√3) • u₁ = regularTetrahedronVertex 1 := hscale 1
  have hs2 : (√3) • u₂ = regularTetrahedronVertex 2 := hscale 2
  have hmul : a • regularTetrahedronVertex 0 + b • regularTetrahedronVertex 1 =
      regularTetrahedronVertex 2 := by
    calc a • regularTetrahedronVertex 0 + b • regularTetrahedronVertex 1
        = a • ((√3) • u₀) + b • ((√3) • u₁) := by rw [hs0, hs1]
      _ = (√3) • (a • u₀ + b • u₁) := by rw [smul_add, smul_comm a, smul_comm b]
      _ = (√3) • u₂ := congrArg ((√3) • ·) hab
      _ = regularTetrahedronVertex 2 := hs2
  exact tet_not_mem_span01 (Submodule.mem_span_pair.mpr ⟨a, b, hmul⟩)

private theorem tet_sin_elevation_two_ne_zero :
    Real.sin (elevationAngle
      (adaptedAxis2 (unitVec 0 (regularTetrahedronVertex 0))
        (unitVec 0 (regularTetrahedronVertex 1)))
      (unitVec 0 (regularTetrahedronVertex 2))) ≠ 0 := by
  have hu₀ : ‖unitVec 0 (regularTetrahedronVertex 0)‖ = 1 := norm_unitVec (tet_ne_zero 0).symm
  have hu₂ : ‖unitVec 0 (regularTetrahedronVertex 2)‖ = 1 := norm_unitVec (tet_ne_zero 2).symm
  obtain ⟨he0, he1, he2, h01, h02, h12⟩ := adaptedFrame_orthonormal hu₀ tet_nc01
  obtain ⟨_, _, hz⟩ := orthonormal_triple_spherical_coords he0 he1 he2 h01 h02 h12 hu₂
  rw [← hz]
  exact tet_e2_inner_two

/-- **Concrete non-vacuity witness for Theorem 3 (`dalembertLagrangeMach_spatial_of_noncoplanar`)**
on the regular tetrahedron in `EuclideanSpace ℝ (Fin 3)` with unit weights: the anchor points are
away from `0`, in D'Alembert-Lagrange equilibrium, satisfy the non-collinearity and non-coplanarity
hypotheses (`sin α₃ ≠ 0`) of the spherical-coordinate proof, and balance to `0`. -/
theorem regularTetrahedron_spatial_witness :
    let A := regularTetrahedronVertex
    let b : Fin 4 → ℝ := fun _ ↦ 1
    let e₂ := adaptedAxis2 (unitVec 0 (A 0)) (unitVec 0 (A 1))
    (∀ i : Fin 4, (0 : EuclideanSpace ℝ (Fin 3)) ≠ A i) ∧
    IsDALEquilibrium Finset.univ b A 0 ∧
    (unitVec 0 (A 1) - ⟪unitVec 0 (A 1), unitVec 0 (A 0)⟫ • unitVec 0 (A 0) ≠ 0) ∧
    Real.sin (elevationAngle e₂ (unitVec 0 (A 2))) ≠ 0 ∧
    ∑ i : Fin 4, b i • unitVec 0 (A i) = 0 := by
  intro A b e₂
  have hw := regularTetrahedron_weightedFermat_witness
  have heq : IsDALEquilibrium Finset.univ b A 0 :=
    (isDALEquilibrium_spatial_iff_balancing (fun i _ ↦ tet_ne_zero i)).mpr hw.2.2.2.2.2.2
  exact ⟨tet_ne_zero, heq, tet_nc01, tet_sin_elevation_two_ne_zero,
    dalembertLagrangeMach_spatial_of_noncoplanar (fun i _ ↦ tet_ne_zero i)
      (Finset.mem_univ 0) (Finset.mem_univ 1) (Finset.mem_univ 2)
      tet_nc01 tet_sin_elevation_two_ne_zero heq⟩

/-- **Errata counterexample for unsigned elevation angles in Section 3 (`main.tex:227, 353`).**
On the regular tetrahedron equilibrium around `A₀ = 0` with equal unit weights `b k = 1`, defining
`α_{k, 01}` as the unsigned angle
`InnerProductGeometry.angle (A k - 0) (orthProjOntoPlane 0 (A 0) (A 1) (A k) - 0)`
in `[0, π]` makes every `sin α_{k, 01} ≥ 0` with `sin α_{2, 01} > 0`, so
`∑ k : Fin 4, (1 : ℝ) * Real.sin α_{k, 01} ≠ 0`, refuting Eq. (3.15) unless
signed elevation angles `elevationAngle` in `[-π/2, π/2]` are used. -/
theorem regularTetrahedron_unsigned_elevation_sum_sin_ne_zero :
    let A := regularTetrahedronVertex
    ∑ k : Fin 4,
      (1 : ℝ) * Real.sin (angle (A k - 0) (orthProjOntoPlane 0 (A 0) (A 1) (A k) - 0)) ≠ 0 := by
  intro A
  have hterm_nonneg : ∀ k : Fin 4,
      0 ≤ (1 : ℝ) * Real.sin (angle (A k - 0) (orthProjOntoPlane 0 (A 0) (A 1) (A k) - 0)) := by
    intro k
    rw [one_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
  have h2_pos :
      0 < (1 : ℝ) * Real.sin (angle (A 2 - 0) (orthProjOntoPlane 0 (A 0) (A 1) (A 2) - 0)) := by
    rw [one_mul, sub_zero, sub_zero]
    set p : EuclideanSpace ℝ (Fin 3) := orthProjOntoPlane 0 (A 0) (A 1) (A 2)
    have hp_mem : p ∈ planeSubspace (0 : EuclideanSpace ℝ (Fin 3)) (A 0) (A 1) := by
      have hm := orthProjOntoPlane_sub_mem (0 : EuclideanSpace ℝ (Fin 3)) (A 0) (A 1) (A 2)
      rwa [sub_zero] at hm
    have hnot_mem : A 2 ∉ planeSubspace (0 : EuclideanSpace ℝ (Fin 3)) (A 0) (A 1) := by
      rw [planeSubspace_def, sub_zero, sub_zero]
      exact tet_not_mem_span01
    have hres_orth : ⟪A 2 - p, p⟫ = 0 :=
      inner_sub_orthProjOntoPlane_eq_zero (A₀ := 0) (Aᵢ := A 0) (Aⱼ := A 1) (P := A 2) hp_mem
    have hinner_eq : ⟪A 2, p⟫ = ‖p‖ ^ 2 := by
      rw [inner_sub_left, sub_eq_zero] at hres_orth
      rw [hres_orth, real_inner_self_eq_norm_sq]
    have hcos_lt : Real.cos (angle (A 2) p) < 1 := by
      by_cases hp0 : p = 0
      · rw [hp0, angle_zero_right, Real.cos_pi_div_two]
        norm_num
      · have hres_ne : A 2 - p ≠ 0 := by
          intro h
          have heq : A 2 = p := sub_eq_zero.mp h
          exact hnot_mem (heq ▸ hp_mem)
        have hpyth : ‖p‖ ^ 2 + ‖A 2 - p‖ ^ 2 = ‖A 2‖ ^ 2 := by
          have hsplit : A 2 = p + (A 2 - p) := by abel
          have hres_orth' : ⟪p, A 2 - p⟫ = 0 := by rw [real_inner_comm]; exact hres_orth
          conv_rhs => rw [hsplit]
          rw [norm_add_sq_real, hres_orth']
          ring
        have hnp_lt : ‖p‖ < ‖A 2‖ := by
          have hpos : 0 < ‖A 2 - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hres_ne)
          nlinarith [norm_nonneg p, norm_nonneg (A 2)]
        have hnp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
        have hna_pos : 0 < ‖A 2‖ := norm_pos_iff.mpr (tet_ne_zero 2).symm
        rw [cos_angle, hinner_eq, sq, mul_div_mul_right _ _ hnp_pos.ne']
        exact (div_lt_one hna_pos).mpr hnp_lt
    have hcos_nonneg : 0 ≤ Real.cos (angle (A 2) p) := by
      by_cases hp0 : p = 0
      · rw [hp0, angle_zero_right, Real.cos_pi_div_two]
      · rw [cos_angle, hinner_eq]
        positivity
    have hsin_sq : 0 < Real.sin (angle (A 2) p) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq (angle (A 2) p)
      nlinarith
    have hnn : 0 ≤ Real.sin (angle (A 2) p) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (angle_nonneg _ _) (angle_le_pi _ _)
    nlinarith
  have hsum_pos :
      0 < ∑ k : Fin 4,
        (1 : ℝ) * Real.sin (angle (A k - 0) (orthProjOntoPlane 0 (A 0) (A 1) (A k) - 0)) :=
    Finset.sum_pos' (fun k _ ↦ hterm_nonneg k) ⟨2, Finset.mem_univ 2, h2_pos⟩
  exact hsum_pos.ne'

/-- **Errata counterexample for the raw negative branch of `c_{i, j0k}` (`main.tex:231`).**
For vertices `A 0` and `A 1` of the regular tetrahedron around `A₀ = 0` with unit displacement
`δ = 1`, the two-step projection falls outside `[0, A 0]` (triggering the negative branch), and
the true signed virtual-work factor is `⟪u(0, A 0), u(0, A 1)⟫ = -1/3 < 0`, whereas the
unmodified negative branch `-1 * cos ω_{0, 102} * cos α_{0, 102}` without reflecting `ω` evaluates
to `+1/3 ≠ -1/3`. -/
theorem spatialProjCoeff_raw_neg_branch_ne_inner :
    let A := regularTetrahedronVertex
    let p := orthProjOntoPlane 0 (A 2) (A 1) (A 0)
    spatialTwoStepProj 0 (A 2) (A 1) (A 0) 1 ∉ segment ℝ 0 (A 0) ∧
    ⟪unitVec 0 (A 0), unitVec 0 (A 1)⟫ = -(1 / 3 : ℝ) ∧
    -(1 : ℝ) * Real.cos (angle (p - 0) (A 1 - 0)) * Real.cos (angle (A 0 - 0) (p - 0)) =
      (1 / 3 : ℝ) ∧
    -(1 : ℝ) * Real.cos (angle (p - 0) (A 1 - 0)) * Real.cos (angle (A 0 - 0) (p - 0)) ≠
      ⟪unitVec 0 (A 0), unitVec 0 (A 1)⟫ := by
  intro A p
  have hinner : ⟪unitVec 0 (A 0), unitVec 0 (A 1)⟫ = -(1 / 3 : ℝ) :=
    tet_unitVec_inner_ne (by decide : (0 : Fin 4) ≠ 1)
  have hnot_seg : spatialTwoStepProj 0 (A 2) (A 1) (A 0) 1 ∉ segment ℝ 0 (A 0) := by
    rintro ⟨a, b, _, hb0, _, hcomb⟩
    rw [smul_zero, zero_add,
      spatialTwoStepProj_eq (tet_ne_zero 1).symm (tet_ne_zero 0).symm (1 : ℝ),
      zero_add, one_mul, real_inner_comm, hinner] at hcomb
    have hdot := congrArg
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪v, unitVec 0 (regularTetrahedronVertex 0)⟫) hcomb
    simp only [A, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_unitVec (tet_ne_zero 0).symm, one_pow, mul_one] at hdot
    have hA0_inner : ⟪regularTetrahedronVertex 0, unitVec 0 (regularTetrahedronVertex 0)⟫ = √3 := by
      rw [unitVec_def, sub_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, tet_norm 0]
      have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpos.ne']
    rw [hA0_inner] at hdot
    have hnonneg : 0 ≤ b * √3 := mul_nonneg hb0 (Real.sqrt_nonneg 3)
    linarith
  have hp_ne : p ≠ 0 := by
    intro h0
    have hproj := inner_orthProjOntoPlane_sub_right (0 : EuclideanSpace ℝ (Fin 3)) (A 2) (A 1) (A 0)
    change ⟪p - 0, A 1 - 0⟫ = ⟪A 0 - 0, A 1 - 0⟫ at hproj
    rw [h0, sub_self, inner_zero_left, sub_zero, sub_zero,
      tet_inner_ne (by decide : (0 : Fin 4) ≠ 1)] at hproj
    norm_num at hproj
  have hprod :
      Real.cos (angle (p - 0) (A 1 - 0)) * Real.cos (angle (A 0 - 0) (p - 0)) = -(1 / 3 : ℝ) := by
    rw [mul_comm, ← inner_unitVec_eq_cos_elevation_mul_cos_azimuth (Aᵢ := A 2)
      (tet_ne_zero 1).symm (tet_ne_zero 0).symm hp_ne]
    exact hinner
  have hraw : -(1 : ℝ) * Real.cos (angle (p - 0) (A 1 - 0)) *
      Real.cos (angle (A 0 - 0) (p - 0)) = (1 / 3 : ℝ) := by
    rw [mul_assoc, hprod]
    norm_num
  refine ⟨hnot_seg, hinner, hraw, ?_⟩
  rw [hinner, hraw]
  norm_num

end SpatialWitnessAndErrata

end Papers.arxiv_2307_05737

end
