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

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
public import Papers.arxiv_2307_05737.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Planar Lagrange-Mach Pulley Construction and D'Alembert-Lagrange Balancing

This module formalizes the two-dimensional Lagrange-Mach mechanical construction of weighted
pulleys in `EuclideanSpace ℝ (Fin 2)` and the trigonometric oriented-angle derivation of the
weighted balancing condition from the D'Alembert-Lagrange virtual-work principle.

## Main declarations

* `virtualStep`, `virtualStep_mem_segment`: displaced point `A_{0', j}` along `[A₀, Aⱼ]` at
  distance `δ`.
* `orthProjOntoLine`, `inner_sub_orthProjOntoLine_eq_zero`,
  `orthProjOntoLine_virtualStep_mem_union`: orthogonal projection trace `A_{0', ij}` onto the
  line `A₀ Aᵢ` and its segment dichotomy between `[A₀, Aᵢ']` and `[A₀, Aᵢ]`.
* `planarProjCoeff`, `planarProjCoeff_eq_cos_angle`, `planarProjCoeff_eq_inner`: piecewise
  cosine projection coefficient `c_{i, j}` and its identity with `cos(∠ Aⱼ A₀ Aᵢ)` and
  `⟪u(A₀, Aᵢ), u(A₀, Aⱼ)⟫`.
* `planarOrientation`, `planarOangle`: canonical orientation and oriented ray angle on
  `EuclideanSpace ℝ (Fin 2)`.
* `sum_cos_oangle_eq_zero_of_projCoeff_sum`, `sin_oangle_mul_sum_sin_oangle_eq_zero`,
  `sum_sin_oangle_eq_zero_of_exists_sin_ne_zero`,
  `sum_sin_oangle_eq_zero_of_sum_cos_oangle_eq_zero`, `planar_cos_sin_imply_balancing`:
  the trigonometric angle-addition proof converting the cosine virtual-work equations into the
  sine equations and the vector balancing identity in any oriented two-dimensional inner product
  space.
* `dalembertLagrangeMach_planar`, `dalembertLagrangeMach_planar_of_projCoeff_sum`,
  `isDALEquilibrium_planar_iff_balancing`: planar D'Alembert-Lagrange balancing theorem and
  equivalence with weighted balancing.
* `lagrangeMach_planar_unweighted_three`: three-pulley equal-weight specialization.
* `equilateralVertices`, `equilateral_nonvacuity_witness`,
  `equilateral_unoriented_sum_sin_ne_zero`: concrete non-collinear equilateral triangle
  equilibrium witness in `EuclideanSpace ℝ (Fin 2)` and counterexample showing that the
  intermediate sine equation fails under unoriented angles in `[0, π]`.

## Source correspondence

* `main.tex` (`arXiv:2307.05737v1`), Section 2 (lines 117–190):
  geometric definitions (`A_{0', j}`, `A_{0', ij}`, `c_{i, j}`), Theorem 1 (`main.tex:142–147`),
  Eqs. (2.1)–(2.3), and Corollary 1 (Lagrange-Mach three-weight construction, `main.tex:186–189`).

## Formalization Notes

* In `main.tex:137, 165–180`, defining `α_{j0i}` as an unoriented angle in `(0, π)` makes
  `sin α_{j0i} ≥ 0`, so Eq. (2.3), `∑ i, b i * sin α_{j0i} = 0`, fails on the
  equilateral triangle equilibrium (`equilateral_unoriented_sum_sin_ne_zero`). Replacing
  unoriented angles with oriented angles in `Real.Angle` repairs angle addition and Eq. (2.3);
  Theorem 1 itself holds unconditionally (`dalembertLagrangeMach_planar`).
* In `main.tex:155`, the virtual-work sum contains a typographical index `δ ξ_i` for `δ ξ_j`.
-/

public section

noncomputable section

open InnerProductGeometry
open scoped Real RealInnerProductSpace

namespace Papers.arxiv_2307_05737

/-! ### 1. Planar Lagrange-Mach Virtual Displacements and Projection Coefficients -/

section VirtualStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Virtual displacement of `A₀` by signed distance `δ` toward `Aⱼ` along the ray `A₀ Aⱼ`. -/
@[nolint defsWithUnderscore]
def virtualStep (A₀ Aⱼ : E) (δ : ℝ) : E :=
  A₀ + δ • unitVec A₀ Aⱼ

/-- Definitional unfolding of `virtualStep`. -/
theorem virtualStep_def (A₀ Aⱼ : E) (δ : ℝ) :
    virtualStep A₀ Aⱼ δ = A₀ + δ • unitVec A₀ Aⱼ := by
  rw [virtualStep]

/-- Zero virtual step leaves `A₀` unchanged. -/
@[simp]
theorem virtualStep_zero (A₀ Aⱼ : E) : virtualStep A₀ Aⱼ 0 = A₀ := by
  simp [virtualStep_def]

/-- Displacement vector from `A₀` to `virtualStep A₀ Aⱼ δ`. -/
@[simp]
theorem virtualStep_sub (A₀ Aⱼ : E) (δ : ℝ) :
    virtualStep A₀ Aⱼ δ - A₀ = δ • unitVec A₀ Aⱼ := by
  rw [virtualStep_def, add_sub_cancel_left]

/-- For `Aⱼ ≠ A₀` and `0 ≤ δ`, the distance from `A₀` to `virtualStep A₀ Aⱼ δ` equals `δ`. -/
theorem norm_virtualStep_sub {A₀ Aⱼ : E} {δ : ℝ} (hA : Aⱼ ≠ A₀) (h0 : 0 ≤ δ) :
    ‖virtualStep A₀ Aⱼ δ - A₀‖ = δ := by
  rw [virtualStep_sub, norm_smul, Real.norm_of_nonneg h0, norm_unitVec hA, mul_one]

/-- For `Aⱼ ≠ A₀` and `0 ≤ δ ≤ ‖Aⱼ - A₀‖`, `virtualStep A₀ Aⱼ δ` lies on the segment
`[A₀, Aⱼ]`. -/
theorem virtualStep_mem_segment {A₀ Aⱼ : E} {δ : ℝ} (hA : Aⱼ ≠ A₀) (h0 : 0 ≤ δ)
    (hδ : δ ≤ ‖Aⱼ - A₀‖) : virtualStep A₀ Aⱼ δ ∈ segment ℝ A₀ Aⱼ := by
  have hnorm_pos : 0 < ‖Aⱼ - A₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hA)
  set t : ℝ := δ / ‖Aⱼ - A₀‖
  have ht0 : 0 ≤ t := div_nonneg h0 hnorm_pos.le
  have ht1 : t ≤ 1 := (div_le_one hnorm_pos).mpr hδ
  refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
  rw [virtualStep_def, unitVec_def, smul_smul, sub_smul, one_smul]
  have hts : t = δ * ‖Aⱼ - A₀‖⁻¹ := div_eq_mul_inv δ ‖Aⱼ - A₀‖
  rw [← hts, smul_sub]
  abel

end VirtualStep

section OrthogonalProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection of a point `P` onto the line through `A₀` and `Aᵢ`. -/
@[nolint defsWithUnderscore]
def orthProjOntoLine (A₀ Aᵢ P : E) : E :=
  A₀ + ⟪P - A₀, unitVec A₀ Aᵢ⟫ • unitVec A₀ Aᵢ

/-- Definitional unfolding of `orthProjOntoLine`. -/
theorem orthProjOntoLine_def (A₀ Aᵢ P : E) :
    orthProjOntoLine A₀ Aᵢ P = A₀ + ⟪P - A₀, unitVec A₀ Aᵢ⟫ • unitVec A₀ Aᵢ := by
  rw [orthProjOntoLine]

/-- Displacement from `A₀` to `orthProjOntoLine A₀ Aᵢ P`. -/
@[simp]
theorem orthProjOntoLine_sub (A₀ Aᵢ P : E) :
    orthProjOntoLine A₀ Aᵢ P - A₀ = ⟪P - A₀, unitVec A₀ Aᵢ⟫ • unitVec A₀ Aᵢ := by
  rw [orthProjOntoLine_def, add_sub_cancel_left]

/-- The residual `P - orthProjOntoLine A₀ Aᵢ P` is orthogonal to `unitVec A₀ Aᵢ`. -/
theorem inner_sub_orthProjOntoLine_unitVec {A₀ Aᵢ : E} (hA : Aᵢ ≠ A₀) (P : E) :
    ⟪P - orthProjOntoLine A₀ Aᵢ P, unitVec A₀ Aᵢ⟫ = 0 := by
  have hsub : P - orthProjOntoLine A₀ Aᵢ P =
      (P - A₀) - ⟪P - A₀, unitVec A₀ Aᵢ⟫ • unitVec A₀ Aᵢ := by
    rw [orthProjOntoLine_def]
    abel
  rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitVec hA]
  ring

/-- The residual `P - orthProjOntoLine A₀ Aᵢ P` is orthogonal to the line direction `Aᵢ - A₀`. -/
theorem inner_sub_orthProjOntoLine_eq_zero {A₀ Aᵢ : E} (hA : Aᵢ ≠ A₀) (P : E) :
    ⟪P - orthProjOntoLine A₀ Aᵢ P, Aᵢ - A₀⟫ = 0 := by
  have hnorm : ‖Aᵢ - A₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA)
  have hdir : Aᵢ - A₀ = ‖Aᵢ - A₀‖ • unitVec A₀ Aᵢ := by
    rw [unitVec_def, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
  rw [hdir, real_inner_smul_right, inner_sub_orthProjOntoLine_unitVec hA P, mul_zero]

/-- When `0 ≤ δ ≤ ‖Aᵢ - A₀‖` and `⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫ ≥ 0`, the projection trace
`orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ)` lies on the segment `[A₀, Aᵢ]`. -/
theorem orthProjOntoLine_virtualStep_mem_segment {A₀ Aᵢ Aⱼ : E} {δ : ℝ}
    (hAᵢ : Aᵢ ≠ A₀) (h0 : 0 ≤ δ) (hδ : δ ≤ ‖Aᵢ - A₀‖)
    (hpos : 0 ≤ ⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫) :
    orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∈ segment ℝ A₀ Aᵢ := by
  have hinner_le : ⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫ ≤ 1 := by
    calc ⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫
        ≤ ‖unitVec A₀ Aⱼ‖ * ‖unitVec A₀ Aᵢ‖ := real_inner_le_norm _ _
      _ ≤ 1 * 1 := by
          refine mul_le_mul ?_ (norm_unitVec hAᵢ).le (norm_nonneg _) zero_le_one
          by_cases hAⱼ : Aⱼ = A₀
          · simp [hAⱼ]
          · exact (norm_unitVec hAⱼ).le
      _ = 1 := one_mul 1
  have hstep : orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) =
      virtualStep A₀ Aᵢ (δ * ⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫) := by
    rw [orthProjOntoLine_def, virtualStep_sub, real_inner_smul_left, virtualStep_def]
  rw [hstep]
  refine virtualStep_mem_segment hAᵢ (mul_nonneg h0 hpos) ?_
  calc δ * ⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫
      ≤ δ * 1 := mul_le_mul_of_nonneg_left hinner_le h0
    _ = δ := mul_one δ
    _ ≤ ‖Aᵢ - A₀‖ := hδ

/-- When `0 ≤ δ ≤ ‖Aᵢ - A₀‖` and `⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫ ≤ 0`, the projection trace
`orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ)` lies on the reflected segment
`[A₀, reflectPoint A₀ Aᵢ]`. -/
theorem orthProjOntoLine_virtualStep_mem_reflect_segment {A₀ Aᵢ Aⱼ : E} {δ : ℝ}
    (hAᵢ : Aᵢ ≠ A₀) (h0 : 0 ≤ δ) (hδ : δ ≤ ‖Aᵢ - A₀‖)
    (hneg : ⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫ ≤ 0) :
    orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∈ segment ℝ A₀ (reflectPoint A₀ Aᵢ) := by
  have hrefl : reflectPoint A₀ Aᵢ ≠ A₀ := by
    intro h
    apply hAᵢ
    have hsub : reflectPoint A₀ Aᵢ - A₀ = 0 := sub_eq_zero.mpr h
    rw [reflectPoint_sub, neg_eq_zero, sub_eq_zero] at hsub
    exact hsub
  have hnorm_refl : ‖reflectPoint A₀ Aᵢ - A₀‖ = ‖Aᵢ - A₀‖ := by
    rw [reflectPoint_sub, norm_neg]
  have hpos' : 0 ≤ ⟪unitVec A₀ Aⱼ, unitVec A₀ (reflectPoint A₀ Aᵢ)⟫ := by
    rw [unitVec_reflectPoint, inner_neg_right]
    linarith
  have hproj_eq : orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) =
      orthProjOntoLine A₀ (reflectPoint A₀ Aᵢ) (virtualStep A₀ Aⱼ δ) := by
    rw [orthProjOntoLine_def, orthProjOntoLine_def, unitVec_reflectPoint, inner_neg_right,
      neg_smul, smul_neg, neg_neg]
  rw [hproj_eq]
  exact orthProjOntoLine_virtualStep_mem_segment hrefl h0 (by rwa [hnorm_refl]) hpos'

/-- For `Aᵢ ≠ A₀` and `0 ≤ δ ≤ ‖Aᵢ - A₀‖`, the projection trace of `virtualStep A₀ Aⱼ δ` onto
the line `A₀ Aᵢ` lies in `[A₀, reflectPoint A₀ Aᵢ] ∪ [A₀, Aᵢ]`. -/
theorem orthProjOntoLine_virtualStep_mem_union {A₀ Aᵢ Aⱼ : E} {δ : ℝ}
    (hAᵢ : Aᵢ ≠ A₀) (h0 : 0 ≤ δ) (hδ : δ ≤ ‖Aᵢ - A₀‖) :
    orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∈
      segment ℝ A₀ (reflectPoint A₀ Aᵢ) ∪ segment ℝ A₀ Aᵢ := by
  rcases le_total ⟪unitVec A₀ Aⱼ, unitVec A₀ Aᵢ⟫ 0 with hneg | hpos
  · exact Or.inl (orthProjOntoLine_virtualStep_mem_reflect_segment hAᵢ h0 hδ hneg)
  · exact Or.inr (orthProjOntoLine_virtualStep_mem_segment hAᵢ h0 hδ hpos)

/-- Piecewise projection coefficient `c_{i, j}` in the planar Lagrange-Mach pulley construction:
`-cos(angle (Aⱼ - A₀) (reflectPoint A₀ Aᵢ - A₀))` if the orthogonal projection of
`virtualStep A₀ Aⱼ δ` onto line `A₀ Aᵢ` falls on `[A₀, reflectPoint A₀ Aᵢ]`, and
`cos(angle (Aⱼ - A₀) (Aᵢ - A₀))` otherwise. -/
@[nolint defsWithUnderscore]
def planarProjCoeff (A₀ Aᵢ Aⱼ : E) (δ : ℝ) : ℝ :=
  @ite ℝ (orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∈ segment ℝ A₀ (reflectPoint A₀ Aᵢ))
    (Classical.propDecidable _)
    (-Real.cos (angle (Aⱼ - A₀) (reflectPoint A₀ Aᵢ - A₀)))
    (Real.cos (angle (Aⱼ - A₀) (Aᵢ - A₀)))

/-- Definitional unfolding of `planarProjCoeff`. -/
theorem planarProjCoeff_def (A₀ Aᵢ Aⱼ : E) (δ : ℝ) :
    planarProjCoeff A₀ Aᵢ Aⱼ δ =
      @ite ℝ (orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∈ segment ℝ A₀ (reflectPoint A₀ Aᵢ))
        (Classical.propDecidable _)
        (-Real.cos (angle (Aⱼ - A₀) (reflectPoint A₀ Aᵢ - A₀)))
        (Real.cos (angle (Aⱼ - A₀) (Aᵢ - A₀))) := by
  rw [planarProjCoeff]

/-- Value of `planarProjCoeff` on the reflected segment `[A₀, reflectPoint A₀ Aᵢ]`. -/
theorem planarProjCoeff_of_mem_reflect_segment {A₀ Aᵢ Aⱼ : E} {δ : ℝ}
    (h : orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∈ segment ℝ A₀ (reflectPoint A₀ Aᵢ)) :
    planarProjCoeff A₀ Aᵢ Aⱼ δ = -Real.cos (angle (Aⱼ - A₀) (reflectPoint A₀ Aᵢ - A₀)) := by
  classical
  rw [planarProjCoeff_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Value of `planarProjCoeff` off the reflected segment `[A₀, reflectPoint A₀ Aᵢ]`. -/
theorem planarProjCoeff_of_not_mem_reflect_segment {A₀ Aᵢ Aⱼ : E} {δ : ℝ}
    (h : orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∉ segment ℝ A₀ (reflectPoint A₀ Aᵢ)) :
    planarProjCoeff A₀ Aᵢ Aⱼ δ = Real.cos (angle (Aⱼ - A₀) (Aᵢ - A₀)) := by
  classical
  rw [planarProjCoeff_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

/-- Both branches of `planarProjCoeff` reduce to `Real.cos (angle (Aⱼ - A₀) (Aᵢ - A₀))`, because
`angle (Aⱼ - A₀) (-(Aᵢ - A₀)) = π - angle (Aⱼ - A₀) (Aᵢ - A₀)`. -/
theorem planarProjCoeff_eq_cos_angle (A₀ Aᵢ Aⱼ : E) (δ : ℝ) :
    planarProjCoeff A₀ Aᵢ Aⱼ δ = Real.cos (angle (Aⱼ - A₀) (Aᵢ - A₀)) := by
  by_cases h : orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) ∈ segment ℝ A₀ (reflectPoint A₀ Aᵢ)
  · rw [planarProjCoeff_of_mem_reflect_segment h, reflectPoint_sub, angle_neg_right,
      Real.cos_pi_sub, neg_neg]
  · exact planarProjCoeff_of_not_mem_reflect_segment h

/-- For `Aᵢ ≠ A₀` and `Aⱼ ≠ A₀`, `planarProjCoeff A₀ Aᵢ Aⱼ δ` equals the inner product of the
corresponding unit ray vectors `⟪unitVec A₀ Aᵢ, unitVec A₀ Aⱼ⟫`. -/
theorem planarProjCoeff_eq_inner {A₀ Aᵢ Aⱼ : E} (hAᵢ : Aᵢ ≠ A₀) (hAⱼ : Aⱼ ≠ A₀) (δ : ℝ) :
    planarProjCoeff A₀ Aᵢ Aⱼ δ = ⟪unitVec A₀ Aᵢ, unitVec A₀ Aⱼ⟫ := by
  rw [planarProjCoeff_eq_cos_angle, angle_comm, inner_unitVec_eq_cos_angle hAᵢ hAⱼ]

/-- Signed coordinate representation of the projection trace `orthProjOntoLine` along `A₀ Aᵢ`
in terms of `planarProjCoeff`. -/
theorem orthProjOntoLine_virtualStep_eq {A₀ Aᵢ Aⱼ : E} (hAᵢ : Aᵢ ≠ A₀) (hAⱼ : Aⱼ ≠ A₀) (δ : ℝ) :
    orthProjOntoLine A₀ Aᵢ (virtualStep A₀ Aⱼ δ) =
      A₀ + (δ * planarProjCoeff A₀ Aᵢ Aⱼ δ) • unitVec A₀ Aᵢ := by
  rw [orthProjOntoLine_def, virtualStep_sub, real_inner_smul_left, real_inner_comm,
    planarProjCoeff_eq_inner hAᵢ hAⱼ]

end OrthogonalProjection

/-! ### 2. Oriented-Angle Trigonometric Derivation in Two Dimensions -/

section OrientedPlaneTrig

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]

/-- Oriented angle between two unit ray vectors equals the oriented angle between the raw
displacement vectors when both endpoints differ from `A₀`. -/
theorem oangle_unitVec (o : Orientation ℝ V (Fin 2)) {A₀ P Q : V}
    (hP : A₀ ≠ P) (hQ : A₀ ≠ Q) :
    o.oangle (unitVec A₀ P) (unitVec A₀ Q) = o.oangle (P - A₀) (Q - A₀) := by
  have hPpos : 0 < ‖P - A₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hP.symm))
  have hQpos : 0 < ‖Q - A₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hQ.symm))
  rw [unitVec_def, unitVec_def, o.oangle_smul_left_of_pos _ _ hPpos,
    o.oangle_smul_right_of_pos _ _ hQpos]

/-- From the normalized piecewise projection equations, deduce the oriented-angle cosine equations
`∑ i ∈ s, b i * cos (o.oangle (A j - A₀) (A i - A₀)) = 0` for every `j ∈ s`. -/
theorem sum_cos_oangle_eq_zero_of_projCoeff_sum (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V} {δξ : ι → ℝ}
    (hsep : ∀ i ∈ s, A₀ ≠ A i)
    (hproj : ∀ j ∈ s, ∑ i ∈ s, b i * planarProjCoeff A₀ (A i) (A j) (δξ j) = 0) :
    ∀ j ∈ s, ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) = 0 := by
  intro j hj
  rw [← hproj j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [planarProjCoeff_eq_cos_angle,
    o.cos_oangle_eq_cos_angle (sub_ne_zero.mpr (hsep j hj).symm)
      (sub_ne_zero.mpr (hsep i hi).symm)]

/-- Cancelling nonzero virtual step lengths `δξ j` from the directional virtual-work sums yields
the cosine equilibrium equations in oriented angles. -/
theorem sum_cos_oangle_eq_zero_of_virtual_work_step (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V} {δξ : ι → ℝ}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hδ : ∀ j ∈ s, δξ j ≠ 0)
    (hwork : ∀ j ∈ s, ∑ i ∈ s, planarProjCoeff A₀ (A i) (A j) (δξ j) * b i * δξ j = 0) :
    ∀ j ∈ s, ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) = 0 := by
  refine sum_cos_oangle_eq_zero_of_projCoeff_sum o (δξ := δξ) hsep fun j hj ↦ ?_
  have hj_work : (∑ i ∈ s, b i * planarProjCoeff A₀ (A i) (A j) (δξ j)) * δξ j = 0 := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ s, b i * planarProjCoeff A₀ (A i) (A j) (δξ j) * δξ j
        = ∑ i ∈ s, planarProjCoeff A₀ (A i) (A j) (δξ j) * b i * δξ j := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := hwork j hj
  exact (mul_eq_zero.mp hj_work).resolve_right (hδ j hj)

/-- Full D'Alembert-Lagrange equilibrium implies the oriented-angle cosine equilibrium equations
along every string ray `j ∈ s`. -/
theorem sum_cos_oangle_eq_zero_of_isDALEquilibrium (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (heq : IsDALEquilibrium s b A A₀) :
    ∀ j ∈ s, ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) = 0 := by
  have hdir := (isDirectionalWorkEquilibrium_def s b A A₀).mp
    (heq.isDirectionalWorkEquilibrium hsep)
  intro j hj
  rw [← hdir j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_unitVec_eq_cos_angle (hsep i hi).symm (hsep j hj).symm, angle_comm,
    o.cos_oangle_eq_cos_angle (sub_ne_zero.mpr (hsep j hj).symm)
      (sub_ne_zero.mpr (hsep i hi).symm)]

/-- Angle-addition identity step: decomposing `o.oangle (A j - A₀) (A i - A₀)` through a fixed
ray `k ∈ s` and applying `Real.Angle.cos_add` yields the sine product equation. -/
theorem sin_oangle_mul_sum_sin_oangle_eq_zero (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V} {k j : ι}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hk : k ∈ s) (hj : j ∈ s)
    (hcos_k : ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A k - A₀) (A i - A₀)) = 0)
    (hcos_j : ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) = 0) :
    Real.Angle.sin (o.oangle (A j - A₀) (A k - A₀)) *
      ∑ i ∈ s, b i * Real.Angle.sin (o.oangle (A k - A₀) (A i - A₀)) = 0 := by
  have hj0 : A j - A₀ ≠ 0 := sub_ne_zero.mpr (hsep j hj).symm
  have hk0 : A k - A₀ ≠ 0 := sub_ne_zero.mpr (hsep k hk).symm
  have hexpand :
      ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) =
        Real.Angle.cos (o.oangle (A j - A₀) (A k - A₀)) *
          (∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A k - A₀) (A i - A₀))) -
        Real.Angle.sin (o.oangle (A j - A₀) (A k - A₀)) *
          (∑ i ∈ s, b i * Real.Angle.sin (o.oangle (A k - A₀) (A i - A₀))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : A i - A₀ ≠ 0 := sub_ne_zero.mpr (hsep i hi).symm
    rw [← o.oangle_add hj0 hk0 hi0, Real.Angle.cos_add]
    ring
  rw [hcos_j, hcos_k, mul_zero, zero_sub] at hexpand
  linarith

/-- Non-collinear cancellation step: if some ray `j ∈ s` is non-collinear with ray `k ∈ s`
(so `sin (o.oangle (A j - A₀) (A k - A₀)) ≠ 0`), then the weighted sine sum about ray `k`
vanishes. -/
theorem sum_sin_oangle_eq_zero_of_exists_sin_ne_zero (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V} {k : ι}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hk : k ∈ s)
    (hcos : ∀ j ∈ s, ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) = 0)
    (hnc : ∃ j ∈ s, Real.Angle.sin (o.oangle (A j - A₀) (A k - A₀)) ≠ 0) :
    ∑ i ∈ s, b i * Real.Angle.sin (o.oangle (A k - A₀) (A i - A₀)) = 0 := by
  rcases hnc with ⟨j, hj, hsin_ne⟩
  have hprod := sin_oangle_mul_sum_sin_oangle_eq_zero o hsep hk hj (hcos k hk) (hcos j hj)
  exact (mul_eq_zero.mp hprod).resolve_left hsin_ne

/-- Unconditional sine equilibrium equation: from the cosine equations along all rays in `s`,
the weighted sine sum about any ray `k ∈ s` vanishes in both the non-collinear and collinear
configurations. -/
theorem sum_sin_oangle_eq_zero_of_sum_cos_oangle_eq_zero (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V} {k : ι}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (hk : k ∈ s)
    (hcos : ∀ j ∈ s, ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) = 0) :
    ∑ i ∈ s, b i * Real.Angle.sin (o.oangle (A k - A₀) (A i - A₀)) = 0 := by
  by_cases hnc : ∃ j ∈ s, Real.Angle.sin (o.oangle (A j - A₀) (A k - A₀)) ≠ 0
  · exact sum_sin_oangle_eq_zero_of_exists_sin_ne_zero o hsep hk hcos hnc
  · push Not at hnc
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hrev : o.oangle (A k - A₀) (A i - A₀) = -o.oangle (A i - A₀) (A k - A₀) :=
      o.oangle_rev (A i - A₀) (A k - A₀)
    rw [hrev, Real.Angle.sin_neg, hnc i hi, neg_zero, mul_zero]

/-- Decomposition of any unit ray vector `unitVec A₀ (A i)` in the positively oriented
orthonormal frame `(unitVec A₀ (A k), o.rightAngleRotation (unitVec A₀ (A k)))`. -/
theorem unitVec_eq_cos_smul_add_sin_smul_rightAngleRotation (o : Orientation ℝ V (Fin 2))
    {A₀ P Q : V} (hP : A₀ ≠ P) (hQ : A₀ ≠ Q) :
    unitVec A₀ Q =
      Real.Angle.cos (o.oangle (P - A₀) (Q - A₀)) • unitVec A₀ P +
      Real.Angle.sin (o.oangle (P - A₀) (Q - A₀)) • o.rightAngleRotation (unitVec A₀ P) := by
  have hnorm : ‖unitVec A₀ P‖ = ‖unitVec A₀ Q‖ := by
    rw [norm_unitVec hP.symm, norm_unitVec hQ.symm]
  have hrot := (o.rotation_oangle_eq_iff_norm_eq (unitVec A₀ P) (unitVec A₀ Q)).mpr hnorm
  rw [o.rotation_apply, oangle_unitVec o hP hQ] at hrot
  exact hrot.symm

/-- Expressing every unit vector `unitVec A₀ (A i)` in the oriented orthonormal frame aligned
with `unitVec A₀ (A k)`, vanishing of both the weighted cosine sum and the weighted sine sum
implies the vector balancing identity `∑ i ∈ s, b i • unitVec A₀ (A i) = 0`. -/
theorem planar_cos_sin_imply_balancing (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V} {k : ι}
    (hk : A₀ ≠ A k) (hsep : ∀ i ∈ s, A₀ ≠ A i)
    (hcos : ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A k - A₀) (A i - A₀)) = 0)
    (hsin : ∑ i ∈ s, b i * Real.Angle.sin (o.oangle (A k - A₀) (A i - A₀)) = 0) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 := by
  calc ∑ i ∈ s, b i • unitVec A₀ (A i)
      = ∑ i ∈ s,
          ((b i * Real.Angle.cos (o.oangle (A k - A₀) (A i - A₀))) • unitVec A₀ (A k) +
           (b i * Real.Angle.sin (o.oangle (A k - A₀) (A i - A₀))) •
             o.rightAngleRotation (unitVec A₀ (A k))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [unitVec_eq_cos_smul_add_sin_smul_rightAngleRotation o hk (hsep i hi),
          smul_add, smul_smul, smul_smul]
    _ = (∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A k - A₀) (A i - A₀))) • unitVec A₀ (A k) +
        (∑ i ∈ s, b i * Real.Angle.sin (o.oangle (A k - A₀) (A i - A₀))) •
          o.rightAngleRotation (unitVec A₀ (A k)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
    _ = 0 := by rw [hcos, hsin, zero_smul, zero_smul, add_zero]

/-- Combining the cosine and sine equilibrium equations yields the weighted balancing condition
in any oriented two-dimensional real inner product space. -/
theorem sum_smul_unitVec_eq_zero_of_sum_cos_oangle_eq_zero (o : Orientation ℝ V (Fin 2))
    {s : Finset ι} {b : ι → ℝ} {A : ι → V} {A₀ : V}
    (hsep : ∀ i ∈ s, A₀ ≠ A i)
    (hcos : ∀ j ∈ s, ∑ i ∈ s, b i * Real.Angle.cos (o.oangle (A j - A₀) (A i - A₀)) = 0) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · simp
  · exact planar_cos_sin_imply_balancing o (hsep k hk) hsep (hcos k hk)
      (sum_sin_oangle_eq_zero_of_sum_cos_oangle_eq_zero o hsep hk hcos)

end OrientedPlaneTrig

/-! ### 3. Planar Balancing Theorem, Equivalence, and Three-Pulley Corollary -/

section PlanarMain

/-- `Fact` witnessing that `EuclideanSpace ℝ (Fin 2)` has real dimension `2`. -/
theorem fact_finrank_euclideanSpace_fin2 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance instFactFinrankEuclideanSpaceFin2 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  fact_finrank_euclideanSpace_fin2

/-- The standard orientation of the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def planarOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- Definitional unfolding of `planarOrientation`. -/
theorem planarOrientation_def :
    planarOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
  rw [planarOrientation]

/-- Oriented angle in `EuclideanSpace ℝ (Fin 2)` from ray `A₀ Aᵢ` to ray `A₀ Aⱼ`. -/
@[nolint defsWithUnderscore]
def planarOangle (A₀ Aᵢ Aⱼ : EuclideanSpace ℝ (Fin 2)) : Real.Angle :=
  planarOrientation.oangle (Aᵢ - A₀) (Aⱼ - A₀)

/-- Definitional unfolding of `planarOangle`. -/
theorem planarOangle_def (A₀ Aᵢ Aⱼ : EuclideanSpace ℝ (Fin 2)) :
    planarOangle A₀ Aᵢ Aⱼ = planarOrientation.oangle (Aᵢ - A₀) (Aⱼ - A₀) := by
  rw [planarOangle]

/-- Planar D'Alembert-Lagrange balancing theorem for the Lagrange-Mach pulley construction in
`EuclideanSpace ℝ (Fin 2)`: virtual-work equilibrium at `A₀` away from the pulley anchors
implies `∑ i ∈ s, b i • unitVec A₀ (A i) = 0`. -/
theorem dalembertLagrangeMach_planar {ι : Type*} {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 2)} {A₀ : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) (heq : IsDALEquilibrium s b A A₀) :
    ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 :=
  sum_smul_unitVec_eq_zero_of_sum_cos_oangle_eq_zero planarOrientation hsep
    (sum_cos_oangle_eq_zero_of_isDALEquilibrium planarOrientation hsep heq)

/-- Finite-indexed (`Fin m`) planar balancing theorem directly from the piecewise projection
coefficient virtual-work equations. -/
theorem dalembertLagrangeMach_planar_of_projCoeff_sum {m : ℕ} {b : Fin m → ℝ}
    {A : Fin m → EuclideanSpace ℝ (Fin 2)} {A₀ : EuclideanSpace ℝ (Fin 2)} {δξ : Fin m → ℝ}
    (hsep : ∀ i, A₀ ≠ A i)
    (hproj : ∀ j, ∑ i, b i * planarProjCoeff A₀ (A i) (A j) (δξ j) = 0) :
    ∑ i, b i • unitVec A₀ (A i) = 0 :=
  sum_smul_unitVec_eq_zero_of_sum_cos_oangle_eq_zero planarOrientation
    (fun i _ ↦ hsep i)
    (sum_cos_oangle_eq_zero_of_projCoeff_sum planarOrientation
      (fun i _ ↦ hsep i) (fun j _ ↦ hproj j))

/-- Finite-indexed (`Fin m`) planar balancing theorem directly from the unnormalized virtual-work
equations `∑ i, c_{i, j} b_i δξ_j = 0` for positive directional displacements `δξ_j > 0`. -/
theorem dalembertLagrangeMach_planar_of_virtual_work_step {m : ℕ} {b : Fin m → ℝ}
    {A : Fin m → EuclideanSpace ℝ (Fin 2)} {A₀ : EuclideanSpace ℝ (Fin 2)} {δξ : Fin m → ℝ}
    (hsep : ∀ i, A₀ ≠ A i) (hδ : ∀ j, 0 < δξ j)
    (hwork : ∀ j, ∑ i, planarProjCoeff A₀ (A i) (A j) (δξ j) * b i * δξ j = 0) :
    ∑ i, b i • unitVec A₀ (A i) = 0 :=
  sum_smul_unitVec_eq_zero_of_sum_cos_oangle_eq_zero planarOrientation
    (fun i _ ↦ hsep i)
    (sum_cos_oangle_eq_zero_of_virtual_work_step planarOrientation
      (fun i _ ↦ hsep i) (fun j _ ↦ (hδ j).ne') (fun j _ ↦ hwork j))

/-- Equivalence of planar D'Alembert-Lagrange equilibrium and the weighted balancing condition
away from the pulley anchor points. -/
theorem isDALEquilibrium_planar_iff_balancing {ι : Type*} {s : Finset ι} {b : ι → ℝ}
    {A : ι → EuclideanSpace ℝ (Fin 2)} {A₀ : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i ∈ s, A₀ ≠ A i) :
    IsDALEquilibrium s b A A₀ ↔ ∑ i ∈ s, b i • unitVec A₀ (A i) = 0 :=
  ⟨dalembertLagrangeMach_planar hsep,
   (isDALEquilibrium_iff_sum_smul_unitVec_eq_zero hsep).mpr⟩

/-- Three-pulley equal-weight Lagrange-Mach specialization: when three positive weights are equal
and all remaining weights vanish, planar D'Alembert-Lagrange equilibrium yields
`unitVec A₀ (A 0) + unitVec A₀ (A 1) + unitVec A₀ (A 2) = 0`. -/
theorem lagrangeMach_planar_unweighted_three {m : ℕ} (hm : 3 ≤ m) {b : Fin m → ℝ}
    {A : Fin m → EuclideanSpace ℝ (Fin 2)} {A₀ : EuclideanSpace ℝ (Fin 2)}
    (hsep : ∀ i, A₀ ≠ A i)
    (hb0 : 0 < b ⟨0, by omega⟩)
    (hb01 : b ⟨0, by omega⟩ = b ⟨1, by omega⟩)
    (hb12 : b ⟨1, by omega⟩ = b ⟨2, by omega⟩)
    (hrest : ∀ i : Fin m, 3 ≤ i.1 → b i = 0)
    (heq : IsDALEquilibrium Finset.univ b A A₀) :
    unitVec A₀ (A ⟨0, by omega⟩) + unitVec A₀ (A ⟨1, by omega⟩) +
      unitVec A₀ (A ⟨2, by omega⟩) = 0 := by
  have hsum : ∑ i : Fin m, b i • unitVec A₀ (A i) = 0 :=
    dalembertLagrangeMach_planar (fun i _ ↦ hsep i) heq
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  let t : Finset (Fin m) := {i₀, i₁, i₂}
  have hsub : ∑ i ∈ t, b i • unitVec A₀ (A i) = ∑ i : Fin m, b i • unitVec A₀ (A i) := by
    refine Finset.sum_subset (Finset.subset_univ t) fun i _ hit ↦ ?_
    have hi0 : i ≠ i₀ := fun h ↦ hit (by simp [t, h])
    have hi1 : i ≠ i₁ := fun h ↦ hit (by simp [t, h])
    have hi2 : i ≠ i₂ := fun h ↦ hit (by simp [t, h])
    have hge : 3 ≤ i.1 := by
      have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have h1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
      have h2 : i.1 ≠ 2 := fun h ↦ hi2 (Fin.ext h)
      omega
    rw [hrest i hge, zero_smul]
  have hne01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hne02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hne12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have hsum_t : b i₀ • unitVec A₀ (A i₀) + b i₁ • unitVec A₀ (A i₁) +
      b i₂ • unitVec A₀ (A i₂) = 0 := by
    rw [hsum] at hsub
    have hexp : ∑ i ∈ t, b i • unitVec A₀ (A i) =
        b i₀ • unitVec A₀ (A i₀) + (b i₁ • unitVec A₀ (A i₁) + b i₂ • unitVec A₀ (A i₂)) := by
      simp [t, Finset.sum_insert, hne01, hne02, hne12]
    rw [hexp, ← add_assoc] at hsub
    exact hsub
  have hb10 : b i₁ = b i₀ := hb01.symm
  have hb20 : b i₂ = b i₀ := (hb01.trans hb12).symm
  have hfac : b i₀ • (unitVec A₀ (A i₀) + unitVec A₀ (A i₁) + unitVec A₀ (A i₂)) = 0 := by
    rw [hb10, hb20] at hsum_t
    rw [smul_add, smul_add]
    exact hsum_t
  exact (smul_eq_zero.mp hfac).resolve_left hb0.ne'

/-! ### 4. Concrete Non-Vacuity Witness: Regular Equilateral Triangle Around the Origin -/

/-- Three unit-circle vertices forming an equilateral triangle around the origin in
`EuclideanSpace ℝ (Fin 2)` at polar angles `0`, `2π / 3`, and `4π / 3`. -/
@[nolint defsWithUnderscore]
def equilateralVertices (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * (i : ℝ) * π / 3), Real.sin (2 * (i : ℝ) * π / 3)]

/-- Definitional unfolding of `equilateralVertices`. -/
theorem equilateralVertices_def (i : Fin 3) :
    equilateralVertices i =
      WithLp.toLp 2 ![Real.cos (2 * (i : ℝ) * π / 3), Real.sin (2 * (i : ℝ) * π / 3)] := by
  rw [equilateralVertices]

/-- Every vertex of `equilateralVertices` has Euclidean norm `1`. -/
theorem norm_equilateralVertices (i : Fin 3) : ‖equilateralVertices i‖ = 1 := by
  have hsq : ‖equilateralVertices i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [equilateralVertices_def, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact Real.cos_sq_add_sin_sq _
  nlinarith [norm_nonneg (equilateralVertices i)]

/-- None of the equilateral triangle vertices coincides with the origin. -/
theorem zero_ne_equilateralVertices (i : Fin 3) : (0 : EuclideanSpace ℝ (Fin 2)) ≠
    equilateralVertices i := by
  intro h
  have hn := norm_equilateralVertices i
  rw [← h, norm_zero] at hn
  exact zero_ne_one hn

/-- The unit vector from `0` to `equilateralVertices i` is `equilateralVertices i` itself. -/
theorem unitVec_zero_equilateralVertices (i : Fin 3) :
    unitVec 0 (equilateralVertices i) = equilateralVertices i := by
  rw [unitVec_def, sub_zero, norm_equilateralVertices, inv_one, one_smul]

/-- Explicit coordinates of vertex `0`: `(1, 0)`. -/
theorem equilateralVertices_zero :
    equilateralVertices 0 = WithLp.toLp 2 ![1, 0] := by
  ext j
  fin_cases j <;> simp [equilateralVertices_def]

/-- Explicit coordinates of vertex `1`: `(-1/2, √3/2)`. -/
theorem equilateralVertices_one :
    equilateralVertices 1 = WithLp.toLp 2 ![-(1 / 2 : ℝ), √3 / 2] := by
  have harg : 2 * ((1 : Fin 3) : ℝ) * π / 3 = π - π / 3 := by
    rw [Fin.val_one, Nat.cast_one]
    ring
  rw [equilateralVertices_def, harg, Real.cos_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- Explicit coordinates of vertex `2`: `(-1/2, -√3/2)`. -/
theorem equilateralVertices_two :
    equilateralVertices 2 = WithLp.toLp 2 ![-(1 / 2 : ℝ), -(√3 / 2)] := by
  have harg : 2 * ((2 : Fin 3) : ℝ) * π / 3 = π / 3 + π := by
    rw [Fin.val_two, Nat.cast_ofNat]
    ring
  rw [equilateralVertices_def, harg, Real.cos_add_pi, Real.cos_pi_div_three,
    Real.sin_add_pi, Real.sin_pi_div_three]

/-- The three unit vectors of the equilateral triangle sum to zero. -/
theorem sum_unitVec_equilateralVertices :
    ∑ i : Fin 3, (1 : ℝ) • unitVec 0 (equilateralVertices i) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [one_smul, unitVec_zero_equilateralVertices]
  rw [equilateralVertices_zero, equilateralVertices_one, equilateralVertices_two]
  ext j
  fin_cases j
  · simp; ring
  · simp

/-- The origin `0` is a D'Alembert-Lagrange equilibrium for unit weights at the equilateral
triangle vertices. -/
theorem isDALEquilibrium_equilateralVertices :
    IsDALEquilibrium Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ)) equilateralVertices 0 :=
  (isDALEquilibrium_planar_iff_balancing (fun i _ ↦ zero_ne_equilateralVertices i)).mpr
    sum_unitVec_equilateralVertices

/-- The first two rays of the equilateral triangle are non-collinear (linearly independent, with
nonzero oriented sine). -/
theorem equilateralVertices_sin_oangle_ne_zero :
    Real.Angle.sin (planarOangle 0 (equilateralVertices 0) (equilateralVertices 1)) ≠ 0 := by
  have hli : LinearIndependent ℝ ![equilateralVertices 0, equilateralVertices 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 * (equilateralVertices 0) 0 + g 1 * (equilateralVertices 1) 0 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
      simpa [Fin.sum_univ_two] using h
    have h1 : g 0 * (equilateralVertices 0) 1 + g 1 * (equilateralVertices 1) 1 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
      simpa [Fin.sum_univ_two] using h
    rw [equilateralVertices_zero, equilateralVertices_one] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hsqrt : (√3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hg1 : g 1 = 0 := by
      have : g 1 * (√3 / 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (div_ne_zero hsqrt two_ne_zero)
    have hg0 : g 0 = 0 := by linarith
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hne := (planarOrientation.oangle_ne_zero_and_ne_pi_iff_linearIndependent).mpr hli
  rw [planarOangle_def, sub_zero, sub_zero, ne_eq, Real.Angle.sin_eq_zero_iff]
  rintro (h | h)
  · exact hne.1 h
  · exact hne.2 h

/-- Joint non-vacuity witness for the planar D'Alembert-Lagrange theorem and the three-weight
unweighted corollary on a genuine non-collinear equilateral triangle configuration in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem equilateral_nonvacuity_witness :
    (∀ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 2)) ≠ equilateralVertices i) ∧
    IsDALEquilibrium Finset.univ (fun _ : Fin 3 ↦ (1 : ℝ)) equilateralVertices 0 ∧
    Real.Angle.sin (planarOangle 0 (equilateralVertices 0) (equilateralVertices 1)) ≠ 0 ∧
    (∑ i : Fin 3, (1 : ℝ) • unitVec 0 (equilateralVertices i) = 0) ∧
    (unitVec 0 (equilateralVertices ⟨0, by omega⟩) +
      unitVec 0 (equilateralVertices ⟨1, by omega⟩) +
      unitVec 0 (equilateralVertices ⟨2, by omega⟩) = 0) :=
  ⟨zero_ne_equilateralVertices,
   isDALEquilibrium_equilateralVertices,
   equilateralVertices_sin_oangle_ne_zero,
   dalembertLagrangeMach_planar (fun i _ ↦ zero_ne_equilateralVertices i)
     isDALEquilibrium_equilateralVertices,
   lagrangeMach_planar_unweighted_three (le_refl 3) zero_ne_equilateralVertices
     zero_lt_one rfl rfl (fun i hi ↦ absurd i.2 (by omega))
     isDALEquilibrium_equilateralVertices⟩

/-- **Errata counterexample for unoriented angles in the proof of Theorem 1 (`main.tex:137, 179`).**
On the equilateral triangle equilibrium `equilateralVertices` around `A₀ = 0` with equal unit
weights `b i = 1`, interpreting `α_{00i}` as the unoriented angle `InnerProductGeometry.angle`
in `[0, π]` yields `∑ i : Fin 3, (1 : ℝ) * Real.sin (angle (A 0 - 0) (A i - 0)) = √3 ≠ 0`,
refuting Eq. (2.3) unless oriented angles (`Real.Angle`) are used. -/
theorem equilateral_unoriented_sum_sin_ne_zero :
    ∑ i : Fin 3,
      (1 : ℝ) * Real.sin (angle (equilateralVertices 0 - 0) (equilateralVertices i - 0)) ≠ 0 := by
  have hcos1 : Real.cos (angle (equilateralVertices 0) (equilateralVertices 1)) = -(1 / 2 : ℝ) := by
    rw [cos_angle, norm_equilateralVertices 0, norm_equilateralVertices 1, mul_one, div_one,
      equilateralVertices_zero, equilateralVertices_one, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have hcos2 : Real.cos (angle (equilateralVertices 0) (equilateralVertices 2)) = -(1 / 2 : ℝ) := by
    rw [cos_angle, norm_equilateralVertices 0, norm_equilateralVertices 2, mul_one, div_one,
      equilateralVertices_zero, equilateralVertices_two, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have hsin_of_cos : ∀ θ : ℝ, 0 ≤ θ → θ ≤ π → Real.cos θ = -(1 / 2 : ℝ) →
      Real.sin θ = √3 / 2 := fun θ h0 hpi hc ↦ by
    have hsq : Real.sin θ ^ 2 = (√3 / 2) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ
      rw [hc] at h1
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    have hnn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
    have hnn2 : 0 ≤ √3 / 2 := by positivity
    nlinarith
  have hsin1 : Real.sin (angle (equilateralVertices 0) (equilateralVertices 1)) = √3 / 2 :=
    hsin_of_cos _ (angle_nonneg _ _) (angle_le_pi _ _) hcos1
  have hsin2 : Real.sin (angle (equilateralVertices 0) (equilateralVertices 2)) = √3 / 2 :=
    hsin_of_cos _ (angle_nonneg _ _) (angle_le_pi _ _) hcos2
  have hsin0 : Real.sin (angle (equilateralVertices 0) (equilateralVertices 0)) = 0 := by
    rw [angle_self (zero_ne_equilateralVertices 0).symm, Real.sin_zero]
  simp only [Fin.sum_univ_three, sub_zero, one_mul, hsin0, hsin1, hsin2]
  have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end PlanarMain

end Papers.arxiv_2307_05737

end
