module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajeev D. S. Raizada, "A simpler
   explanation of the reflective properties of conic sections, by following light rays along
   local isosceles paths", arXiv:2301.03695 (v1), https://arxiv.org/abs/2301.03695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Papers.arxiv_2301_03695.IsoscelesReflection

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tangent Limit and Reflective Property of the Hyperbola via Local Isosceles Paths

Formalizes the hyperbola section of Raizada (`arXiv:2301.03695v2`):
1. **Hyperbola two-step isosceles path**: for a hyperbola branch `{x | dist x F₁ - dist x F₂ = c}`
   (`E₁ ≠ F₁`, `E₁ ≠ F₂`), taking a step of length `δ` directly away from `F₁` to
   `D_hyp(δ) = E₁ + δ • unitDir F₁ E₁` and then a step of length `δ` directly away from `F₂`
   (either along the fixed direction `unitDir F₂ E₁` or along `unitDir F₂ (D_hyp δ)`) produces
   an isosceles triangle `E₁ D_hyp(δ) H₂(δ)` with equal legs of length `|δ|`.
2. **First-order focal-difference invariance and exact return**: both focal-difference residuals
   `dist (H₂ δ) F₁ - dist (H₂ δ) F₂ - c` and
   `dist (H₂_exactAim δ) F₁ - dist (H₂_exactAim δ) F₂ - c` are `O(δ ^ 2)` as `δ → 0`. Whenever
   `unitDir F₁ E₁ - unitDir F₂ E₁ ≠ 0`, an exact hyperbola point `H₂*(δ)` exists within `O(δ ^ 2)`
   of `H₂(δ)`.
3. **Tangent convergence and reflective property**: as `δ → 0`, `D_hyp(δ) → E₁`,
   `δ⁻¹ • (H₂_exactAim δ - E₁) → unitDir F₁ E₁ + unitDir F₂ E₁`, the limiting tangent direction is
   orthogonal to `unitDir F₁ E₁ - unitDir F₂ E₁`, and a light ray from `F₁` reflects off the
   tangent at `E₁` directly away from the second focus `F₂`:
   `∠ F₁ E₁ T₁ = ∠ (E₁ + (E₁ - F₂)) E₁ T₂`.

## Main declarations

- `Papers.arxiv_2301_03695.hyperbolaTwoStepApex`,
  `Papers.arxiv_2301_03695.hyperbolaTwoStepEndpoint`,
  `Papers.arxiv_2301_03695.hyperbolaExactAimEndpoint`
- `Papers.arxiv_2301_03695.hyperbola_two_step_isosceles`,
  `Papers.arxiv_2301_03695.hyperbola_exact_aim_isosceles`
- `Papers.arxiv_2301_03695.hyperbola_two_step_residual_isBigO`,
  `Papers.arxiv_2301_03695.hyperbola_exact_aim_residual_isBigO`,
  `Papers.arxiv_2301_03695.hyperbola_exact_return_exists`
- `Papers.arxiv_2301_03695.hyperbola_reflective_property`,
  `Papers.arxiv_2301_03695.hyperbola_isosceles_angles_tendsto`

## Source correspondence

- `raj_conic_reflect_draft_Jan9b.tex`:
  - Section "Applying exactly the same argument to parabolas and hyperbolas" (lines 109–115)
    and Figure `fig:hyperbola` (`Figs/hyperbola_broadview.pdf`).

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2301_03695

section HyperbolaReflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The apex `D_hyp(δ) = E₁ + δ • unitDir F₁ E₁` obtained by stepping distance `δ` directly away
from the first focus `F₁`. -/
@[expose] noncomputable def hyperbolaTwoStepApex (F₁ E₁ : V) (δ : ℝ) : V :=
  E₁ + δ • unitDir F₁ E₁

lemma hyperbolaTwoStepApex_def (F₁ E₁ : V) (δ : ℝ) :
    hyperbolaTwoStepApex F₁ E₁ δ = E₁ + δ • unitDir F₁ E₁ :=
  rfl

/-- The two-step endpoint `H₂(δ) = D_hyp(δ) + δ • unitDir F₂ E₁` for the hyperbola, formed by
stepping distance `δ` directly away from `F₁` and then distance `δ` directly away from `F₂`. -/
@[expose] noncomputable def hyperbolaTwoStepEndpoint (F₁ F₂ E₁ : V) (δ : ℝ) : V :=
  hyperbolaTwoStepApex F₁ E₁ δ + δ • unitDir F₂ E₁

lemma hyperbolaTwoStepEndpoint_def (F₁ F₂ E₁ : V) (δ : ℝ) :
    hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ = E₁ + δ • (unitDir F₁ E₁ + unitDir F₂ E₁) := by
  simp only [hyperbolaTwoStepEndpoint, hyperbolaTwoStepApex]
  module

/-- The exact-aim two-step endpoint `H₂_exactAim(δ) = D_hyp(δ) + δ • unitDir F₂ (D_hyp(δ))`, where
the second `δ`-step moves directly away from `F₂` starting from `D_hyp(δ)`. -/
@[expose] noncomputable def hyperbolaExactAimEndpoint (F₁ F₂ E₁ : V) (δ : ℝ) : V :=
  hyperbolaTwoStepApex F₁ E₁ δ + δ • unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ)

lemma hyperbolaExactAimEndpoint_def (F₁ F₂ E₁ : V) (δ : ℝ) :
    hyperbolaExactAimEndpoint F₁ F₂ E₁ δ =
      hyperbolaTwoStepApex F₁ E₁ δ + δ • unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ) :=
  rfl

/-- In the hyperbola two-step construction (`E₁ ≠ F₁`, `E₁ ≠ F₂`), the two legs `E₁ D_hyp(δ)` and
`H₂(δ) D_hyp(δ)` have equal length `|δ|`, forming an isosceles triangle. -/
theorem hyperbola_two_step_isosceles {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) (δ : ℝ) :
    dist E₁ (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist E₁ (hyperbolaTwoStepApex F₁ E₁ δ) =
        dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) (hyperbolaTwoStepApex F₁ E₁ δ) := by
  have hu₁ : ‖unitDir F₁ E₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂ : ‖unitDir F₂ E₁‖ = 1 := norm_unitDir hF₂.symm
  have hd₁ : dist E₁ (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [hyperbolaTwoStepApex_def, dist_eq_norm,
      show E₁ - (E₁ + δ • unitDir F₁ E₁) = -(δ • unitDir F₁ E₁) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, hu₁, mul_one]
  have hd₂ : dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [hyperbolaTwoStepEndpoint, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, hu₂, mul_one]
  exact ⟨hd₁, hd₂, hd₁.trans hd₂.symm⟩

/-- In the exact-aim hyperbola two-step construction, whenever `D_hyp(δ) ≠ F₂` and `E₁ ≠ F₁`,
both legs `E₁ D_hyp(δ)` and `H₂_exactAim(δ) D_hyp(δ)` have equal length `|δ|`. -/
theorem hyperbola_exact_aim_isosceles {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) {δ : ℝ}
    (hDF₂ : hyperbolaTwoStepApex F₁ E₁ δ ≠ F₂) :
    dist E₁ (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist E₁ (hyperbolaTwoStepApex F₁ E₁ δ) =
        dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) (hyperbolaTwoStepApex F₁ E₁ δ) := by
  have hu₁ : ‖unitDir F₁ E₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂ : ‖unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ)‖ = 1 := norm_unitDir hDF₂.symm
  have hd₁ : dist E₁ (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [hyperbolaTwoStepApex_def, dist_eq_norm,
      show E₁ - (E₁ + δ • unitDir F₁ E₁) = -(δ • unitDir F₁ E₁) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, hu₁, mul_one]
  have hd₂ : dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) (hyperbolaTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [hyperbolaExactAimEndpoint_def, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, hu₂, mul_one]
  exact ⟨hd₁, hd₂, hd₁.trans hd₂.symm⟩

/-- First-order hyperbola-locus invariance along the two-step path: if `E₁` lies on the hyperbola
branch `dist E₁ F₁ - dist E₁ F₂ = c` (`E₁ ≠ F₁`, `E₁ ≠ F₂`), then the focal-difference residual
`dist (H₂ δ) F₁ - dist (H₂ δ) F₂ - c` is `O(δ ^ 2)` as `δ → 0`. -/
theorem hyperbola_two_step_residual_isBigO {F₁ F₂ E₁ : V} {c : ℝ}
    (h_on : dist E₁ F₁ - dist E₁ F₂ = c) (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    (fun δ : ℝ => dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) F₁ -
      dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) F₂ - c) =O[nhds 0] (fun δ : ℝ => δ ^ 2) := by
  set x₁ : V := E₁ - F₁
  set x₂ : V := E₁ - F₂
  have hx₁ : x₁ ≠ 0 := sub_ne_zero.mpr hF₁
  have hx₂ : x₂ ≠ 0 := sub_ne_zero.mpr hF₂
  set u₁ : V := unitDir F₁ E₁
  set u₂ : V := unitDir F₂ E₁
  set v : V := u₁ + u₂
  have h1 := norm_add_smul_sub_isBigO hx₁ v (nhds 0) Filter.tendsto_id
  have h2 := norm_add_smul_sub_isBigO hx₂ v (nhds 0) Filter.tendsto_id
  have h_diff := h1.sub h2
  have h_cancel : ∀ δ : ℝ,
      (‖x₁ + δ • v‖ - ‖x₁‖ - δ * ⟪‖x₁‖⁻¹ • x₁, v⟫) -
        (‖x₂ + δ • v‖ - ‖x₂‖ - δ * ⟪‖x₂‖⁻¹ • x₂, v⟫) =
        dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) F₁ -
          dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) F₂ - c := by
    intro δ
    have hu₁_eq : ‖x₁‖⁻¹ • x₁ = u₁ := (unitDir_def F₁ E₁).symm
    have hu₂_eq : ‖x₂‖⁻¹ • x₂ = u₂ := (unitDir_def F₂ E₁).symm
    have h_inner_diff : ⟪u₁, v⟫ - ⟪u₂, v⟫ = 0 := by
      have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
      have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
      simp only [v, inner_add_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow,
        real_inner_comm u₂ u₁]
      ring
    have hd1 : dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) F₁ = ‖x₁ + δ • v‖ := by
      rw [hyperbolaTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₁, v]
      abel
    have hd2 : dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) F₂ = ‖x₂ + δ • v‖ := by
      rw [hyperbolaTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₂, v]
      abel
    have hc_eq : ‖x₁‖ - ‖x₂‖ = c := by
      simpa only [x₁, x₂, dist_eq_norm] using h_on
    rw [hd1, hd2, hu₁_eq, hu₂_eq]
    calc
      (‖x₁ + δ • v‖ - ‖x₁‖ - δ * ⟪u₁, v⟫) - (‖x₂ + δ • v‖ - ‖x₂‖ - δ * ⟪u₂, v⟫)
        = ‖x₁ + δ • v‖ - ‖x₂ + δ • v‖ - (‖x₁‖ - ‖x₂‖) - δ * (⟪u₁, v⟫ - ⟪u₂, v⟫) := by ring
      _ = ‖x₁ + δ • v‖ - ‖x₂ + δ • v‖ - c := by rw [hc_eq, h_inner_diff, mul_zero, sub_zero]
  simpa only [h_cancel] using h_diff

/-- First-order hyperbola-locus invariance along the exact-aim two-step path
`H₂_exactAim(δ) = D_hyp(δ) + δ • unitDir F₂ (D_hyp(δ))`. -/
theorem hyperbola_exact_aim_residual_isBigO {F₁ F₂ E₁ : V} {c : ℝ}
    (h_on : dist E₁ F₁ - dist E₁ F₂ = c) (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    (fun δ : ℝ => dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) F₁ -
      dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) F₂ - c) =O[nhds 0] (fun δ : ℝ => δ ^ 2) := by
  set x₁ : V := E₁ - F₁
  set x₂ : V := E₁ - F₂
  have hx₁ : x₁ ≠ 0 := sub_ne_zero.mpr hF₁
  have hx₂ : x₂ ≠ 0 := sub_ne_zero.mpr hF₂
  set u₁ : V := unitDir F₁ E₁
  set u₂ : V := unitDir F₂ E₁
  set v₀ : V := u₁ + u₂
  let v : ℝ → V := fun δ => u₁ + unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ)
  have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
  have hv_diff : (fun δ : ℝ => v δ - v₀) =O[nhds 0] (fun δ : ℝ => δ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 / ‖x₂‖, ?_⟩
    have hx₂_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr hx₂
    have hev : ∀ᶠ δ : ℝ in nhds 0, |δ| ≤ ‖x₂‖ / 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hx₂_pos)] with δ hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      exact hδ.le
    filter_upwards [hev] with δ hδ
    have h_diff_eq : v δ - v₀ = unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ) - u₂ := by
      simp only [v, v₀]
      abel
    have h_step_norm : ‖(hyperbolaTwoStepApex F₁ E₁ δ - F₂) - x₂‖ ≤ ‖x₂‖ / 2 := by
      have h_sub : (hyperbolaTwoStepApex F₁ E₁ δ - F₂) - x₂ = δ • u₁ := by
        simp only [hyperbolaTwoStepApex_def, x₂]
        abel
      rw [h_sub, norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one]
      exact hδ
    have h_lip := unitVec_sub_norm_le hx₂ h_step_norm
    have h_norm_sub : ‖(hyperbolaTwoStepApex F₁ E₁ δ - F₂) - x₂‖ = |δ| := by
      have h_sub : (hyperbolaTwoStepApex F₁ E₁ δ - F₂) - x₂ = δ • u₁ := by
        simp only [hyperbolaTwoStepApex_def, x₂]
        abel
      rw [h_sub, norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one]
    rw [h_diff_eq, Real.norm_eq_abs]
    have h_lhs_eq :
        unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ) - u₂ =
          ‖hyperbolaTwoStepApex F₁ E₁ δ - F₂‖⁻¹ • (hyperbolaTwoStepApex F₁ E₁ δ - F₂) -
            ‖x₂‖⁻¹ • x₂ := rfl
    rw [h_lhs_eq]
    calc
      ‖‖hyperbolaTwoStepApex F₁ E₁ δ - F₂‖⁻¹ • (hyperbolaTwoStepApex F₁ E₁ δ - F₂) -
          ‖x₂‖⁻¹ • x₂‖
        ≤ (4 / ‖x₂‖) * ‖(hyperbolaTwoStepApex F₁ E₁ δ - F₂) - x₂‖ := h_lip
      _ = (4 / ‖x₂‖) * |δ| := by rw [h_norm_sub]
  have h1 := norm_add_smul_varying_sub_isBigO hx₁ v (nhds 0) Filter.tendsto_id hv_diff
  have h2 := norm_add_smul_varying_sub_isBigO hx₂ v (nhds 0) Filter.tendsto_id hv_diff
  have h_diff := h1.sub h2
  have h_cancel : ∀ δ : ℝ,
      (‖x₁ + δ • v δ‖ - ‖x₁‖ - δ * ⟪‖x₁‖⁻¹ • x₁, v₀⟫) -
        (‖x₂ + δ • v δ‖ - ‖x₂‖ - δ * ⟪‖x₂‖⁻¹ • x₂, v₀⟫) =
        dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) F₁ -
          dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) F₂ - c := by
    intro δ
    have hu₁_eq : ‖x₁‖⁻¹ • x₁ = u₁ := (unitDir_def F₁ E₁).symm
    have hu₂_eq : ‖x₂‖⁻¹ • x₂ = u₂ := (unitDir_def F₂ E₁).symm
    have h_inner_diff : ⟪u₁, v₀⟫ - ⟪u₂, v₀⟫ = 0 := by
      have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
      simp only [v₀, inner_add_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow,
        real_inner_comm u₂ u₁]
      ring
    have hd1 : dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) F₁ = ‖x₁ + δ • v δ‖ := by
      rw [hyperbolaExactAimEndpoint_def, hyperbolaTwoStepApex_def, dist_eq_norm]
      congr 1
      simp only [x₁, v, hyperbolaTwoStepApex_def, smul_add]
      abel
    have hd2 : dist (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ) F₂ = ‖x₂ + δ • v δ‖ := by
      rw [hyperbolaExactAimEndpoint_def, hyperbolaTwoStepApex_def, dist_eq_norm]
      congr 1
      simp only [x₂, v, hyperbolaTwoStepApex_def, smul_add]
      abel
    have hc_eq : ‖x₁‖ - ‖x₂‖ = c := by
      simpa only [x₁, x₂, dist_eq_norm] using h_on
    rw [hd1, hd2, hu₁_eq, hu₂_eq]
    calc
      (‖x₁ + δ • v δ‖ - ‖x₁‖ - δ * ⟪u₁, v₀⟫) - (‖x₂ + δ • v δ‖ - ‖x₂‖ - δ * ⟪u₂, v₀⟫)
        = ‖x₁ + δ • v δ‖ - ‖x₂ + δ • v δ‖ - (‖x₁‖ - ‖x₂‖) - δ * (⟪u₁, v₀⟫ - ⟪u₂, v₀⟫) := by ring
      _ = ‖x₁ + δ • v δ‖ - ‖x₂ + δ • v δ‖ - c := by rw [hc_eq, h_inner_diff, mul_zero, sub_zero]
  simpa only [h_cancel] using h_diff

/-- For a non-degenerate hyperbola (`u₁ - u₂ ≠ 0`, i.e. `E₁` does not lie on the ray from `F₁`
through `F₂`), adding an `O(δ ^ 2)` adjustment along the gradient direction `w = u₁ - u₂` to the
two-step endpoint `H₂(δ)` produces an exact hyperbola point `H₂*(δ)` satisfying
`dist (H₂*(δ)) F₁ - dist (H₂*(δ)) F₂ = c` for all sufficiently small `δ`. -/
theorem hyperbola_exact_return_exists {F₁ F₂ E₁ : V} {c : ℝ}
    (h_on : dist E₁ F₁ - dist E₁ F₂ = c) (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂)
    (h_nondeg : unitDir F₁ E₁ - unitDir F₂ E₁ ≠ 0) :
    ∃ H₂_star : ℝ → V,
      (∀ᶠ δ in nhds (0 : ℝ),
        dist (H₂_star δ) F₁ - dist (H₂_star δ) F₂ = c) ∧
      (fun δ => H₂_star δ - hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) =O[nhds 0]
        (fun δ : ℝ => δ ^ 2) := by
  set u₁ : V := unitDir F₁ E₁
  set u₂ : V := unitDir F₂ E₁
  set w : V := u₁ - u₂
  set v : V := u₁ + u₂
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h_nondeg)
  have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
  have hw_inner : ⟪u₁, w⟫ - ⟪u₂, w⟫ = ‖w‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  let f : ℝ → ℝ → ℝ := fun δ t =>
    dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₁ -
      dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₂ - c
  have hf_cont : ∀ δ : ℝ, Continuous (f δ) := fun δ => by
    unfold f
    fun_prop
  set x₁ : V := E₁ - F₁
  set x₂ : V := E₁ - F₂
  have hx₁ : x₁ ≠ 0 := sub_ne_zero.mpr hF₁
  have hx₂ : x₂ ≠ 0 := sub_ne_zero.mpr hF₂
  have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁
  have hx₂_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr hx₂
  set m : ℝ := min ‖x₁‖ ‖x₂‖
  have hm_pos : 0 < m := lt_min hx₁_pos hx₂_pos
  have hf_approx : ∀ δ t : ℝ,
      ‖v‖ * |δ| + ‖w‖ * |t| ≤ m / 2 →
      |f δ t - ‖w‖ ^ 2 * t| ≤
        (2 / m) * (‖v‖ * |δ| + ‖w‖ * |t|) ^ 2 := by
    intro δ t h_small
    have h_step_norm : ‖δ • v + t • w‖ ≤ ‖v‖ * |δ| + ‖w‖ * |t| := by
      calc
        ‖δ • v + t • w‖ ≤ ‖δ • v‖ + ‖t • w‖ := norm_add_le _ _
        _ = ‖v‖ * |δ| + ‖w‖ * |t| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            ring
    have h1_small : |(1 : ℝ)| * ‖δ • v + t • w‖ ≤ ‖x₁‖ / 2 := by
      rw [abs_one, one_mul]
      exact h_step_norm.trans
        (h_small.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
    have h2_small : |(1 : ℝ)| * ‖δ • v + t • w‖ ≤ ‖x₂‖ / 2 := by
      rw [abs_one, one_mul]
      exact h_step_norm.trans
        (h_small.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
    have hb1 := norm_add_smul_sub_bounds hx₁ h1_small
    have hb2 := norm_add_smul_sub_bounds hx₂ h2_small
    simp only [one_smul, one_mul, one_pow] at hb1 hb2
    have hd1 : dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₁ =
        ‖x₁ + (δ • v + t • w)‖ := by
      rw [hyperbolaTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₁, v]
      abel
    have hd2 : dist (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₂ =
        ‖x₂ + (δ • v + t • w)‖ := by
      rw [hyperbolaTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₂, v]
      abel
    have hc_eq : ‖x₁‖ - ‖x₂‖ = c := by
      simpa only [x₁, x₂, dist_eq_norm] using h_on
    have hu₁_eq : ‖x₁‖⁻¹ • x₁ = u₁ := (unitDir_def F₁ E₁).symm
    have hu₂_eq : ‖x₂‖⁻¹ • x₂ = u₂ := (unitDir_def F₂ E₁).symm
    have h_lin : ⟪u₁, δ • v + t • w⟫ - ⟪u₂, δ • v + t • w⟫ = ‖w‖ ^ 2 * t := by
      have hv_cancel : ⟪u₁, v⟫ - ⟪u₂, v⟫ = 0 := by
        simp only [v, inner_add_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow,
          real_inner_comm u₂ u₁]
        ring
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      calc
        (δ * ⟪u₁, v⟫ + t * ⟪u₁, w⟫) - (δ * ⟪u₂, v⟫ + t * ⟪u₂, w⟫)
          = δ * (⟪u₁, v⟫ - ⟪u₂, v⟫) + t * (⟪u₁, w⟫ - ⟪u₂, w⟫) := by ring
        _ = δ * 0 + t * ‖w‖ ^ 2 := by rw [hv_cancel, hw_inner]
        _ = ‖w‖ ^ 2 * t := by ring
    have hf_decomp :
        f δ t - ‖w‖ ^ 2 * t =
          (‖x₁ + (δ • v + t • w)‖ - ‖x₁‖ - ⟪‖x₁‖⁻¹ • x₁, δ • v + t • w⟫) -
            (‖x₂ + (δ • v + t • w)‖ - ‖x₂‖ - ⟪‖x₂‖⁻¹ • x₂, δ • v + t • w⟫) := by
      simp only [f, hd1, hd2]
      rw [hu₁_eq, hu₂_eq, ← hc_eq, ← h_lin]
      ring
    rw [hf_decomp]
    have hm1 : 1 / ‖x₁‖ ≤ 1 / m := one_div_le_one_div_of_le hm_pos (min_le_left _ _)
    have hm2 : 1 / ‖x₂‖ ≤ 1 / m := one_div_le_one_div_of_le hm_pos (min_le_right _ _)
    calc
      |(‖x₁ + (δ • v + t • w)‖ - ‖x₁‖ - ⟪‖x₁‖⁻¹ • x₁, δ • v + t • w⟫) -
          (‖x₂ + (δ • v + t • w)‖ - ‖x₂‖ - ⟪‖x₂‖⁻¹ • x₂, δ • v + t • w⟫)|
        ≤ |‖x₁ + (δ • v + t • w)‖ - ‖x₁‖ - ⟪‖x₁‖⁻¹ • x₁, δ • v + t • w⟫| +
            |‖x₂ + (δ • v + t • w)‖ - ‖x₂‖ - ⟪‖x₂‖⁻¹ • x₂, δ • v + t • w⟫| := abs_sub _ _
      _ ≤ (‖δ • v + t • w‖ ^ 2 / ‖x₁‖) + (‖δ • v + t • w‖ ^ 2 / ‖x₂‖) := by
          rw [abs_of_nonneg hb1.1, abs_of_nonneg hb2.1]
          exact add_le_add (hb1.2.trans_eq (mul_one _)) (hb2.2.trans_eq (mul_one _))
      _ = ‖δ • v + t • w‖ ^ 2 * (1 / ‖x₁‖ + 1 / ‖x₂‖) := by ring
      _ ≤ (‖v‖ * |δ| + ‖w‖ * |t|) ^ 2 * (1 / m + 1 / m) := by gcongr
      _ = (2 / m) * (‖v‖ * |δ| + ‖w‖ * |t|) ^ 2 := by ring
  obtain ⟨t_choice, ht_zero, ht_bigO⟩ :=
    quad_root_exists_isBigO hf_cont hw_sq_pos (half_pos hm_pos) (K := 2 / m)
      (by positivity) (norm_nonneg v) (norm_nonneg w) hf_approx
  refine ⟨fun δ => hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ + t_choice δ • w, ?_, ?_⟩
  · filter_upwards [ht_zero] with δ hδ
    simp only [f] at hδ
    linarith
  · rw [Asymptotics.isBigO_iff] at ht_bigO ⊢
    obtain ⟨C, hC⟩ := ht_bigO
    refine ⟨max C 0 * ‖w‖, ?_⟩
    filter_upwards [hC] with δ hδ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg δ)] at hδ
    have hC' : |t_choice δ| ≤ max C 0 * δ ^ 2 :=
      hδ.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg δ))
    calc
      |t_choice δ| * ‖w‖ ≤ (max C 0 * δ ^ 2) * ‖w‖ := by gcongr
      _ = (max C 0 * ‖w‖) * |δ ^ 2| := by
          rw [abs_of_nonneg (sq_nonneg δ)]
          ring

/-- **Reflective property of the hyperbola** (Raizada `arXiv:2301.03695v2`): at any point `E₁`
on a hyperbola with foci `F₁`, `F₂` (`E₁ ≠ F₁`, `E₁ ≠ F₂`), let `v = unitDir F₁ E₁ + unitDir F₂ E₁`
be the limiting secant/tangent direction `(H₂(δ) - E₁) / δ`, and let `T₁ = E₁ - v`, `T₂ = E₁ + v`
lie on opposite sides of `E₁` along the tangent line. Then:
1. `D_hyp(δ) → E₁` and `δ⁻¹ • (H₂_exactAim(δ) - E₁) → v` as `δ → 0`.
2. `v` is orthogonal to the hyperbola gradient `unitDir F₁ E₁ - unitDir F₂ E₁`.
3. A light ray originating at `F₁` reflects off the tangent at `E₁` directly away from the second
   focus `F₂` (pointing along `E₁ + (E₁ - F₂)`): `∠ F₁ E₁ T₁ = ∠ (E₁ + (E₁ - F₂)) E₁ T₂`. -/
theorem hyperbola_reflective_property {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    let u₁ : V := unitDir F₁ E₁
    let u₂ : V := unitDir F₂ E₁
    let v : V := u₁ + u₂
    let T₁ : V := E₁ - v
    let T₂ : V := E₁ + v
    Filter.Tendsto (hyperbolaTwoStepApex F₁ E₁) (nhds 0) (nhds E₁) ∧
      Filter.Tendsto (fun δ : ℝ => δ⁻¹ • (hyperbolaExactAimEndpoint F₁ F₂ E₁ δ - E₁))
        (nhdsWithin 0 {0}ᶜ) (nhds v) ∧
      ⟪u₁ - u₂, v⟫ = 0 ∧
      ∠ F₁ E₁ T₁ = ∠ (E₁ + (E₁ - F₂)) E₁ T₂ := by
  intro u₁ u₂ v T₁ T₂
  have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_eq : hyperbolaTwoStepApex F₁ E₁ = fun δ : ℝ => E₁ + δ • u₁ := by
      ext δ
      exact hyperbolaTwoStepApex_def F₁ E₁ δ
    rw [h_eq]
    have h_cont : ContinuousAt (fun δ : ℝ => E₁ + δ • u₁) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using h_cont.tendsto
  · have h_tend_apex :
        Filter.Tendsto (hyperbolaTwoStepApex F₁ E₁) (nhdsWithin 0 {0}ᶜ) (nhds E₁) := by
      have h_eq : hyperbolaTwoStepApex F₁ E₁ = fun δ : ℝ => E₁ + δ • u₁ := by
        ext δ
        exact hyperbolaTwoStepApex_def F₁ E₁ δ
      rw [h_eq]
      have h_cont : ContinuousAt (fun δ : ℝ => E₁ + δ • u₁) 0 := by fun_prop
      simpa only [zero_smul, add_zero] using h_cont.tendsto.mono_left nhdsWithin_le_nhds
    have h_tend_unit :
        Filter.Tendsto (fun δ : ℝ => unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ))
          (nhdsWithin 0 {0}ᶜ) (nhds u₂) := by
      have hx₂ : E₁ - F₂ ≠ 0 := sub_ne_zero.mpr hF₂
      have h_cont_norm : ContinuousAt (fun p : V => ‖p - F₂‖⁻¹ • (p - F₂)) E₁ := by
        refine ContinuousAt.smul (ContinuousAt.inv₀ ?_ (norm_ne_zero_iff.mpr hx₂)) ?_
        · exact (continuous_id.sub continuous_const).norm.continuousAt
        · exact (continuous_id.sub continuous_const).continuousAt
      have h_eq_fn : (fun δ : ℝ => unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ)) =
          fun δ : ℝ => ‖hyperbolaTwoStepApex F₁ E₁ δ - F₂‖⁻¹ •
            (hyperbolaTwoStepApex F₁ E₁ δ - F₂) := by
        ext δ
        exact unitDir_def F₂ _
      rw [h_eq_fn]
      exact h_cont_norm.tendsto.comp h_tend_apex
    have h_tend_add :
        Filter.Tendsto (fun δ : ℝ => u₁ + unitDir F₂ (hyperbolaTwoStepApex F₁ E₁ δ))
          (nhdsWithin 0 {0}ᶜ) (nhds (u₁ + u₂)) :=
      tendsto_const_nhds.add h_tend_unit
    refine h_tend_add.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := hδ
    rw [hyperbolaExactAimEndpoint_def, hyperbolaTwoStepApex_def]
    calc
      u₁ + unitDir F₂ (E₁ + δ • u₁)
        = (δ⁻¹ * δ) • (u₁ + unitDir F₂ (E₁ + δ • u₁)) := by
            rw [inv_mul_cancel₀ hδ0, one_smul]
      _ = δ⁻¹ • ((E₁ + δ • u₁ + δ • unitDir F₂ (E₁ + δ • u₁)) - E₁) := by
            rw [← smul_smul]
            congr 1
            module
  · simp only [v, inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq,
      hu₁_norm, hu₂_norm, real_inner_comm u₂ u₁]
    ring
  · have h_ang1 : ∠ F₁ E₁ T₁ = InnerProductGeometry.angle (-u₁) (-v) := by
      simp only [EuclideanGeometry.angle, T₁, vsub_eq_sub]
      have h_F₁E₁ : F₁ - E₁ = -(‖E₁ - F₁‖ • u₁) := by
        have h_pos : ‖E₁ - F₁‖ • u₁ = E₁ - F₁ := smul_unitDir hF₁.symm
        rw [h_pos]
        abel
      have h_T₁E₁ : (E₁ - v) - E₁ = -v := by abel
      rw [h_F₁E₁, h_T₁E₁, InnerProductGeometry.angle_neg_neg]
      have h_nz : 0 < ‖E₁ - F₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₁)
      rw [InnerProductGeometry.angle_smul_left_of_pos u₁ v h_nz,
        InnerProductGeometry.angle_neg_neg]
    have h_ang2 : ∠ (E₁ + (E₁ - F₂)) E₁ T₂ = InnerProductGeometry.angle u₂ v := by
      simp only [EuclideanGeometry.angle, T₂, vsub_eq_sub, add_sub_cancel_left]
      have h_E₁F₂ : E₁ - F₂ = ‖E₁ - F₂‖ • u₂ := (smul_unitDir hF₂.symm).symm
      have h_nz : 0 < ‖E₁ - F₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₂)
      rw [h_E₁F₂, InnerProductGeometry.angle_smul_left_of_pos u₂ v h_nz]
    rw [h_ang1, h_ang2]
    refine Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
        InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ ?_
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    have h_norm_neg_u₁ : ‖-u₁‖ = 1 := by rw [norm_neg, hu₁_norm]
    have h_norm_neg_v : ‖-v‖ = ‖v‖ := norm_neg v
    have h_in_eq : ⟪-u₁, -v⟫ = ⟪u₂, v⟫ := by
      simp only [inner_neg_left, inner_neg_right, v, inner_add_right,
        real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow, real_inner_comm u₂ u₁]
      ring
    rw [h_norm_neg_u₁, hu₂_norm, h_norm_neg_v, h_in_eq]

/-- Limit-of-isosceles-angles formulation for the hyperbola: for every `δ`, the four angles of
the isosceles triangle `E₁ D_hyp(δ) H₂(δ)` are equal, and as `δ → 0⁺`, the base angles converge
to `∠ F₁ E₁ (E₁ - v)` and `∠ (E₁ + (E₁ - F₂)) E₁ (E₁ + v)`. -/
theorem hyperbola_isosceles_angles_tendsto {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    let u₁ : V := unitDir F₁ E₁
    let u₂ : V := unitDir F₂ E₁
    let v : V := u₁ + u₂
    (∀ δ : ℝ,
      let D := hyperbolaTwoStepApex F₁ E₁ δ
      let H₂ := hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ
      ∠ (D + (E₁ - H₂)) D E₁ = ∠ D E₁ H₂ ∧
        ∠ D E₁ H₂ = ∠ D H₂ E₁ ∧
        ∠ D H₂ E₁ = ∠ (D + (H₂ - E₁)) D H₂) ∧
      Filter.Tendsto
        (fun δ : ℝ => ∠ (hyperbolaTwoStepApex F₁ E₁ δ) E₁ (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∠ F₁ E₁ (E₁ - v))) ∧
      Filter.Tendsto
        (fun δ : ℝ => ∠ (hyperbolaTwoStepApex F₁ E₁ δ) (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) E₁)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∠ (E₁ + (E₁ - F₂)) E₁ (E₁ + v))) := by
  intro u₁ u₂ v
  refine ⟨fun δ => isosceles_four_angles_eq (hyperbola_two_step_isosceles hF₁ hF₂ δ).2.2, ?_, ?_⟩
  · have h_eq_on : ∀ δ > (0 : ℝ),
        ∠ (hyperbolaTwoStepApex F₁ E₁ δ) E₁ (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) =
          ∠ F₁ E₁ (E₁ - v) := by
      intro δ hδ
      have h_ang_lhs :
          ∠ (hyperbolaTwoStepApex F₁ E₁ δ) E₁ (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) =
            InnerProductGeometry.angle u₁ v := by
        simp only [EuclideanGeometry.angle, hyperbolaTwoStepApex_def, hyperbolaTwoStepEndpoint_def,
          vsub_eq_sub, add_sub_cancel_left]
        rw [InnerProductGeometry.angle_smul_left_of_pos u₁ (δ • v) hδ,
          InnerProductGeometry.angle_smul_right_of_pos u₁ v hδ]
      have h_ang_rhs : ∠ F₁ E₁ (E₁ - v) = InnerProductGeometry.angle u₁ v := by
        simp only [EuclideanGeometry.angle, vsub_eq_sub]
        have h_F₁E₁ : F₁ - E₁ = ‖E₁ - F₁‖ • (-u₁) := by
          have h_pos : ‖E₁ - F₁‖ • u₁ = E₁ - F₁ := smul_unitDir hF₁.symm
          rw [smul_neg, h_pos]
          abel
        have h_sub : (E₁ - v) - E₁ = -v := by abel
        have h_nz : 0 < ‖E₁ - F₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₁)
        rw [h_F₁E₁, h_sub, InnerProductGeometry.angle_smul_left_of_pos (-u₁) (-v) h_nz,
          InnerProductGeometry.angle_neg_neg]
      exact h_ang_lhs.trans h_ang_rhs.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (h_eq_on δ hδ).symm
  · have h_eq_on : ∀ δ > (0 : ℝ),
        ∠ (hyperbolaTwoStepApex F₁ E₁ δ) (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) E₁ =
          ∠ (E₁ + (E₁ - F₂)) E₁ (E₁ + v) := by
      intro δ hδ
      have h_ang_lhs :
          ∠ (hyperbolaTwoStepApex F₁ E₁ δ) (hyperbolaTwoStepEndpoint F₁ F₂ E₁ δ) E₁ =
            InnerProductGeometry.angle (-u₂) (-v) := by
        simp only [EuclideanGeometry.angle, hyperbolaTwoStepApex_def, hyperbolaTwoStepEndpoint_def,
          vsub_eq_sub]
        have h1 : (E₁ + δ • u₁) - (E₁ + δ • v) = δ • (-u₂) := by
          simp only [v]
          module
        have h2 : E₁ - (E₁ + δ • v) = δ • (-v) := by module
        rw [h1, h2, InnerProductGeometry.angle_smul_left_of_pos (-u₂) (δ • (-v)) hδ,
          InnerProductGeometry.angle_smul_right_of_pos (-u₂) (-v) hδ]
      have h_ang_rhs : ∠ (E₁ + (E₁ - F₂)) E₁ (E₁ + v) =
          InnerProductGeometry.angle (-u₂) (-v) := by
        simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left]
        have h_E₁F₂ : E₁ - F₂ = ‖E₁ - F₂‖ • u₂ := (smul_unitDir hF₂.symm).symm
        have h_nz : 0 < ‖E₁ - F₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₂)
        rw [h_E₁F₂, InnerProductGeometry.angle_smul_left_of_pos u₂ v h_nz,
          ← InnerProductGeometry.angle_neg_neg u₂ v]
      exact h_ang_lhs.trans h_ang_rhs.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (h_eq_on δ hδ).symm

end HyperbolaReflection

end Papers.arxiv_2301_03695
