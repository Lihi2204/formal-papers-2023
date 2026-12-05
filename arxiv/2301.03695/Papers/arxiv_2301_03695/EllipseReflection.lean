module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajeev D. S. Raizada, "A simpler
   explanation of the reflective properties of conic sections, by following light rays along
   local isosceles paths", arXiv:2301.03695 (v2), https://arxiv.org/abs/2301.03695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Papers.arxiv_2301_03695.IsoscelesReflection

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tangent Limit and Reflective Property of the Ellipse via Local Isosceles Paths

Formalizes the ellipse arguments of Raizada (`arXiv:2301.03695v2`):
1. **Two-step isosceles path**: starting at a point `E₁` on the ellipse
   `{x | dist x F₁ + dist x F₂ = c}` (with `E₁ ≠ F₁`, `E₁ ≠ F₂`), taking a step of length `δ`
   directly away from `F₁` to the apex `D(δ) = E₁ + δ • u₁` and then a step of length `δ`
   directly toward `F₂` (either along the fixed direction `-u₂` from `E₁`, or along the exact
   unit vector from `D(δ)` toward `F₂`) produces an isosceles triangle `E₁ D(δ) E₂(δ)` with
   legs of equal length `|δ|`.
2. **First-order invariance and exact return in the `δ → 0` limit**: the focal-sum residual
   `dist (E₂ δ) F₁ + dist (E₂ δ) F₂ - c` is `O(δ ^ 2)` as `δ → 0`, matching the paper's
   orthogonal-projection cancellation when `E₁ → F₁` and `E₂ → F₁` become parallel as `δ → 0`.
   For non-degenerate ellipses (`F₁` and `F₂` not collinear with `E₁` in the opposite direction,
   i.e. `u₁ + u₂ ≠ 0`, equivalently `dist F₁ F₂ < c`), the implicit-function/secant correction
   actually produces an exact ellipse point `E₂_exact δ` with `E₂_exact δ - E₂ δ = O(δ ^ 2)`.
3. **Convergence to the tangent and the reflective property**: as `δ → 0`, the reflection apex
   `D(δ)` converges to `E₁`, the normalized secant direction `(E₂ δ - E₁)` converges to the
   ellipse tangent direction (orthogonal to `u₁ + u₂`), and the four-angle isosceles equality
   converges to the exact ellipse reflection law `∠ F₁ E₁ T₁ = ∠ F₂ E₁ T₂` along the tangent
   line through `E₁`.

## Main declarations

- `Papers.arxiv_2301_03695.ellipseTwoStepApex` and
  `Papers.arxiv_2301_03695.ellipseTwoStepEndpoint`: the apex `D(δ)` and endpoint `E₂(δ)` after
  two `δ`-steps away from `F₁` and toward `F₂`.
- `Papers.arxiv_2301_03695.ellipse_two_step_isosceles`: `dist E₁ (D δ) = dist (E₂ δ) (D δ)`.
- `Papers.arxiv_2301_03695.ellipse_two_step_residual_isBigO` and
  `Papers.arxiv_2301_03695.ellipse_exact_aim_residual_isBigO`: `O(δ ^ 2)` focal-sum
  invariance along both the fixed-angle and exact-apex-direction two-step paths.
- `Papers.arxiv_2301_03695.ellipse_exact_return_exists`: existence of an exact ellipse point
  `E₂*(δ)` within `O(δ ^ 2)` of the two-step endpoint `E₂(δ)` for small `δ`.
- `Papers.arxiv_2301_03695.ellipse_reflective_property`: exact reflective equality
  `∠ F₁ E₁ T₁ = ∠ F₂ E₁ T₂` at `E₁` derived from the `δ → 0` limit of the isosceles triangle
  `E₁ D(δ) E₂(δ)`.

## Source correspondence

- `raj_conics_v3_Feb2.tex` (`arXiv:2301.03695v2`):
  - Section "Moving along the curve of a conic by taking two equal-length steps"
    and Fig. 2 (`Figs/ellipse_triangle_close_up.pdf`, `Figs/ellipse_broadview.pdf`).
  - Section "The second step returns exactly to the path of the curve, as the triangle shrinks
    towards zero size" and Fig. 3 (`Figs/orthog_proj.pdf`).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2301_03695

section EllipseReflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The apex `D(δ) = E₁ + δ • unitDir F₁ E₁` obtained by taking a step of signed length `δ` from
`E₁` directly away from the focus `F₁`. -/
@[expose] noncomputable def ellipseTwoStepApex (F₁ E₁ : V) (δ : ℝ) : V :=
  E₁ + δ • unitDir F₁ E₁

lemma ellipseTwoStepApex_def (F₁ E₁ : V) (δ : ℝ) :
    ellipseTwoStepApex F₁ E₁ δ = E₁ + δ • unitDir F₁ E₁ :=
  rfl

/-- The two-step endpoint `E₂(δ) = D(δ) - δ • unitDir F₂ E₁` (using the fixed focal direction at
`E₁`), forming an isosceles triangle with `E₁` and `D(δ)` of leg length `|δ|`. -/
@[expose] noncomputable def ellipseTwoStepEndpoint (F₁ F₂ E₁ : V) (δ : ℝ) : V :=
  ellipseTwoStepApex F₁ E₁ δ - δ • unitDir F₂ E₁

lemma ellipseTwoStepEndpoint_def (F₁ F₂ E₁ : V) (δ : ℝ) :
    ellipseTwoStepEndpoint F₁ F₂ E₁ δ = E₁ + δ • (unitDir F₁ E₁ - unitDir F₂ E₁) := by
  simp only [ellipseTwoStepEndpoint, ellipseTwoStepApex]
  module

/-- The exact-aim two-step endpoint `E₂_exactAim(δ) = D(δ) - δ • unitDir F₂ (D(δ))`, where the
second step of length `δ` aims directly from the apex `D(δ)` toward `F₂`. -/
@[expose] noncomputable def ellipseExactAimEndpoint (F₁ F₂ E₁ : V) (δ : ℝ) : V :=
  ellipseTwoStepApex F₁ E₁ δ - δ • unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ)

lemma ellipseExactAimEndpoint_def (F₁ F₂ E₁ : V) (δ : ℝ) :
    ellipseExactAimEndpoint F₁ F₂ E₁ δ =
      ellipseTwoStepApex F₁ E₁ δ - δ • unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ) :=
  rfl

/-- In the two-step construction for the ellipse, the two legs `E₁ D(δ)` and `E₂(δ) D(δ)` have
equal length `|δ|` (assuming `E₁ ≠ F₁` and `E₁ ≠ F₂`), so `E₁ D(δ) E₂(δ)` is isosceles. -/
theorem ellipse_two_step_isosceles {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) (δ : ℝ) :
    dist E₁ (ellipseTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) (ellipseTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist E₁ (ellipseTwoStepApex F₁ E₁ δ) =
        dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) (ellipseTwoStepApex F₁ E₁ δ) := by
  have hu₁ : ‖unitDir F₁ E₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂ : ‖unitDir F₂ E₁‖ = 1 := norm_unitDir hF₂.symm
  have hd₁ : dist E₁ (ellipseTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [ellipseTwoStepApex_def, dist_eq_norm,
      show E₁ - (E₁ + δ • unitDir F₁ E₁) = -(δ • unitDir F₁ E₁) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, hu₁, mul_one]
  have hd₂ : dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) (ellipseTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [ellipseTwoStepEndpoint, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, hu₂, mul_one]
  exact ⟨hd₁, hd₂, hd₁.trans hd₂.symm⟩

/-- In the exact-aim two-step construction, whenever `D(δ) ≠ F₂` and `E₁ ≠ F₁`, the triangle
`E₁ D(δ) E₂_exactAim(δ)` also has both legs of equal length `|δ|`. -/
theorem ellipse_exact_aim_isosceles {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) {δ : ℝ}
    (hDF₂ : ellipseTwoStepApex F₁ E₁ δ ≠ F₂) :
    dist E₁ (ellipseTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) (ellipseTwoStepApex F₁ E₁ δ) = |δ| ∧
      dist E₁ (ellipseTwoStepApex F₁ E₁ δ) =
        dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) (ellipseTwoStepApex F₁ E₁ δ) := by
  have hu₁ : ‖unitDir F₁ E₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂ : ‖unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ)‖ = 1 := norm_unitDir hDF₂.symm
  have hd₁ : dist E₁ (ellipseTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [ellipseTwoStepApex_def, dist_eq_norm,
      show E₁ - (E₁ + δ • unitDir F₁ E₁) = -(δ • unitDir F₁ E₁) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, hu₁, mul_one]
  have hd₂ : dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) (ellipseTwoStepApex F₁ E₁ δ) = |δ| := by
    rw [ellipseExactAimEndpoint_def, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, hu₂, mul_one]
  exact ⟨hd₁, hd₂, hd₁.trans hd₂.symm⟩

/-- First-order focal-sum invariance for the two-step ellipse path: if `E₁` lies on the ellipse
`dist E₁ F₁ + dist E₁ F₂ = c` with `E₁ ≠ F₁` and `E₁ ≠ F₂`, then the two-step endpoint
`E₂(δ) = E₁ + δ • (u₁ - u₂)` satisfies
`dist (E₂ δ) F₁ + dist (E₂ δ) F₂ - c = O(δ ^ 2)` as `δ → 0`.
This captures the paper's orthogonal-projection cancellation
`(δ - δ * ⟪u₁, u₂⟫) + (-δ + δ * ⟪u₂, u₁⟫) = 0`. -/
theorem ellipse_two_step_residual_isBigO {F₁ F₂ E₁ : V} {c : ℝ}
    (h_on : dist E₁ F₁ + dist E₁ F₂ = c) (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    (fun δ : ℝ => dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) F₁ +
      dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) F₂ - c) =O[nhds 0] (fun δ : ℝ => δ ^ 2) := by
  set x₁ : V := E₁ - F₁
  set x₂ : V := E₁ - F₂
  have hx₁ : x₁ ≠ 0 := sub_ne_zero.mpr hF₁
  have hx₂ : x₂ ≠ 0 := sub_ne_zero.mpr hF₂
  set u₁ : V := unitDir F₁ E₁
  set u₂ : V := unitDir F₂ E₁
  set v : V := u₁ - u₂
  have h1 : (fun δ : ℝ => ‖x₁ + δ • v‖ - ‖x₁‖ - δ * ⟪‖x₁‖⁻¹ • x₁, v⟫) =O[nhds 0]
      (fun δ : ℝ => δ ^ 2) :=
    norm_add_smul_sub_isBigO hx₁ v (nhds 0) Filter.tendsto_id
  have h2 : (fun δ : ℝ => ‖x₂ + δ • v‖ - ‖x₂‖ - δ * ⟪‖x₂‖⁻¹ • x₂, v⟫) =O[nhds 0]
      (fun δ : ℝ => δ ^ 2) :=
    norm_add_smul_sub_isBigO hx₂ v (nhds 0) Filter.tendsto_id
  have h_sum := h1.add h2
  have h_cancel : ∀ δ : ℝ,
      (‖x₁ + δ • v‖ - ‖x₁‖ - δ * ⟪‖x₁‖⁻¹ • x₁, v⟫) +
        (‖x₂ + δ • v‖ - ‖x₂‖ - δ * ⟪‖x₂‖⁻¹ • x₂, v⟫) =
        dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) F₁ +
          dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) F₂ - c := by
    intro δ
    have hu₁_eq : ‖x₁‖⁻¹ • x₁ = u₁ := rfl
    have hu₂_eq : ‖x₂‖⁻¹ • x₂ = u₂ := rfl
    have h_inner_sum : ⟪u₁, v⟫ + ⟪u₂, v⟫ = 0 := by
      have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
      have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
      simp only [v, inner_sub_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow,
        real_inner_comm u₂ u₁]
      ring
    have hd1 : dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) F₁ = ‖x₁ + δ • v‖ := by
      rw [ellipseTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₁, v]
      abel
    have hd2 : dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) F₂ = ‖x₂ + δ • v‖ := by
      rw [ellipseTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₂, v]
      abel
    have hc_eq : ‖x₁‖ + ‖x₂‖ = c := by
      simpa only [x₁, x₂, dist_eq_norm] using h_on
    rw [hd1, hd2, hu₁_eq, hu₂_eq]
    calc
      (‖x₁ + δ • v‖ - ‖x₁‖ - δ * ⟪u₁, v⟫) + (‖x₂ + δ • v‖ - ‖x₂‖ - δ * ⟪u₂, v⟫)
        = ‖x₁ + δ • v‖ + ‖x₂ + δ • v‖ - (‖x₁‖ + ‖x₂‖) - δ * (⟪u₁, v⟫ + ⟪u₂, v⟫) := by ring
      _ = ‖x₁ + δ • v‖ + ‖x₂ + δ • v‖ - c := by rw [hc_eq, h_inner_sum, mul_zero, sub_zero]
  simpa only [h_cancel] using h_sum

/-- First-order focal-sum invariance for the exact-aim two-step ellipse path
`E₂_exactAim(δ) = D(δ) - δ • unitDir F₂ (D(δ))`, showing that the deviation of the direction
`unitDir F₂ (D(δ)) - unitDir F₂ E₁` is `O(δ)` and the focal-sum residual remains `O(δ ^ 2)`
as `δ → 0`. -/
theorem ellipse_exact_aim_residual_isBigO {F₁ F₂ E₁ : V} {c : ℝ}
    (h_on : dist E₁ F₁ + dist E₁ F₂ = c) (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    (fun δ : ℝ => dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) F₁ +
      dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) F₂ - c) =O[nhds 0] (fun δ : ℝ => δ ^ 2) := by
  set x₁ : V := E₁ - F₁
  set x₂ : V := E₁ - F₂
  have hx₁ : x₁ ≠ 0 := sub_ne_zero.mpr hF₁
  have hx₂ : x₂ ≠ 0 := sub_ne_zero.mpr hF₂
  set u₁ : V := unitDir F₁ E₁
  set u₂ : V := unitDir F₂ E₁
  set v₀ : V := u₁ - u₂
  let v : ℝ → V := fun δ => u₁ - unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ)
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
    have h_diff_eq : v δ - v₀ = -(unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ) - u₂) := by
      simp only [v, v₀]
      abel
    have h_step_norm : ‖(ellipseTwoStepApex F₁ E₁ δ - F₂) - x₂‖ ≤ ‖x₂‖ / 2 := by
      have h_sub : (ellipseTwoStepApex F₁ E₁ δ - F₂) - x₂ = δ • u₁ := by
        simp only [ellipseTwoStepApex_def, x₂]
        abel
      rw [h_sub, norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one]
      exact hδ
    have h_lip := unitVec_sub_norm_le hx₂ h_step_norm
    have h_norm_sub : ‖(ellipseTwoStepApex F₁ E₁ δ - F₂) - x₂‖ = |δ| := by
      have h_sub : (ellipseTwoStepApex F₁ E₁ δ - F₂) - x₂ = δ • u₁ := by
        simp only [ellipseTwoStepApex_def, x₂]
        abel
      rw [h_sub, norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one]
    rw [h_diff_eq, norm_neg, Real.norm_eq_abs]
    calc
      ‖unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ) - u₂‖
        ≤ (4 / ‖x₂‖) * ‖(ellipseTwoStepApex F₁ E₁ δ - F₂) - x₂‖ := h_lip
      _ = (4 / ‖x₂‖) * |δ| := by rw [h_norm_sub]
  have h1 := norm_add_smul_varying_sub_isBigO hx₁ v (nhds 0) Filter.tendsto_id hv_diff
  have h2 := norm_add_smul_varying_sub_isBigO hx₂ v (nhds 0) Filter.tendsto_id hv_diff
  have h_sum := h1.add h2
  have h_cancel : ∀ δ : ℝ,
      (‖x₁ + δ • v δ‖ - ‖x₁‖ - δ * ⟪‖x₁‖⁻¹ • x₁, v₀⟫) +
        (‖x₂ + δ • v δ‖ - ‖x₂‖ - δ * ⟪‖x₂‖⁻¹ • x₂, v₀⟫) =
        dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) F₁ +
          dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) F₂ - c := by
    intro δ
    have hu₁_eq : ‖x₁‖⁻¹ • x₁ = u₁ := rfl
    have hu₂_eq : ‖x₂‖⁻¹ • x₂ = u₂ := rfl
    have h_inner_sum : ⟪u₁, v₀⟫ + ⟪u₂, v₀⟫ = 0 := by
      have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
      simp only [v₀, inner_sub_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow,
        real_inner_comm u₂ u₁]
      ring
    have hd1 : dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) F₁ = ‖x₁ + δ • v δ‖ := by
      rw [ellipseExactAimEndpoint_def, ellipseTwoStepApex_def, dist_eq_norm]
      congr 1
      simp only [x₁, v, ellipseTwoStepApex_def, smul_sub]
      abel
    have hd2 : dist (ellipseExactAimEndpoint F₁ F₂ E₁ δ) F₂ = ‖x₂ + δ • v δ‖ := by
      rw [ellipseExactAimEndpoint_def, ellipseTwoStepApex_def, dist_eq_norm]
      congr 1
      simp only [x₂, v, ellipseTwoStepApex_def, smul_sub]
      abel
    have hc_eq : ‖x₁‖ + ‖x₂‖ = c := by
      simpa only [x₁, x₂, dist_eq_norm] using h_on
    rw [hd1, hd2, hu₁_eq, hu₂_eq]
    calc
      (‖x₁ + δ • v δ‖ - ‖x₁‖ - δ * ⟪u₁, v₀⟫) + (‖x₂ + δ • v δ‖ - ‖x₂‖ - δ * ⟪u₂, v₀⟫)
        = ‖x₁ + δ • v δ‖ + ‖x₂ + δ • v δ‖ - (‖x₁‖ + ‖x₂‖) - δ * (⟪u₁, v₀⟫ + ⟪u₂, v₀⟫) := by ring
      _ = ‖x₁ + δ • v δ‖ + ‖x₂ + δ • v δ‖ - c := by rw [hc_eq, h_inner_sum, mul_zero, sub_zero]
  simpa only [h_cancel] using h_sum

/-- For a non-degenerate ellipse (`E₁` not on the segment `F₁ F₂`, equivalently `u₁ + u₂ ≠ 0`,
or `dist F₁ F₂ < dist E₁ F₁ + dist E₁ F₂`), moving from the two-step endpoint `E₂(δ)` along the
gradient direction `w = u₁ + u₂` by a small `O(δ ^ 2)` adjustment produces an exact point `E₂*(δ)`
on the ellipse locus `dist (E₂*(δ)) F₁ + dist (E₂*(δ)) F₂ = c` for all sufficiently small `δ`. -/
theorem ellipse_exact_return_exists {F₁ F₂ E₁ : V} {c : ℝ}
    (h_on : dist E₁ F₁ + dist E₁ F₂ = c) (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂)
    (h_nondeg : unitDir F₁ E₁ + unitDir F₂ E₁ ≠ 0) :
    ∃ E₂_star : ℝ → V,
      (∀ᶠ δ in nhds (0 : ℝ),
        dist (E₂_star δ) F₁ + dist (E₂_star δ) F₂ = c) ∧
      (fun δ => E₂_star δ - ellipseTwoStepEndpoint F₁ F₂ E₁ δ) =O[nhds 0]
        (fun δ : ℝ => δ ^ 2) := by
  set u₁ : V := unitDir F₁ E₁
  set u₂ : V := unitDir F₂ E₁
  set w : V := u₁ + u₂
  set v : V := u₁ - u₂
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h_nondeg)
  have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
  have hw_inner : ⟪u₁, w⟫ + ⟪u₂, w⟫ = ‖w‖ ^ 2 := by
    rw [← inner_add_left, real_inner_self_eq_norm_sq]
  let f : ℝ → ℝ → ℝ := fun δ t =>
    dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₁ +
      dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₂ - c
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
      |δ| * ‖v‖ + |t| * ‖w‖ ≤ m / 2 →
      |f δ t - t * ‖w‖ ^ 2| ≤
        (2 / m) * (|δ| * ‖v‖ + |t| * ‖w‖) ^ 2 := by
    intro δ t h_small
    have h_step_norm : ‖δ • v + t • w‖ ≤ |δ| * ‖v‖ + |t| * ‖w‖ := by
      calc
        ‖δ • v + t • w‖ ≤ ‖δ • v‖ + ‖t • w‖ := norm_add_le _ _
        _ = |δ| * ‖v‖ + |t| * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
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
    have hd1 : dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₁ = ‖x₁ + (δ • v + t • w)‖ := by
      rw [ellipseTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₁, v]
      abel
    have hd2 : dist (ellipseTwoStepEndpoint F₁ F₂ E₁ δ + t • w) F₂ = ‖x₂ + (δ • v + t • w)‖ := by
      rw [ellipseTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x₂, v]
      abel
    have hc_eq : ‖x₁‖ + ‖x₂‖ = c := by
      simpa only [x₁, x₂, dist_eq_norm] using h_on
    have hu₁_eq : ‖x₁‖⁻¹ • x₁ = u₁ := rfl
    have hu₂_eq : ‖x₂‖⁻¹ • x₂ = u₂ := rfl
    have h_lin : ⟪u₁, δ • v + t • w⟫ + ⟪u₂, δ • v + t • w⟫ = t * ‖w‖ ^ 2 := by
      have hv_cancel : ⟪u₁, v⟫ + ⟪u₂, v⟫ = 0 := by
        simp only [v, inner_sub_right, real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow,
          real_inner_comm u₂ u₁]
        ring
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      calc
        (δ * ⟪u₁, v⟫ + t * ⟪u₁, w⟫) + (δ * ⟪u₂, v⟫ + t * ⟪u₂, w⟫)
          = δ * (⟪u₁, v⟫ + ⟪u₂, v⟫) + t * (⟪u₁, w⟫ + ⟪u₂, w⟫) := by ring
        _ = δ * 0 + t * ‖w‖ ^ 2 := by rw [hv_cancel, hw_inner]
        _ = t * ‖w‖ ^ 2 := by ring
    have hf_decomp :
        f δ t - t * ‖w‖ ^ 2 =
          (‖x₁ + (δ • v + t • w)‖ - ‖x₁‖ - ⟪‖x₁‖⁻¹ • x₁, δ • v + t • w⟫) +
            (‖x₂ + (δ • v + t • w)‖ - ‖x₂‖ - ⟪‖x₂‖⁻¹ • x₂, δ • v + t • w⟫) := by
      simp only [f, hd1, hd2]
      rw [hu₁_eq, hu₂_eq, ← hc_eq, ← h_lin]
      ring
    rw [hf_decomp]
    have hm1 : 1 / ‖x₁‖ ≤ 1 / m := one_div_le_one_div_of_le hm_pos (min_le_left _ _)
    have hm2 : 1 / ‖x₂‖ ≤ 1 / m := one_div_le_one_div_of_le hm_pos (min_le_right _ _)
    calc
      |(‖x₁ + (δ • v + t • w)‖ - ‖x₁‖ - ⟪‖x₁‖⁻¹ • x₁, δ • v + t • w⟫) +
          (‖x₂ + (δ • v + t • w)‖ - ‖x₂‖ - ⟪‖x₂‖⁻¹ • x₂, δ • v + t • w⟫)|
        ≤ |‖x₁ + (δ • v + t • w)‖ - ‖x₁‖ - ⟪‖x₁‖⁻¹ • x₁, δ • v + t • w⟫| +
            |‖x₂ + (δ • v + t • w)‖ - ‖x₂‖ - ⟪‖x₂‖⁻¹ • x₂, δ • v + t • w⟫| := abs_add_le _ _
      _ ≤ (‖δ • v + t • w‖ ^ 2 / ‖x₁‖) + (‖δ • v + t • w‖ ^ 2 / ‖x₂‖) := by
          rw [abs_of_nonneg hb1.1, abs_of_nonneg hb2.1]
          exact add_le_add (hb1.2.trans_eq (mul_one _)) (hb2.2.trans_eq (mul_one _))
      _ = ‖δ • v + t • w‖ ^ 2 * (1 / ‖x₁‖ + 1 / ‖x₂‖) := by ring
      _ ≤ (|δ| * ‖v‖ + |t| * ‖w‖) ^ 2 * (1 / m + 1 / m) := by gcongr
      _ = (2 / m) * (|δ| * ‖v‖ + |t| * ‖w‖) ^ 2 := by ring
  obtain ⟨t_choice, ht_zero, ht_bigO⟩ :=
    quad_root_exists_isBigO hf_cont hw_sq_pos (half_pos hm_pos) (K := 2 / m) (by positivity)
      (norm_nonneg v) (norm_nonneg w) (fun δ t h => by
        have h' : |δ| * ‖v‖ + |t| * ‖w‖ ≤ m / 2 := by linarith
        simpa only [mul_comm t (‖w‖ ^ 2), mul_comm ‖v‖, mul_comm ‖w‖] using hf_approx δ t h')
  refine ⟨fun δ => ellipseTwoStepEndpoint F₁ F₂ E₁ δ + t_choice δ • w, ?_, ?_⟩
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

/-- **Tangent convergence and reflective property of the ellipse** (Raizada `arXiv:2301.03695v2`):
at any point `E₁` on the ellipse (with `E₁ ≠ F₁`, `E₁ ≠ F₂`, and non-collinear opposite rays
`u₁ + u₂ ≠ 0`), let `v = u₁ - u₂` be the limiting secant/tangent direction `(E₂(δ) - E₁) / δ`
(equivalently, the tangent vector orthogonal to the focal-sum gradient `u₁ + u₂`), and let
`T₁ = E₁ - v`, `T₂ = E₁ + v` be two points on the tangent line through `E₁` on opposite sides of
`E₁`. Then:
1. As `δ → 0`, the reflection apex `D(δ) = ellipseTwoStepApex F₁ E₁ δ` converges to `E₁`, and the
   normalized secant direction `δ⁻¹ • (E₂(δ) - E₁)` equals `v` (and even for the exact-aim path,
   `δ⁻¹ • (E₂_exactAim(δ) - E₁) → v` as `δ → 0`).
2. `v` is orthogonal to the gradient `u₁ + u₂` of `x ↦ dist x F₁ + dist x F₂` at `E₁`.
3. Taking the limit `δ → 0` of the four-angle isosceles identity `isosceles_four_angles_eq` yields
   the exact reflective law of the ellipse: `∠ F₁ E₁ T₁ = ∠ F₂ E₁ T₂` (the angle between the
   incoming ray from `F₁` and the tangent equals the angle between the outgoing ray to `F₂` and
   the tangent). -/
theorem ellipse_reflective_property {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    let u₁ : V := unitDir F₁ E₁
    let u₂ : V := unitDir F₂ E₁
    let v : V := u₁ - u₂
    let T₁ : V := E₁ - v
    let T₂ : V := E₁ + v
    Filter.Tendsto (ellipseTwoStepApex F₁ E₁) (nhds 0) (nhds E₁) ∧
      Filter.Tendsto (fun δ : ℝ => δ⁻¹ • (ellipseExactAimEndpoint F₁ F₂ E₁ δ - E₁))
        (nhdsWithin 0 {0}ᶜ) (nhds v) ∧
      ⟪u₁ + u₂, v⟫ = 0 ∧
      ∠ F₁ E₁ T₁ = ∠ F₂ E₁ T₂ := by
  intro u₁ u₂ v T₁ T₂
  have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
  have hu₂_norm : ‖u₂‖ = 1 := norm_unitDir hF₂.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_eq : ellipseTwoStepApex F₁ E₁ = fun δ : ℝ => E₁ + δ • u₁ := by
      ext δ
      exact ellipseTwoStepApex_def F₁ E₁ δ
    rw [h_eq]
    have h_cont : ContinuousAt (fun δ : ℝ => E₁ + δ • u₁) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using h_cont.tendsto
  · have h_tend_apex : Filter.Tendsto (ellipseTwoStepApex F₁ E₁) (nhdsWithin 0 {0}ᶜ) (nhds E₁) := by
      have h_eq : ellipseTwoStepApex F₁ E₁ = fun δ : ℝ => E₁ + δ • u₁ := by
        ext δ
        exact ellipseTwoStepApex_def F₁ E₁ δ
      rw [h_eq]
      have h_cont : ContinuousAt (fun δ : ℝ => E₁ + δ • u₁) 0 := by fun_prop
      simpa only [zero_smul, add_zero] using h_cont.tendsto.mono_left nhdsWithin_le_nhds
    have h_tend_unit :
        Filter.Tendsto (fun δ : ℝ => unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ))
          (nhdsWithin 0 {0}ᶜ) (nhds u₂) := by
      have hx₂ : E₁ - F₂ ≠ 0 := sub_ne_zero.mpr hF₂
      have h_cont_norm : ContinuousAt (fun p : V => ‖p - F₂‖⁻¹ • (p - F₂)) E₁ := by
        refine ContinuousAt.smul (ContinuousAt.inv₀ ?_ (norm_ne_zero_iff.mpr hx₂)) ?_
        · exact (continuous_id.sub continuous_const).norm.continuousAt
        · exact (continuous_id.sub continuous_const).continuousAt
      have h_eq_fn : (fun δ : ℝ => unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ)) =
          fun δ : ℝ => ‖ellipseTwoStepApex F₁ E₁ δ - F₂‖⁻¹ •
            (ellipseTwoStepApex F₁ E₁ δ - F₂) := by
        ext δ
        exact unitDir_def F₂ _
      rw [h_eq_fn]
      exact h_cont_norm.tendsto.comp h_tend_apex
    have h_tend_sub :
        Filter.Tendsto (fun δ : ℝ => u₁ - unitDir F₂ (ellipseTwoStepApex F₁ E₁ δ))
          (nhdsWithin 0 {0}ᶜ) (nhds (u₁ - u₂)) :=
      tendsto_const_nhds.sub h_tend_unit
    refine h_tend_sub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := hδ
    rw [ellipseExactAimEndpoint_def, ellipseTwoStepApex_def]
    calc
      u₁ - unitDir F₂ (E₁ + δ • u₁)
        = (δ⁻¹ * δ) • (u₁ - unitDir F₂ (E₁ + δ • u₁)) := by
            rw [inv_mul_cancel₀ hδ0, one_smul]
      _ = δ⁻¹ • ((E₁ + δ • u₁ - δ • unitDir F₂ (E₁ + δ • u₁)) - E₁) := by
            rw [← smul_smul]
            congr 1
            module
  · simp only [v, inner_add_left, inner_sub_right, real_inner_self_eq_norm_sq,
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
    have h_ang2 : ∠ F₂ E₁ T₂ = InnerProductGeometry.angle (-u₂) v := by
      simp only [EuclideanGeometry.angle, T₂, vsub_eq_sub]
      have h_F₂E₁ : F₂ - E₁ = -(‖E₁ - F₂‖ • u₂) := by
        have h_pos : ‖E₁ - F₂‖ • u₂ = E₁ - F₂ := smul_unitDir hF₂.symm
        rw [h_pos]
        abel
      have h_T₂E₁ : (E₁ + v) - E₁ = v := by abel
      rw [h_F₂E₁, h_T₂E₁]
      have h_nz : 0 < ‖E₁ - F₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₂)
      have h_smul : -(‖E₁ - F₂‖ • u₂) = ‖E₁ - F₂‖ • (-u₂) := by module
      rw [h_smul, InnerProductGeometry.angle_smul_left_of_pos (-u₂) v h_nz]
    rw [h_ang1, h_ang2]
    refine Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
        InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ ?_
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    have h_norm_neg_u₁ : ‖-u₁‖ = 1 := by rw [norm_neg, hu₁_norm]
    have h_norm_neg_u₂ : ‖-u₂‖ = 1 := by rw [norm_neg, hu₂_norm]
    have h_norm_neg_v : ‖-v‖ = ‖v‖ := norm_neg v
    have h_in_eq : ⟪-u₁, -v⟫ = ⟪-u₂, v⟫ := by
      simp only [inner_neg_left, inner_neg_right, v, inner_sub_right,
        real_inner_self_eq_norm_sq, hu₁_norm, hu₂_norm, one_pow, real_inner_comm u₂ u₁]
      ring
    rw [h_norm_neg_u₁, h_norm_neg_u₂, h_norm_neg_v, h_in_eq]

/-- Limit-of-isosceles-angles formulation for the ellipse: for every `δ ≠ 0`, the four angles of
the finite isosceles triangle `E₁ D(δ) E₂(δ)` are equal (`θ_in(δ) = α(δ) = β(δ) = θ_reflect(δ)`),
and as `δ → 0⁺`, `α(δ) → ∠ F₁ E₁ (E₁ - v)` and `β(δ) → ∠ F₂ E₁ (E₁ + v)`. -/
theorem ellipse_isosceles_angles_tendsto {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    let u₁ : V := unitDir F₁ E₁
    let u₂ : V := unitDir F₂ E₁
    let v : V := u₁ - u₂
    (∀ δ : ℝ,
      let D := ellipseTwoStepApex F₁ E₁ δ
      let E₂ := ellipseTwoStepEndpoint F₁ F₂ E₁ δ
      ∠ (D + (E₁ - E₂)) D E₁ = ∠ D E₁ E₂ ∧
        ∠ D E₁ E₂ = ∠ D E₂ E₁ ∧
        ∠ D E₂ E₁ = ∠ (D + (E₂ - E₁)) D E₂) ∧
      Filter.Tendsto
        (fun δ : ℝ => ∠ (ellipseTwoStepApex F₁ E₁ δ) E₁ (ellipseTwoStepEndpoint F₁ F₂ E₁ δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∠ F₁ E₁ (E₁ - v))) ∧
      Filter.Tendsto
        (fun δ : ℝ => ∠ (ellipseTwoStepApex F₁ E₁ δ) (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) E₁)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∠ F₂ E₁ (E₁ + v))) := by
  intro u₁ u₂ v
  refine ⟨fun δ => isosceles_four_angles_eq (ellipse_two_step_isosceles hF₁ hF₂ δ).2.2, ?_, ?_⟩
  · have h_eq_on : ∀ δ > (0 : ℝ),
        ∠ (ellipseTwoStepApex F₁ E₁ δ) E₁ (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) =
          ∠ F₁ E₁ (E₁ - v) := by
      intro δ hδ
      have h_ang_lhs :
          ∠ (ellipseTwoStepApex F₁ E₁ δ) E₁ (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) =
            InnerProductGeometry.angle u₁ v := by
        simp only [EuclideanGeometry.angle, ellipseTwoStepApex_def, ellipseTwoStepEndpoint_def,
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
        ∠ (ellipseTwoStepApex F₁ E₁ δ) (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) E₁ =
          ∠ F₂ E₁ (E₁ + v) := by
      intro δ hδ
      have h_ang_lhs :
          ∠ (ellipseTwoStepApex F₁ E₁ δ) (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) E₁ =
            InnerProductGeometry.angle u₂ (-v) := by
        simp only [EuclideanGeometry.angle, ellipseTwoStepApex_def, ellipseTwoStepEndpoint_def,
          vsub_eq_sub]
        have h1 : (E₁ + δ • u₁) - (E₁ + δ • v) = δ • u₂ := by
          simp only [v]
          module
        have h2 : E₁ - (E₁ + δ • v) = δ • (-v) := by module
        rw [h1, h2, InnerProductGeometry.angle_smul_left_of_pos u₂ (δ • (-v)) hδ,
          InnerProductGeometry.angle_smul_right_of_pos u₂ (-v) hδ]
      have h_ang_rhs : ∠ F₂ E₁ (E₁ + v) = InnerProductGeometry.angle u₂ (-v) := by
        simp only [EuclideanGeometry.angle, vsub_eq_sub]
        have h_F₂E₁ : F₂ - E₁ = ‖E₁ - F₂‖ • (-u₂) := by
          have h_pos : ‖E₁ - F₂‖ • u₂ = E₁ - F₂ := smul_unitDir hF₂.symm
          rw [smul_neg, h_pos]
          abel
        have h_add : (E₁ + v) - E₁ = v := by abel
        have h_nz : 0 < ‖E₁ - F₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₂)
        rw [h_F₂E₁, h_add, InnerProductGeometry.angle_smul_left_of_pos (-u₂) v h_nz,
          ← InnerProductGeometry.angle_neg_neg (-u₂) v, neg_neg]
      exact h_ang_lhs.trans h_ang_rhs.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (h_eq_on δ hδ).symm

/-- On a non-degenerate ellipse (`dist F₁ F₂ < c`), for every `δ > 0`, the finite-step reflection
apex `D(δ) = ellipseTwoStepApex F₁ E₁ δ` lies strictly outside the ellipse:
`c < dist (D δ) F₁ + dist (D δ) F₂`. -/
theorem ellipse_apex_outside_of_pos {F₁ F₂ E₁ : V} {c : ℝ}
    (h_on : dist E₁ F₁ + dist E₁ F₂ = c) (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂)
    (h_nondeg : dist F₁ F₂ < c) {δ : ℝ} (hδ : 0 < δ) :
    c < dist (ellipseTwoStepApex F₁ E₁ δ) F₁ + dist (ellipseTwoStepApex F₁ E₁ δ) F₂ := by
  set x₁ : V := E₁ - F₁
  set x₂ : V := E₁ - F₂
  set u₁ : V := unitDir F₁ E₁
  have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₁)
  have hx₂_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF₂)
  have hu₁_norm : ‖u₁‖ = 1 := norm_unitDir hF₁.symm
  have hd1 : dist (ellipseTwoStepApex F₁ E₁ δ) F₁ = dist E₁ F₁ + δ := by
    have h_vec : ellipseTwoStepApex F₁ E₁ δ - F₁ = (‖x₁‖ + δ) • u₁ := by
      have h_smul : ‖x₁‖ • u₁ = x₁ := smul_unitDir hF₁.symm
      rw [ellipseTwoStepApex_def, add_smul, h_smul]
      simp only [x₁]
      abel
    rw [dist_eq_norm, h_vec, norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one,
      abs_of_pos (by linarith), dist_eq_norm]
  have hd2_ge : dist E₁ F₂ - δ ≤ dist (ellipseTwoStepApex F₁ E₁ δ) F₂ := by
    have h_tri := dist_triangle E₁ (ellipseTwoStepApex F₁ E₁ δ) F₂
    have h_leg : dist E₁ (ellipseTwoStepApex F₁ E₁ δ) = δ := by
      rw [(ellipse_two_step_isosceles hF₁ hF₂ δ).1, abs_of_pos hδ]
    linarith
  by_contra h_not_gt
  push Not at h_not_gt
  have hd2_eq : dist (ellipseTwoStepApex F₁ E₁ δ) F₂ = dist E₁ F₂ - δ := by linarith
  have h_norm2 : ‖x₂ + δ • u₁‖ = ‖x₂‖ - δ := by
    have h1 : dist (ellipseTwoStepApex F₁ E₁ δ) F₂ = ‖x₂ + δ • u₁‖ := by
      rw [ellipseTwoStepApex_def, dist_eq_norm]
      congr 1
      simp only [x₂]
      abel
    simpa only [h1, dist_eq_norm] using hd2_eq
  have h_δ_le : δ ≤ ‖x₂‖ := by
    have : 0 ≤ ‖x₂ + δ • u₁‖ := norm_nonneg _
    linarith
  have h_sq_eq : ‖x₂ + δ • u₁‖ ^ 2 = (‖x₂‖ - δ) ^ 2 := by rw [h_norm2]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hu₁_norm, one_pow, mul_one] at h_sq_eq
  have h_symm : ⟪x₂, u₁⟫ = ⟪u₁, x₂⟫ := real_inner_comm u₁ x₂
  rw [h_symm, sub_sq] at h_sq_eq
  have h_in_neg : ⟪u₁, x₂⟫ = -‖x₂‖ := by
    have h_diff : 2 * δ * (⟪u₁, x₂⟫ + ‖x₂‖) = 0 := by linear_combination h_sq_eq
    have h2δ : 2 * δ ≠ 0 := by positivity
    have h_sum0 : ⟪u₁, x₂⟫ + ‖x₂‖ = 0 := (mul_eq_zero.mp h_diff).resolve_left h2δ
    linarith
  have h_col_eq : ‖x₂ + ‖x₂‖ • u₁‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu₁_norm, one_pow, mul_one, h_symm, h_in_neg]
    ring
  have hx₂_eq : x₂ = -(‖x₂‖ • u₁) := by
    have h0 : x₂ + ‖x₂‖ • u₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h_col_eq)
    exact eq_neg_of_add_eq_zero_left h0
  have hF₁F₂ : F₂ - F₁ = (‖x₁‖ + ‖x₂‖) • u₁ := by
    have hx₁_eq : x₁ = ‖x₁‖ • u₁ := (smul_unitDir hF₁.symm).symm
    calc
      F₂ - F₁ = x₁ - x₂ := by simp only [x₁, x₂]; abel
      _ = ‖x₁‖ • u₁ - (-(‖x₂‖ • u₁)) := by conv_lhs => rw [hx₁_eq, hx₂_eq]
      _ = (‖x₁‖ + ‖x₂‖) • u₁ := by module
  have hd_foci : dist F₁ F₂ = c := by
    rw [dist_comm, dist_eq_norm, hF₁F₂, norm_smul, Real.norm_eq_abs, hu₁_norm, mul_one,
      abs_of_pos (by positivity)]
    simpa only [x₁, x₂, dist_eq_norm] using h_on
  linarith

/-- Parallel-ray convergence in the `δ → 0` limit: as the isosceles triangle `E₁ D(δ) E₂(δ)`
shrinks (`δ → 0`), the unit focal directions `unitDir F₁ (E₂ δ)` and `unitDir F₂ (E₂ δ)` from the
second base vertex `E₂(δ)` converge to `unitDir F₁ E₁` and `unitDir F₂ E₁` respectively. -/
theorem ellipse_focal_rays_parallel_tendsto {F₁ F₂ E₁ : V} (hF₁ : E₁ ≠ F₁) (hF₂ : E₁ ≠ F₂) :
    Filter.Tendsto
        (fun δ : ℝ => unitDir F₁ (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) - unitDir F₁ E₁)
        (nhds 0) (nhds 0) ∧
      Filter.Tendsto
        (fun δ : ℝ => unitDir F₂ (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) - unitDir F₂ E₁)
        (nhds 0) (nhds 0) := by
  have h_end_tendsto :
      Filter.Tendsto (ellipseTwoStepEndpoint F₁ F₂ E₁) (nhds 0) (nhds E₁) := by
    have h_eq : ellipseTwoStepEndpoint F₁ F₂ E₁ =
        fun δ : ℝ => E₁ + δ • (unitDir F₁ E₁ - unitDir F₂ E₁) := by
      ext δ
      exact ellipseTwoStepEndpoint_def F₁ F₂ E₁ δ
    rw [h_eq]
    have h_cont : ContinuousAt (fun δ : ℝ => E₁ + δ • (unitDir F₁ E₁ - unitDir F₂ E₁)) 0 := by
      fun_prop
    simpa only [zero_smul, add_zero] using h_cont.tendsto
  have h_unit_tendsto : ∀ {F : V}, E₁ ≠ F →
      Filter.Tendsto (fun δ : ℝ => unitDir F (ellipseTwoStepEndpoint F₁ F₂ E₁ δ) - unitDir F E₁)
        (nhds 0) (nhds 0) := by
    intro F hF
    have hx : E₁ - F ≠ 0 := sub_ne_zero.mpr hF
    have h_cont : ContinuousAt (fun p : V => ‖p - F‖⁻¹ • (p - F)) E₁ := by
      refine ContinuousAt.smul (ContinuousAt.inv₀ ?_ (norm_ne_zero_iff.mpr hx)) ?_
      · exact (continuous_id.sub continuous_const).norm.continuousAt
      · exact (continuous_id.sub continuous_const).continuousAt
    have h_eq : (fun δ : ℝ => unitDir F (ellipseTwoStepEndpoint F₁ F₂ E₁ δ)) =
        fun δ : ℝ => ‖ellipseTwoStepEndpoint F₁ F₂ E₁ δ - F‖⁻¹ •
          (ellipseTwoStepEndpoint F₁ F₂ E₁ δ - F) := by
      ext δ
      exact unitDir_def F _
    have h_lim : Filter.Tendsto (fun δ : ℝ => unitDir F (ellipseTwoStepEndpoint F₁ F₂ E₁ δ))
        (nhds 0) (nhds (unitDir F E₁)) := by
      rw [h_eq]
      exact h_cont.tendsto.comp h_end_tendsto
    have h_const : Filter.Tendsto (fun _ : ℝ => unitDir F E₁) (nhds 0) (nhds (unitDir F E₁)) :=
      tendsto_const_nhds
    simpa only [sub_self] using h_lim.sub h_const
  exact ⟨h_unit_tendsto hF₁, h_unit_tendsto hF₂⟩

end EllipseReflection

end Papers.arxiv_2301_03695
