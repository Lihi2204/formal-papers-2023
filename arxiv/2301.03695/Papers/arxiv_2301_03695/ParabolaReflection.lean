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
public import Mathlib.Geometry.Euclidean.SignedDist
public import Papers.arxiv_2301_03695.IsoscelesReflection

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tangent Limit and Reflective Property of the Parabola via Local Isosceles Paths

Formalizes the parabola section of Raizada (`arXiv:2301.03695v2`):
1. **Directrix signed distance bridge**: identifies `EuclideanGeometry.signedDist n d₀ x` (and
   `Metric.infDist x {y | ⟪y - d₀, n⟫ = 0}` on the positive half-space `0 ≤ ⟪x - d₀, n⟫`) with
   `⟪x - d₀, n⟫` when `‖n‖ = 1`.
2. **Parabola two-step isosceles path**: starting from `P₁` on the parabola
   `dist P₁ F = ⟪P₁ - d₀, n⟫` (`P₁ ≠ F`, `‖n‖ = 1`), taking a step of length `δ` straight toward
   the directrix (`-n`) to `D_par(δ) = P₁ - δ • n` and then a step of length `δ` straight toward
   the focus `F` (either along the fixed direction `-unitDir F P₁` or the exact apex direction
   `-unitDir F (D_par(δ))`) produces an isosceles triangle `P₁ D_par(δ) P₂(δ)` of leg length `|δ|`.
3. **First-order locus invariance and exact return**: both signed residuals
   `dist (P₂ δ) F - ⟪P₂ δ - d₀, n⟫` and `dist (P₂_exactAim δ) F - ⟪P₂_exactAim δ - d₀, n⟫` are
   `O(δ ^ 2)` as `δ → 0`. When `F` does not lie on the directrix (`⟪F - d₀, n⟫ ≠ 0`), an exact
   parabola point `P₂*(δ)` exists within `O(δ ^ 2)` of `P₂(δ)`.
4. **Tangent convergence and reflective property**: as `δ → 0`, `D_par(δ) → P₁`,
   `δ⁻¹ • (P₂_exactAim δ - P₁) → -n - unitDir F P₁`, the limiting tangent direction is
   orthogonal to `unitDir F P₁ - n`, and an incoming beam perpendicular to the directrix reflects
   directly to the focus: `∠ (P₁ + n) P₁ T₁ = ∠ F P₁ T₂`.

## Main declarations

- `Papers.arxiv_2301_03695.directrix_signedDist_eq` and
  `Papers.arxiv_2301_03695.directrix_infDist_eq`
- `Papers.arxiv_2301_03695.parabolaTwoStepApex`,
  `Papers.arxiv_2301_03695.parabolaTwoStepEndpoint`,
  `Papers.arxiv_2301_03695.parabolaExactAimEndpoint`
- `Papers.arxiv_2301_03695.parabola_two_step_isosceles`,
  `Papers.arxiv_2301_03695.parabola_exact_aim_isosceles`
- `Papers.arxiv_2301_03695.parabola_two_step_residual_isBigO`,
  `Papers.arxiv_2301_03695.parabola_exact_aim_residual_isBigO`,
  `Papers.arxiv_2301_03695.parabola_exact_return_exists`
- `Papers.arxiv_2301_03695.parabola_reflective_property`,
  `Papers.arxiv_2301_03695.parabola_isosceles_angles_tendsto`

## Source correspondence

- `raj_conic_reflect_draft_Jan9b.tex`:
  - Section "Applying exactly the same argument to parabolas and hyperbolas" (lines 95–107) and
    Figure `fig:parabola` (`Figs/parabola_broadview.pdf`).

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2301_03695

section ParabolaReflection

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a unit normal `n` (`‖n‖ = 1`), the Mathlib signed distance `signedDist n d₀ x` from the
directrix hyperplane `{y | ⟪y - d₀, n⟫ = 0}` equals `⟪x - d₀, n⟫`. -/
lemma directrix_signedDist_eq {d₀ n : V} (hn : ‖n‖ = 1) (x : V) :
    signedDist n d₀ x = ⟪x - d₀, n⟫ := by
  rw [signedDist_apply_apply, NormedSpace.normalize_eq_self_of_norm_eq_one hn,
    vsub_eq_sub, real_inner_comm]

/-- For a unit normal `n` (`‖n‖ = 1`) and any `x` in the positive half-space `0 ≤ ⟪x - d₀, n⟫`,
the metric distance `Metric.infDist x {y | ⟪y - d₀, n⟫ = 0}` to the directrix hyperplane equals
`⟪x - d₀, n⟫` (attained at the orthogonal foot `x - ⟪x - d₀, n⟫ • n`). -/
theorem directrix_infDist_eq {d₀ n x : V} (hn : ‖n‖ = 1) (hx : 0 ≤ ⟪x - d₀, n⟫) :
    Metric.infDist x {y : V | ⟪y - d₀, n⟫ = 0} = ⟪x - d₀, n⟫ := by
  let L : Set V := {y : V | ⟪y - d₀, n⟫ = 0}
  let foot : V := x - ⟪x - d₀, n⟫ • n
  have h_foot_mem : foot ∈ L := by
    simp only [L, Set.mem_ofPred_eq, foot]
    rw [show x - ⟪x - d₀, n⟫ • n - d₀ = (x - d₀) - ⟪x - d₀, n⟫ • n by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      sub_self]
  have h_foot_dist : dist x foot = ⟪x - d₀, n⟫ := by
    simp only [foot, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hn, mul_one]
    exact abs_of_nonneg hx
  refine le_antisymm ?_ ?_
  · rw [← h_foot_dist]
    exact Metric.infDist_le_dist_of_mem h_foot_mem
  · refine (Metric.le_infDist ⟨foot, h_foot_mem⟩).mpr ?_
    intro y hy
    have hy0 : ⟪y - d₀, n⟫ = 0 := hy
    have h_inner_eq : ⟪x - y, n⟫ = ⟪x - d₀, n⟫ := by
      have hxy : x - y = (x - d₀) - (y - d₀) := by abel
      rw [hxy, inner_sub_left, hy0, sub_zero]
    calc
      ⟪x - d₀, n⟫ = ⟪x - y, n⟫ := h_inner_eq.symm
      _ ≤ |⟪x - y, n⟫| := le_abs_self _
      _ ≤ ‖x - y‖ * ‖n‖ := abs_real_inner_le_norm _ _
      _ = dist x y := by rw [hn, mul_one, dist_eq_norm]

/-- The apex `D_par(δ) = P₁ - δ • n` obtained by stepping distance `δ` directly toward the
directrix (whose inward unit normal is `n` with `‖n‖ = 1`). -/
@[expose] noncomputable def parabolaTwoStepApex (n P₁ : V) (δ : ℝ) : V :=
  P₁ - δ • n

lemma parabolaTwoStepApex_def (n P₁ : V) (δ : ℝ) :
    parabolaTwoStepApex n P₁ δ = P₁ - δ • n :=
  rfl

/-- The two-step endpoint `P₂(δ) = D_par(δ) - δ • unitDir F P₁` for the parabola, formed by
stepping distance `δ` toward the directrix and then distance `δ` toward the focus `F`. -/
@[expose] noncomputable def parabolaTwoStepEndpoint (F n P₁ : V) (δ : ℝ) : V :=
  parabolaTwoStepApex n P₁ δ - δ • unitDir F P₁

lemma parabolaTwoStepEndpoint_def (F n P₁ : V) (δ : ℝ) :
    parabolaTwoStepEndpoint F n P₁ δ = P₁ + δ • (-n - unitDir F P₁) := by
  simp only [parabolaTwoStepEndpoint, parabolaTwoStepApex]
  module

/-- The exact-aim two-step endpoint `P₂_exactAim(δ) = D_par(δ) - δ • unitDir F (D_par(δ))`,
where the second `δ`-step aims directly from the apex `D_par(δ)` toward the focus `F`. -/
@[expose] noncomputable def parabolaExactAimEndpoint (F n P₁ : V) (δ : ℝ) : V :=
  parabolaTwoStepApex n P₁ δ - δ • unitDir F (parabolaTwoStepApex n P₁ δ)

lemma parabolaExactAimEndpoint_def (F n P₁ : V) (δ : ℝ) :
    parabolaExactAimEndpoint F n P₁ δ =
      parabolaTwoStepApex n P₁ δ - δ • unitDir F (parabolaTwoStepApex n P₁ δ) :=
  rfl

/-- In the parabola two-step construction (`‖n‖ = 1`, `P₁ ≠ F`), the two legs `P₁ D_par(δ)` and
`P₂(δ) D_par(δ)` have equal length `|δ|`, forming an isosceles triangle. -/
theorem parabola_two_step_isosceles {F n P₁ : V} (hn : ‖n‖ = 1) (hF : P₁ ≠ F) (δ : ℝ) :
    dist P₁ (parabolaTwoStepApex n P₁ δ) = |δ| ∧
      dist (parabolaTwoStepEndpoint F n P₁ δ) (parabolaTwoStepApex n P₁ δ) = |δ| ∧
      dist P₁ (parabolaTwoStepApex n P₁ δ) =
        dist (parabolaTwoStepEndpoint F n P₁ δ) (parabolaTwoStepApex n P₁ δ) := by
  have hu : ‖unitDir F P₁‖ = 1 := norm_unitDir hF.symm
  have hd₁ : dist P₁ (parabolaTwoStepApex n P₁ δ) = |δ| := by
    rw [parabolaTwoStepApex_def, dist_eq_norm,
      show P₁ - (P₁ - δ • n) = δ • n by abel, norm_smul, Real.norm_eq_abs, hn, mul_one]
  have hd₂ : dist (parabolaTwoStepEndpoint F n P₁ δ) (parabolaTwoStepApex n P₁ δ) = |δ| := by
    rw [parabolaTwoStepEndpoint, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, hu, mul_one]
  exact ⟨hd₁, hd₂, hd₁.trans hd₂.symm⟩

/-- In the exact-aim parabola two-step construction, whenever `D_par(δ) ≠ F`, both legs
`P₁ D_par(δ)` and `P₂_exactAim(δ) D_par(δ)` have equal length `|δ|`. -/
theorem parabola_exact_aim_isosceles {F n P₁ : V} (hn : ‖n‖ = 1) {δ : ℝ}
    (hDF : parabolaTwoStepApex n P₁ δ ≠ F) :
    dist P₁ (parabolaTwoStepApex n P₁ δ) = |δ| ∧
      dist (parabolaExactAimEndpoint F n P₁ δ) (parabolaTwoStepApex n P₁ δ) = |δ| ∧
      dist P₁ (parabolaTwoStepApex n P₁ δ) =
        dist (parabolaExactAimEndpoint F n P₁ δ) (parabolaTwoStepApex n P₁ δ) := by
  have hu : ‖unitDir F (parabolaTwoStepApex n P₁ δ)‖ = 1 := norm_unitDir hDF.symm
  have hd₁ : dist P₁ (parabolaTwoStepApex n P₁ δ) = |δ| := by
    rw [parabolaTwoStepApex_def, dist_eq_norm,
      show P₁ - (P₁ - δ • n) = δ • n by abel, norm_smul, Real.norm_eq_abs, hn, mul_one]
  have hd₂ : dist (parabolaExactAimEndpoint F n P₁ δ) (parabolaTwoStepApex n P₁ δ) = |δ| := by
    rw [parabolaExactAimEndpoint_def, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, hu, mul_one]
  exact ⟨hd₁, hd₂, hd₁.trans hd₂.symm⟩

/-- First-order parabola-locus invariance along the two-step path: if `P₁` lies on the parabola
`dist P₁ F = ⟪P₁ - d₀, n⟫` (where `‖n‖ = 1` is the unit normal pointing from the directrix
hyperplane `{x | ⟪x - d₀, n⟫ = 0}` into the focus side, and `P₁ ≠ F`), then the signed parabola
residual `dist (P₂ δ) F - ⟪P₂ δ - d₀, n⟫` is `O(δ ^ 2)` as `δ → 0`. -/
theorem parabola_two_step_residual_isBigO {F d₀ n P₁ : V} (hn : ‖n‖ = 1)
    (h_on : dist P₁ F = ⟪P₁ - d₀, n⟫) (hF : P₁ ≠ F) :
    (fun δ : ℝ => dist (parabolaTwoStepEndpoint F n P₁ δ) F -
      ⟪parabolaTwoStepEndpoint F n P₁ δ - d₀, n⟫) =O[nhds 0] (fun δ : ℝ => δ ^ 2) := by
  set x : V := P₁ - F
  have hx : x ≠ 0 := sub_ne_zero.mpr hF
  set u : V := unitDir F P₁
  set v : V := -n - u
  have h1 := norm_add_smul_sub_isBigO hx v (nhds 0) Filter.tendsto_id
  have h_eq : ∀ δ : ℝ,
      ‖x + δ • v‖ - ‖x‖ - δ * ⟪‖x‖⁻¹ • x, v⟫ =
        dist (parabolaTwoStepEndpoint F n P₁ δ) F -
          ⟪parabolaTwoStepEndpoint F n P₁ δ - d₀, n⟫ := by
    intro δ
    have hu_eq : ‖x‖⁻¹ • x = u := (unitDir_def F P₁).symm
    have hu_norm : ‖u‖ = 1 := norm_unitDir hF.symm
    have hd : dist (parabolaTwoStepEndpoint F n P₁ δ) F = ‖x + δ • v‖ := by
      rw [parabolaTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x, v]
      abel
    have h_dir_dist :
        ⟪parabolaTwoStepEndpoint F n P₁ δ - d₀, n⟫ =
          ⟪P₁ - d₀, n⟫ + δ * ⟪v, n⟫ := by
      rw [parabolaTwoStepEndpoint_def]
      rw [show P₁ + δ • (-n - unitDir F P₁) - d₀ = (P₁ - d₀) + δ • v by
        simp only [v]
        abel]
      rw [inner_add_left, real_inner_smul_left]
    have h_inner_cancel : ⟪u, v⟫ = ⟪v, n⟫ := by
      rw [← real_inner_comm v n]
      simp only [v, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, hn, hu_norm,
        one_pow]
      have h_nu : ⟪n, u⟫ = ⟪u, n⟫ := real_inner_comm u n
      linarith
    have hx_on : ‖x‖ = ⟪P₁ - d₀, n⟫ := by
      simpa only [x, dist_eq_norm] using h_on
    rw [hd, h_dir_dist, hu_eq, h_inner_cancel, hx_on]
    ring
  simpa only [h_eq] using h1

/-- First-order parabola-locus invariance along the exact-aim two-step path
`P₂_exactAim(δ) = D_par(δ) - δ • unitDir F (D_par(δ))`. -/
theorem parabola_exact_aim_residual_isBigO {F d₀ n P₁ : V} (hn : ‖n‖ = 1)
    (h_on : dist P₁ F = ⟪P₁ - d₀, n⟫) (hF : P₁ ≠ F) :
    (fun δ : ℝ => dist (parabolaExactAimEndpoint F n P₁ δ) F -
      ⟪parabolaExactAimEndpoint F n P₁ δ - d₀, n⟫) =O[nhds 0] (fun δ : ℝ => δ ^ 2) := by
  set x : V := P₁ - F
  have hx : x ≠ 0 := sub_ne_zero.mpr hF
  set u : V := unitDir F P₁
  set v₀ : V := -n - u
  let v : ℝ → V := fun δ => -n - unitDir F (parabolaTwoStepApex n P₁ δ)
  have hu_norm : ‖u‖ = 1 := norm_unitDir hF.symm
  have h_unit_diff :
      (fun δ : ℝ => unitDir F (parabolaTwoStepApex n P₁ δ) - u) =O[nhds 0] (fun δ : ℝ => δ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 / ‖x‖, ?_⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hev : ∀ᶠ δ : ℝ in nhds 0, |δ| ≤ ‖x‖ / 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hx_pos)] with δ hδ
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hδ
      exact hδ.le
    filter_upwards [hev] with δ hδ
    have h_step_norm : ‖(parabolaTwoStepApex n P₁ δ - F) - x‖ ≤ ‖x‖ / 2 := by
      have h_sub : (parabolaTwoStepApex n P₁ δ - F) - x = -(δ • n) := by
        simp only [parabolaTwoStepApex_def, x]
        abel
      rw [h_sub, norm_neg, norm_smul, Real.norm_eq_abs, hn, mul_one]
      exact hδ
    have h_lip := unitVec_sub_norm_le hx h_step_norm
    have h_norm_sub : ‖(parabolaTwoStepApex n P₁ δ - F) - x‖ = |δ| := by
      have h_sub : (parabolaTwoStepApex n P₁ δ - F) - x = -(δ • n) := by
        simp only [parabolaTwoStepApex_def, x]
        abel
      rw [h_sub, norm_neg, norm_smul, Real.norm_eq_abs, hn, mul_one]
    rw [Real.norm_eq_abs]
    have hu_eq : ‖x‖⁻¹ • x = u := (unitDir_def F P₁).symm
    calc
      ‖unitDir F (parabolaTwoStepApex n P₁ δ) - u‖
        = ‖‖parabolaTwoStepApex n P₁ δ - F‖⁻¹ • (parabolaTwoStepApex n P₁ δ - F) -
            ‖x‖⁻¹ • x‖ := by rw [unitDir_def, hu_eq]
      _ ≤ (4 / ‖x‖) * ‖(parabolaTwoStepApex n P₁ δ - F) - x‖ := h_lip
      _ = (4 / ‖x‖) * |δ| := by rw [h_norm_sub]
  have hv_diff : (fun δ : ℝ => v δ - v₀) =O[nhds 0] (fun δ : ℝ => δ) := by
    have h_eq : (fun δ : ℝ => v δ - v₀) =
        fun δ : ℝ => -(unitDir F (parabolaTwoStepApex n P₁ δ) - u) := by
      ext δ
      simp only [v, v₀]
      abel
    rw [h_eq]
    exact h_unit_diff.neg_left
  have h1 := norm_add_smul_varying_sub_isBigO hx v (nhds 0) Filter.tendsto_id hv_diff
  have h_corr :
      (fun δ : ℝ => δ * ⟪unitDir F (parabolaTwoStepApex n P₁ δ) - u, n⟫) =O[nhds 0]
        (fun δ : ℝ => δ ^ 2) := by
    have h_inner :
        (fun δ : ℝ => ⟪unitDir F (parabolaTwoStepApex n P₁ δ) - u, n⟫) =O[nhds 0]
          (fun δ : ℝ => δ) := by
      rw [Asymptotics.isBigO_iff] at h_unit_diff ⊢
      obtain ⟨C, hC⟩ := h_unit_diff
      refine ⟨C, ?_⟩
      filter_upwards [hC] with δ hδ
      rw [Real.norm_eq_abs] at hδ ⊢
      calc
        |⟪unitDir F (parabolaTwoStepApex n P₁ δ) - u, n⟫|
          ≤ ‖unitDir F (parabolaTwoStepApex n P₁ δ) - u‖ * ‖n‖ := abs_real_inner_le_norm _ _
        _ = ‖unitDir F (parabolaTwoStepApex n P₁ δ) - u‖ := by rw [hn, mul_one]
        _ ≤ C * |δ| := hδ
    have hid : (fun δ : ℝ => δ) =O[nhds 0] (fun δ : ℝ => δ) := Asymptotics.isBigO_refl _ _
    simpa only [sq] using hid.mul h_inner
  have h_sum := h1.add h_corr
  have h_eq : ∀ δ : ℝ,
      (‖x + δ • v δ‖ - ‖x‖ - δ * ⟪‖x‖⁻¹ • x, v₀⟫) +
        δ * ⟪unitDir F (parabolaTwoStepApex n P₁ δ) - u, n⟫ =
        dist (parabolaExactAimEndpoint F n P₁ δ) F -
          ⟪parabolaExactAimEndpoint F n P₁ δ - d₀, n⟫ := by
    intro δ
    have hu_eq : ‖x‖⁻¹ • x = u := (unitDir_def F P₁).symm
    have hd : dist (parabolaExactAimEndpoint F n P₁ δ) F = ‖x + δ • v δ‖ := by
      rw [parabolaExactAimEndpoint_def, parabolaTwoStepApex_def, dist_eq_norm]
      congr 1
      simp only [x, v, parabolaTwoStepApex_def, smul_sub]
      module
    have h_dir_dist :
        ⟪parabolaExactAimEndpoint F n P₁ δ - d₀, n⟫ =
          ⟪P₁ - d₀, n⟫ + δ * ⟪v δ, n⟫ := by
      rw [parabolaExactAimEndpoint_def, parabolaTwoStepApex_def,
        show P₁ - δ • n - δ • unitDir F (P₁ - δ • n) - d₀ = (P₁ - d₀) + δ • v δ by
          simp only [v, parabolaTwoStepApex_def]
          module,
        inner_add_left, real_inner_smul_left]
    have hx_on : ‖x‖ = ⟪P₁ - d₀, n⟫ := by
      simpa only [x, dist_eq_norm] using h_on
    have h_uv₀ : ⟪u, v₀⟫ = -⟪u, n⟫ - 1 := by
      simp only [v₀, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, hu_norm,
        one_pow]
    have h_vn : ⟪v δ, n⟫ = -1 - ⟪unitDir F (parabolaTwoStepApex n P₁ δ), n⟫ := by
      simp only [v, inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq, hn, one_pow]
    have h_diff_in : ⟪unitDir F (parabolaTwoStepApex n P₁ δ) - u, n⟫ =
        ⟪unitDir F (parabolaTwoStepApex n P₁ δ), n⟫ - ⟪u, n⟫ := inner_sub_left _ _ _
    rw [hd, h_dir_dist, hu_eq, hx_on, h_uv₀, h_vn, h_diff_in]
    ring
  simpa only [h_eq] using h_sum

/-- For a non-degenerate parabola (where the focus `F` does not lie on the directrix, i.e.
`⟪F - d₀, n⟫ ≠ 0`, equivalently `unitDir F P₁ - n ≠ 0` on the parabola), adding an `O(δ ^ 2)`
correction along `w = u - n` to the two-step endpoint `P₂(δ)` yields an exact parabola point
`P₂*(δ)` satisfying `dist (P₂*(δ)) F = ⟪P₂*(δ) - d₀, n⟫` for all sufficiently small `δ`. -/
theorem parabola_exact_return_exists {F d₀ n P₁ : V} (hn : ‖n‖ = 1)
    (h_on : dist P₁ F = ⟪P₁ - d₀, n⟫) (hF : P₁ ≠ F)
    (h_nondeg : ⟪F - d₀, n⟫ ≠ 0) :
    ∃ P₂_star : ℝ → V,
      (∀ᶠ δ in nhds (0 : ℝ),
        dist (P₂_star δ) F = ⟪P₂_star δ - d₀, n⟫) ∧
      (fun δ => P₂_star δ - parabolaTwoStepEndpoint F n P₁ δ) =O[nhds 0]
        (fun δ : ℝ => δ ^ 2) := by
  set x : V := P₁ - F
  have hx : x ≠ 0 := sub_ne_zero.mpr hF
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set u : V := unitDir F P₁
  set w : V := u - n
  set v : V := -n - u
  have hu_norm : ‖u‖ = 1 := norm_unitDir hF.symm
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hun : u = n := sub_eq_zero.mp hw0
    have h_un : ⟪x, n⟫ = ‖x‖ := by
      have h_eq : x = ‖x‖ • u := (smul_unitDir hF.symm).symm
      calc
        ⟪x, n⟫ = ⟪‖x‖ • u, n⟫ := by conv_lhs => rw [h_eq]
        _ = ‖x‖ * ⟪n, n⟫ := by rw [hun, real_inner_smul_left]
        _ = ‖x‖ := by rw [real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    have h_zero : ⟪F - d₀, n⟫ = 0 := by
      have hx_eq : x = (P₁ - d₀) - (F - d₀) := by
        simp only [x]
        abel
      have hx_dist : ‖x‖ = ⟪P₁ - d₀, n⟫ := by
        simpa only [x, dist_eq_norm] using h_on
      have h_in_sub : ⟪x, n⟫ = ⟪P₁ - d₀, n⟫ - ⟪F - d₀, n⟫ := by
        rw [hx_eq, inner_sub_left]
      linarith
    exact h_nondeg h_zero
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hw_lin : ⟪u - n, w⟫ = ‖w‖ ^ 2 := by
    rw [show u - n = w from rfl, real_inner_self_eq_norm_sq]
  let f : ℝ → ℝ → ℝ := fun δ t =>
    dist (parabolaTwoStepEndpoint F n P₁ δ + t • w) F -
      ⟪parabolaTwoStepEndpoint F n P₁ δ + t • w - d₀, n⟫
  have hf_cont : ∀ δ : ℝ, Continuous (f δ) := fun δ => by
    unfold f
    fun_prop
  have hf_approx : ∀ δ t : ℝ,
      ‖v‖ * |δ| + ‖w‖ * |t| ≤ ‖x‖ / 2 →
      |f δ t - ‖w‖ ^ 2 * t| ≤
        (1 / ‖x‖) * (‖v‖ * |δ| + ‖w‖ * |t|) ^ 2 := by
    intro δ t h_small
    have h_step_norm : ‖δ • v + t • w‖ ≤ ‖v‖ * |δ| + ‖w‖ * |t| := by
      calc
        ‖δ • v + t • w‖ ≤ ‖δ • v‖ + ‖t • w‖ := norm_add_le _ _
        _ = ‖v‖ * |δ| + ‖w‖ * |t| := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            ring
    have h1_small : |(1 : ℝ)| * ‖δ • v + t • w‖ ≤ ‖x‖ / 2 := by
      rw [abs_one, one_mul]
      exact h_step_norm.trans h_small
    have hb := norm_add_smul_sub_bounds hx h1_small
    simp only [one_smul, one_mul, one_pow] at hb
    have hd : dist (parabolaTwoStepEndpoint F n P₁ δ + t • w) F = ‖x + (δ • v + t • w)‖ := by
      rw [parabolaTwoStepEndpoint_def, dist_eq_norm]
      congr 1
      simp only [x, v]
      abel
    have h_dir_dist :
        ⟪parabolaTwoStepEndpoint F n P₁ δ + t • w - d₀, n⟫ =
          ⟪P₁ - d₀, n⟫ + ⟪δ • v + t • w, n⟫ := by
      rw [parabolaTwoStepEndpoint_def]
      rw [show P₁ + δ • (-n - unitDir F P₁) + t • w - d₀ = (P₁ - d₀) + (δ • v + t • w) by
        simp only [v]
        abel]
      rw [inner_add_left]
    have hx_on : ‖x‖ = ⟪P₁ - d₀, n⟫ := by
      simpa only [x, dist_eq_norm] using h_on
    have hu_eq : ‖x‖⁻¹ • x = u := (unitDir_def F P₁).symm
    have h_lin : ⟪u, δ • v + t • w⟫ - ⟪δ • v + t • w, n⟫ = ‖w‖ ^ 2 * t := by
      have hv_cancel : ⟪u, v⟫ - ⟪v, n⟫ = 0 := by
        have h_vn : ⟪v, n⟫ = ⟪n, v⟫ := real_inner_comm n v
        rw [h_vn]
        simp only [v, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, hn, hu_norm,
          one_pow]
        have h_nu : ⟪n, u⟫ = ⟪u, n⟫ := real_inner_comm u n
        linarith
      have hw_diff : ⟪u, w⟫ - ⟪w, n⟫ = ‖w‖ ^ 2 := by
        have h_wn : ⟪w, n⟫ = ⟪n, w⟫ := real_inner_comm n w
        rw [h_wn]
        have h_sub : ⟪u, w⟫ - ⟪n, w⟫ = ⟪u - n, w⟫ := (inner_sub_left u n w).symm
        rw [h_sub, hw_lin]
      rw [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_left]
      calc
        (δ * ⟪u, v⟫ + t * ⟪u, w⟫) - (δ * ⟪v, n⟫ + t * ⟪w, n⟫)
          = δ * (⟪u, v⟫ - ⟪v, n⟫) + t * (⟪u, w⟫ - ⟪w, n⟫) := by ring
        _ = δ * 0 + t * ‖w‖ ^ 2 := by rw [hv_cancel, hw_diff]
        _ = ‖w‖ ^ 2 * t := by ring
    have hf_decomp :
        f δ t - ‖w‖ ^ 2 * t =
          ‖x + (δ • v + t • w)‖ - ‖x‖ - ⟪‖x‖⁻¹ • x, δ • v + t • w⟫ := by
      simp only [f, hd, h_dir_dist]
      rw [hu_eq, ← hx_on, ← h_lin]
      ring
    rw [hf_decomp, abs_of_nonneg hb.1]
    calc
      ‖x + (δ • v + t • w)‖ - ‖x‖ - ⟪‖x‖⁻¹ • x, δ • v + t • w⟫
        ≤ ‖δ • v + t • w‖ ^ 2 / ‖x‖ := hb.2.trans_eq (mul_one _)
      _ = (1 / ‖x‖) * ‖δ • v + t • w‖ ^ 2 := by ring
      _ ≤ (1 / ‖x‖) * (‖v‖ * |δ| + ‖w‖ * |t|) ^ 2 := by gcongr
  obtain ⟨t_choice, ht_zero, ht_bigO⟩ :=
    quad_root_exists_isBigO hf_cont hw_sq_pos (half_pos hx_pos) (by positivity)
      (norm_nonneg v) (norm_nonneg w) hf_approx
  refine ⟨fun δ => parabolaTwoStepEndpoint F n P₁ δ + t_choice δ • w, ?_, ?_⟩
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

/-- **Reflective property of the parabola** (Raizada `arXiv:2301.03695v2`): at any point `P₁` on
a parabola with focus `F` and directrix inward unit normal `n` (`‖n‖ = 1`, `P₁ ≠ F`), let
`v = -n - unitDir F P₁` be the limiting secant/tangent direction `(P₂(δ) - P₁) / δ`, and let
`T₁ = P₁ - v` and `T₂ = P₁ + v` lie on opposite sides of `P₁` along the tangent line. Then:
1. `D_par(δ) → P₁` and `δ⁻¹ • (P₂_exactAim(δ) - P₁) → v` as `δ → 0`.
2. `v` is orthogonal to the parabola gradient `unitDir F P₁ - n`.
3. The incoming ray perpendicular to the directrix (entering `P₁` from direction `P₁ + n`) makes
   the same angle with the tangent as the reflected ray toward the focus `F`:
   `∠ (P₁ + n) P₁ T₁ = ∠ F P₁ T₂`. -/
theorem parabola_reflective_property {F n P₁ : V} (hn : ‖n‖ = 1) (hF : P₁ ≠ F) :
    let u : V := unitDir F P₁
    let v : V := -n - u
    let T₁ : V := P₁ - v
    let T₂ : V := P₁ + v
    Filter.Tendsto (parabolaTwoStepApex n P₁) (nhds 0) (nhds P₁) ∧
      Filter.Tendsto (fun δ : ℝ => δ⁻¹ • (parabolaExactAimEndpoint F n P₁ δ - P₁))
        (nhdsWithin 0 {0}ᶜ) (nhds v) ∧
      ⟪u - n, v⟫ = 0 ∧
      ∠ (P₁ + n) P₁ T₁ = ∠ F P₁ T₂ := by
  intro u v T₁ T₂
  have hu_norm : ‖u‖ = 1 := norm_unitDir hF.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_eq : parabolaTwoStepApex n P₁ = fun δ : ℝ => P₁ - δ • n := by
      ext δ
      exact parabolaTwoStepApex_def n P₁ δ
    rw [h_eq]
    have h_cont : ContinuousAt (fun δ : ℝ => P₁ - δ • n) 0 := by fun_prop
    simpa only [zero_smul, sub_zero] using h_cont.tendsto
  · have h_tend_apex : Filter.Tendsto (parabolaTwoStepApex n P₁) (nhdsWithin 0 {0}ᶜ) (nhds P₁) := by
      have h_eq : parabolaTwoStepApex n P₁ = fun δ : ℝ => P₁ - δ • n := by
        ext δ
        exact parabolaTwoStepApex_def n P₁ δ
      rw [h_eq]
      have h_cont : ContinuousAt (fun δ : ℝ => P₁ - δ • n) 0 := by fun_prop
      simpa only [zero_smul, sub_zero] using h_cont.tendsto.mono_left nhdsWithin_le_nhds
    have h_tend_unit :
        Filter.Tendsto (fun δ : ℝ => unitDir F (parabolaTwoStepApex n P₁ δ))
          (nhdsWithin 0 {0}ᶜ) (nhds u) := by
      have hx : P₁ - F ≠ 0 := sub_ne_zero.mpr hF
      have h_cont_norm : ContinuousAt (fun p : V => ‖p - F‖⁻¹ • (p - F)) P₁ := by
        refine ContinuousAt.smul (ContinuousAt.inv₀ ?_ (norm_ne_zero_iff.mpr hx)) ?_
        · exact (continuous_id.sub continuous_const).norm.continuousAt
        · exact (continuous_id.sub continuous_const).continuousAt
      have h_eq_fn : (fun δ : ℝ => unitDir F (parabolaTwoStepApex n P₁ δ)) =
          fun δ : ℝ => ‖parabolaTwoStepApex n P₁ δ - F‖⁻¹ •
            (parabolaTwoStepApex n P₁ δ - F) := by
        ext δ
        exact unitDir_def F _
      rw [h_eq_fn]
      exact h_cont_norm.tendsto.comp h_tend_apex
    have h_tend_sub :
        Filter.Tendsto (fun δ : ℝ => -n - unitDir F (parabolaTwoStepApex n P₁ δ))
          (nhdsWithin 0 {0}ᶜ) (nhds (-n - u)) :=
      tendsto_const_nhds.sub h_tend_unit
    refine h_tend_sub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := hδ
    rw [parabolaExactAimEndpoint_def, parabolaTwoStepApex_def]
    calc
      -n - unitDir F (P₁ - δ • n)
        = (δ⁻¹ * δ) • (-n - unitDir F (P₁ - δ • n)) := by
            rw [inv_mul_cancel₀ hδ0, one_smul]
      _ = δ⁻¹ • ((P₁ - δ • n - δ • unitDir F (P₁ - δ • n)) - P₁) := by
            rw [← smul_smul]
            congr 1
            module
  · simp only [v, inner_sub_left, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq,
      hu_norm, hn, real_inner_comm n u]
    ring
  · have h_ang1 : ∠ (P₁ + n) P₁ T₁ = InnerProductGeometry.angle n (-v) := by
      simp only [EuclideanGeometry.angle, T₁, vsub_eq_sub, add_sub_cancel_left]
      congr 1
      abel
    have h_ang2 : ∠ F P₁ T₂ = InnerProductGeometry.angle (-u) v := by
      simp only [EuclideanGeometry.angle, T₂, vsub_eq_sub]
      have h_FP : F - P₁ = ‖P₁ - F‖ • (-u) := by
        have h_pos : ‖P₁ - F‖ • u = P₁ - F := smul_unitDir hF.symm
        rw [smul_neg, h_pos]
        abel
      have h_TP : P₁ + v - P₁ = v := by abel
      have h_nz : 0 < ‖P₁ - F‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF)
      rw [h_FP, h_TP, InnerProductGeometry.angle_smul_left_of_pos (-u) v h_nz]
    rw [h_ang1, h_ang2]
    refine Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
        InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ ?_
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    have h_norm_neg_u : ‖-u‖ = 1 := by rw [norm_neg, hu_norm]
    have h_norm_neg_v : ‖-v‖ = ‖v‖ := norm_neg v
    have h_in_eq : ⟪n, -v⟫ = ⟪-u, v⟫ := by
      simp only [inner_neg_right, inner_neg_left, v, inner_sub_right, inner_neg_right,
        real_inner_self_eq_norm_sq, hu_norm, hn, one_pow, real_inner_comm n u]
      ring
    rw [hn, h_norm_neg_u, h_norm_neg_v, h_in_eq]

/-- Limit-of-isosceles-angles formulation for the parabola: for every `δ`, the four angles of the
isosceles triangle `P₁ D_par(δ) P₂(δ)` are equal, and as `δ → 0⁺`, the two base angles converge
to `∠ (P₁ + n) P₁ (P₁ - v)` and `∠ F P₁ (P₁ + v)`. -/
theorem parabola_isosceles_angles_tendsto {F n P₁ : V} (hn : ‖n‖ = 1) (hF : P₁ ≠ F) :
    let u : V := unitDir F P₁
    let v : V := -n - u
    (∀ δ : ℝ,
      let D := parabolaTwoStepApex n P₁ δ
      let P₂ := parabolaTwoStepEndpoint F n P₁ δ
      ∠ (D + (P₁ - P₂)) D P₁ = ∠ D P₁ P₂ ∧
        ∠ D P₁ P₂ = ∠ D P₂ P₁ ∧
        ∠ D P₂ P₁ = ∠ (D + (P₂ - P₁)) D P₂) ∧
      Filter.Tendsto
        (fun δ : ℝ => ∠ (parabolaTwoStepApex n P₁ δ) P₁ (parabolaTwoStepEndpoint F n P₁ δ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∠ (P₁ + n) P₁ (P₁ - v))) ∧
      Filter.Tendsto
        (fun δ : ℝ => ∠ (parabolaTwoStepApex n P₁ δ) (parabolaTwoStepEndpoint F n P₁ δ) P₁)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∠ F P₁ (P₁ + v))) := by
  intro u v
  refine ⟨fun δ => isosceles_four_angles_eq (parabola_two_step_isosceles hn hF δ).2.2, ?_, ?_⟩
  · have h_eq_on : ∀ δ > (0 : ℝ),
        ∠ (parabolaTwoStepApex n P₁ δ) P₁ (parabolaTwoStepEndpoint F n P₁ δ) =
          ∠ (P₁ + n) P₁ (P₁ - v) := by
      intro δ hδ
      have h_ang_lhs :
          ∠ (parabolaTwoStepApex n P₁ δ) P₁ (parabolaTwoStepEndpoint F n P₁ δ) =
            InnerProductGeometry.angle (-n) v := by
        simp only [EuclideanGeometry.angle, parabolaTwoStepApex_def, parabolaTwoStepEndpoint_def,
          vsub_eq_sub, add_sub_cancel_left]
        have h1 : P₁ - δ • n - P₁ = δ • (-n) := by module
        rw [h1, InnerProductGeometry.angle_smul_left_of_pos (-n) (δ • v) hδ,
          InnerProductGeometry.angle_smul_right_of_pos (-n) v hδ]
      have h_ang_rhs : ∠ (P₁ + n) P₁ (P₁ - v) = InnerProductGeometry.angle (-n) v := by
        simp only [EuclideanGeometry.angle, vsub_eq_sub, add_sub_cancel_left]
        have h2 : P₁ - v - P₁ = -v := by abel
        rw [h2, ← InnerProductGeometry.angle_neg_neg (-n) v, neg_neg]
      exact h_ang_lhs.trans h_ang_rhs.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (h_eq_on δ hδ).symm
  · have h_eq_on : ∀ δ > (0 : ℝ),
        ∠ (parabolaTwoStepApex n P₁ δ) (parabolaTwoStepEndpoint F n P₁ δ) P₁ =
          ∠ F P₁ (P₁ + v) := by
      intro δ hδ
      have h_ang_lhs :
          ∠ (parabolaTwoStepApex n P₁ δ) (parabolaTwoStepEndpoint F n P₁ δ) P₁ =
            InnerProductGeometry.angle u (-v) := by
        simp only [EuclideanGeometry.angle, parabolaTwoStepApex_def, parabolaTwoStepEndpoint_def,
          vsub_eq_sub]
        have h1 : (P₁ - δ • n) - (P₁ + δ • v) = δ • u := by
          simp only [v]
          module
        have h2 : P₁ - (P₁ + δ • v) = δ • (-v) := by module
        rw [h1, h2, InnerProductGeometry.angle_smul_left_of_pos u (δ • (-v)) hδ,
          InnerProductGeometry.angle_smul_right_of_pos u (-v) hδ]
      have h_ang_rhs : ∠ F P₁ (P₁ + v) = InnerProductGeometry.angle u (-v) := by
        simp only [EuclideanGeometry.angle, vsub_eq_sub]
        have h_FP : F - P₁ = ‖P₁ - F‖ • (-u) := by
          have h_pos : ‖P₁ - F‖ • u = P₁ - F := smul_unitDir hF.symm
          rw [smul_neg, h_pos]
          abel
        have h_add : P₁ + v - P₁ = v := by abel
        have h_nz : 0 < ‖P₁ - F‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hF)
        rw [h_FP, h_add, InnerProductGeometry.angle_smul_left_of_pos (-u) v h_nz,
          ← InnerProductGeometry.angle_neg_neg (-u) v, neg_neg]
      exact h_ang_lhs.trans h_ang_rhs.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (h_eq_on δ hδ).symm

end ParabolaReflection

end Papers.arxiv_2301_03695
