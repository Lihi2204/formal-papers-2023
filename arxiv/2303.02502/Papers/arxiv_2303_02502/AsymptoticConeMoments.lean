module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalPointwise
public import Papers.arxiv_2303_02502.ScalarInequalities

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Directional Moments, Hessian Identities, and Quadratic-Cone Integral Bridges

Directional gradient moment bounds on balls and principal-value annuli, exact Hessian-weighted
integral identities recovering `classicalPLaplacian`, non-singular quadratic-cone geometry,
equatorial spherical-cap bounds via the squared-coordinate Beta law, polar singular-kernel
bounds on cone complements, pointwise-to-integral error bridges, and fourth-order Euclidean
Taylor decompositions over any finite-dimensional real inner product space `E`.

## Main declarations

* `pv_setAverage_grad_direction_rpow_le`,
  `pv_integral_grad_direction_rpow_div_norm_le`: directional gradient integral bounds
  on balls and principal-value annuli.
* `integral_ball_hessian_div_norm_eq_classicalPLaplacian`,
  `tendsto_annulus_hessian_div_norm_eq_classicalPLaplacian`,
  `asympExpPLapConst_mul_sphere_hessian_div_eq_classicalPLaplacian`,
  `asympExpPLapBall_hessian_div_rpow_eq_classicalPLaplacian`,
  `hessian_pv_and_meanValue_eq_classicalPLaplacian`: exact Hessian-weighted integral
  identities recovering `classicalPLaplacian`.
* `gradQuadCone`, `sphereCapConst`,
  `measureReal_uniformSphereMeasure_abs_inner_le`,
  `measureReal_uniformSphereMeasure_notMem_gradQuadCone_le`,
  `coneComplBallConst`,
  `integral_norm_rpow_ball_sdiff_gradQuadCone_le`,
  `integral_norm_rpow_div_ball_sdiff_gradQuadCone_le`,
  `setAverage_norm_rpow_ball_sdiff_gradQuadCone_le`: non-singular quadratic cone,
  unit-sphere equatorial cap bound via the squared-coordinate Beta law, and polar singular-kernel
  estimates on `ball 0 r \ gradQuadCone K₀ v`.
* `integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn`,
  `integrable_sphere_pLaplaceVec_sub_of_isBoundedContDiffOn`,
  `integral_annulus_pLaplaceVec_div_norm_eq_half_symm`,
  `integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise`,
  `asympExpPLap_sub_classicalPLaplacian_le_of_pointwise`,
  `fourthOrderTaylor_bounds`: reusable `C_b^1` integrability, annulus symmetrization,
  pointwise-to-nonlocal/local error bridges, and fourth-order Euclidean Taylor bounds.
* `witness_mem_gradQuadCone_euclideanFinTwo`,
  `witness_notMem_gradQuadCone_euclideanFinTwo`,
  `exists_mem_gradQuadCone_of_ne_zero`: `[Nontrivial]` witnesses for `gradQuadCone`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  * Eq. (3.1) (line 576), Lemma 3.1 / Eq. (3.2) (lines 600–609):
    `pv_setAverage_grad_direction_rpow_le`,
    `pv_integral_grad_direction_rpow_div_norm_le`,
    `integral_annulus_pLaplaceVec_div_norm_eq_half_symm`.
  * Lemma 3.2 / Eqs. (3.3)–(3.4) (lines 638–651):
    `integral_ball_hessian_div_norm_eq_classicalPLaplacian`,
    `tendsto_annulus_hessian_div_norm_eq_classicalPLaplacian`,
    `asympExpPLapConst_mul_sphere_hessian_div_eq_classicalPLaplacian`,
    `asympExpPLapBall_hessian_div_rpow_eq_classicalPLaplacian`,
    `hessian_pv_and_meanValue_eq_classicalPLaplacian`.
  * Quadratic-cone complement geometry and integral bridges underlying Lemma 3.3 (lines 696–701)
    and Theorem 3.7 (lines 903–913):
    `gradQuadCone`, `measureReal_uniformSphereMeasure_abs_inner_le`,
    `integral_norm_rpow_ball_sdiff_gradQuadCone_le`,
    `integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise`,
    `asympExpPLap_sub_classicalPLaplacian_le_of_pointwise`,
    `fourthOrderTaylor_bounds`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Gradient InnerProductSpace Real Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Directional Gradient Integral Estimates -/

section DirectionalGradientEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Directional gradient moment bound on balls and principal-value annuli: for `1 ≤ dim E` and
`-1 < α`, there exists `γ > 0` depending only on `(E, α)` such that whenever `α ≤ 0 → ∇ φ x ≠ 0`
and `0 < r`, the normalized directional power `y ↦ |⟪∇ φ x, ‖y‖⁻¹ • y⟫|^α` is integrable on
`ball 0 r`, its annulus averages over `ball 0 r \ ball 0 ε` converge as `ε → 0⁺` to the ball
average, and that ball average is at most `γ * ‖∇ φ x‖ ^ α`. -/
theorem pv_setAverage_grad_direction_rpow_le (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ}
    (hα : -1 < α) :
    ∃ γ > 0, ∀ (φ : E → ℝ) (x : E), (α ≤ 0 → ∇ φ x ≠ 0) → ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun y : E ↦ |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α) (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
            ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε, |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α)
          (𝓝[>] 0) (𝓝 (⨍ y in Metric.ball (0 : E) r, |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α)) ∧
        (⨍ y in Metric.ball (0 : E) r, |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α) ≤ γ * ‖∇ φ x‖ ^ α := by
  refine ⟨unitSphereProjMoment E α, unitSphereProjMoment_pos hd hα, fun φ x hgrad r hr ↦ ?_⟩
  refine ⟨integrableOn_ball_abs_inner_direction_rpow hd hα hgrad hr, ?_, ?_⟩
  · rw [setAverage_ball_abs_inner_gradient_direction_rpow hd φ hα hgrad hr]
    exact tendsto_setAverage_annulus_abs_inner_direction_rpow hd hα hgrad hr
  · exact (setAverage_ball_abs_inner_gradient_direction_rpow hd φ hα hgrad hr).le

/-- Fractional-kernel directional gradient moment bound on balls and principal-value annuli: for
`1 ≤ dim E`, `s < 1`, `0 < p`, and `-1 < α`, there exists `γ > 0` depending only on `(s, p, E, α)`
such that whenever `α ≤ 0 → ∇ φ x ≠ 0` and `0 < r`, the singular directional kernel
`y ↦ |⟪∇ φ x, ‖y‖⁻¹ • y⟫|^α / ‖y‖^{d - (1 - s) p}` is integrable on `ball 0 r`, its annulus
integrals converge as `ε → 0⁺` to the ball integral, and that integral is bounded by
`γ * ‖∇ φ x‖ ^ α * r ^ ((1 - s) * p)`. -/
theorem pv_integral_grad_direction_rpow_div_norm_le (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 0 < p) {α : ℝ} (hα : -1 < α) :
    ∃ γ > 0, ∀ (φ : E → ℝ) (x : E), (α ≤ 0 → ∇ φ x ≠ 0) → ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun y : E ↦
          |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
        (Metric.ball (0 : E) r) volume ∧
        Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
            |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
          (𝓝[>] 0)
          (𝓝 (∫ y in Metric.ball (0 : E) r,
            |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
        (∫ y in Metric.ball (0 : E) r,
            |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) ≤
          γ * ‖∇ φ x‖ ^ α * r ^ ((1 - s) * p) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hsig : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
  have hmom : 0 < unitSphereProjMoment E α := unitSphereProjMoment_pos hd hα
  refine ⟨((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α) /
      ((1 - s) * p), by positivity, fun φ x hgrad r hr ↦ ?_⟩
  refine ⟨integrableOn_ball_abs_inner_direction_rpow_div_norm hd hs₁ hp hα hgrad hr, ?_, ?_⟩
  · rw [integral_ball_abs_inner_gradient_direction_rpow_div_norm hd hs₁ hp φ hα hgrad hr]
    exact tendsto_integral_annulus_abs_inner_direction_rpow_div_norm hd hs₁ hp hα hgrad hr
  · exact (integral_ball_abs_inner_gradient_direction_rpow_div_norm hd hs₁ hp φ hα hgrad hr).le

end DirectionalGradientEstimates

/-! ### Section 2: Hessian-Weighted Integral Identities for `classicalPLaplacian` -/

section HessianIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Unscaled nonlocal ball Hessian identity: on `ball 0 r` (`0 < r`), the fractional singular
integral of `(p - 1) |⟪∇ φ x, y⟫|^{p - 2} ⟪D²φ(x) y, y⟫ / ‖y‖^{d + s p}` equals
`(asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s))`. -/
theorem integral_ball_hessian_div_norm_eq_classicalPLaplacian (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (φ : E → ℝ) (x : E) (hgrad : p < 2 → ∇ φ x ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    (∫ y in Metric.ball (0 : E) r,
        (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) =
      (asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s)) := by
  have ha : asympExpFracPLapConst s p E ≠ 0 :=
    (asympExpFracPLapConst_pos hd hs₁ (zero_lt_one.trans hp)).ne'
  have h := asympExpFracPLapConst_mul_integral_ball_hessian_eq_classicalPLaplacian
    hd hs₁ hp φ x hgrad hr
  calc ∫ y in Metric.ball (0 : E) r,
        (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)
      = (asympExpFracPLapConst s p E)⁻¹ * (asympExpFracPLapConst s p E *
          ∫ y in Metric.ball (0 : E) r,
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
              ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = (asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s)) := by
        rw [h, mul_assoc]

/-- Unscaled principal-value annulus limit for the nonlocal Hessian integral on
`ball 0 r \ ball 0 ε` as `ε → 0⁺`. -/
theorem tendsto_annulus_hessian_div_norm_eq_classicalPLaplacian (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (φ : E → ℝ) (x : E) (hgrad : p < 2 → ∇ φ x ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
        (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0)
      (𝓝 ((asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s)))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have ht := tendsto_integral_annulus_of_integrableOn
    (integrableOn_ball_pLaplace_hessian_div_norm hd hs₁ hp (∇ φ x)
      (hessianOperator φ x) hgrad hr)
  rwa [integral_ball_hessian_div_norm_eq_classicalPLaplacian hd hs₁ hp φ x hgrad hr] at ht

/-- Scale-normalized spherical Hessian identity recovering `classicalPLaplacian p φ x` for any
`0 < r`. -/
theorem asympExpPLapConst_mul_sphere_hessian_div_eq_classicalPLaplacian
    (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p) (φ : E → ℝ) (x : E)
    (hgrad : p < 2 → ∇ φ x ≠ 0) {r : ℝ} (hr : 0 < r) :
    asympExpPLapConst p E * (∫ u : Metric.sphere (0 : E) 1,
        (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p
      ∂uniformSphereMeasure E) = classicalPLaplacian p φ x := by
  have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr p).ne'
  have hpt : (fun u : Metric.sphere (0 : E) 1 ↦
        (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p) =
      fun u : Metric.sphere (0 : E) 1 ↦ (r ^ p)⁻¹ *
        ((p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ) := by
    ext u
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  rw [hpt, integral_const_mul, mul_left_comm,
    asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian_eq_classicalPLaplacian
      hd hp φ x hgrad hr.le]
  field_simp [hrp]

/-- Scale-normalized ball-average Hessian identity recovering `classicalPLaplacian p φ x` for any
`0 < r`. -/
theorem asympExpPLapBall_hessian_div_rpow_eq_classicalPLaplacian (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 1 < p) (φ : E → ℝ) (x : E) (hgrad : p < 2 → ∇ φ x ≠ 0) {r : ℝ} (hr : 0 < r) :
    (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
        ((Module.finrank ℝ E : ℝ) * r ^ p)) *
      (⨍ y in Metric.ball (0 : E) r,
        (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ) =
      classicalPLaplacian p φ x := by
  have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr p).ne'
  have h := asympExpPLapBall_hessian_eq_classicalPLaplacian hd hp φ x hgrad hr
  calc (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
          ((Module.finrank ℝ E : ℝ) * r ^ p)) *
        (⨍ y in Metric.ball (0 : E) r,
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ)
      = (r ^ p)⁻¹ * ((((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
            (Module.finrank ℝ E : ℝ)) *
          ⨍ y in Metric.ball (0 : E) r,
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ) := by
        rw [div_mul_eq_div_div, div_eq_inv_mul (a := _ / _), mul_assoc]
    _ = classicalPLaplacian p φ x := by rw [h]; field_simp [hrp]

/-- Combined nonlocal principal-value and local sphere/ball Hessian identities for
`classicalPLaplacian`: for `1 ≤ dim E`, `s < 1`, `1 < p`, `0 < r`, and `p < 2 → ∇ φ x ≠ 0`,
both the principal-value annulus limit and Lebesgue ball integral (scaled by
`asympExpFracPLapConst s p E`) equal `classicalPLaplacian p φ x * r ^ (p * (1 - s))`, while both
the spherical and ball averages (scaled by `asympExpPLapConst p E`) equal
`classicalPLaplacian p φ x * r ^ p`. -/
theorem hessian_pv_and_meanValue_eq_classicalPLaplacian (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (φ : E → ℝ) (x : E) (hgrad : p < 2 → ∇ φ x ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ asympExpFracPLapConst s p E *
        ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
            ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 (classicalPLaplacian p φ x * r ^ (p * (1 - s)))) ∧
      asympExpFracPLapConst s p E * (∫ y in Metric.ball (0 : E) r,
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
            ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) =
        classicalPLaplacian p φ x * r ^ (p * (1 - s)) ∧
      asympExpPLapConst p E * (∫ u : Metric.sphere (0 : E) 1,
          (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ
        ∂uniformSphereMeasure E) = classicalPLaplacian p φ x * r ^ p ∧
      (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) / (Module.finrank ℝ E : ℝ)) *
          (⨍ y in Metric.ball (0 : E) r,
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ) =
        classicalPLaplacian p φ x * r ^ p :=
  ⟨tendsto_asympExpFracPLapConst_mul_integral_annulus_hessian_eq_classicalPLaplacian
      hd hs₁ hp φ x hgrad hr,
    asympExpFracPLapConst_mul_integral_ball_hessian_eq_classicalPLaplacian
      hd hs₁ hp φ x hgrad hr,
    asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian_eq_classicalPLaplacian
      hd hp φ x hgrad hr.le,
    asympExpPLapBall_hessian_eq_classicalPLaplacian hd hp φ x hgrad hr⟩

end HessianIdentities

/-! ### Section 3: Non-Singular Quadratic Cone, Spherical Cap, and Polar Complement Bounds -/

section ConeDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The non-singular quadratic region `{y ∈ E : K₀ ‖y‖² < |⟪v, y⟫|}` outside which the directional
derivative along `v` dominates quadratic Taylor remainders of scale `K₀`. -/
def gradQuadCone (K₀ : ℝ) (v : E) : Set E :=
  {y : E | K₀ * ‖y‖ ^ 2 < |⟪v, y⟫_ℝ|}

/-- Unfolding lemma for `gradQuadCone`. -/
theorem gradQuadCone_def (K₀ : ℝ) (v : E) :
    gradQuadCone K₀ v = {y : E | K₀ * ‖y‖ ^ 2 < |⟪v, y⟫_ℝ|} := by rfl

/-- Membership characterization of `gradQuadCone`. -/
@[simp, grind =]
theorem mem_gradQuadCone_iff {K₀ : ℝ} {v y : E} :
    y ∈ gradQuadCone K₀ v ↔ K₀ * ‖y‖ ^ 2 < |⟪v, y⟫_ℝ| := by rfl

/-- The origin never belongs to `gradQuadCone K₀ v`. -/
theorem zero_notMem_gradQuadCone (K₀ : ℝ) (v : E) : (0 : E) ∉ gradQuadCone K₀ v := by
  simp [gradQuadCone_def]

/-- Every element of `gradQuadCone K₀ v` is nonzero. -/
theorem ne_zero_of_mem_gradQuadCone {K₀ : ℝ} {v y : E} (hy : y ∈ gradQuadCone K₀ v) : y ≠ 0 :=
  fun h ↦ zero_notMem_gradQuadCone K₀ v (h ▸ hy)

/-- For `0 ≤ K₀`, every `y ∈ gradQuadCone K₀ v` has nonzero inner product with `v`. -/
theorem inner_ne_zero_of_mem_gradQuadCone {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {v y : E}
    (hy : y ∈ gradQuadCone K₀ v) : ⟪v, y⟫_ℝ ≠ 0 := by
  rw [mem_gradQuadCone_iff] at hy
  exact abs_pos.mp ((mul_nonneg hK₀ (sq_nonneg ‖y‖)).trans_lt hy)

/-- Symmetry of `gradQuadCone K₀ v` under negation `y ↦ -y`. -/
theorem neg_mem_gradQuadCone_iff {K₀ : ℝ} {v y : E} :
    -y ∈ gradQuadCone K₀ v ↔ y ∈ gradQuadCone K₀ v := by
  simp [gradQuadCone_def]

/-- Invariance of `gradQuadCone K₀ v` under negating the direction `v`. -/
@[simp]
theorem gradQuadCone_neg_right (K₀ : ℝ) (v : E) :
    gradQuadCone K₀ (-v) = gradQuadCone K₀ v := by
  ext y; simp [gradQuadCone_def]

/-- For `0 ≤ K₀`, `gradQuadCone K₀ 0` is empty. -/
@[simp]
theorem gradQuadCone_zero_right {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    gradQuadCone K₀ (0 : E) = ∅ := by
  ext y
  simp only [mem_gradQuadCone_iff, inner_zero_left, abs_zero, mem_empty_iff_false, iff_false,
    not_lt]
  exact mul_nonneg hK₀ (sq_nonneg ‖y‖)

/-- Antitonicity of `gradQuadCone K₀ v` in the curvature scale `K₀`. -/
theorem gradQuadCone_anti_left {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) (v : E) :
    gradQuadCone K₂ v ⊆ gradQuadCone K₁ v := fun y hy ↦
  (mul_le_mul_of_nonneg_right hK (sq_nonneg ‖y‖)).trans_lt hy

/-- Positive scalar radial rescaling characterization of `gradQuadCone K₀ v`. -/
theorem smul_mem_gradQuadCone_iff {K₀ r : ℝ} (hr : 0 < r) {v u : E} :
    r • u ∈ gradQuadCone K₀ v ↔ K₀ * r * ‖u‖ ^ 2 < |⟪v, u⟫_ℝ| := by
  rw [mem_gradQuadCone_iff, norm_smul, Real.norm_of_nonneg hr.le, real_inner_smul_right,
    abs_mul, abs_of_nonneg hr.le,
    show K₀ * (r * ‖u‖) ^ 2 = r * (K₀ * r * ‖u‖ ^ 2) by ring]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hr.le, fun h ↦ mul_lt_mul_of_pos_left h hr⟩

/-- Openness of `gradQuadCone K₀ v`. -/
theorem isOpen_gradQuadCone (K₀ : ℝ) (v : E) : IsOpen (gradQuadCone K₀ v) :=
  isOpen_lt (continuous_const.mul (continuous_norm.pow 2))
    (continuous_const.inner continuous_id).abs

/-- Unit-sphere radial slice characterization of the complement of `gradQuadCone K₀ v`. -/
theorem smul_sphere_notMem_gradQuadCone_iff {K₀ r : ℝ} (hr : 0 < r) {v : E}
    (u : Metric.sphere (0 : E) 1) :
    r • (u : E) ∉ gradQuadCone K₀ v ↔ |⟪v, (u : E)⟫_ℝ| ≤ K₀ * r := by
  rw [smul_mem_gradQuadCone_iff hr, norm_eq_of_mem_sphere u, one_pow, mul_one, not_lt]

end ConeDefs

section ConeComplementBounds

/-- Explicit dimension-only constant bounding the `uniformSphereMeasure E` mass of an equatorial
cap `{u ∈ S^{d-1} : |⟪v, u⟫| ≤ η ‖v‖}` for `0 ≤ η ≤ 1 / √2`. -/
def sphereCapConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  if 2 ≤ Module.finrank ℝ E then
    2 * Real.sqrt 2 / ProbabilityTheory.beta (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)
  else 1

/-- Unfolding lemma for `sphereCapConst`. -/
theorem sphereCapConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    sphereCapConst E =
      if 2 ≤ Module.finrank ℝ E then
        2 * Real.sqrt 2 / ProbabilityTheory.beta (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2)
      else 1 := by rfl

/-- Positivity of `sphereCapConst E`. -/
theorem sphereCapConst_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    0 < sphereCapConst E := by
  rw [sphereCapConst_def]
  split_ifs with hd2
  · have hd2' : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_le.mpr hd2
    have hb : 0 < ProbabilityTheory.beta (1 / 2) (((Module.finrank ℝ E : ℝ) - 1) / 2) :=
      ProbabilityTheory.beta_pos (by norm_num) (by linarith)
    positivity
  · exact one_pos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma one_sub_rpow_le_sqrt_two {b x : ℝ} (hb : (1 / 2 : ℝ) ≤ b) (hx0 : 0 ≤ x)
    (hxhalf : x ≤ 1 / 2) : (1 - x) ^ (b - 1) ≤ Real.sqrt 2 := by
  have h1x_half : 1 / 2 ≤ 1 - x := by linarith
  have h1x_one : 1 - x ≤ 1 := by linarith
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  by_cases hb1 : 0 ≤ b - 1
  · exact (Real.rpow_le_one (by linarith) h1x_one hb1).trans h1_le_sqrt2
  · push Not at hb1
    calc (1 - x) ^ (b - 1) ≤ (1 / 2 : ℝ) ^ (b - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) h1x_half hb1.le
      _ = (2 : ℝ) ^ (1 - b) := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm

/-- Equatorial spherical-cap bound: for `1 ≤ dim E`, `v ≠ 0`, and `0 ≤ η ≤ 1 / √2`, the
`uniformSphereMeasure E` mass of `{u ∈ S^{d-1} : |⟪v, u⟫| ≤ η ‖v‖}` is at most
`sphereCapConst E * η`. -/
theorem measureReal_uniformSphereMeasure_abs_inner_le (hd : 1 ≤ Module.finrank ℝ E)
    {v : E} (hv : v ≠ 0) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / Real.sqrt 2) :
    (uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| ≤ η * ‖v‖} ≤
      sphereCapConst E * η := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hvn.ne']
  have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hvn.ne']
  have hset_e : {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| ≤ η * ‖v‖} =
      {u : Metric.sphere (0 : E) 1 | |⟪e, (u : E)⟫_ℝ| ≤ η} := by
    ext u
    change |⟪v, (u : E)⟫_ℝ| ≤ η * ‖v‖ ↔ |⟪e, (u : E)⟫_ℝ| ≤ η
    nth_rw 1 [hv_eq]
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg hvn.le, mul_comm η ‖v‖]
    exact mul_le_mul_iff_right₀ hvn
  have hsqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hη_lt_one : η < 1 := hη.trans_lt ((div_lt_one (zero_lt_one.trans hsqrt2_gt_one)).mpr
    hsqrt2_gt_one)
  rcases lt_or_eq_of_le hd with hd2 | hd1
  · have hd2_le : 2 ≤ Module.finrank ℝ E := hd2
    rw [sphereCapConst_def, ite_eq_left hd2_le, hset_e]
    let b : ℝ := ((Module.finrank ℝ E : ℝ) - 1) / 2
    have hd2_real : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_le.mpr hd2_le
    have hb_half : (1 / 2 : ℝ) ≤ b := by dsimp [b]; linarith
    have hb_pos : 0 < b := lt_of_lt_of_le (by norm_num) hb_half
    let φ : Metric.sphere (0 : E) 1 → ℝ := fun u ↦ ⟪e, (u : E)⟫_ℝ ^ 2
    have hφ_meas : Measurable φ := by fun_prop
    have hpre : {u : Metric.sphere (0 : E) 1 | |⟪e, (u : E)⟫_ℝ| ≤ η} = φ ⁻¹' Iic (η ^ 2) := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iic, φ]
      rw [sq_le_sq, abs_of_nonneg hη0]
    have hmap : (uniformSphereMeasure E).map φ = betaMeasure (1 / 2) b := by
      simpa [φ, he] using TauCeti.Probability.map_sq_inner_uniformSphereMeasure hd2_le e
    have hmeas_eq : (uniformSphereMeasure E).real (φ ⁻¹' Iic (η ^ 2)) =
        (betaMeasure (1 / 2) b).real (Iic (η ^ 2)) := by
      rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hφ_meas measurableSet_Iic]
    rw [hpre, hmeas_eq, ← integral_indicator_one measurableSet_Iic,
      TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (by norm_num) hb_pos]
    simp only [smul_eq_mul]
    have hη2_le_half : η ^ 2 ≤ 1 / 2 := by
      have hsq : η ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hη0 hη 2
      simpa [div_pow] using hsq
    have hind_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
        (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (b - 1)) * (Iic (η ^ 2)).indicator 1 x =
          (Iic (η ^ 2)).indicator (fun t ↦ t ^ (-1 / 2 : ℝ) * (1 - t) ^ (b - 1)) x := by
      intro x _
      by_cases hx : x ∈ Iic (η ^ 2)
      · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, mul_one,
          show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    have hinter : Ioo (0 : ℝ) 1 ∩ Iic (η ^ 2) = Ioc (0 : ℝ) (η ^ 2) := by
      ext x
      simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by linarith⟩, h.2⟩⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hind_eq,
      setIntegral_indicator measurableSet_Iic, hinter, integral_Ioc_eq_integral_Ioo]
    rcases eq_or_lt_of_le hη0 with rfl | hη_pos
    · simp
    · have hη2_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
      have hint_upper : IntegrableOn (fun t : ℝ ↦ Real.sqrt 2 * t ^ (-1 / 2 : ℝ))
          (Ioo (0 : ℝ) (η ^ 2)) :=
        ((intervalIntegral.integrableOn_Ioo_rpow_iff hη2_pos).mpr (by norm_num)).const_mul _
      have hint_lower : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * (1 - t) ^ (b - 1))
          (Ioo (0 : ℝ) (η ^ 2)) := by
        refine hint_upper.mono'
          (by fun_prop : Measurable fun t : ℝ ↦
            t ^ (-1 / 2 : ℝ) * (1 - t) ^ (b - 1)).aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
        have ht_le : (1 - t) ^ (b - 1) ≤ Real.sqrt 2 :=
          one_sub_rpow_le_sqrt_two hb_half ht.1.le (ht.2.le.trans hη2_le_half)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (by linarith [ht.2]) _)), mul_comm (Real.sqrt 2)]
        exact mul_le_mul_of_nonneg_left ht_le (Real.rpow_nonneg ht.1.le _)
      have hmono : (∫ t in Ioo (0 : ℝ) (η ^ 2), t ^ (-1 / 2 : ℝ) * (1 - t) ^ (b - 1)) ≤
          ∫ t in Ioo (0 : ℝ) (η ^ 2), Real.sqrt 2 * t ^ (-1 / 2 : ℝ) :=
        setIntegral_mono_on hint_lower hint_upper measurableSet_Ioo fun t ht ↦ by
          rw [mul_comm (Real.sqrt 2)]
          exact mul_le_mul_of_nonneg_left
            (one_sub_rpow_le_sqrt_two hb_half ht.1.le (ht.2.le.trans hη2_le_half))
            (Real.rpow_nonneg ht.1.le _)
      have hval : (∫ t in Ioo (0 : ℝ) (η ^ 2), Real.sqrt 2 * t ^ (-1 / 2 : ℝ)) =
          2 * Real.sqrt 2 * η := by
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hη2_pos.le,
          integral_rpow (Or.inl (by norm_num))]
        have hexp : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
        rw [hexp, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hη0]
        ring
      have hbeta_pos : 0 < ProbabilityTheory.beta (1 / 2) b :=
        ProbabilityTheory.beta_pos (by norm_num) hb_pos
      calc (1 / ProbabilityTheory.beta (1 / 2) b) *
            ∫ t in Ioo (0 : ℝ) (η ^ 2), t ^ (-1 / 2 : ℝ) * (1 - t) ^ (b - 1)
          ≤ (1 / ProbabilityTheory.beta (1 / 2) b) * (2 * Real.sqrt 2 * η) := by
            rw [← hval]
            exact mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 2 * Real.sqrt 2 / ProbabilityTheory.beta (1 / 2) b * η := by ring
  · rw [sphereCapConst_def, ite_eq_right (by omega), hset_e]
    have hempty : {u : Metric.sphere (0 : E) 1 | |⟪e, (u : E)⟫_ℝ| ≤ η} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rcases sphere_eq_pair_of_finrank_eq_one hd1.symm he u with h | h <;>
        simpa [h, inner_neg_right, real_inner_self_eq_norm_sq, he] using hη_lt_one
    rw [hempty, measureReal_empty, one_mul]
    exact hη0

/-- Indicator-integral form of `measureReal_uniformSphereMeasure_abs_inner_le`. -/
theorem integral_indicator_abs_inner_le_uniformSphereMeasure (hd : 1 ≤ Module.finrank ℝ E)
    {v : E} (hv : v ≠ 0) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / Real.sqrt 2) :
    (∫ u : Metric.sphere (0 : E) 1,
        {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| ≤ η * ‖v‖}.indicator 1 u
      ∂uniformSphereMeasure E) ≤ sphereCapConst E * η := by
  have hmeas : MeasurableSet {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| ≤ η * ‖v‖} :=
    isClosed_le (continuous_const.inner continuous_subtype_val).abs continuous_const
      |>.measurableSet
  rw [integral_indicator_one hmeas]
  exact measureReal_uniformSphereMeasure_abs_inner_le hd hv hη0 hη

/-- Scale-`r` spherical-cap bound on the complement of `gradQuadCone K₀ v`: whenever `0 ≤ K₀`,
`0 < r`, `v ≠ 0`, and `K₀ * r ≤ ‖v‖ / √2`, the `uniformSphereMeasure E` mass of
`{u ∈ S^{d-1} : r • u ∉ gradQuadCone K₀ v}` is at most `sphereCapConst E * (K₀ / ‖v‖) * r`. -/
theorem measureReal_uniformSphereMeasure_notMem_gradQuadCone_le (hd : 1 ≤ Module.finrank ℝ E)
    {K₀ r : ℝ} (hK₀ : 0 ≤ K₀) (hr : 0 < r) {v : E} (hv : v ≠ 0)
    (hKr : K₀ * r ≤ ‖v‖ / Real.sqrt 2) :
    (uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 | r • (u : E) ∉ gradQuadCone K₀ v} ≤
      sphereCapConst E * (K₀ / ‖v‖) * r := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let η : ℝ := K₀ * r / ‖v‖
  have hη0 : 0 ≤ η := by positivity
  have hη : η ≤ 1 / Real.sqrt 2 := by
    dsimp only [η]
    exact (div_le_div_of_nonneg_right hKr hvn.le).trans_eq (by field_simp [hvn.ne'])
  have hset : {u : Metric.sphere (0 : E) 1 | r • (u : E) ∉ gradQuadCone K₀ v} =
      {u : Metric.sphere (0 : E) 1 | |⟪v, (u : E)⟫_ℝ| ≤ η * ‖v‖} := by
    ext u
    change r • (u : E) ∉ gradQuadCone K₀ v ↔ |⟪v, (u : E)⟫_ℝ| ≤ η * ‖v‖
    rw [smul_sphere_notMem_gradQuadCone_iff hr u]
    dsimp only [η]
    rw [div_mul_cancel₀ _ hvn.ne']
  rw [hset]
  exact (measureReal_uniformSphereMeasure_abs_inner_le hd hv hη0 hη).trans_eq
    (by dsimp only [η]; ring)

/-- Indicator-integral form of `measureReal_uniformSphereMeasure_notMem_gradQuadCone_le`. -/
theorem integral_indicator_notMem_gradQuadCone_uniformSphereMeasure_le
    (hd : 1 ≤ Module.finrank ℝ E) {K₀ r : ℝ} (hK₀ : 0 ≤ K₀) (hr : 0 < r) {v : E} (hv : v ≠ 0)
    (hKr : K₀ * r ≤ ‖v‖ / Real.sqrt 2) :
    (∫ u : Metric.sphere (0 : E) 1,
        {u : Metric.sphere (0 : E) 1 | r • (u : E) ∉ gradQuadCone K₀ v}.indicator 1 u
      ∂uniformSphereMeasure E) ≤ sphereCapConst E * (K₀ / ‖v‖) * r := by
  have hmeas : MeasurableSet {u : Metric.sphere (0 : E) 1 | r • (u : E) ∉ gradQuadCone K₀ v} :=
    ((isOpen_gradQuadCone K₀ v).preimage
      (continuous_const.smul continuous_subtype_val)).measurableSet.compl
  rw [integral_indicator_one hmeas]
  exact measureReal_uniformSphereMeasure_notMem_gradQuadCone_le hd hK₀ hr hv hKr

variable (E) in
/-- Explicit constant depending only on `(E, β)` in the polar norm-power integral bound over
`ball 0 r \ gradQuadCone K₀ v`. -/
def coneComplBallConst (β : ℝ) : ℝ :=
  ((volume : Measure E).toSphere.real Set.univ * sphereCapConst E) /
    ((Module.finrank ℝ E : ℝ) + 1 + β)

/-- Unfolding lemma for `coneComplBallConst`. -/
theorem coneComplBallConst_def (β : ℝ) :
    coneComplBallConst E β =
      ((volume : Measure E).toSphere.real Set.univ * sphereCapConst E) /
        ((Module.finrank ℝ E : ℝ) + 1 + β) := by rfl

/-- Positivity of `coneComplBallConst E β` for `1 ≤ dim E` and `-dim E < β`. -/
theorem coneComplBallConst_pos (hd : 1 ≤ Module.finrank ℝ E) {β : ℝ}
    (hβ : -(Module.finrank ℝ E : ℝ) < β) : 0 < coneComplBallConst E β := by
  rw [coneComplBallConst_def]
  have hsig : 0 < (volume : Measure E).toSphere.real Set.univ := toSphere_real_univ_pos hd
  have hcap : 0 < sphereCapConst E := sphereCapConst_pos E
  have hden : 0 < (Module.finrank ℝ E : ℝ) + 1 + β := by linarith
  positivity

/-- Integrability of `y ↦ ‖y‖ ^ β` on `ball 0 r \ gradQuadCone K₀ v` for `-dim E < β`. -/
theorem integrableOn_norm_rpow_ball_sdiff_gradQuadCone {β : ℝ}
    (hβ : -(Module.finrank ℝ E : ℝ) < β) (K₀ r : ℝ) (v : E) :
    IntegrableOn (fun y : E ↦ ‖y‖ ^ β)
      (Metric.ball (0 : E) r \ gradQuadCone K₀ v) volume :=
  (TauCeti.integrableOn_norm_rpow_ball hβ).mono_set Set.sdiff_subset

/-- Polar norm-power integral bound on `ball 0 r \ gradQuadCone K₀ v`: whenever `1 ≤ dim E`,
`-dim E < β`, `0 ≤ K₀`, `0 < r`, `v ≠ 0`, and `K₀ * r ≤ ‖v‖ / √2`, the integral of `‖y‖ ^ β` over
`ball 0 r \ gradQuadCone K₀ v` is bounded by
`coneComplBallConst E β * (K₀ / ‖v‖) * r ^ (dim E + 1 + β)`. -/
theorem integral_norm_rpow_ball_sdiff_gradQuadCone_le (hd : 1 ≤ Module.finrank ℝ E)
    {β : ℝ} (hβ : -(Module.finrank ℝ E : ℝ) < β) {K₀ r : ℝ} (hK₀ : 0 ≤ K₀) (hr : 0 < r)
    {v : E} (hv : v ≠ 0) (hKr : K₀ * r ≤ ‖v‖ / Real.sqrt 2) :
    (∫ y in Metric.ball (0 : E) r \ gradQuadCone K₀ v, ‖y‖ ^ β) ≤
      coneComplBallConst E β * (K₀ / ‖v‖) * r ^ ((Module.finrank ℝ E : ℝ) + 1 + β) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  set Ω : Set E := gradQuadCone K₀ v
  have hΩc : MeasurableSet Ωᶜ := (isOpen_gradQuadCone K₀ v).measurableSet.compl
  have hint : IntegrableOn (Ωᶜ.indicator fun y : E ↦ ‖y‖ ^ β) (Metric.ball (0 : E) r) volume :=
    (TauCeti.integrableOn_norm_rpow_ball hβ).indicator hΩc
  have hpolar : (∫ y in Metric.ball (0 : E) r \ Ω, ‖y‖ ^ β) =
      ∫ t in Ioo (0 : ℝ) r, t ^ (d - 1) •
        ∫ u : Metric.sphere (0 : E) 1, Ωᶜ.indicator (fun y : E ↦ ‖y‖ ^ β) (t • (u : E))
          ∂(volume : Measure E).toSphere := by
    rw [Set.sdiff_eq, ← setIntegral_indicator hΩc,
      TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint]
  rw [hpolar]
  have hsmul_meas : (volume : Measure E).toSphere =
      (volume : Measure E).toSphere Set.univ • uniformSphereMeasure E := by
    rw [uniformSphereMeasure_def, smul_smul,
      ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
        (measure_ne_top (volume : Measure E).toSphere Set.univ), one_smul]
  let σ : ℝ := (volume : Measure E).toSphere.real Set.univ
  have hσ_nonneg : 0 ≤ σ := (toSphere_real_univ_pos hd).le
  have hslice_le : ∀ t ∈ Ioo (0 : ℝ) r,
      t ^ (d - 1) • (∫ u : Metric.sphere (0 : E) 1,
          Ωᶜ.indicator (fun y : E ↦ ‖y‖ ^ β) (t • (u : E)) ∂(volume : Measure E).toSphere) ≤
        (σ * sphereCapConst E * (K₀ / ‖v‖)) * t ^ ((d : ℝ) + β) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hKt : K₀ * t ≤ ‖v‖ / Real.sqrt 2 :=
      (mul_le_mul_of_nonneg_left ht.2.le hK₀).trans hKr
    have hpt : (fun u : Metric.sphere (0 : E) 1 ↦
          Ωᶜ.indicator (fun y : E ↦ ‖y‖ ^ β) (t • (u : E))) =
        fun u : Metric.sphere (0 : E) 1 ↦ t ^ β *
          {u : Metric.sphere (0 : E) 1 | t • (u : E) ∉ Ω}.indicator 1 u := by
      ext u
      have hnorm : ‖t • (u : E)‖ = t := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg ht0.le]
      by_cases hu : t • (u : E) ∉ Ω
      · have hu1 : t • (u : E) ∈ Ωᶜ := hu
        have hu2 : u ∈ {u : Metric.sphere (0 : E) 1 | t • (u : E) ∉ Ω} := hu
        rw [indicator_of_mem hu1, indicator_of_mem hu2, hnorm, Pi.one_apply, mul_one]
      · have hu1 : t • (u : E) ∉ Ωᶜ := hu
        have hu2 : u ∉ {u : Metric.sphere (0 : E) 1 | t • (u : E) ∉ Ω} := hu
        rw [indicator_of_notMem hu1, indicator_of_notMem hu2, mul_zero]
    rw [hpt, hsmul_meas, integral_smul_measure, integral_const_mul, smul_eq_mul, smul_eq_mul,
      ← measureReal_def]
    have hcap := integral_indicator_notMem_gradQuadCone_uniformSphereMeasure_le hd hK₀ ht0 hv hKt
    have hpow : t ^ (d - 1) * (t ^ β * t) = t ^ ((d : ℝ) + β) := by
      rw [← Real.rpow_natCast t (d - 1), Nat.cast_sub hd, Nat.cast_one,
        ← Real.rpow_add_one ht0.ne' β, ← Real.rpow_add ht0]
      congr 1; ring
    calc t ^ (d - 1) * (σ * (t ^ β * ∫ u : Metric.sphere (0 : E) 1,
            {u : Metric.sphere (0 : E) 1 | t • (u : E) ∉ Ω}.indicator 1 u
            ∂uniformSphereMeasure E))
        ≤ t ^ (d - 1) * (σ * (t ^ β * (sphereCapConst E * (K₀ / ‖v‖) * t))) := by
          gcongr
      _ = (σ * sphereCapConst E * (K₀ / ‖v‖)) * (t ^ (d - 1) * (t ^ β * t)) := by ring
      _ = (σ * sphereCapConst E * (K₀ / ‖v‖)) * t ^ ((d : ℝ) + β) := by rw [hpow]
  have hint_upper : IntegrableOn
      (fun t : ℝ ↦ (σ * sphereCapConst E * (K₀ / ‖v‖)) * t ^ ((d : ℝ) + β))
      (Ioo (0 : ℝ) r) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by linarith)).const_mul _
  have hmeas_prod : Measurable fun p : ℝ × Metric.sphere (0 : E) 1 ↦
      Ωᶜ.indicator (fun y : E ↦ ‖y‖ ^ β) (p.1 • (p.2 : E)) :=
    ((measurable_norm.pow_const β).indicator hΩc).comp
      (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))
  have hint_lower : IntegrableOn (fun t : ℝ ↦ t ^ (d - 1) •
      ∫ u : Metric.sphere (0 : E) 1, Ωᶜ.indicator (fun y : E ↦ ‖y‖ ^ β) (t • (u : E))
        ∂(volume : Measure E).toSphere) (Ioo (0 : ℝ) r) := by
    have hsm : StronglyMeasurable fun t : ℝ ↦ t ^ (d - 1) •
        ∫ u : Metric.sphere (0 : E) 1, Ωᶜ.indicator (fun y : E ↦ ‖y‖ ^ β) (t • (u : E))
          ∂(volume : Measure E).toSphere :=
      (measurable_id.pow_const (d - 1)).stronglyMeasurable.smul
        hmeas_prod.stronglyMeasurable.integral_prod_right'
    refine hint_upper.mono' hsm.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    have hnn : 0 ≤ t ^ (d - 1) • ∫ u : Metric.sphere (0 : E) 1,
        Ωᶜ.indicator (fun y : E ↦ ‖y‖ ^ β) (t • (u : E)) ∂(volume : Measure E).toSphere :=
      smul_nonneg (pow_nonneg ht.1.le _) (integral_nonneg fun u ↦
        indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (norm_nonneg y) _) (t • (u : E)))
    rw [Real.norm_of_nonneg hnn]
    exact hslice_le t ht
  have hmono := setIntegral_mono_on hint_lower hint_upper measurableSet_Ioo hslice_le
  have hrad : (∫ t in Ioo (0 : ℝ) r, (σ * sphereCapConst E * (K₀ / ‖v‖)) * t ^ ((d : ℝ) + β)) =
      coneComplBallConst E β * (K₀ / ‖v‖) * r ^ ((d : ℝ) + 1 + β) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero,
      show (d : ℝ) + β + 1 = (d : ℝ) + 1 + β by ring, coneComplBallConst_def]
    dsimp only [σ, d]; ring
  exact hmono.trans_eq hrad

/-- Fractional singular-kernel bound on `ball 0 r \ gradQuadCone K₀ v`: for `-(1 - s) * p < γ`,
`∫_{B_r \ Ω} ‖y‖^γ / ‖y‖^{d - (1-s)p} ≤ C * (K₀ / ‖v‖) * r ^ (1 + γ + p(1-s))`. -/
theorem integral_norm_rpow_div_ball_sdiff_gradQuadCone_le (hd : 1 ≤ Module.finrank ℝ E)
    {s p γ : ℝ} (hγ : -((1 - s) * p) < γ) {K₀ r : ℝ} (hK₀ : 0 ≤ K₀) (hr : 0 < r)
    {v : E} (hv : v ≠ 0) (hKr : K₀ * r ≤ ‖v‖ / Real.sqrt 2) :
    (∫ y in Metric.ball (0 : E) r \ gradQuadCone K₀ v,
        ‖y‖ ^ γ / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) ≤
      coneComplBallConst E (γ - ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) *
        (K₀ / ‖v‖) * r ^ (1 + γ + p * (1 - s)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set β : ℝ := γ - ((Module.finrank ℝ E : ℝ) - (1 - s) * p)
  have hβ : -(Module.finrank ℝ E : ℝ) < β := by dsimp [β]; linarith
  have hcongr : (∫ y in Metric.ball (0 : E) r \ gradQuadCone K₀ v,
        ‖y‖ ^ γ / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) =
      ∫ y in Metric.ball (0 : E) r \ gradQuadCone K₀ v, ‖y‖ ^ β := by
    refine setIntegral_congr_ae
      (isOpen_ball.measurableSet.diff (isOpen_gradQuadCone K₀ v).measurableSet) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy _
    rw [← Real.rpow_sub (norm_pos_iff.mpr hy)]
  rw [hcongr]
  exact (integral_norm_rpow_ball_sdiff_gradQuadCone_le hd hβ hK₀ hr hv hKr).trans_eq
    (by rw [show (Module.finrank ℝ E : ℝ) + 1 + β = 1 + γ + p * (1 - s) by dsimp [β]; ring])

/-- Normalized ball-average bound on `ball 0 r \ gradQuadCone K₀ v`: for `-dim E < γ`,
`|B_r|⁻¹ ∫_{B_r \ Ω} ‖y‖^γ ≤ (dim E * sphereCapConst E / (dim E + 1 + γ)) * (K₀ / ‖v‖) * r^{1+γ}`.
-/
theorem setAverage_norm_rpow_ball_sdiff_gradQuadCone_le (hd : 1 ≤ Module.finrank ℝ E)
    {γ : ℝ} (hγ : -(Module.finrank ℝ E : ℝ) < γ) {K₀ r : ℝ} (hK₀ : 0 ≤ K₀) (hr : 0 < r)
    {v : E} (hv : v ≠ 0) (hKr : K₀ * r ≤ ‖v‖ / Real.sqrt 2) :
    ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
        (∫ y in Metric.ball (0 : E) r \ gradQuadCone K₀ v, ‖y‖ ^ γ) ≤
      (((Module.finrank ℝ E : ℝ) * sphereCapConst E) / ((Module.finrank ℝ E : ℝ) + 1 + γ)) *
        (K₀ / ‖v‖) * r ^ (1 + γ) := by
  set d : ℕ := Module.finrank ℝ E
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hvol := volume_real_ball_eq_toSphere_mul_rpow hd hr
  have hvol_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) r) := by
    rw [hvol]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos hr _) hd_pos) (toSphere_real_univ_pos hd)
  have hint_le := integral_norm_rpow_ball_sdiff_gradQuadCone_le hd hγ hK₀ hr hv hKr
  calc ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
          (∫ y in Metric.ball (0 : E) r \ gradQuadCone K₀ v, ‖y‖ ^ γ)
      ≤ ((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
          (coneComplBallConst E γ * (K₀ / ‖v‖) * r ^ ((d : ℝ) + 1 + γ)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
    _ = (((d : ℝ) * sphereCapConst E) / ((d : ℝ) + 1 + γ)) * (K₀ / ‖v‖) * r ^ (1 + γ) := by
        rw [hvol, coneComplBallConst_def]
        dsimp only [d]
        rw [show (Module.finrank ℝ E : ℝ) + 1 + γ = (Module.finrank ℝ E : ℝ) + (1 + γ) by ring,
          Real.rpow_add hr]
        have hsig : (volume : Measure E).toSphere.real Set.univ ≠ 0 :=
          (toSphere_real_univ_pos hd).ne'
        have hrd : r ^ (Module.finrank ℝ E : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
        have hden : (Module.finrank ℝ E : ℝ) + (1 + γ) ≠ 0 := by linarith
        field_simp [hd_pos.ne', hsig, hrd, hden]

end ConeComplementBounds

/-! ### Section 4: `C_b^1` Integrability and Principal-Value Annulus Symmetrization -/

section SmoothBallIntegrability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma add_mem_ball_of_half {x₀ x y : E} {R r : ℝ} (hx : x ∈ Metric.ball x₀ (R / 2))
    (hrR : r < R / 2) (hy : y ∈ Metric.closedBall (0 : E) r) : x + y ∈ Metric.ball x₀ R := by
  rw [mem_ball] at hx ⊢
  rw [mem_closedBall_zero_iff] at hy
  calc dist (x + y) x₀ ≤ dist (x + y) x + dist x x₀ := dist_triangle _ _ _
    _ = ‖y‖ + dist x x₀ := by simp [dist_eq_norm]
    _ < R / 2 + R / 2 := by linarith
    _ = R := by ring

/-- For `1 < p` and `φ ∈ C_b^1(ball x₀ R)`, `y ↦ pLaplaceVec p (φ (x + y) - φ x)` is integrable
on `ball 0 r` whenever `x ∈ ball x₀ (R / 2)` and `r < R / 2`. -/
theorem integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn {p : ℝ} (hp : 1 < p)
    {x₀ : E} {R : ℝ} {φ : E → ℝ} (hφ : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ)
    {x : E} (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hrR : r < R / 2) :
    IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.ball (0 : E) r) volume := by
  have hcont : ContinuousOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.closedBall (0 : E) r) :=
    (continuous_pLaplaceVec hp).comp_continuousOn
      ((hφ.contDiffOn.continuousOn.comp (continuousOn_const.add continuousOn_id)
        fun y hy ↦ add_mem_ball_of_half hx hrR hy).sub continuousOn_const)
  exact (hcont.integrableOn_compact (isCompact_closedBall (0 : E) r)).mono_set
    Metric.ball_subset_closedBall

/-- For `1 < p` and `φ ∈ C_b^1(ball x₀ R)`, `u ↦ pLaplaceVec p (φ (x + r • u) - φ x)` is
integrable on `uniformSphereMeasure E` whenever `x ∈ ball x₀ (R / 2)` and `0 ≤ r < R / 2`. -/
theorem integrable_sphere_pLaplaceVec_sub_of_isBoundedContDiffOn {p : ℝ} (hp : 1 < p)
    {x₀ : E} {R : ℝ} {φ : E → ℝ} (hφ : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ)
    {x : E} (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R / 2) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦
      pLaplaceVec p (φ (x + r • (u : E)) - φ x)) (uniformSphereMeasure E) := by
  have hcont : Continuous fun u : Metric.sphere (0 : E) 1 ↦
      pLaplaceVec p (φ (x + r • (u : E)) - φ x) := by
    rw [← continuousOn_univ]
    exact (continuous_pLaplaceVec hp).comp_continuousOn
      ((hφ.contDiffOn.continuousOn.comp
        (continuousOn_const.add (continuousOn_const.smul continuous_subtype_val.continuousOn))
        fun u _ ↦ add_mem_ball_of_half hx hrR (by
          rw [mem_closedBall_zero_iff]
          change ‖r • (u : E)‖ ≤ r
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0])).sub
        continuousOn_const)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Exact annulus symmetrization on `ball 0 r \ ball 0 ε` (`0 < ε`, `r < R / 2`) for
`φ ∈ C_b^1(ball x₀ R)`: the truncated fractional `p`-Laplace integral equals `(1 / 2)` times the
annulus integral of `symmSecondDiffPLap p φ x y / ‖y‖^{d - (1-s)p}`. -/
theorem integral_annulus_pLaplaceVec_div_norm_eq_half_symm {s p : ℝ} (hp : 1 < p)
    {x₀ : E} {R : ℝ} {φ : E → ℝ} (hφ : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ)
    {x : E} (hx : x ∈ Metric.ball x₀ (R / 2)) {r ε : ℝ} (hε0 : 0 < ε) (hrR : r < R / 2) :
    (∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) =
      (1 / 2) * ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
        symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  set β : ℝ := (Module.finrank ℝ E : ℝ) - (1 - s) * p
  let A : Set E := Metric.ball (0 : E) r \ Metric.ball (0 : E) ε
  let f : E → ℝ := fun y ↦ pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ α
  let g : E → ℝ := fun y ↦ symmSecondDiffPLap p φ x y / ‖y‖ ^ β
  have hA_meas : MeasurableSet A := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hint_J : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x)) A :=
    (integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ hx hrR).mono_set
      Set.sdiff_subset
  have hint_A : IntegrableOn f A := by
    have hbd : ∀ y ∈ A, ‖(‖y‖ ^ α)⁻¹‖ ≤ max (ε ^ (-α)) (r ^ (-α)) := fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)),
        ← Real.rpow_neg (norm_nonneg y)]
      have hy_ge : ε ≤ ‖y‖ := not_lt.mp (by simpa using hy.2)
      have hy_lt : ‖y‖ < r := by simpa using hy.1
      by_cases hα0 : 0 ≤ α
      · exact (Real.rpow_le_rpow_of_nonpos hε0 hy_ge (neg_nonpos.mpr hα0)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (norm_nonneg y) hy_lt.le (by linarith)).trans (le_max_right _ _)
    refine (hint_J.norm.const_mul (max (ε ^ (-α)) (r ^ (-α)))).mono'
      ((hint_J.aestronglyMeasurable.mul
        (measurable_norm.pow_const α).inv.aestronglyMeasurable.restrict).congr
        (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm))
      (ae_restrict_of_forall_mem hA_meas fun y hy ↦ ?_)
    dsimp only [f]; rw [div_eq_mul_inv, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd y hy) (norm_nonneg _)
  have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume := Measure.measurePreserving_neg _
  have hpreA : (fun y : E ↦ -y) ⁻¹' A = A := by ext y; simp [A]
  have hint_A_neg : IntegrableOn (fun y : E ↦ f (-y)) A := by
    have h := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding).mpr
      hint_A
    rwa [hpreA] at h
  have heq_neg : ∫ y in A, f y = ∫ y in A, f (-y) := by
    have h := (hmp.setIntegral_preimage_emb (MeasurableEquiv.neg E).measurableEmbedding f A).symm
    rwa [hpreA] at h
  have hsum_A : ∫ y in A, g y = (∫ y in A, f y) + ∫ y in A, f (-y) := by
    rw [← integral_add hint_A hint_A_neg]
    refine setIntegral_congr_fun hA_meas fun y hy ↦ ?_
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hε0 (not_lt.mp (by simpa using hy.2))
    have hpow : ‖y‖ ^ p * ‖y‖ ^ β = ‖y‖ ^ α := by
      rw [← Real.rpow_add hy0, show p + β = α by dsimp [α, β]; ring]
    simp only [g, f, symmSecondDiffPLap_def, norm_neg, ← sub_eq_add_neg, div_div, hpow]; ring
  rw [← heq_neg] at hsum_A
  dsimp only [A, f, g] at hsum_A ⊢
  linarith

end SmoothBallIntegrability

/-! ### Section 5: Pointwise-to-Integral Error Bridges -/

section PointwiseBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Global pointwise-to-nonlocal bridge: if the pointwise symmetric difference remainder is
bounded by `B * ‖y‖ ^ γ` on `ball 0 r \ {0}` with `-(1 - s) * p < γ`, then the symmetrized
fractional kernel is integrable on `ball 0 r`, the principal-value annulus integral converges as
`ε → 0⁺` to `(1 / 2)` times that ball integral, and its distance to
`(2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s))` is
`O(B * r ^ (γ + p * (1 - s)))`. -/
theorem integrableOn_and_pv_sub_classicalPLaplacian_le_of_pointwise
    (hd : 1 ≤ Module.finrank ℝ E) {s p γ B : ℝ} (hs₁ : s < 1) (hp : 1 < p)
    (hγ : -((1 - s) * p) < γ) {x₀ : E} {R : ℝ} {φ : E → ℝ}
    (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ) {x : E}
    (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hr0 : 0 < r) (hrR : r < R / 2)
    (hgrad : p < 2 → ∇ φ x ≠ 0)
    (hpt : ∀ y ∈ Metric.ball (0 : E) r \ {0},
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        B * ‖y‖ ^ γ) :
    IntegrableOn (fun y : E ↦
        symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r) volume ∧
      Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
        (𝓝[>] 0)
        (𝓝 ((1 / 2) * ∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))) ∧
      |(1 / 2) * (∫ y in Metric.ball (0 : E) r,
            symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
          (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s))| ≤
        (((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1)) /
            (2 * (γ + p * (1 - s)))) * B * r ^ (γ + p * (1 - s)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  set α : ℝ := (d : ℝ) - (1 - s) * p
  let g : E → ℝ := fun y ↦ symmSecondDiffPLap p φ x y / ‖y‖ ^ α
  let h : E → ℝ := fun y ↦
    ((p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) / ‖y‖ ^ α
  have hpow_ae : ∀ᵐ y ∂(volume : Measure E),
      ‖y‖ ^ p * ‖y‖ ^ α = ‖y‖ ^ ((d : ℝ) + s * p) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
    rw [← Real.rpow_add (norm_pos_iff.mpr hy)]; congr 1; dsimp [α]; ring
  have hint_h : IntegrableOn h (Metric.ball (0 : E) r) volume := by
    refine (integrableOn_ball_pLaplace_hessian_div_norm hd hs₁ hp (∇ φ x)
      (hessianOperator φ x) hgrad hr0).congr (ae_restrict_of_ae ?_)
    filter_upwards [hpow_ae] with y hy; dsimp only [h]; rw [div_div, hy]
  have hint_J_pos : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.ball (0 : E) r) volume :=
    integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hrR
  have hint_J_neg : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x - y) - φ x))
      (Metric.ball (0 : E) r) volume := by
    have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume := Measure.measurePreserving_neg _
    have hpre : (fun y : E ↦ -y) ⁻¹' Metric.ball (0 : E) r = Metric.ball (0 : E) r := by
      ext y; simp
    have hn := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding).mpr
      hint_J_pos
    rw [hpre] at hn
    exact hn.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet
  have hg_asm : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : E) r)) := by
    have hsym_asm : AEStronglyMeasurable (symmSecondDiffPLap p φ x)
        (volume.restrict (Metric.ball (0 : E) r)) :=
      ((hint_J_pos.add hint_J_neg).aestronglyMeasurable.mul
        (measurable_norm.pow_const p).inv.aestronglyMeasurable.restrict).congr
        (ae_of_all _ fun y ↦ by simp [symmSecondDiffPLap_def, div_eq_mul_inv])
    exact (hsym_asm.mul
      (measurable_norm.pow_const α).inv.aestronglyMeasurable.restrict).congr
      (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm)
  have hβ : -(d : ℝ) < γ - α := by dsimp [α]; linarith
  have hint_maj : IntegrableOn (fun y : E ↦ B * ‖y‖ ^ (γ - α)) (Metric.ball (0 : E) r) volume :=
    (TauCeti.integrableOn_norm_rpow_ball hβ).const_mul B
  have hdiff_ae : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r),
      ‖g y - h y‖ ≤ B * ‖y‖ ^ (γ - α) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with y hyr hy0
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    dsimp only [g, h]
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
    calc |symmSecondDiffPLap p φ x y -
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| /
          ‖y‖ ^ α
        ≤ (B * ‖y‖ ^ γ) / ‖y‖ ^ α :=
          div_le_div_of_nonneg_right (hpt y ⟨hyr, hy0⟩) (Real.rpow_nonneg hy_pos.le _)
      _ = B * ‖y‖ ^ (γ - α) := by rw [mul_div_assoc, ← Real.rpow_sub hy_pos]
  have hint_diff : IntegrableOn (fun y : E ↦ g y - h y) (Metric.ball (0 : E) r) volume :=
    hint_maj.mono' (hg_asm.sub hint_h.aestronglyMeasurable) hdiff_ae
  have hint_g : IntegrableOn g (Metric.ball (0 : E) r) volume :=
    (hint_diff.add hint_h).congr_fun (fun y _ ↦ sub_add_cancel _ _) isOpen_ball.measurableSet
  refine ⟨hint_g, ?_, ?_⟩
  · refine ((tendsto_integral_annulus_of_integrableOn hint_g).const_mul (1 / 2)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_annulus_pLaplaceVec_div_norm_eq_half_symm hp hφ1 hx hε hrR).symm
  · have hhess_val : (1 / 2) * (∫ y in Metric.ball (0 : E) r, h y) =
        (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s)) := by
      have heq : (∫ y in Metric.ball (0 : E) r, h y) =
          ∫ y in Metric.ball (0 : E) r,
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
              ‖y‖ ^ ((d : ℝ) + s * p) :=
        setIntegral_congr_ae isOpen_ball.measurableSet
          (hpow_ae.mono fun y hy _ ↦ by dsimp only [h]; rw [div_div, hy])
      rw [heq, integral_ball_hessian_div_norm_eq_classicalPLaplacian hd hs₁ hp φ x hgrad hr0]
      ring
    rw [← hhess_val, ← mul_sub, ← integral_sub hint_g hint_h, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← Real.norm_eq_abs]
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint_diff.norm hint_maj (hdiff_ae.mono fun _ hy ↦ hy))
    have hval : (∫ y in Metric.ball (0 : E) r, B * ‖y‖ ^ (γ - α)) =
        B * ((d : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1) *
          (r ^ (γ + p * (1 - s)) / (γ + p * (1 - s)))) := by
      rw [integral_const_mul, TauCeti.integral_norm_rpow_ball hβ hr0.le,
        show (d : ℝ) + (γ - α) = γ + p * (1 - s) by dsimp [α]; ring]
    have hden : γ + p * (1 - s) ≠ 0 := by linarith
    refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
    rw [hval]; field_simp [hden]

/-- Global pointwise-to-local bridge: if the pointwise symmetric difference remainder is bounded
by `B * ‖y‖ ^ γ` on `closedBall 0 r \ {0}` with `-dim E < p + γ`, then both `asympExpPLapSphere`
and `asympExpPLapBall` approximate `classicalPLaplacian p φ x` to order `O(B * r ^ γ)`. -/
theorem asympExpPLap_sub_classicalPLaplacian_le_of_pointwise
    (hd : 1 ≤ Module.finrank ℝ E) {p γ B : ℝ} (hp : 1 < p)
    (hγ : -(Module.finrank ℝ E : ℝ) < p + γ)
    {x₀ : E} {R : ℝ} {φ : E → ℝ} (hφ1 : IsBoundedContDiffOn 1 (Metric.ball x₀ R) φ)
    {x : E} (hx : x ∈ Metric.ball x₀ (R / 2)) {r : ℝ} (hr0 : 0 < r) (hrR : r < R / 2)
    (hgrad : p < 2 → ∇ φ x ≠ 0)
    (hpt : ∀ y ∈ Metric.closedBall (0 : E) r \ {0},
      |symmSecondDiffPLap p φ x y -
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p| ≤
        B * ‖y‖ ^ γ) :
    |asympExpPLapSphere p φ r x - classicalPLaplacian p φ x| ≤
        asympExpPLapConst p E * B * r ^ γ ∧
      |asympExpPLapBall p φ r x - classicalPLaplacian p φ x| ≤
        (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
            ((Module.finrank ℝ E : ℝ) + p + γ)) * B * r ^ γ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  set d : ℕ := Module.finrank ℝ E
  have ha_pos : 0 < asympExpPLapConst p E := asympExpPLapConst_pos hd (by linarith)
  constructor
  · have hint_sph_pos := integrable_sphere_pLaplaceVec_sub_of_isBoundedContDiffOn
      hp hφ1 hx hr0.le hrR
    have hint_sph_neg : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        pLaplaceVec p (φ (x - r • (u : E)) - φ x)) (uniformSphereMeasure E) := by
      let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
        Subtype.map (LinearIsometryEquiv.neg ℝ) fun z hz ↦ by simpa using hz
      have hmp : MeasurePreserving negS (uniformSphereMeasure E) (uniformSphereMeasure E) :=
        ⟨(LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _,
          (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure⟩
      exact (hmp.integrable_comp_emb (Homeomorph.neg (Metric.sphere (0 : E) 1)
        |>.measurableEmbedding)).mpr hint_sph_pos |>.congr (ae_of_all _ fun u ↦ by
          dsimp only [Function.comp_apply, negS]
          rw [Subtype.map_coe]
          simp [sub_eq_add_neg])
    have hint_sym_sph : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        symmSecondDiffPLap p φ x (r • (u : E))) (uniformSphereMeasure E) := by
      refine ((hint_sph_pos.add hint_sph_neg).div_const (r ^ p)).congr (ae_of_all _ fun u ↦ ?_)
      simp [symmSecondDiffPLap_def, norm_smul, norm_eq_of_mem_sphere u,
        Real.norm_of_nonneg hr0.le]
    have hint_hess_sph : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
        (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p)
        (uniformSphereMeasure E) := by
      refine (integrable_pLaplace_hessian_uniformSphereMeasure hd hp (∇ φ x)
        (hessianOperator φ x) hgrad).congr (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      rw [hnorm, real_inner_smul_right, abs_mul, abs_of_nonneg hr0.le,
        Real.mul_rpow hr0.le (abs_nonneg _), map_smul, real_inner_smul_left,
        real_inner_smul_right]
      have hrp : r ^ (p - 2) * r ^ 2 = r ^ p := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]; congr 1; push_cast; ring
      have hrp_ne : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr0 p).ne'
      symm
      rw [show (p - 1) * (r ^ (p - 2) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 2)) *
            (r * (r * ⟪hessianOperator φ x (u : E), (u : E)⟫_ℝ)) =
          (r ^ (p - 2) * r ^ 2) * ((p - 1) * |⟪∇ φ x, (u : E)⟫_ℝ| ^ (p - 2) *
            ⟪hessianOperator φ x (u : E), (u : E)⟫_ℝ) by ring, hrp,
        mul_div_cancel_left₀ _ hrp_ne]
    rw [asympExpPLapSphere_eq_half_symm hr0 x hint_sph_pos,
      ← asympExpPLapConst_mul_sphere_hessian_div_eq_classicalPLaplacian hd hp φ x hgrad hr0,
      ← mul_sub, ← integral_sub hint_sym_sph hint_hess_sph, abs_mul, abs_of_nonneg ha_pos.le,
      ← Real.norm_eq_abs]
    have hbd_sph : ∀ u : Metric.sphere (0 : E) 1,
        ‖symmSecondDiffPLap p φ x (r • (u : E)) -
            (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
              ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ / ‖r • (u : E)‖ ^ p‖ ≤
          B * r ^ γ := fun u ↦ by
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      have hmem : r • (u : E) ∈ Metric.closedBall (0 : E) r \ {0} :=
        ⟨by simp [hnorm], by intro h0; rw [h0, norm_zero] at hnorm; linarith⟩
      rw [Real.norm_eq_abs]
      exact (hpt _ hmem).trans_eq (by rw [hnorm])
    have hle := (norm_integral_le_integral_norm _).trans
      (integral_mono (hint_sym_sph.sub hint_hess_sph).norm (integrable_const _) hbd_sph)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact (mul_le_mul_of_nonneg_left hle ha_pos.le).trans_eq (by ring)
  · have hint_ball_pos := integrableOn_ball_pLaplaceVec_sub_of_isBoundedContDiffOn hp hφ1 hx hrR
    have hint_ball_neg : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x - y) - φ x))
        (Metric.ball (0 : E) r) volume := by
      have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume := Measure.measurePreserving_neg _
      have hpre : (fun y : E ↦ -y) ⁻¹' Metric.ball (0 : E) r = Metric.ball (0 : E) r := by
        ext y; simp
      have hn := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding).mpr
        hint_ball_pos
      rw [hpre] at hn
      exact hn.congr_fun (fun y _ ↦ by simp [sub_eq_add_neg]) isOpen_ball.measurableSet
    let G₁ : E → ℝ := fun y ↦ ‖y‖ ^ p * symmSecondDiffPLap p φ x y
    let G₂ : E → ℝ := fun y ↦ (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ
    have hint_G₁ : IntegrableOn G₁ (Metric.ball (0 : E) r) volume := by
      refine (hint_ball_pos.add hint_ball_neg).congr (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
      dsimp only [G₁]
      rw [Pi.add_apply, symmSecondDiffPLap_def]
      exact (mul_div_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p).ne').symm
    have hint_G₂ : IntegrableOn G₂ (Metric.ball (0 : E) r) volume :=
      integrableOn_ball_pLaplace_hessian hd hp (∇ φ x) (hessianOperator φ x) hgrad hr0
    have hint_maj : IntegrableOn (fun y : E ↦ B * ‖y‖ ^ (p + γ)) (Metric.ball (0 : E) r) volume :=
      (TauCeti.integrableOn_norm_rpow_ball hγ).const_mul B
    have hdiff_ae : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) r),
        ‖G₁ y - G₂ y‖ ≤ B * ‖y‖ ^ (p + γ) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))] with y hyr hy0
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hG₂_eq : G₂ y = ‖y‖ ^ p * (G₂ y / ‖y‖ ^ p) :=
        (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy_pos p).ne').symm
      rw [Real.norm_eq_abs, hG₂_eq]; dsimp only [G₁, G₂]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      calc ‖y‖ ^ p * |symmSecondDiffPLap p φ x y -
              (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p|
          ≤ ‖y‖ ^ p * (B * ‖y‖ ^ γ) := mul_le_mul_of_nonneg_left
            (hpt y ⟨Metric.ball_subset_closedBall hyr, hy0⟩) (Real.rpow_nonneg hy_pos.le _)
        _ = B * ‖y‖ ^ (p + γ) := by rw [mul_left_comm, ← Real.rpow_add hy_pos]
    set C_pre : ℝ := ((p + (d : ℝ)) * asympExpPLapConst p E) / ((d : ℝ) * r ^ p)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hC_pos : 0 < C_pre := by
      dsimp only [C_pre]; exact div_pos (mul_pos (by linarith) ha_pos)
        (mul_pos hd_pos (Real.rpow_pos_of_pos hr0 p))
    have hvol_r := volume_real_ball_eq_toSphere_mul_rpow hd hr0
    have hvol_1 := volume_real_ball_eq_toSphere_mul_rpow hd one_pos
    have hvol_pos : 0 < (volume : Measure E).real (Metric.ball (0 : E) r) := by
      rw [hvol_r]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos hr0 _) hd_pos) (toSphere_real_univ_pos hd)
    rw [asympExpPLapBall_eq_half_symm x hint_ball_pos,
      ← asympExpPLapBall_hessian_div_rpow_eq_classicalPLaplacian hd hp φ x hgrad hr0]
    change |C_pre * (⨍ y in Metric.ball (0 : E) r, G₁ y) -
        C_pre * (⨍ y in Metric.ball (0 : E) r, G₂ y)| ≤ _
    rw [← mul_sub, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← integral_sub hint_G₁ hint_G₂, abs_mul, abs_mul, abs_of_nonneg hC_pos.le,
      abs_of_nonneg (inv_nonneg.mpr hvol_pos.le), ← Real.norm_eq_abs]
    have hle : ‖∫ y in Metric.ball (0 : E) r, G₁ y - G₂ y‖ ≤
        ∫ y in Metric.ball (0 : E) r, B * ‖y‖ ^ (p + γ) :=
      (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hint_G₁.sub hint_G₂).norm hint_maj hdiff_ae)
    have hval : (∫ y in Metric.ball (0 : E) r, B * ‖y‖ ^ (p + γ)) =
        B * ((d : ℝ) * (volume : Measure E).real (Metric.ball (0 : E) 1) *
          (r ^ ((d : ℝ) + p + γ) / ((d : ℝ) + p + γ))) := by
      rw [integral_const_mul, TauCeti.integral_norm_rpow_ball hγ hr0.le,
        show (d : ℝ) + (p + γ) = (d : ℝ) + p + γ by ring]
    calc C_pre * (((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
            ‖∫ y in Metric.ball (0 : E) r, G₁ y - G₂ y‖)
        ≤ C_pre * (((volume : Measure E).real (Metric.ball (0 : E) r))⁻¹ *
            (∫ y in Metric.ball (0 : E) r, B * ‖y‖ ^ (p + γ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hvol_pos.le)) hC_pos.le
      _ = (((p + (d : ℝ)) * asympExpPLapConst p E) / ((d : ℝ) + p + γ)) * B * r ^ γ := by
          rw [hval, hvol_r, hvol_1]; dsimp only [C_pre, d]
          dsimp only [d] at hd_pos
          rw [Real.one_rpow]
          have hsig : (volume : Measure E).toSphere.real Set.univ ≠ 0 :=
            (toSphere_real_univ_pos hd).ne'
          have hrd : r ^ (Module.finrank ℝ E : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
          have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr0 p).ne'
          have hden : (Module.finrank ℝ E : ℝ) + p + γ ≠ 0 := by linarith
          have hrpow_split : r ^ ((Module.finrank ℝ E : ℝ) + p + γ) =
              r ^ (Module.finrank ℝ E : ℝ) * r ^ p * r ^ γ := by
            rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
          rw [hrpow_split]
          field_simp [hd_pos.ne', hsig, hrd, hrp, hden]

end PointwiseBridges

/-! ### Section 6: Fourth-Order Euclidean Taylor Decomposition on Balls -/

section TaylorSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma pow_le_pow_of_norm_le_one {y : E} (hy : ‖y‖ ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    ‖y‖ ^ n ≤ ‖y‖ ^ m :=
  pow_le_pow_of_le_one (norm_nonneg y) hy hmn

/-- Fourth-order Euclidean Taylor decomposition and remainder bounds at `x ± y` for
`φ ∈ C_b^4(ball x₀ R)` with `R < 1`, `boundedContDiffNorm 4 (ball x₀ R) φ ≤ M`,
`x ∈ ball x₀ (R / 2)`, and `‖y‖ < R / 2`. -/
theorem fourthOrderTaylor_bounds {x₀ : E} {R M : ℝ} (hR : R < 1) {φ : E → ℝ}
    (hφ : IsBoundedContDiffOn 4 (Metric.ball x₀ R) φ)
    (hM : boundedContDiffNorm 4 (Metric.ball x₀ R) φ ≤ M)
    {x y : E} (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : ‖y‖ < R / 2) :
    let a := ⟪∇ φ x, y⟫_ℝ
    let B := (1 / 2 : ℝ) * ⟪hessianOperator φ x y, y⟫_ℝ
    let c := cubicTerm φ x y
    let e₁ := φ (x + y) - φ x - a - B - c
    let e₂ := φ (x - y) - φ x - (-a) - B - (-c)
    φ (x + y) - φ x = a + (B + c + e₁) ∧
      φ (x - y) - φ x = -a + (B - c + e₂) ∧
      0 ≤ M ∧ ‖y‖ ≤ 1 ∧ |a| ≤ M * ‖y‖ ∧
      |e₁| + |e₂| ≤ (1 / 12) * M * ‖y‖ ^ 4 ∧
      |2 * B + e₁ + e₂| ≤ 2 * M * ‖y‖ ^ 2 ∧
      |2 * c + e₁ - e₂| ≤ M * ‖y‖ ^ 3 ∧
      |B + c + e₁| ≤ M * ‖y‖ ^ 2 ∧
      |B - c + e₂| ≤ M * ‖y‖ ^ 2 := by
  intro a B c e₁ e₂
  have hR0 : 0 < R := by linarith [norm_nonneg y]
  have hxR : x ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hx
  have hy1 : ‖y‖ ≤ 1 := by linarith
  have hM0 : 0 ≤ M := (boundedContDiffNorm_nonneg 4 (Metric.ball x₀ R) φ).trans hM
  have hK1 : iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ ≤ M :=
    (iteratedFDerivSupNorm_le_boundedContDiffNorm _ _ (by norm_num)).trans hM
  have hK2 : iteratedFDerivSupNorm 2 (Metric.ball x₀ R) φ ≤ M :=
    (iteratedFDerivSupNorm_le_boundedContDiffNorm _ _ (by norm_num)).trans hM
  have hK3 : iteratedFDerivSupNorm 3 (Metric.ball x₀ R) φ ≤ M :=
    (iteratedFDerivSupNorm_le_boundedContDiffNorm _ _ (by norm_num)).trans hM
  have hK4 : iteratedFDerivSupNorm 4 (Metric.ball x₀ R) φ ≤ M :=
    (iteratedFDerivSupNorm_le_boundedContDiffNorm _ _ le_rfl).trans hM
  have ha : |a| ≤ M * ‖y‖ := by
    calc |⟪∇ φ x, y⟫_ℝ| ≤ ‖∇ φ x‖ * ‖y‖ := abs_real_inner_le_norm _ _
      _ ≤ iteratedFDerivSupNorm 1 (Metric.ball x₀ R) φ * ‖y‖ :=
          mul_le_mul_of_nonneg_right
            (norm_gradient_le_iteratedFDerivSupNorm hφ (by norm_num) hxR) (norm_nonneg y)
      _ ≤ M * ‖y‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg y)
  have hB : |B| ≤ (1 / 2) * M * ‖y‖ ^ 2 := by
    dsimp only [B]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hH : |⟪hessianOperator φ x y, y⟫_ℝ| ≤ M * ‖y‖ ^ 2 := by
      calc |⟪hessianOperator φ x y, y⟫_ℝ|
          ≤ ‖hessianOperator φ x y‖ * ‖y‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖hessianOperator φ x‖ * ‖y‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((hessianOperator φ x).le_opNorm y) (norm_nonneg y)
        _ ≤ (M * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((norm_hessianOperator_le_iteratedFDerivSupNorm hφ (by norm_num) hxR).trans hK2)
            (norm_nonneg y)) (norm_nonneg y)
        _ = M * ‖y‖ ^ 2 := by ring
    linarith
  have hc : |c| ≤ (1 / 6) * M * ‖y‖ ^ 3 :=
    (abs_cubicTerm_le (hφ.of_le (by norm_num)) hxR y).trans (by gcongr)
  have he1 : |e₁| ≤ (1 / 24) * M * ‖y‖ ^ 4 :=
    (abs_sub_thirdOrderTaylor_le hφ hx hy).trans (by gcongr)
  have he2 : |e₂| ≤ (1 / 24) * M * ‖y‖ ^ 4 := by
    have hm := abs_sub_thirdOrderTaylor_le hφ hx (y := -y) (by simpa [norm_neg] using hy)
    simp only [← sub_eq_add_neg, inner_neg_right, map_neg, inner_neg_left, neg_neg,
      cubicTerm_neg, norm_neg] at hm
    exact hm.trans (by gcongr)
  have hy43 : ‖y‖ ^ 4 ≤ ‖y‖ ^ 3 := pow_le_pow_of_norm_le_one hy1 (by norm_num)
  have hy32 : ‖y‖ ^ 3 ≤ ‖y‖ ^ 2 := pow_le_pow_of_norm_le_one hy1 (by norm_num)
  have hy42 : ‖y‖ ^ 4 ≤ ‖y‖ ^ 2 := hy43.trans hy32
  have he_sum : |e₁| + |e₂| ≤ (1 / 12) * M * ‖y‖ ^ 4 := by linarith
  have h2B : |2 * B + e₁ + e₂| ≤ 2 * M * ‖y‖ ^ 2 := by
    calc |2 * B + e₁ + e₂| ≤ |2 * B| + |e₁ + e₂| := by
          rw [add_assoc]; exact abs_add_le _ _
      _ ≤ 2 * |B| + (|e₁| + |e₂|) := by
          rw [abs_mul, abs_of_nonneg zero_le_two]; gcongr; exact abs_add_le _ _
      _ ≤ 2 * ((1 / 2) * M * ‖y‖ ^ 2) + (1 / 12) * M * ‖y‖ ^ 4 := by gcongr
      _ ≤ 2 * ((1 / 2) * M * ‖y‖ ^ 2) + (1 / 12) * M * ‖y‖ ^ 2 := by gcongr
      _ ≤ 2 * M * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have h2c : |2 * c + e₁ - e₂| ≤ M * ‖y‖ ^ 3 := by
    calc |2 * c + e₁ - e₂| = |2 * c + (e₁ - e₂)| := by ring_nf
      _ ≤ |2 * c| + |e₁ - e₂| := abs_add_le _ _
      _ ≤ 2 * |c| + (|e₁| + |e₂|) := by
          rw [abs_mul, abs_of_nonneg zero_le_two]; gcongr; exact abs_sub _ _
      _ ≤ 2 * ((1 / 6) * M * ‖y‖ ^ 3) + (1 / 12) * M * ‖y‖ ^ 4 := by gcongr
      _ ≤ 2 * ((1 / 6) * M * ‖y‖ ^ 3) + (1 / 12) * M * ‖y‖ ^ 3 := by gcongr
      _ ≤ M * ‖y‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg y) 3]
  have hBce1 : |B + c + e₁| ≤ M * ‖y‖ ^ 2 := by
    calc |B + c + e₁| ≤ |B + c| + |e₁| := abs_add_le _ _
      _ ≤ (|B| + |c|) + |e₁| := by gcongr; exact abs_add_le _ _
      _ ≤ ((1 / 2) * M * ‖y‖ ^ 2 + (1 / 6) * M * ‖y‖ ^ 3) + (1 / 24) * M * ‖y‖ ^ 4 := by gcongr
      _ ≤ ((1 / 2) * M * ‖y‖ ^ 2 + (1 / 6) * M * ‖y‖ ^ 2) + (1 / 24) * M * ‖y‖ ^ 2 := by gcongr
      _ ≤ M * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hBce2 : |B - c + e₂| ≤ M * ‖y‖ ^ 2 := by
    calc |B - c + e₂| ≤ |B - c| + |e₂| := abs_add_le _ _
      _ ≤ (|B| + |c|) + |e₂| := by gcongr; exact abs_sub _ _
      _ ≤ ((1 / 2) * M * ‖y‖ ^ 2 + (1 / 6) * M * ‖y‖ ^ 3) + (1 / 24) * M * ‖y‖ ^ 4 := by gcongr
      _ ≤ ((1 / 2) * M * ‖y‖ ^ 2 + (1 / 6) * M * ‖y‖ ^ 2) + (1 / 24) * M * ‖y‖ ^ 2 := by gcongr
      _ ≤ M * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  exact ⟨by dsimp [e₁]; ring, by dsimp [e₂]; ring, hM0, hy1, ha, he_sum, h2B, h2c, hBce1, hBce2⟩

end TaylorSetup

/-! ### Section 7: Non-Vacuity `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness on `EuclideanSpace ℝ (Fin 2)` for `gradQuadCone`:
`(1, 0)` belongs to `gradQuadCone 1 (2, 0)`. -/
theorem witness_mem_gradQuadCone_euclideanFinTwo :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
      gradQuadCone 1 (EuclideanSpace.single 0 (2 : ℝ)) := by
  rw [mem_gradQuadCone_iff, EuclideanSpace.inner_single_left]
  simp

/-- Concrete `[Nontrivial]` negative witness on `EuclideanSpace ℝ (Fin 2)` for `gradQuadCone`:
the nonzero orthogonal vector `(0, 1)` does not belong to `gradQuadCone 1 (2, 0)`. -/
theorem witness_notMem_gradQuadCone_euclideanFinTwo :
    (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∉
      gradQuadCone 1 (EuclideanSpace.single 0 (2 : ℝ)) := by
  rw [mem_gradQuadCone_iff, EuclideanSpace.inner_single_left]
  simp

/-- On any real inner product space, every nonzero direction `v ≠ 0` admits a vector
inside `gradQuadCone K₀ v` for every `0 ≤ K₀`. -/
theorem exists_mem_gradQuadCone_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {v : E} (hv : v ≠ 0) :
    ∃ y : E, y ∈ gradQuadCone K₀ v := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (K₀ + 1)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  refine ⟨t • v, ?_⟩
  rw [smul_mem_gradQuadCone_iff ht, real_inner_self_eq_norm_sq, abs_of_pos (sq_pos_of_pos hvn)]
  have hlt : K₀ * t < 1 := by
    dsimp [t]; rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  nlinarith [sq_pos_of_pos hvn]

end Witnesses

end Papers.arxiv_2303_02502
end
