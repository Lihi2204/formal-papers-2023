module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00730.Defs
public import PaperLib.Analysis.SpecialFunctions.Bessel

import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# CBFV Gyro-Averaging, Half-Step Gyrocenter Convergence, and Bessel $J_0$ FLR Theory

Continuum and asymptotic analysis of Ricketson and Chacón (`arXiv:2312.00730v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Sec. 2.1: `cbfvEffectiveForce_decomp`, `integral_one_add_mul_cos_div`, `integral_add_cos_div`,
  `integral_sin_sq_div`, `integral_add_mul_cos_mul_sin_div`, `cbfvGSourceRepaired_gyroAverage`,
  and `cbfvEffectiveForce_gyroAverage_eq` (`u < ‖vE‖` and `u > ‖vE‖`).
- Sec. 3.1: `halfGyrocenter_add_halfGyroradius_initialGyroDir`, `halfGyroradius_ratio_sq_eq`,
  `halfGyrocenter_add_halfGyroradius_sub_halfStepVec_norm_le`, and `gyroAvgE_affine_eq`.
- Sec. 4.1: `cos_gyroAverage_eq_besselJ`, `sinusoidE_gyroAverage_exbDrift`, and
  `abs_besselJ_zero_sub_quadratic_le` (`|J₀(x) - (1 - x^2 / 4)| ≤ x^4 / 64` for `|x| ≤ 2`).

## Formalization Notes
- Uses `cbfvGSourceRepaired` (`v_∥ / v_E`) rather than printed Eq. (3) (`v_∥ / v_⊥`).
- `cbfvEffectiveForce_gyroAverage_eq` explicitly requires `0 < u`, `vE ≠ 0`, and `u ≠ ‖vE‖`
  (excluding the sonic singularity `v_⊥(π) = 0`), and `initialGyroDir_eq_unitDir_sub` requires
  `0 < Ωc`.
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry NumericalAnalysis
open scoped RealInnerProductSpace

/-! ### Section 2.1: Poisson Circle Integrals and Exact CBFV Gyro-Average -/

/-- Instantaneous velocity along the circular gyro-orbit at gyrophase `φ` around `vE` and
parallel velocity `vPar` along unit axis `b` with gyration speed `u`. -/
noncomputable def gyroVelocity (b vE : E3) (vPar u φ : ℝ) : E3 :=
  vPar • b + vE + u • (Real.cos φ • unitDir vE + Real.sin φ • cross3 (unitDir vE) b)

/-- Definitional unfolding of `gyroVelocity`. -/
lemma gyroVelocity_def (b vE : E3) (vPar u φ : ℝ) :
    gyroVelocity b vE vPar u φ =
      vPar • b + vE + u • (Real.cos φ • unitDir vE + Real.sin φ • cross3 (unitDir vE) b) := by
  rfl

/-- Gyro-average invariance of the repaired CBFV source vector (`⟨G⟩ = G`, Eq. (6)). -/
theorem cbfvGSourceRepaired_gyroAverage (FB b vE : E3) (vPar u : ℝ) :
    (2 * Real.pi)⁻¹ •
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), cbfvGSourceRepaired FB b vE vPar u ‖vE‖ =
      cbfvGSourceRepaired FB b vE vPar u ‖vE‖ := by
  rw [intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- Vector-algebraic decomposition of `cbfvEffectiveForce` for `vMid = vPar • b + vPerp` with
`‖b‖ = 1`, `⟪vPerp, b⟫ = 0`, and `vPerp ≠ 0`. -/
theorem cbfvEffectiveForce_decomp {b vPerp : E3} (hb : ‖b‖ = 1) (hvPerp : ⟪vPerp, b⟫ = 0)
    (hne : vPerp ≠ 0) (vPar : ℝ) (G : E3) :
    cbfvEffectiveForce (vPar • b + vPerp) G b =
      G - ((vPar * ⟪G, b⟫ + ⟪vPerp, perpPart b G⟫) / ‖vPerp‖ ^ 2) • vPerp := by
  have hp : perpPart b (vPar • b + vPerp) = vPerp := by
    rw [perpPart_add, perpPart_smul_self hb, zero_add, perpPart_def, hvPerp, zero_smul, sub_zero]
  have hnorm_ne : ‖vPerp‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have h1 : ⟪vPar • b + vPerp, vPerp⟫ = ‖vPerp‖ ^ 2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm, hvPerp, mul_zero, zero_add,
      real_inner_self_eq_norm_sq]
  have h2 : ⟪vPar • b + vPerp, G⟫ = vPar * ⟪G, b⟫ + ⟪vPerp, perpPart b G⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm b G, perpPart_def, inner_sub_right,
      real_inner_smul_right, hvPerp, mul_zero, sub_zero]
  rw [cbfvEffectiveForce_def, hp, cross3_cross3_right, h1, h2, smul_sub, smul_smul,
    one_div_mul_cancel hnorm_ne, one_smul, one_div, div_eq_mul_inv, smul_smul]
  congr 2; ring

private lemma poisson_denom_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * Real.cos θ := by
  have h1 := mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one θ)
  rw [← abs_mul] at h1; nlinarith [sq_abs r, (abs_le.mp h1).1]

private lemma one_sub_sq_ne_zero {r : ℝ} (hr : |r| < 1) : 1 - r ^ 2 ≠ 0 := by
  have hsq : r ^ 2 < 1 := by rw [← sq_abs r]; nlinarith [abs_nonneg r]
  linarith

private lemma circleMap_sub_neg_ofReal_norm_sq (r θ : ℝ) :
    ‖circleMap 0 1 θ - (-r : ℂ)‖ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos θ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_neg_eq_add, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im,
    add_zero, one_mul, one_mul]
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma poisson_circleAverage_re {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos θ)) * (f (circleMap 0 1 θ)).re =
      (f (-r : ℂ)).re := by
  have hw : (-r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hr
  have hre := congrArg Complex.re (hf.circleAverage_poissonKernel_smul' hw)
  have hcont_f : Continuous (fun θ : ℝ ↦ f (circleMap 0 1 θ)) :=
    hf.continuousOn.comp_continuous (continuous_circleMap 0 1) fun θ ↦ by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right,
        norm_circleMap_zero, abs_one]
  have hint : IntervalIntegrable (fun θ : ℝ ↦
      ((‖circleMap 0 1 θ - 0‖ ^ 2 - ‖(-r : ℂ) - 0‖ ^ 2) /
        ‖(circleMap 0 1 θ - 0) - ((-r : ℂ) - 0)‖ ^ 2) • f (circleMap 0 1 θ))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    simp only [sub_zero, norm_circleMap_zero, abs_one, one_pow, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, circleMap_sub_neg_ofReal_norm_sq]
    exact ((Continuous.div continuous_const (by fun_prop)
      fun θ ↦ (poisson_denom_pos hr θ).ne').smul hcont_f).intervalIntegrable 0 (2 * Real.pi)
  rw [Real.circleAverage_def, Complex.smul_re, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re hint] at hre
  rw [← hre, smul_eq_mul]; congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [RCLike.re_to_complex, sub_zero, norm_circleMap_zero, abs_one, one_pow, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, circleMap_sub_neg_ofReal_norm_sq,
    Complex.real_smul, Complex.re_ofReal_mul]

private lemma integral_inv_poisson_denom {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + r ^ 2 + 2 * r * Real.cos θ)⁻¹ =
      (1 - r ^ 2)⁻¹ := by
  have h1 := poisson_circleAverage_re (f := fun _ ↦ (1 : ℂ))
    (differentiable_const (1 : ℂ)).diffContOnCl hr
  simp only [Complex.one_re, mul_one, div_eq_mul_inv, intervalIntegral.integral_const_mul] at h1
  exact eq_inv_of_mul_eq_one_right (by linarith [h1])

private lemma integral_cos_div_poisson_denom {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ / (1 + r ^ 2 + 2 * r * Real.cos θ) =
      -r / (1 - r ^ 2) := by
  have h1 := poisson_circleAverage_re (f := fun z ↦ z) differentiable_id.diffContOnCl hr
  simp only [circleMap_zero_re, one_mul, Complex.neg_re, Complex.ofReal_re] at h1
  have hfun : (fun θ : ℝ ↦ ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos θ)) * Real.cos θ) =
      fun θ : ℝ ↦ (1 - r ^ 2) * (Real.cos θ / (1 + r ^ 2 + 2 * r * Real.cos θ)) :=
    funext fun θ ↦ by ring
  rw [hfun, intervalIntegral.integral_const_mul] at h1
  exact eq_div_of_mul_eq (one_sub_sq_ne_zero hr) (by linarith [h1])

private lemma poisson_integrable {r : ℝ} (hr : |r| < 1) {num : ℝ → ℝ} (hnum : Continuous num) :
    IntervalIntegrable (fun θ ↦ num θ / (1 + r ^ 2 + 2 * r * Real.cos θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (hnum.div (by fun_prop) fun θ ↦ (poisson_denom_pos hr θ).ne').intervalIntegrable 0 (2 * Real.pi)

private lemma integral_affine_cos_div (a b r : ℝ) (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a + b * Real.cos θ) / (1 + r ^ 2 + 2 * r * Real.cos θ) =
      (a - b * r) / (1 - r ^ 2) := by
  have hsplit : (fun θ : ℝ ↦ (a + b * Real.cos θ) / (1 + r ^ 2 + 2 * r * Real.cos θ)) =
      fun θ : ℝ ↦ a * (1 / (1 + r ^ 2 + 2 * r * Real.cos θ)) +
        b * (Real.cos θ / (1 + r ^ 2 + 2 * r * Real.cos θ)) := funext fun θ ↦ by ring
  rw [hsplit, intervalIntegral.integral_add ((poisson_integrable hr continuous_const).const_mul a)
      ((poisson_integrable hr Real.continuous_cos).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
  simp_rw [one_div]
  rw [mul_left_comm (2 * Real.pi)⁻¹ a, integral_inv_poisson_denom hr,
    mul_left_comm (2 * Real.pi)⁻¹ b, integral_cos_div_poisson_denom hr]
  field_simp [one_sub_sq_ne_zero hr]; ring

/-- First Poisson circle-average integral (`Eq. (6)`):
`(2π)⁻¹ ∫_0^{2π} (1 + r cos θ) / (1 + r² + 2r cos θ) dθ = 1` for `|r| < 1`. -/
theorem integral_one_add_mul_cos_div {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 + r * Real.cos θ) / (1 + r ^ 2 + 2 * r * Real.cos θ) = 1 := by
  rw [integral_affine_cos_div 1 r r hr]; field_simp [one_sub_sq_ne_zero hr]

/-- Second Poisson circle-average integral (`Eq. (6)`):
`(2π)⁻¹ ∫_0^{2π} (r + cos θ) / (1 + r² + 2r cos θ) dθ = 0` for `|r| < 1`. -/
theorem integral_add_cos_div {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (r + Real.cos θ) / (1 + r ^ 2 + 2 * r * Real.cos θ) =
      0 := by
  simpa only [one_mul, sub_self, zero_div] using integral_affine_cos_div r 1 r hr

/-- Third Poisson circle-average integral (`Eq. (6)`):
`(2π)⁻¹ ∫_0^{2π} sin² θ / (1 + r² + 2r cos θ) dθ = 1 / 2` for `|r| < 1`. -/
theorem integral_sin_sq_div {r : ℝ} (hr : |r| < 1) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 / (1 + r ^ 2 + 2 * r * Real.cos θ) =
      1 / 2 := by
  have h1 := poisson_circleAverage_re (f := fun z ↦ z ^ 2)
    (differentiable_id.pow 2).diffContOnCl hr
  have hre : ∀ θ : ℝ, ((circleMap 0 1 θ) ^ 2).re = Real.cos (2 * θ) := fun θ ↦ by
    rw [circleMap_zero_pow, one_pow, circleMap_zero_re, one_mul, Nat.cast_ofNat]
  have hf_r : ((-r : ℂ) ^ 2).re = r ^ 2 := by norm_cast; simp
  simp_rw [hre, hf_r] at h1
  have hfun : (fun θ : ℝ ↦
      ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos θ)) * Real.cos (2 * θ)) =
      fun θ : ℝ ↦ (1 - r ^ 2) * (1 / (1 + r ^ 2 + 2 * r * Real.cos θ) -
        2 * (Real.sin θ ^ 2 / (1 + r ^ 2 + 2 * r * Real.cos θ))) := funext fun θ ↦ by
    have htrig : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
    rw [htrig]; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (poisson_integrable hr (by fun_prop))
      ((poisson_integrable hr (by fun_prop)).const_mul 2),
    intervalIntegral.integral_const_mul] at h1
  simp_rw [one_div] at h1
  rw [mul_left_comm (2 * Real.pi)⁻¹ (1 - r ^ 2), mul_sub, integral_inv_poisson_denom hr,
    mul_left_comm (2 * Real.pi)⁻¹ 2] at h1
  have hne := one_sub_sq_ne_zero hr
  rw [mul_sub, mul_inv_cancel₀ hne] at h1
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hne) (by linarith)

private lemma integral_affine_cos_mul_sin_div (A B a b : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (A + B * Real.cos θ) * Real.sin θ / (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ) = 0 := by
  let g : ℝ → ℝ := fun θ ↦
    (A + B * Real.cos θ) * Real.sin θ / (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ)
  have hsub := intervalIntegral.integral_comp_sub_left (f := g) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (2 * Real.pi)
  have hneg : (fun θ : ℝ ↦ g (2 * Real.pi - θ)) = fun θ : ℝ ↦ -g θ := funext fun θ ↦ by
    dsimp only [g]; rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]; ring
  rw [sub_self, sub_zero, hneg, intervalIntegral.integral_neg] at hsub
  change (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0
  rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0 by linarith, mul_zero]

/-- Oddness integral over `[0, 2π]`:
`(2π)⁻¹ ∫_0^{2π} (a + b cos θ) sin θ / (a² + b² + 2ab cos θ) dθ = 0`. -/
theorem integral_add_mul_cos_mul_sin_div (a b : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (a + b * Real.cos θ) * Real.sin θ / (a ^ 2 + b ^ 2 + 2 * a * b * Real.cos θ) = 0 :=
  integral_affine_cos_mul_sin_div a b a b

private lemma cbfv_perp_denom_pos {vEMag u : ℝ} (hne : u ≠ vEMag) (hvEMag : 0 ≤ vEMag)
    (hu : 0 ≤ u) (φ : ℝ) : 0 < vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ := by
  have := Real.neg_one_le_cos φ; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  nlinarith [mul_nonneg hvEMag hu]

private lemma cbfv_perp_sin_sq_avg {vEMag u : ℝ} (hvEMag : 0 < vEMag) (hu : 0 < u)
    (hne : u ≠ vEMag) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        u ^ 2 * Real.sin φ ^ 2 / (vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ) =
      (min 1 (u / vEMag)) ^ 2 / 2 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hr : |u / vEMag| < 1 := by
      rw [abs_of_pos (div_pos hu hvEMag), div_lt_one hvEMag]; exact hlt
    have heq : (fun φ : ℝ ↦
        u ^ 2 * Real.sin φ ^ 2 / (vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ)) =
        fun φ : ℝ ↦ (u / vEMag) ^ 2 *
          (Real.sin φ ^ 2 / (1 + (u / vEMag) ^ 2 + 2 * (u / vEMag) * Real.cos φ)) :=
      funext fun φ ↦ by field_simp [hvEMag.ne']
    rw [min_eq_right ((div_lt_one hvEMag).mpr hlt).le, heq, intervalIntegral.integral_const_mul,
      mul_left_comm (2 * Real.pi)⁻¹ ((u / vEMag) ^ 2), integral_sin_sq_div hr]; ring
  · have hr : |vEMag / u| < 1 := by
      rw [abs_of_pos (div_pos hvEMag hu), div_lt_one hu]; exact hgt
    have heq : (fun φ : ℝ ↦
        u ^ 2 * Real.sin φ ^ 2 / (vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ)) =
        fun φ : ℝ ↦ Real.sin φ ^ 2 / (1 + (vEMag / u) ^ 2 + 2 * (vEMag / u) * Real.cos φ) :=
      funext fun φ ↦ by field_simp [hu.ne']; ring
    rw [min_eq_left ((one_le_div hvEMag).mpr hgt.le), heq, integral_sin_sq_div hr]; norm_num

private lemma cbfv_perp_cos_avg {vEMag u : ℝ} (hvEMag : 0 < vEMag) (hu : 0 < u)
    (hne : u ≠ vEMag) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (vEMag + u * Real.cos φ) / (vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ) =
      (if vEMag > u then (1 : ℝ) else 0) / vEMag := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hr : |u / vEMag| < 1 := by
      rw [abs_of_pos (div_pos hu hvEMag), div_lt_one hvEMag]; exact hlt
    have heq : (fun φ : ℝ ↦
        (vEMag + u * Real.cos φ) / (vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ)) =
        fun φ : ℝ ↦ vEMag⁻¹ * ((1 + (u / vEMag) * Real.cos φ) /
          (1 + (u / vEMag) ^ 2 + 2 * (u / vEMag) * Real.cos φ)) :=
      funext fun φ ↦ by field_simp [hvEMag.ne']
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), heq, intervalIntegral.integral_const_mul,
      mul_left_comm (2 * Real.pi)⁻¹ vEMag⁻¹, integral_one_add_mul_cos_div hr]; ring
  · have hr : |vEMag / u| < 1 := by
      rw [abs_of_pos (div_pos hvEMag hu), div_lt_one hu]; exact hgt
    have heq : (fun φ : ℝ ↦
        (vEMag + u * Real.cos φ) / (vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ)) =
        fun φ : ℝ ↦ u⁻¹ * (((vEMag / u) + Real.cos φ) /
          (1 + (vEMag / u) ^ 2 + 2 * (vEMag / u) * Real.cos φ)) :=
      funext fun φ ↦ by field_simp [hu.ne']; ring
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hgt)), heq,
      intervalIntegral.integral_const_mul, mul_left_comm (2 * Real.pi)⁻¹ u⁻¹,
      integral_add_cos_div hr]; ring

/-- **Exact gyro-average of the CBFV effective force (`Eq. (6)`)**: for `‖b‖ = 1`,
`⟪vE, b⟫ = 0`, `vE ≠ 0`, `0 < u`, `u ≠ ‖vE‖`, and `G = cbfvGSourceRepaired FB b vE vPar u ‖vE‖`,
the circular gyro-average of `cbfvEffectiveForce (gyroVelocity b vE vPar u φ) G b` over
`φ ∈ [0, 2π]` equals `FB` in both `u < ‖vE‖` and `u > ‖vE‖` regimes. -/
theorem cbfvEffectiveForce_gyroAverage_eq {b vE : E3} (hb : ‖b‖ = 1) (hvEb : ⟪vE, b⟫ = 0)
    (hvE_ne : vE ≠ 0) {u : ℝ} (hu : 0 < u) (hne : u ≠ ‖vE‖) (vPar : ℝ) (FB : E3) :
    (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
        cbfvEffectiveForce (gyroVelocity b vE vPar u φ)
          (cbfvGSourceRepaired FB b vE vPar u ‖vE‖) b = FB := by
  let e₁ : E3 := unitDir vE; let e₂ : E3 := cross3 e₁ b
  have he₁_norm : ‖e₁‖ = 1 := norm_unitDir hvE_ne
  have he₁b : ⟪e₁, b⟫ = 0 := by
    dsimp only [e₁]; rw [unitDir_def, real_inner_smul_left, hvEb, mul_zero]
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_cross3_of_inner_eq_zero he₁b, he₁_norm, hb, mul_one]
  have he₂e₁ : ⟪e₂, e₁⟫ = 0 := inner_cross3_left_self e₁ b
  have he₁e₂ : ⟪e₁, e₂⟫ = 0 := by rw [real_inner_comm, he₂e₁]
  have he₂b : ⟪e₂, b⟫ = 0 := inner_cross3_right_self e₁ b
  have hframe : IsRightHandedFrame3 e₂ e₁ b := by
    refine (isRightHandedFrame3_iff e₂ e₁ b).mpr ⟨he₂_norm, he₁_norm, he₂e₁, ?_⟩
    rw [show e₂ = cross3 e₁ b from rfl, cross3_cross3_left, real_inner_self_eq_norm_sq,
      he₁_norm, one_pow, one_smul, real_inner_comm, he₁b, zero_smul, sub_zero]
  set vEMag : ℝ := ‖vE‖
  have hvEMag_pos : 0 < vEMag := norm_pos_iff.mpr hvE_ne
  set G : E3 := cbfvGSourceRepaired FB b vE vPar u vEMag
  set η : ℝ := min 1 (u / vEMag)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hu hvEMag_pos)
  have hη_le : η ≤ 1 := min_le_left 1 (u / vEMag)
  have hη_sq_ne : η ^ 2 ≠ 0 := pow_ne_zero 2 hη_pos.ne'
  have hη_half_ne : 1 - η ^ 2 / 2 ≠ 0 := by nlinarith [sq_nonneg η, hη_le]
  let ind : ℝ := if vEMag > u then 1 else 0
  let FBPar : ℝ := ⟪FB, b⟫; let FB₁ : ℝ := ⟪FB, e₁⟫; let FB₂ : ℝ := ⟪FB, e₂⟫
  have hFB_exp : FB = FB₂ • e₂ + FB₁ • e₁ + FBPar • b := by
    simpa only [FB₂, FB₁, FBPar, real_inner_comm e₂ FB, real_inner_comm e₁ FB,
      real_inner_comm b FB] using hframe.eq_inner_smul_add FB
  have hFBPerp : perpPart b FB = FB₂ • e₂ + FB₁ • e₁ := by
    rw [perpPart_def, show ⟪FB, b⟫ = FBPar from rfl]; nth_rw 1 [hFB_exp]; abel
  have he₁_FBPerp : ⟪e₁, perpPart b FB⟫ = FB₁ := by
    rw [hFBPerp, inner_add_right, real_inner_smul_right, real_inner_smul_right, he₁e₂,
      real_inner_self_eq_norm_sq, he₁_norm]; ring
  have hFBPerp_e₁ : ⟪perpPart b FB, e₁⟫ = FB₁ := by rw [real_inner_comm, he₁_FBPerp]
  let G₁ : ℝ := 2 / η ^ 2 * (FB₁ + ind * FBPar * (vPar / vEMag))
  let G₂ : ℝ := (1 / (1 - η ^ 2 / 2)) * FB₂
  have hG_exp : G = G₂ • e₂ + G₁ • e₁ + FBPar • b := by
    dsimp only [G]; rw [cbfvGSourceRepaired_def, cbfvGSource_def, parallelPart_def]; dsimp only
    rw [show unitDir vE = e₁ from rfl, hFBPerp_e₁, he₁_FBPerp, hFBPerp,
      show FB₂ • e₂ + FB₁ • e₁ - FB₁ • e₁ = FB₂ • e₂ by abel, smul_smul]
    change FBPar • b + G₂ • e₂ + G₁ • e₁ = G₂ • e₂ + G₁ • e₁ + FBPar • b; abel
  have hG_b : ⟪G, b⟫ = FBPar := by
    rw [hG_exp, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, he₂b, he₁b, real_inner_self_eq_norm_sq, hb]; ring
  have hG_perp : perpPart b G = G₂ • e₂ + G₁ • e₁ := by
    rw [perpPart_def, hG_b]; nth_rw 1 [hG_exp]; abel
  let D : ℝ → ℝ := fun φ ↦ vEMag ^ 2 + u ^ 2 + 2 * vEMag * u * Real.cos φ
  have hD_pos : ∀ φ : ℝ, 0 < D φ := fun φ ↦ cbfv_perp_denom_pos hne hvEMag_pos.le hu.le φ
  let c₁ : ℝ → ℝ := fun φ ↦ G₁ * (u ^ 2 * Real.sin φ ^ 2 / D φ) -
    vPar * FBPar * ((vEMag + u * Real.cos φ) / D φ) -
    G₂ * u * ((vEMag + u * Real.cos φ) * Real.sin φ / D φ)
  let c₂ : ℝ → ℝ := fun φ ↦ G₂ * (1 - u ^ 2 * Real.sin φ ^ 2 / D φ) -
    u * (((vPar * FBPar + G₁ * vEMag) + G₁ * u * Real.cos φ) * Real.sin φ / D φ)
  have hpt : ∀ φ : ℝ, cbfvEffectiveForce (gyroVelocity b vE vPar u φ) G b =
      c₂ φ • e₂ + c₁ φ • e₁ + FBPar • b := fun φ ↦ by
    let vP : E3 := (vEMag + u * Real.cos φ) • e₁ + (u * Real.sin φ) • e₂
    have hv_eq : gyroVelocity b vE vPar u φ = vPar • b + vP := by
      rw [gyroVelocity_def]; nth_rw 1 [(norm_smul_unitDir vE).symm]
      change vPar • b + vEMag • e₁ + u • (Real.cos φ • e₁ + Real.sin φ • e₂) = vPar • b + vP
      dsimp only [vP]; module
    have hvP_b : ⟪vP, b⟫ = 0 := by
      simp only [vP, inner_add_left, real_inner_smul_left, he₁b, he₂b, mul_zero, add_zero]
    have hvP_sq : ‖vP‖ ^ 2 = D φ := by
      dsimp only [vP, D]; rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, he₁_norm, real_inner_self_eq_norm_sq,
        he₂_norm, he₁e₂, he₂e₁]
      linear_combination u ^ 2 * Real.sin_sq_add_cos_sq φ
    have hvP_ne : vP ≠ 0 := fun h0 ↦ by
      have hsq0 : ‖vP‖ ^ 2 = 0 := by simp [h0]
      linarith [hvP_sq, hD_pos φ]
    have hvP_G : ⟪vP, perpPart b G⟫ = (vEMag + u * Real.cos φ) * G₁ + (u * Real.sin φ) * G₂ := by
      rw [hG_perp]; dsimp only [vP]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, he₂_norm, real_inner_self_eq_norm_sq,
        he₁_norm, he₁e₂, he₂e₁]; ring
    rw [hv_eq, cbfvEffectiveForce_decomp hb hvP_b hvP_ne vPar G, hG_b, hvP_G, hvP_sq]
    nth_rw 1 [hG_exp]; dsimp only [vP]
    have hDne : D φ ≠ 0 := (hD_pos φ).ne'
    have htrig : (vEMag + u * Real.cos φ) ^ 2 + u ^ 2 * Real.sin φ ^ 2 = D φ := by
      dsimp only [D]; linear_combination u ^ 2 * Real.sin_sq_add_cos_sq φ
    have hc1_eq : G₁ - (vPar * FBPar + ((vEMag + u * Real.cos φ) * G₁ + u * Real.sin φ * G₂)) /
        D φ * (vEMag + u * Real.cos φ) = c₁ φ := by
      dsimp only [c₁]; field_simp [hDne]; linear_combination -G₁ * htrig
    have hc2_eq : G₂ - (vPar * FBPar + ((vEMag + u * Real.cos φ) * G₁ + u * Real.sin φ * G₂)) /
        D φ * (u * Real.sin φ) = c₂ φ := by
      dsimp only [c₂]; field_simp [hDne]; ring
    rw [← hc1_eq, ← hc2_eq]; module
  have hdiv_cont : ∀ {num : ℝ → ℝ}, Continuous num → Continuous fun φ ↦ num φ / D φ :=
    fun hnum ↦ hnum.div (by fun_prop) fun φ ↦ (hD_pos φ).ne'
  have hdiv_int : ∀ num : ℝ → ℝ, Continuous num →
      IntervalIntegrable (fun φ ↦ num φ / D φ) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun _ hnum ↦ (hdiv_cont hnum).intervalIntegrable _ _
  have hc2_int : IntervalIntegrable (fun φ ↦ c₂ φ • e₂) MeasureTheory.volume 0 (2 * Real.pi) :=
    (((continuous_const.mul (continuous_const.sub (hdiv_cont (by fun_prop)))).sub
      (continuous_const.mul (hdiv_cont (by fun_prop)))).smul
      continuous_const).intervalIntegrable 0 (2 * Real.pi)
  have hc1_int : IntervalIntegrable (fun φ ↦ c₁ φ • e₁) MeasureTheory.volume 0 (2 * Real.pi) :=
    ((((continuous_const.mul (hdiv_cont (by fun_prop))).sub
      (continuous_const.mul (hdiv_cont (by fun_prop)))).sub
      (continuous_const.mul (hdiv_cont (by fun_prop)))).smul
      continuous_const).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 2 * Real.pi)
      (μ := MeasureTheory.volume) fun φ _ ↦ hpt φ,
    intervalIntegral.integral_add (hc2_int.add hc1_int) intervalIntegrable_const,
    intervalIntegral.integral_add hc2_int hc1_int, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_const, sub_zero, smul_add,
    smul_add, smul_smul, smul_smul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  have hsin_avg := cbfv_perp_sin_sq_avg hvEMag_pos hu hne
  have hc1_avg : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), c₁ φ = FB₁ := by
    dsimp only [c₁]
    rw [intervalIntegral.integral_sub ((hdiv_int _ (by fun_prop)).const_mul G₁ |>.sub
          ((hdiv_int _ (by fun_prop)).const_mul (vPar * FBPar)))
        ((hdiv_int _ (by fun_prop)).const_mul (G₂ * u)),
      intervalIntegral.integral_sub ((hdiv_int _ (by fun_prop)).const_mul G₁)
        ((hdiv_int _ (by fun_prop)).const_mul (vPar * FBPar)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, mul_sub, mul_sub, mul_left_comm (2 * Real.pi)⁻¹ G₁,
      mul_left_comm (2 * Real.pi)⁻¹ (vPar * FBPar), mul_left_comm (2 * Real.pi)⁻¹ (G₂ * u),
      hsin_avg, cbfv_perp_cos_avg hvEMag_pos hu hne, integral_add_mul_cos_mul_sin_div vEMag u,
      mul_zero, sub_zero]
    dsimp only [G₁, η, ind]; field_simp [hη_sq_ne, hvEMag_pos.ne']; ring
  have hc2_avg : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), c₂ φ = FB₂ := by
    dsimp only [c₂]
    rw [intervalIntegral.integral_sub
        ((intervalIntegrable_const.sub (hdiv_int _ (by fun_prop))).const_mul G₂)
        ((hdiv_int _ (by fun_prop)).const_mul u),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (hdiv_int _ (by fun_prop)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, mul_sub, ← mul_assoc,
      mul_comm (2 * Real.pi)⁻¹ G₂, mul_assoc, mul_sub,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), hsin_avg,
      mul_left_comm (2 * Real.pi)⁻¹ u,
      integral_affine_cos_mul_sin_div (vPar * FBPar + G₁ * vEMag) (G₁ * u) vEMag u,
      mul_zero, sub_zero]
    dsimp only [G₂, η]
    have h2η : 2 - min 1 (u / vEMag) ^ 2 ≠ 0 := by nlinarith [sq_nonneg η, hη_le]
    field_simp [hη_half_ne, h2η]
  rw [hc2_avg, hc1_avg, ← hFB_exp]

/-! ### Section 3.1: Half-Step Gyro-Evaluation and Second-Order Accuracy -/

private lemma rodriguesRotate_zero_vec (b : E3) (θ : ℝ) : rodriguesRotate b θ 0 = 0 := by
  simpa using rodriguesRotate_smul_vec b θ 0 0

/-- The initial gyrophase unit vector `initialGyroDir uMid b` coincides with the unit vector from
`halfGyrocenter` to `halfStepVec x₀ x₁` when `Ωc > 0`, `‖b‖ = 1`, `⟪uMid, b⟫ = 0`, and
`uMid ≠ 0` (`Eq. (24)`). -/
theorem initialGyroDir_eq_unitDir_sub {x₀ x₁ u₀ u₁ b : E3} {Ωc : ℝ} (hb : ‖b‖ = 1)
    (hΩ : 0 < Ωc) (hu : ⟪halfStepVec u₀ u₁, b⟫ = 0) (hne : halfStepVec u₀ u₁ ≠ 0) :
    unitDir (halfStepVec x₀ x₁ - halfGyrocenter x₀ x₁ u₀ u₁ b Ωc) =
      initialGyroDir (halfStepVec u₀ u₁) b := by
  set uMid := halfStepVec u₀ u₁
  have hcr : cross3 uMid b = (1 / 2 : ℝ) • (cross3 u₀ b + cross3 u₁ b) := by
    simp only [uMid, halfStepVec_def, cross3_smul_left, cross3_add_left]
  have hdiff : halfStepVec x₀ x₁ - halfGyrocenter x₀ x₁ u₀ u₁ b Ωc = (-Ωc⁻¹) • cross3 uMid b := by
    rw [halfGyrocenter_def, gyrocenter_def, gyrocenter_def, halfStepVec_def, halfStepVec_def, hcr]
    module
  have hcb_norm : ‖cross3 uMid b‖ = ‖uMid‖ := by
    rw [norm_cross3_of_inner_eq_zero hu, hb, mul_one]
  rw [hdiff, unitDir_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hΩ,
    hcb_norm, smul_smul, initialGyroDir_def]
  congr 1; field_simp [hΩ.ne', norm_ne_zero_iff.mpr hne]

/-- Exact algebraic expansion of `halfGyrocenter + halfGyroradius • initialGyroDir` relative
to `halfStepVec x₀ x₁` (Eq. (25)). -/
theorem halfGyrocenter_add_halfGyroradius_initialGyroDir (x₀ x₁ u₀ u₁ b : E3) (Ωc : ℝ) :
    halfGyrocenter x₀ x₁ u₀ u₁ b Ωc +
        halfGyroradius u₀ u₁ Ωc • initialGyroDir (halfStepVec u₀ u₁) b =
      halfStepVec x₀ x₁ +
        (1 - (‖u₁‖ + ‖u₀‖) / (2 * ‖halfStepVec u₀ u₁‖)) •
          (Ωc⁻¹ • cross3 (halfStepVec u₀ u₁) b) := by
  set uMid := halfStepVec u₀ u₁
  have hcr : (1 / 2 : ℝ) • (cross3 u₀ b + cross3 u₁ b) = cross3 uMid b := by
    simp only [uMid, halfStepVec_def, cross3_smul_left, cross3_add_left]
  rw [halfGyrocenter_def, gyrocenter_def, gyrocenter_def, halfStepVec_def, halfGyroradius_def,
    gyroradius_def, gyroradius_def, initialGyroDir_def, neg_smul]
  have hhalf : (1 / 2 : ℝ) • (x₀ + Ωc⁻¹ • cross3 u₀ b + (x₁ + Ωc⁻¹ • cross3 u₁ b)) =
      halfStepVec x₀ x₁ + Ωc⁻¹ • cross3 uMid b := by rw [← hcr, halfStepVec_def]; module
  rw [hhalf, smul_neg, smul_smul, smul_smul,
    show ((‖u₀‖ / Ωc + ‖u₁‖ / Ωc) / 2) * (1 / ‖uMid‖) =
      ((‖u₁‖ + ‖u₀‖) / (2 * ‖uMid‖)) * Ωc⁻¹ by ring]
  module

/-- Crank–Nicolson pure gyration step `u₁ - u₀ = α • cross3 (halfStepVec u₀ u₁) b` equals
Rodrigues rotation `u₁ = rodriguesRotate b (cnRotAngle α) u₀`. -/
theorem rodriguesRotate_cnRotAngle_of_step {b u₀ u₁ : E3} (hb : ‖b‖ = 1) (hu₀ : ⟪u₀, b⟫ = 0)
    (α : ℝ) (hstep : u₁ - u₀ = α • cross3 (halfStepVec u₀ u₁) b) :
    u₁ = rodriguesRotate b (cnRotAngle α) u₀ := by
  have hmid := halfStepVec_cn_eq hb hu₀ α hstep
  have hu₁ : u₁ = (2 : ℝ) • halfStepVec u₀ u₁ - u₀ := (two_smul_halfStepVec_sub u₀ u₁).symm
  rw [hu₁, hmid, rodriguesRotate_of_inner_eq_zero hu₀, cos_cnRotAngle, sin_cnRotAngle]
  have hden : 1 + α ^ 2 / 4 ≠ 0 := by positivity
  have h1 : (1 - α ^ 2 / 4) / (1 + α ^ 2 / 4) = 2 * (1 / (1 + α ^ 2 / 4)) - 1 := by
    field_simp [hden]; ring
  have h2 : α / (1 + α ^ 2 / 4) = 2 * (1 / (1 + α ^ 2 / 4)) * (α / 2) := by field_simp [hden]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, h1, h2]; module

/-- Exact cosine-angle identity `2 / (1 + cos (cnRotAngle α)) = 1 + α^2 / 4` (`Eq. (27)`). -/
theorem two_div_one_add_cos_cnRotAngle (α : ℝ) :
    2 / (1 + Real.cos (cnRotAngle α)) = 1 + α ^ 2 / 4 := by
  rw [cos_cnRotAngle]; field_simp [show 1 + α ^ 2 / 4 ≠ 0 by positivity]; ring

/-- Exact squared norm ratio `((‖u₁‖ + ‖u₀‖) / (2 ‖u^{n+1/2}‖))^2 = 1 + α^2 / 4` under
Crank–Nicolson rotation `u₁ = rodriguesRotate b (cnRotAngle α) u₀` (`Eq. (27)`). -/
theorem halfGyroradius_ratio_sq_eq {b u₀ u₁ : E3} (hb : ‖b‖ = 1) (hu₀ : ⟪u₀, b⟫ = 0)
    (hu₀_ne : u₀ ≠ 0) (α : ℝ) (hu₁ : u₁ = rodriguesRotate b (cnRotAngle α) u₀) :
    ((‖u₁‖ + ‖u₀‖) / (2 * ‖halfStepVec u₀ u₁‖)) ^ 2 = 2 / (1 + Real.cos (cnRotAngle α)) ∧
      ((‖u₁‖ + ‖u₀‖) / (2 * ‖halfStepVec u₀ u₁‖)) ^ 2 = 1 + α ^ 2 / 4 := by
  have hu₁_norm : ‖u₁‖ = ‖u₀‖ := by rw [hu₁, norm_rodriguesRotate hb]
  have hsum_sq :
      (2 * ‖halfStepVec u₀ u₁‖) ^ 2 = 2 * (1 + Real.cos (cnRotAngle α)) * ‖u₀‖ ^ 2 := by
    have h2 : (2 : ℝ) • halfStepVec u₀ u₁ = u₁ + u₀ := by rw [halfStepVec_def]; module
    nth_rw 1 [← Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    rw [← norm_smul, h2, hu₁]; exact norm_rodriguesRotate_add_self_sq hb hu₀ (cnRotAngle α)
  have hcos_pos : 0 < 1 + Real.cos (cnRotAngle α) := by
    rw [cos_cnRotAngle]; have hden : 0 < 1 + α ^ 2 / 4 := by positivity
    rw [show 1 + (1 - α ^ 2 / 4) / (1 + α ^ 2 / 4) = 2 / (1 + α ^ 2 / 4) by
      field_simp [hden.ne']; ring]; positivity
  have hu₀_sq_ne : ‖u₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀_ne)
  have hfirst :
      ((‖u₁‖ + ‖u₀‖) / (2 * ‖halfStepVec u₀ u₁‖)) ^ 2 = 2 / (1 + Real.cos (cnRotAngle α)) := by
    rw [div_pow, hu₁_norm, hsum_sq, show (‖u₀‖ + ‖u₀‖) ^ 2 = 4 * ‖u₀‖ ^ 2 by ring]
    field_simp [hcos_pos.ne', hu₀_sq_ne]; ring
  exact ⟨hfirst, hfirst.trans (two_div_one_add_cos_cnRotAngle α)⟩

/-- Exact square-root formula for `1 - (‖u₁‖ + ‖u₀‖) / (2 ‖u^{n+1/2}‖)` (`Eq. (28)`). -/
theorem one_sub_halfGyroradius_ratio_eq {b u₀ u₁ : E3} (hb : ‖b‖ = 1) (hu₀ : ⟪u₀, b⟫ = 0)
    (hu₀_ne : u₀ ≠ 0) (α : ℝ) (hu₁ : u₁ = rodriguesRotate b (cnRotAngle α) u₀) :
    1 - (‖u₁‖ + ‖u₀‖) / (2 * ‖halfStepVec u₀ u₁‖) = 1 - Real.sqrt (1 + α ^ 2 / 4) := by
  have hnn : 0 ≤ (‖u₁‖ + ‖u₀‖) / (2 * ‖halfStepVec u₀ u₁‖) := by positivity
  rw [← Real.sqrt_sq hnn, (halfGyroradius_ratio_sq_eq hb hu₀ hu₀_ne α hu₁).2]

/-- Quadratic bound `0 ≤ √(1 + α²/4) - 1 ≤ α²/8` and quartic remainder
`|1 - √(1 + α²/4) + α²/8| ≤ α⁴/128` (`Eq. (28)`). -/
theorem sqrt_one_add_sq_div_four_bounds (α : ℝ) :
    0 ≤ Real.sqrt (1 + α ^ 2 / 4) - 1 ∧
      Real.sqrt (1 + α ^ 2 / 4) - 1 ≤ α ^ 2 / 8 ∧
      |1 - Real.sqrt (1 + α ^ 2 / 4) + α ^ 2 / 8| ≤ α ^ 4 / 128 := by
  have h1 : 1 ≤ Real.sqrt (1 + α ^ 2 / 4) := by
    nth_rw 1 [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
  have h2 : Real.sqrt (1 + α ^ 2 / 4) ≤ 1 + α ^ 2 / 8 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (α ^ 2)]⟩
  have hpos_sum : 2 ≤ 1 + α ^ 2 / 8 + Real.sqrt (1 + α ^ 2 / 4) := by linarith [sq_nonneg α]
  have hs : Real.sqrt (1 + α ^ 2 / 4) ^ 2 = 1 + α ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hdiff : (1 + α ^ 2 / 8) - Real.sqrt (1 + α ^ 2 / 4) =
      (α ^ 4 / 64) / (1 + α ^ 2 / 8 + Real.sqrt (1 + α ^ 2 / 4)) :=
    eq_div_of_mul_eq (by linarith) (by linear_combination -hs)
  have hrem_nn : 0 ≤ 1 - Real.sqrt (1 + α ^ 2 / 4) + α ^ 2 / 8 := by linarith
  have hrem_le : 1 - Real.sqrt (1 + α ^ 2 / 4) + α ^ 2 / 8 ≤ α ^ 4 / 128 := by
    rw [show 1 - Real.sqrt (1 + α ^ 2 / 4) + α ^ 2 / 8 =
        (1 + α ^ 2 / 8) - Real.sqrt (1 + α ^ 2 / 4) by ring, hdiff,
      show α ^ 4 / 128 = (α ^ 4 / 64) / 2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpos_sum
  exact ⟨by linarith, by linarith, by rwa [abs_of_nonneg hrem_nn]⟩

/-- Second-order $O(\Delta t^2)$ spatial agreement between `halfGyrocenter + halfGyroradius •
initialGyroDir` and `halfStepVec x₀ x₁` under `u₁ = rodriguesRotate b (cnRotAngle (Ωc * dt)) u₀`
(`Eq. (28)`). -/
theorem halfGyrocenter_add_halfGyroradius_sub_halfStepVec_norm_le {b u₀ u₁ : E3} (x₀ x₁ : E3)
    (hb : ‖b‖ = 1) (hu₀ : ⟪u₀, b⟫ = 0) (Ωc dt : ℝ)
    (hu₁ : u₁ = rodriguesRotate b (cnRotAngle (Ωc * dt)) u₀) :
    ‖halfGyrocenter x₀ x₁ u₀ u₁ b Ωc +
        halfGyroradius u₀ u₁ Ωc • initialGyroDir (halfStepVec u₀ u₁) b - halfStepVec x₀ x₁‖ ≤
      (‖u₀‖ * |Ωc| / 8) * dt ^ 2 := by
  rw [halfGyrocenter_add_halfGyroradius_initialGyroDir, add_sub_cancel_left]
  set uMid := halfStepVec u₀ u₁
  by_cases hΩ : Ωc = 0; · simp [hΩ]
  by_cases hu₀_ne : u₀ = 0
  · have hu₁_zero : u₁ = 0 := by rw [hu₁, hu₀_ne, rodriguesRotate_zero_vec]
    simp [uMid, halfStepVec_def, hu₀_ne, hu₁_zero]
  have hratio := one_sub_halfGyroradius_ratio_eq hb hu₀ hu₀_ne (Ωc * dt) hu₁
  have hbounds := sqrt_one_add_sq_div_four_bounds (Ωc * dt)
  have huMid_b : ⟪uMid, b⟫ = 0 := by
    simp only [uMid, halfStepVec_def, real_inner_smul_left, inner_add_left, hu₁,
      inner_rodriguesRotate_axis hb, hu₀, add_zero, mul_zero]
  have hcb_norm : ‖cross3 uMid b‖ = ‖uMid‖ := by
    rw [norm_cross3_of_inner_eq_zero huMid_b, hb, mul_one]
  have huMid_le : ‖uMid‖ ≤ ‖u₀‖ := by
    have h1 : ‖u₀ + u₁‖ ≤ 2 * ‖u₀‖ := by
      have hna := norm_add_le u₀ u₁; rw [hu₁, norm_rodriguesRotate hb] at hna
      rw [hu₁]; linarith
    rw [show uMid = (1 / 2 : ℝ) • (u₀ + u₁) from halfStepVec_def u₀ u₁, norm_smul,
      Real.norm_of_nonneg (by norm_num)]; linarith
  have hdiff_abs : |1 - (‖u₁‖ + ‖u₀‖) / (2 * ‖uMid‖)| ≤ (Ωc * dt) ^ 2 / 8 := by
    rw [hratio, abs_sub_comm, abs_of_nonneg hbounds.1]; exact hbounds.2.1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, hcb_norm]
  calc |1 - (‖u₁‖ + ‖u₀‖) / (2 * ‖uMid‖)| * (|Ωc|⁻¹ * ‖uMid‖)
      ≤ ((Ωc * dt) ^ 2 / 8) * (|Ωc|⁻¹ * ‖u₀‖) := by gcongr
    _ = (‖u₀‖ * |Ωc| / 8) * dt ^ 2 := by
      rw [mul_pow, ← sq_abs Ωc]; field_simp [abs_ne_zero.mpr hΩ]

/-- Exact vanishing of the sum of `n_g ≥ 2` equispaced gyrosample unit directions in `b⊥`
when `‖b‖ = 1` and `⟪n₁, b⟫ = 0`. -/
theorem sum_gyroSampleDir_eq_zero {b n₁ : E3} (hb : ‖b‖ = 1) (hn₁ : ⟪n₁, b⟫ = 0)
    {ng : ℕ} (hng : 2 ≤ ng) :
    ∑ k ∈ Finset.range ng, gyroSampleDir b n₁ ng k = 0 := by
  let S : E3 := ∑ k ∈ Finset.range ng, gyroSampleDir b n₁ ng k
  let θ : ℝ := 2 * Real.pi / (ng : ℝ)
  have hS_b : ⟪S, b⟫ = 0 := by
    dsimp only [S]; rw [sum_inner]; exact Finset.sum_eq_zero fun k _ ↦
      inner_gyroSampleDir_axis hb hn₁ ng k
  have hrot_sum : ∀ m : ℕ, rodriguesRotate b θ (∑ k ∈ Finset.range m, gyroSampleDir b n₁ ng k) =
      ∑ k ∈ Finset.range m, rodriguesRotate b θ (gyroSampleDir b n₁ ng k) := fun m ↦ by
    induction m with
    | zero => rw [Finset.sum_range_zero, rodriguesRotate_zero_vec, Finset.sum_range_zero]
    | succ m ih => rw [Finset.sum_range_succ, rodriguesRotate_add_vec, ih, Finset.sum_range_succ]
  have hS_rot : rodriguesRotate b θ S = S := by
    dsimp only [S]; rw [hrot_sum]
    have hsucc : ∑ k ∈ Finset.range ng, rodriguesRotate b θ (gyroSampleDir b n₁ ng k) =
        ∑ k ∈ Finset.range ng, gyroSampleDir b n₁ ng (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ (gyroSampleDir_succ hb n₁ ng k).symm
    have hend : gyroSampleDir b n₁ ng ng = gyroSampleDir b n₁ ng 0 := by
      rw [gyroSampleDir_def, gyroSampleDir_zero,
        show 2 * Real.pi * (ng : ℝ) / (ng : ℝ) = 2 * Real.pi by
          field_simp [Nat.cast_ne_zero.mpr (by omega : 0 < ng).ne'], rodriguesRotate_two_pi]
    have hshift := Finset.sum_range_succ' (fun k ↦ gyroSampleDir b n₁ ng k) ng
    have hshift2 := Finset.sum_range_succ (fun k ↦ gyroSampleDir b n₁ ng k) ng
    rw [hend] at hshift2; rw [hsucc]; exact add_right_cancel (hshift.symm.trans hshift2)
  have hinner : ‖S‖ ^ 2 = Real.cos θ * ‖S‖ ^ 2 := by
    nth_rw 1 [← real_inner_self_eq_norm_sq, ← hS_rot]
    exact inner_rodriguesRotate_self_of_inner_eq_zero hS_b θ
  have hθ_pos : 0 < θ := div_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega))
  have hθ_le : θ ≤ Real.pi := by
    dsimp only [θ]; rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    have hng_real : (2 : ℝ) ≤ ng := by exact_mod_cast hng
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
  rcases mul_eq_zero.mp (show (1 - Real.cos θ) * ‖S‖ ^ 2 = 0 by linarith) with h1 | h2
  · exact absurd (sub_eq_zero.mp h1).symm hcos_lt.ne
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)

/-- Exactness of the explicit $n_g$-point `gyroAvgE` operator on affine electric fields
`E(x) = E₀ + L x` for every `ng ≥ 2` (`Eq. (21)`). -/
theorem gyroAvgE_affine_eq (E₀ : E3) (L : E3 →ₗ[ℝ] E3) (xc : E3) (ρ : ℝ) {b n₁ : E3}
    (hb : ‖b‖ = 1) (hn₁ : ⟪n₁, b⟫ = 0) {ng : ℕ} (hng : 2 ≤ ng) :
    gyroAvgE (fun x ↦ E₀ + L x) xc ρ b n₁ ng = E₀ + L xc := by
  have hng_ne : (ng : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k : ℕ, E₀ + L (xc + ρ • gyroSampleDir b n₁ ng k) =
      (E₀ + L xc) + ρ • L (gyroSampleDir b n₁ ng k) := fun k ↦ by rw [map_add, map_smul]; abel
  rw [gyroAvgE_def]; simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ ng,
    ← Finset.smul_sum, ← map_sum, sum_gyroSampleDir_eq_zero hb hn₁ hng, map_zero, smul_zero,
    add_zero, smul_smul, one_div_mul_cancel hng_ne, one_smul]

/-! ### Section 4.1: Bessel $J_0$ FLR Asymptotic Theory -/

/-- Exact circular gyro-average of a 1D sinusoidal profile in terms of `Real.besselJ 0`:
`(2π)⁻¹ ∫_0^{2π} cos(kPerp * (yc + ρ sin φ)) dφ = J₀(kPerp * ρ) cos(kPerp * yc)`. -/
theorem cos_gyroAverage_eq_besselJ (kPerp ρ yc : ℝ) :
    (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (kPerp * (yc + ρ * Real.sin φ)) =
      Real.besselJ 0 (kPerp * ρ) * Real.cos (kPerp * yc) := by
  let x : ℝ := kPerp * ρ; let α : ℝ := kPerp * yc
  have hexpand : ∀ φ : ℝ, Real.cos (kPerp * (yc + ρ * Real.sin φ)) =
      Real.cos α * Real.cos (x * Real.sin φ) - Real.sin α * Real.sin (x * Real.sin φ) :=
    fun φ ↦ by rw [show kPerp * (yc + ρ * Real.sin φ) = α + x * Real.sin φ by ring, Real.cos_add]
  have hodd_sin : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (x * Real.sin φ) = 0 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun φ : ℝ ↦ Real.sin (x * Real.sin φ)) (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi)
    simp_rw [Real.sin_two_pi_sub, mul_neg, Real.sin_neg] at hsub
    rw [sub_self, sub_zero, intervalIntegral.integral_neg] at hsub; linarith
  have heven_cos : ∫ φ in Real.pi..(2 * Real.pi), Real.cos (x * Real.sin φ) =
      ∫ φ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin φ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun φ : ℝ ↦ Real.cos (x * Real.sin φ)) (a := (0 : ℝ)) (b := Real.pi) (2 * Real.pi)
    simp_rw [Real.sin_two_pi_sub, mul_neg, Real.cos_neg] at hsub
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub; exact hsub.symm
  have hbessel : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.sin φ) =
      Real.besselJ 0 x := by
    have hb := Real.besselJ_int_eq_integral 0 x
    simp only [Int.cast_zero, zero_mul, sub_zero] at hb
    rw [hb, ← intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) Real.pi (2 * Real.pi)),
      heven_cos, two_mul]
    field_simp [Real.pi_ne_zero]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hodd_sin, mul_zero,
    sub_zero, mul_left_comm, hbessel, mul_comm]

/-- Exact Bessel-$J_0$ gyro-averaged $\mathbf{E} \times \mathbf{B}$ drift for the 1D sinusoidal
field `E(x) = cos(kPerp * ⟪x, e₁⟫) • e₁` in uniform `B = B₀ • e₂` (`Section 4.1`). -/
theorem sinusoidE_gyroAverage_exbDrift {e₀ e₁ e₂ : E3} (hf : IsRightHandedFrame3 e₀ e₁ e₂)
    {B₀ : ℝ} (hB₀ : B₀ ≠ 0) (kPerp ρ : ℝ) :
    (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..(2 * Real.pi),
        exbDrift (Real.cos (kPerp * ⟪(0 : E3) + ρ • (Real.cos φ • e₀ + Real.sin φ • e₁), e₁⟫)
          • e₁) (B₀ • e₂) =
      Real.besselJ 0 (kPerp * ρ) • ((1 / B₀) • e₀) := by
  have hpt : ∀ φ : ℝ,
      exbDrift (Real.cos (kPerp * ⟪(0 : E3) + ρ • (Real.cos φ • e₀ + Real.sin φ • e₁), e₁⟫)
          • e₁) (B₀ • e₂) =
        (Real.cos (kPerp * (0 + ρ * Real.sin φ)) / B₀) • e₀ := fun φ ↦ by
    have hinner :
        ⟪(0 : E3) + ρ • (Real.cos φ • e₀ + Real.sin φ • e₁), e₁⟫ = 0 + ρ * Real.sin φ := by
      rw [zero_add, real_inner_smul_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hf.inner_t_n, hf.inner_n_n, mul_zero, zero_add, mul_one, zero_add]
    rw [hinner, exbDrift_def, norm_smul, Real.norm_eq_abs, hf.norm_b, mul_one, sq_abs,
      cross3_smul_left, cross3_smul_right, hf.cross3_n_b, smul_smul, smul_smul]
    congr 1; field_simp [hB₀]
  simp_rw [hpt]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, smul_smul,
    ← mul_div_assoc, cos_gyroAverage_eq_besselJ kPerp ρ 0, mul_zero, Real.cos_zero, mul_one,
    smul_smul]; congr 1; ring

/-- Quartic Taylor remainder bound `|J₀(x) - (1 - x² / 4)| ≤ x⁴ / 64` for `|x| ≤ 2`,
justifying `v_E ≈ v_{E,gc}(1 - k_⊥² ρ² / 4)` in Section 4.1 (`k_⊥ ρ ≲ 1`). -/
theorem abs_besselJ_zero_sub_quadratic_le {x : ℝ} (hx : |x| ≤ 2) :
    |Real.besselJ 0 x - (1 - x ^ 2 / 4)| ≤ x ^ 4 / 64 := by
  let f : ℕ → ℝ := fun j ↦ (x / 2) ^ (2 * j) / (j.factorial : ℝ) ^ 2
  have hsum_r : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * f j) (Real.besselJ 0 x) := by
    have hre := Complex.hasSum_re (Complex.hasSum_besselJ_natCast 0 (x : ℂ))
    rw [show Complex.re (Complex.besselJ ((0 : ℕ) : ℂ) (x : ℂ)) = Real.besselJ 0 x by
      simp [Real.besselJ_eq_re]] at hre
    refine hre.congr_fun fun j ↦ ?_; dsimp only [f]
    have hterm : (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + 0) /
        ((j.factorial : ℂ) * ((j + 0).factorial : ℂ)) =
        (((-1 : ℝ) ^ j * ((x / 2) ^ (2 * j) / (j.factorial : ℝ) ^ 2) : ℝ) : ℂ) := by
      simp only [Nat.add_zero, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast,
        sq, mul_div_assoc']
    rw [hterm, Complex.ofReal_re]
  have hbound_x : (x / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs (x / 2)]
    nlinarith [abs_nonneg (x / 2),
      show |x / 2| ≤ 1 by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith]
  have hf_anti : Antitone f := by
    refine antitone_nat_of_succ_le fun j ↦ ?_; dsimp only [f]
    have hfac : ((j + 1).factorial : ℝ) = (j + 1 : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hpow : (x / 2) ^ (2 * (j + 1)) = ((x / 2) ^ 2) ^ j * (x / 2) ^ 2 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, pow_mul]
    rw [hpow, hfac, mul_pow, pow_mul]
    have hj_ge : (1 : ℝ) ≤ (j + 1 : ℝ) ^ 2 := by nlinarith [j.cast_nonneg (α := ℝ)]
    have hden_pos : 0 < (j.factorial : ℝ) ^ 2 := by positivity
    calc ((x / 2) ^ 2) ^ j * (x / 2) ^ 2 / ((j + 1 : ℝ) ^ 2 * (j.factorial : ℝ) ^ 2)
        ≤ ((x / 2) ^ 2) ^ j * 1 / (1 * (j.factorial : ℝ) ^ 2) := by gcongr
      _ = ((x / 2) ^ 2) ^ j / (j.factorial : ℝ) ^ 2 := by ring
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun j ↦ by dsimp only [f]; rw [pow_mul]; positivity)
      (fun j ↦ ?_) (Real.summable_pow_div_factorial ((x / 2) ^ 2))
    dsimp only [f]; rw [pow_mul]
    have h1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hfac_ge : (j.factorial : ℝ) ≤ (j.factorial : ℝ) ^ 2 := by nlinarith
    gcongr
  have herr := alternating_series_error_bound f hf_anti hf_sum 2
  rwa [hsum_r.tsum_eq, show ∑ i ∈ Finset.range 2, (-1 : ℝ) ^ i * f i = 1 - x ^ 2 / 4 by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; dsimp only [f]; norm_num; ring,
    show f 2 = x ^ 4 / 64 by dsimp only [f]; norm_num; ring] at herr

end Papers.arxiv_2312_00730
