module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "Isotonic
   Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale
   Parameters of a Bivariate Distribution: A Unified Study", arXiv:2301.00690,
   https://arxiv.org/abs/2301.00690. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.00690/README.md.
-/

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility
public import Papers.arxiv_2301_00690.LocationAdmissibility

/-!
# Admissibility of Isotonic Regression Estimators of Scale Parameters

This module formalizes Section 5 of Garg and Misra (2023), *Isotonic Regression Estimators For
Simultaneous Estimation of Order Restricted Location/Scale Parameters of a Bivariate Distribution:
A Unified Study* (`arXiv:2301.00690v1`):

* Scale family `f_θ(x₁, x₂) = (1 / (θ₁ θ₂)) f(x₁ / θ₁, x₂ / θ₂)` on
  `Θ₀ = {(θ₁, θ₂) ∈ ℝ_{++}² : θ₁ ≤ θ₂}` (`\eqref{eq:5.1}`) and weighted sum of squared errors
  loss `L(θ, a) = p₁ (a₁ - θ₁)² + p₂ (a₂ - θ₂)²` (`\eqref{eq:5.2}`).
* Characterization of scale-equivariant estimators and optimality of the best scale equivariant
  estimator (BSEE) `δ₀(X) = (c_{0,1} X₁, c_{0,2} X₂)` where `c_{0,i} = E[Z_i] / E[Z_i²]`.
* Isotonic regression estimators (IREs) `δ_α^M` based on the BSEE
  (`\eqref{eq:5.3}`–`\eqref{eq:5.4}`), their exact quadratic risk deviation, and the unique risk
  minimizer `α(λ)` (`\eqref{eq:5.5}`).
* Likelihood-ratio and stochastic dominance of the tilted family `S_λ` (`\eqref{eq:5.6}`),
  **Lemma 5.1 (a)–(b)**, and **Theorem 5.1 (a)–(b)**.
-/

@[expose] public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

/-! ### Scale Family, Scale-Equivariant Estimators, and BSEE -/

section ScaleSetup

/-- Bivariate scale family density `f_θ(x₁, x₂) = (1 / (θ₁ θ₂)) f(x₁ / θ₁, x₂ / θ₂)`
(`\eqref{eq:5.1}`). -/
noncomputable def scalePdf (f : ℝ × ℝ → ℝ) (θ x : ℝ × ℝ) : ℝ :=
  (1 / (θ.1 * θ.2)) * f (x.1 / θ.1, x.2 / θ.2)

@[simp]
theorem scalePdf_def (f : ℝ × ℝ → ℝ) (θ x : ℝ × ℝ) :
    scalePdf f θ x = (1 / (θ.1 * θ.2)) * f (x.1 / θ.1, x.2 / θ.2) := rfl

/-- Bivariate scale probability measure induced by `scalePdf f θ`. -/
noncomputable def scaleMeasure (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  densityMeasure volume (scalePdf f θ)

@[simp]
theorem scaleMeasure_def (f : ℝ × ℝ → ℝ) (θ : ℝ × ℝ) :
    scaleMeasure f θ = densityMeasure volume (scalePdf f θ) := rfl

private lemma scale_fubini_aux {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hint : Integrable g (scaleMeasure f θ)) :
    Integrable (fun z : ℝ × ℝ ↦
        (ENNReal.ofReal (f z)).toReal • g (θ.1 * z.1, θ.2 * z.2)) volume ∧
      ∫ x, g x ∂(scaleMeasure f θ) =
        ∫ z, g (θ.1 * z.1, θ.2 * z.2) ∂(densityMeasure volume f) := by
  have hmeas_θ : Measurable (scalePdf f θ) :=
    measurable_const.mul
      (hf_meas.comp ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)))
  rw [scaleMeasure_def, densityMeasure_def] at hint
  let φ : ℝ × ℝ → ℝ := fun x ↦ (ENNReal.ofReal (scalePdf f θ x)).toReal • g x
  have hφ_meas : Measurable φ :=
    (ENNReal.measurable_toReal.comp hmeas_θ.ennreal_ofReal).smul hg_meas
  have hint_vol : Integrable φ (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [φ, smul_eq_mul, mul_comm] using
      (integrable_withDensity_iff hmeas_θ.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).1 hint
  have hprod1 := (integrable_prod_iff hφ_meas.aestronglyMeasurable).1 hint_vol
  let ψ : ℝ × ℝ → ℝ := fun p ↦ θ.2 * φ (p.1, θ.2 * p.2)
  have hψ_meas : Measurable ψ :=
    measurable_const.mul
      (hφ_meas.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  have h_scale_slice : ∀ x₁ : ℝ, ∀ h : ℝ → ℝ,
      (∫ z₂ : ℝ, θ.2 * h (θ.2 * z₂)) = ∫ x₂ : ℝ, h x₂ := by
    intro _ h
    have hs := Measure.integral_comp_mul_left h θ.2
    rw [abs_inv, abs_of_pos hθ₂, smul_eq_mul] at hs
    have hm := congr_arg (fun r ↦ θ.2 * r) hs
    rw [← mul_assoc, mul_inv_cancel₀ hθ₂.ne', one_mul, ← integral_const_mul] at hm
    exact hm
  have hint_ψ : Integrable ψ (volume.prod volume) := by
    refine (integrable_prod_iff hψ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hprod1.1] with x₁ hx₁
      exact (hx₁.comp_mul_left' hθ₂.ne').const_mul θ.2
    · have h_norm_eq : (fun x₁ : ℝ ↦ ∫ z₂ : ℝ, ‖ψ (x₁, z₂)‖) =
          fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖φ (x₁, x₂)‖ := by
        ext x₁
        have h_pt : ∀ z₂ : ℝ, ‖ψ (x₁, z₂)‖ = θ.2 * ‖φ (x₁, θ.2 * z₂)‖ := fun z₂ ↦ by
          dsimp [ψ]
          rw [abs_mul, abs_of_pos hθ₂]
        simp_rw [h_pt]
        exact h_scale_slice x₁ (fun x₂ ↦ ‖φ (x₁, x₂)‖)
      rw [h_norm_eq]
      exact hprod1.2
  let χ : ℝ × ℝ → ℝ := fun z ↦ θ.1 * ψ (θ.1 * z.1, z.2)
  have hχ_meas : Measurable χ :=
    measurable_const.mul
      (hψ_meas.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd))
  have hprod2 := (integrable_prod_iff hψ_meas.aestronglyMeasurable).1 hint_ψ
  have h_scale_slice1 : ∀ z₂ : ℝ, ∀ h : ℝ → ℝ,
      (∫ z₁ : ℝ, θ.1 * h (θ.1 * z₁)) = ∫ x₁ : ℝ, h x₁ := by
    intro _ h
    have hs := Measure.integral_comp_mul_left h θ.1
    rw [abs_inv, abs_of_pos hθ₁, smul_eq_mul] at hs
    have hm := congr_arg (fun r ↦ θ.1 * r) hs
    rw [← mul_assoc, mul_inv_cancel₀ hθ₁.ne', one_mul, ← integral_const_mul] at hm
    exact hm
  have hint_χ : Integrable χ (volume.prod volume) := by
    refine (integrable_prod_iff hχ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · have hqmp : QuasiMeasurePreserving (fun z₁ : ℝ ↦ θ.1 * z₁) volume volume := by
        refine ⟨(measurable_id.const_mul θ.1).aemeasurable, ?_⟩
        have hmap : Measure.map (fun z₁ : ℝ ↦ θ.1 * z₁) volume =
            ENNReal.ofReal |(θ.1 ^ Module.finrank ℝ ℝ)⁻¹| • volume := by
          have hsmul : (fun z₁ : ℝ ↦ θ.1 * z₁) = (fun x : ℝ ↦ θ.1 • x) :=
            funext fun _ ↦ (smul_eq_mul _ _).symm
          rw [hsmul]
          exact Measure.map_addHaar_smul volume hθ₁.ne'
        rw [hmap]
        exact Measure.smul_absolutelyContinuous
      filter_upwards [QuasiMeasurePreserving.ae hqmp hprod2.1] with z₁ hz₁
      exact hz₁.const_mul θ.1
    · have h_norm_eq : (fun z₁ : ℝ ↦ ∫ z₂ : ℝ, ‖χ (z₁, z₂)‖) =
          fun z₁ : ℝ ↦ θ.1 * ∫ z₂ : ℝ, ‖ψ (θ.1 * z₁, z₂)‖ := by
        ext z₁
        have h_pt : ∀ z₂ : ℝ, ‖χ (z₁, z₂)‖ = θ.1 * ‖ψ (θ.1 * z₁, z₂)‖ := fun z₂ ↦ by
          dsimp [χ]
          rw [abs_mul, abs_of_pos hθ₁]
        simp_rw [h_pt, integral_const_mul]
      rw [h_norm_eq]
      exact (hprod2.2.comp_mul_left' hθ₁.ne').const_mul θ.1
  have hχ_eq : χ = fun z : ℝ × ℝ ↦
      (ENNReal.ofReal (f z)).toReal • g (θ.1 * z.1, θ.2 * z.2) := by
    ext z
    dsimp [χ, ψ, φ, scalePdf]
    have h1 : (θ.1 * z.1) / θ.1 = z.1 := mul_div_cancel_left₀ z.1 hθ₁.ne'
    have h2 : (θ.2 * z.2) / θ.2 = z.2 := mul_div_cancel_left₀ z.2 hθ₂.ne'
    rw [h1, h2, ENNReal.ofReal_mul (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp [hθ₁.ne', hθ₂.ne']
  refine ⟨?_, ?_⟩
  · rw [Measure.volume_eq_prod, ← hχ_eq]
    exact hint_χ
  · rw [scaleMeasure_def, densityMeasure_def, densityMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hmeas_θ.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      Measure.volume_eq_prod, integral_prod _ hint_vol]
    have h_step1 : (∫ x₁ : ℝ, ∫ x₂ : ℝ, φ (x₁, x₂)) =
        ∫ z₂ : ℝ, ∫ x₁ : ℝ, ψ (x₁, z₂) := by
      have h1 : ∀ x₁ : ℝ, (∫ x₂ : ℝ, φ (x₁, x₂)) = ∫ z₂ : ℝ, ψ (x₁, z₂) := fun x₁ ↦
        (h_scale_slice x₁ (fun x₂ ↦ φ (x₁, x₂))).symm
      simp_rw [h1]
      exact (integral_prod ψ hint_ψ).symm.trans (integral_prod_symm ψ hint_ψ)
    have h_step2 : (∫ z₂ : ℝ, ∫ x₁ : ℝ, ψ (x₁, z₂)) =
        ∫ z : ℝ × ℝ, χ z ∂(volume.prod volume) := by
      have h2 : ∀ z₂ : ℝ, (∫ x₁ : ℝ, ψ (x₁, z₂)) = ∫ z₁ : ℝ, χ (z₁, z₂) := fun z₂ ↦
        (h_scale_slice1 z₂ (fun x₁ ↦ ψ (x₁, z₂))).symm
      simp_rw [h2]
      exact (integral_prod_symm χ hint_χ).symm
    rw [h_step1, h_step2, ← Measure.volume_eq_prod, hχ_eq]

/-- Scale change of variables for expectations under `scaleMeasure f θ` when `θ₁ > 0, θ₂ > 0`. -/
theorem integral_scaleMeasure {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hint : Integrable g (scaleMeasure f θ)) :
    ∫ x, g x ∂(scaleMeasure f θ) =
      ∫ z, g (θ.1 * z.1, θ.2 * z.2) ∂(densityMeasure volume f) :=
  (scale_fubini_aux hf_meas hθ₁ hθ₂ hg_meas hint).2

/-- Scale change of variables preserving `Integrable` from `scaleMeasure f θ` to
`densityMeasure volume f`. -/
theorem integrable_scaleMeasure {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g)
    (hint : Integrable g (scaleMeasure f θ)) :
    Integrable (fun z : ℝ × ℝ ↦ g (θ.1 * z.1, θ.2 * z.2)) (densityMeasure volume f) := by
  rw [densityMeasure_def]
  refine (integrable_withDensity_iff hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).2 ?_
  simpa only [smul_eq_mul, mul_comm] using
    (scale_fubini_aux hf_meas hθ₁ hθ₂ hg_meas hint).1

/-- Scale equivariance under the multiplicative group `g_{c₁,c₂}(x₁, x₂) = (c₁ x₁, c₂ x₂)` on
`(0, ∞)²`. -/
def IsScaleEquivariant (δ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ c x : ℝ × ℝ, 0 < c.1 → 0 < c.2 → 0 < x.1 → 0 < x.2 →
    δ (c.1 * x.1, c.2 * x.2) = (c.1 * (δ x).1, c.2 * (δ x).2)

/-- Scale-equivariant estimator `δ_c(x) = (c₁ x₁, c₂ x₂)`. -/
def scaleEquivEst (c x : ℝ × ℝ) : ℝ × ℝ :=
  (c.1 * x.1, c.2 * x.2)

@[simp]
theorem scaleEquivEst_def (c x : ℝ × ℝ) :
    scaleEquivEst c x = (c.1 * x.1, c.2 * x.2) := rfl

/-- Characterization of scale-equivariant estimators on `(0, ∞)²`: `δ` is scale equivariant iff
`δ(x₁, x₂) = (c₁ x₁, c₂ x₂)` on `(0, ∞)²` for some `c = (c₁, c₂) ∈ ℝ²`. -/
theorem isScaleEquivariant_iff (δ : ℝ × ℝ → ℝ × ℝ) :
    IsScaleEquivariant δ ↔
      ∃ c : ℝ × ℝ, ∀ x : ℝ × ℝ, 0 < x.1 → 0 < x.2 → δ x = scaleEquivEst c x := by
  constructor
  · intro h
    refine ⟨((δ (1, 1)).1, (δ (1, 1)).2), fun x hx₁ hx₂ ↦ ?_⟩
    have hx := h x (1, 1) hx₁ hx₂ zero_lt_one zero_lt_one
    simp only [mul_one, scaleEquivEst_def] at hx ⊢
    simpa only [mul_comm] using hx
  · rintro ⟨c, hc⟩ c' x hc₁ hc₂ hx₁ hx₂
    rw [hc (c'.1 * x.1, c'.2 * x.2) (mul_pos hc₁ hx₁) (mul_pos hc₂ hx₂), hc x hx₁ hx₂]
    ext <;> simp [scaleEquivEst_def] <;> ring

/-- Every `scaleEquivEst c` is scale equivariant on `(0, ∞)²`. -/
theorem isScaleEquivariant_scaleEquivEst (c : ℝ × ℝ) :
    IsScaleEquivariant (scaleEquivEst c) :=
  (isScaleEquivariant_iff _).2 ⟨c, fun _ _ _ ↦ rfl⟩

/-- Quadratic risk decomposition for scale-equivariant estimators around
`c_{0,i} = E[Z_i] / E[Z_i²]`. -/
theorem bsee_risk_decomposition {p₁ p₂ : ℝ} {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {c₀ : ℝ × ℝ}
    (hc₀₁ : c₀.1 = (∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume f)) /
      (∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume f)))
    (hc₀₂ : c₀.2 = (∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume f)) /
      (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume f)))
    (hden₁ : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume f) ≠ 0)
    (hden₂ : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume f) ≠ 0)
    (hint₁ : Integrable (fun z : ℝ × ℝ ↦ z.1) (densityMeasure volume f))
    (hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.2) (densityMeasure volume f))
    (hint₁_sq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume f))
    (hint₂_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume f))
    (hint_c : ∀ d : ℝ × ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleEquivEst d x)) (scaleMeasure f θ))
    (c : ℝ × ℝ) :
    densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleEquivEst c) θ =
      densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleEquivEst c₀) θ +
        p₁ * θ.1 ^ 2 * (∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume f)) * (c.1 - c₀.1) ^ 2 +
        p₂ * θ.2 ^ 2 * (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume f)) * (c.2 - c₀.2) ^ 2 := by
  let μ := densityMeasure volume f
  have hloss_meas : ∀ d : ℝ × ℝ, Measurable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleEquivEst d x)) :=
    fun d ↦ (((measurable_fst.const_mul d.1).sub measurable_const).pow_const 2 |>.const_mul p₁).add
      (((measurable_snd.const_mul d.2).sub measurable_const).pow_const 2 |>.const_mul p₂)
  rw [densityRisk_def, densityRisk_def,
    integral_scaleMeasure hf_meas hθ₁ hθ₂ (hloss_meas c) (hint_c c),
    integral_scaleMeasure hf_meas hθ₁ hθ₂ (hloss_meas c₀) (hint_c c₀)]
  have hint_z : ∀ d : ℝ × ℝ, Integrable (fun z : ℝ × ℝ ↦
      weightedSqLoss p₁ p₂ θ (scaleEquivEst d (θ.1 * z.1, θ.2 * z.2))) μ := fun d ↦
    integrable_scaleMeasure hf_meas hθ₁ hθ₂ (hloss_meas d) (hint_c d)
  rw [add_assoc, add_comm (∫ z : ℝ × ℝ, weightedSqLoss p₁ p₂ θ (scaleEquivEst c₀ _) ∂μ),
    ← sub_eq_iff_eq_add, ← integral_sub (hint_z c) (hint_z c₀)]
  have hid : ∀ z : ℝ × ℝ,
      weightedSqLoss p₁ p₂ θ (scaleEquivEst c (θ.1 * z.1, θ.2 * z.2)) -
        weightedSqLoss p₁ p₂ θ (scaleEquivEst c₀ (θ.1 * z.1, θ.2 * z.2)) =
        ((p₁ * θ.1 ^ 2 * (c.1 ^ 2 - c₀.1 ^ 2)) * z.1 ^ 2 -
          (2 * p₁ * θ.1 ^ 2 * (c.1 - c₀.1)) * z.1) +
        ((p₂ * θ.2 ^ 2 * (c.2 ^ 2 - c₀.2 ^ 2)) * z.2 ^ 2 -
          (2 * p₂ * θ.2 ^ 2 * (c.2 - c₀.2)) * z.2) := fun z ↦ by
    simp only [weightedSqLoss_def, scaleEquivEst_def]
    ring
  simp_rw [hid]
  have hint_p1 : Integrable (fun z : ℝ × ℝ ↦
      (p₁ * θ.1 ^ 2 * (c.1 ^ 2 - c₀.1 ^ 2)) * z.1 ^ 2 -
        (2 * p₁ * θ.1 ^ 2 * (c.1 - c₀.1)) * z.1) μ :=
    (hint₁_sq.const_mul _).sub (hint₁.const_mul _)
  have hint_p2 : Integrable (fun z : ℝ × ℝ ↦
      (p₂ * θ.2 ^ 2 * (c.2 ^ 2 - c₀.2 ^ 2)) * z.2 ^ 2 -
        (2 * p₂ * θ.2 ^ 2 * (c.2 - c₀.2)) * z.2) μ :=
    (hint₂_sq.const_mul _).sub (hint₂.const_mul _)
  rw [integral_add hint_p1 hint_p2,
    integral_sub (hint₁_sq.const_mul _) (hint₁.const_mul _),
    integral_sub (hint₂_sq.const_mul _) (hint₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 : ∫ z : ℝ × ℝ, z.1 ∂μ = c₀.1 * ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ :=
    (div_eq_iff hden₁).1 hc₀₁.symm
  have h2 : ∫ z : ℝ × ℝ, z.2 ∂μ = c₀.2 * ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ :=
    (div_eq_iff hden₂).1 hc₀₂.symm
  change ((p₁ * θ.1 ^ 2 * (c.1 ^ 2 - c₀.1 ^ 2)) * ∫ z : ℝ × ℝ, z.1 ^ 2 ∂μ -
    (2 * p₁ * θ.1 ^ 2 * (c.1 - c₀.1)) * ∫ z : ℝ × ℝ, z.1 ∂μ) +
    ((p₂ * θ.2 ^ 2 * (c.2 ^ 2 - c₀.2 ^ 2)) * ∫ z : ℝ × ℝ, z.2 ^ 2 ∂μ -
    (2 * p₂ * θ.2 ^ 2 * (c.2 - c₀.2)) * ∫ z : ℝ × ℝ, z.2 ∂μ) = _
  rw [h1, h2]
  ring

/-- **BSEE optimality**: Under positive weights `p₁ > 0, p₂ > 0` and positive support,
`δ₀(X) = (c_{0,1} X₁, c_{0,2} X₂)` minimizes risk among all scale-equivariant estimators. -/
theorem bsee_minimizes_scale_risk {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {c₀ : ℝ × ℝ}
    (hc₀₁ : c₀.1 = (∫ z : ℝ × ℝ, z.1 ∂(densityMeasure volume f)) /
      (∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume f)))
    (hc₀₂ : c₀.2 = (∫ z : ℝ × ℝ, z.2 ∂(densityMeasure volume f)) /
      (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume f)))
    (hden₁ : 0 < ∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume f))
    (hden₂ : 0 < ∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume f))
    (hint₁ : Integrable (fun z : ℝ × ℝ ↦ z.1) (densityMeasure volume f))
    (hint₂ : Integrable (fun z : ℝ × ℝ ↦ z.2) (densityMeasure volume f))
    (hint₁_sq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume f))
    (hint₂_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume f))
    (hint_c : ∀ d : ℝ × ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleEquivEst d x)) (scaleMeasure f θ))
    (hsupp : ∀ᵐ x ∂(scaleMeasure f θ), 0 < x.1 ∧ 0 < x.2)
    {δ : ℝ × ℝ → ℝ × ℝ} (hδ : IsScaleEquivariant δ) :
    densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleEquivEst c₀) θ ≤
      densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) δ θ := by
  obtain ⟨c, hc⟩ := (isScaleEquivariant_iff δ).1 hδ
  have hae : densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) δ θ =
      densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleEquivEst c) θ := by
    rw [densityRisk_def, densityRisk_def]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with x hx
    rw [hc x hx.1 hx.2]
  rw [hae, bsee_risk_decomposition hf_meas hθ₁ hθ₂ hc₀₁ hc₀₂ hden₁.ne' hden₂.ne'
    hint₁ hint₂ hint₁_sq hint₂_sq hint_c c]
  have h1 : 0 ≤ p₁ * θ.1 ^ 2 * (∫ z : ℝ × ℝ, z.1 ^ 2 ∂(densityMeasure volume f)) *
      (c.1 - c₀.1) ^ 2 := by positivity
  have h2 : 0 ≤ p₂ * θ.2 ^ 2 * (∫ z : ℝ × ℝ, z.2 ^ 2 ∂(densityMeasure volume f)) *
      (c.2 - c₀.2) ^ 2 := by positivity
  linarith

end ScaleSetup

/-! ### Isotonic Regression Estimators Based on BSEE and Quadratic Risk Expansion -/

section ScaleRisk

/-- Isotonic regression estimator `δ_α^M` based on the BSEE `(c_{0,1} X₁, c_{0,2} X₂)`
(`\eqref{eq:5.3}`–`\eqref{eq:5.4}`). -/
noncomputable def scaleIre (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  mixedEstimator p₁ p₂ α (scaleEquivEst c₀)

@[simp]
theorem scaleIre_def (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) :
    scaleIre p₁ p₂ c₀ α = mixedEstimator p₁ p₂ α (scaleEquivEst c₀) := rfl

/-- The class `𝒟 = {δ_α^M : α ∈ ℝ}` of isotonic regression estimators based on BSEEs. -/
noncomputable def scaleIreClass (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) : Set (ℝ × ℝ → ℝ × ℝ) :=
  Set.range (scaleIre p₁ p₂ c₀)

/-- Measurability of `scaleIre p₁ p₂ c₀ α`. -/
theorem measurable_scaleIre (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) :
    Measurable (scaleIre p₁ p₂ c₀ α) := by
  have hbase : Measurable (scaleEquivEst c₀) :=
    (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
  have hmix : Measurable (mixedPoint p₁ p₂ α ∘ scaleEquivEst c₀) :=
    (((measurable_const.mul (measurable_fst.comp hbase)).add
        (measurable_const.mul (measurable_snd.comp hbase))).prodMk
      ((measurable_const.mul (measurable_fst.comp hbase)).add
        (measurable_const.mul (measurable_snd.comp hbase))))
  exact Measurable.ite (measurableSet_le (measurable_fst.comp hbase) (measurable_snd.comp hbase))
    hbase hmix

/-- Left branch (`c_{0,1} X₁ ≤ c_{0,2} X₂`) of `\eqref{eq:5.3}`–`\eqref{eq:5.4}`. -/
theorem scaleIre_apply_of_le (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) {x : ℝ × ℝ}
    (hx : c₀.1 * x.1 ≤ c₀.2 * x.2) :
    scaleIre p₁ p₂ c₀ α x = (c₀.1 * x.1, c₀.2 * x.2) :=
  ite_eq_left_iff.2 fun hnot ↦ absurd hx hnot

/-- Right branch (`c_{0,1} X₁ > c_{0,2} X₂`) of `\eqref{eq:5.3}`–`\eqref{eq:5.4}`. -/
theorem scaleIre_apply_of_gt (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) {x : ℝ × ℝ}
    (hx : c₀.2 * x.2 < c₀.1 * x.1) :
    scaleIre p₁ p₂ c₀ α x =
      (α * (c₀.1 * x.1) + (1 - α) * (c₀.2 * x.2),
        (p₁ / p₂) * (1 - α) * (c₀.1 * x.1) + (1 - (p₁ / p₂) * (1 - α)) * (c₀.2 * x.2)) :=
  ite_eq_right_iff.2 fun hle ↦ absurd hle (not_le.2 hx)

/-- Violation event `{z ∈ ℝ_{++}² : z₂ / z₁ < c_{0,1} / (c_{0,2} λ)}` in standardized
coordinates. -/
def scaleViolSet (c₀ : ℝ × ℝ) (lam : ℝ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.2 / z.1 < c₀.1 / (c₀.2 * lam)}

theorem scaleViolSet_def (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleViolSet c₀ lam =
      {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.2 / z.1 < c₀.1 / (c₀.2 * lam)} := rfl

theorem measurableSet_scaleViolSet (c₀ : ℝ × ℝ) (lam : ℝ) :
    MeasurableSet (scaleViolSet c₀ lam) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_snd.div measurable_fst) measurable_const))

/-- Quadratic curvature coefficient `A_{scale}(θ₁, λ)` in
`R(θ, δ_α^M) - R(θ, δ_{α(λ)}^M) = A_{scale}(θ₁, λ) (α - α(λ))²`. -/
noncomputable def scaleA (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (θ₁ lam : ℝ) : ℝ :=
  θ₁ ^ 2 * (p₁ * (p₁ + p₂) / p₂) *
    ∫ z in scaleViolSet c₀ lam,
      z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2 ∂(densityMeasure volume f)

/-- Numerator factor of `α₁(λ)` (`\eqref{eq:5.5}`). -/
noncomputable def scaleAlpha1Num (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  (lam - 1) * ∫ z in scaleViolSet c₀ lam,
    z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ∂(densityMeasure volume f)

theorem scaleAlpha1Num_def (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleAlpha1Num f c₀ lam =
      (lam - 1) * ∫ z in scaleViolSet c₀ lam,
        z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ∂(densityMeasure volume f) := rfl

/-- Denominator factor of `α₁(λ)` (`\eqref{eq:5.5}`). -/
noncomputable def scaleAlpha1Den (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  ∫ z in scaleViolSet c₀ lam,
    z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2 ∂(densityMeasure volume f)

theorem scaleAlpha1Den_def (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleAlpha1Den f c₀ lam =
      ∫ z in scaleViolSet c₀ lam,
        z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2 ∂(densityMeasure volume f) := rfl

/-- Auxiliary minimizer `α₁(λ)` (`\eqref{eq:5.5}`). -/
noncomputable def scaleAlpha1 (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  scaleAlpha1Num f c₀ lam / scaleAlpha1Den f c₀ lam

theorem scaleAlpha1_def (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleAlpha1 f c₀ lam = scaleAlpha1Num f c₀ lam / scaleAlpha1Den f c₀ lam := rfl

/-- Risk-minimizing mixing coefficient `α(λ) = p₁ / (p₁ + p₂) - (p₂ / (p₁ + p₂)) α₁(λ)`
(`\eqref{eq:5.5}`). -/
noncomputable def scaleAlpha (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  p₁ / (p₁ + p₂) - (p₂ / (p₁ + p₂)) * scaleAlpha1 f c₀ lam

theorem scaleAlpha_def (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleAlpha p₁ p₂ f c₀ lam = p₁ / (p₁ + p₂) - (p₂ / (p₁ + p₂)) * scaleAlpha1 f c₀ lam := rfl

@[simp]
theorem scaleAlpha1_one (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) :
    scaleAlpha1 f c₀ 1 = 0 := by
  simp [scaleAlpha1, scaleAlpha1Num]

@[simp]
theorem scaleAlpha_one (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) :
    scaleAlpha p₁ p₂ f c₀ 1 = p₁ / (p₁ + p₂) := by
  simp [scaleAlpha]

/-- Positivity of `scaleAlpha1Den` when `c₀.2 > 0`, `lam > 0`, and `scaleViolSet` has positive
measure. -/
theorem scaleAlpha1Den_pos {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {lam : ℝ}
    (hc₀₂ : 0 < c₀.2) (hlam : 0 < lam)
    (hint : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2)
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hpos : 0 < densityMeasure volume f (scaleViolSet c₀ lam)) :
    0 < scaleAlpha1Den f c₀ lam := by
  rw [scaleAlpha1Den, integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint]
  refine lt_of_lt_of_le hpos ?_
  rw [Measure.restrict_apply' (measurableSet_scaleViolSet c₀ lam)]
  refine measure_mono fun z hz ↦ ⟨?_, hz⟩
  rcases hz with ⟨hz₁, _, hz_rat⟩
  have h_pos_term : 0 < c₀.1 - c₀.2 * lam * (z.2 / z.1) := by
    have h1 : z.2 / z.1 * (c₀.2 * lam) < c₀.1 := (lt_div_iff₀ (mul_pos hc₀₂ hlam)).1 hz_rat
    linarith
  exact Function.mem_support.2 (mul_ne_zero (pow_ne_zero 2 hz₁.ne') (pow_ne_zero 2 h_pos_term.ne'))

/-- Positivity of `scaleA` when `p₁, p₂, θ₁ > 0` and `scaleAlpha1Den > 0`. -/
theorem scaleA_pos {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {θ₁ lam : ℝ} (hθ₁ : 0 < θ₁)
    (hden : 0 < scaleAlpha1Den f c₀ lam) :
    0 < scaleA p₁ p₂ f c₀ θ₁ lam := by
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  rw [scaleA]
  exact mul_pos (by positivity) hden

/-- Pointwise algebraic identity on `(0, ∞)²` for the difference of quadratic losses at `α` and
`α₀` under scale parameters `θ = (θ₁, θ₂)` with `θ₁ > 0, θ₂ > 0` and `c₀.2 > 0`. -/
private lemma scale_pointwise_loss_diff {p₁ p₂ : ℝ} (hp₂ : 0 < p₂)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    {z : ℝ × ℝ} (hz₁ : 0 < z.1) (hz₂ : 0 < z.2) (α α₀ : ℝ) :
    let lam := θ.2 / θ.1
    let v := z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1))
    weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α (θ.1 * z.1, θ.2 * z.2)) -
      weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α₀ (θ.1 * z.1, θ.2 * z.2)) =
      (scaleViolSet c₀ lam).indicator
        (fun _ ↦ θ.1 ^ 2 * ((p₁ * (p₁ + p₂) / p₂) * v ^ 2 * (α ^ 2 - α₀ ^ 2) -
          2 * p₁ * ((p₁ / p₂) * v ^ 2 - (lam - 1) * v) * (α - α₀))) z := by
  intro lam v
  have hlam_pos : 0 < lam := div_pos hθ₂ hθ₁
  have hθ₂_eq : θ.2 = θ.1 * lam := by
    dsimp [lam]
    field_simp [hθ₁.ne']
  by_cases hz : z ∈ scaleViolSet c₀ lam
  · have hz_rat : z.2 / z.1 < c₀.1 / (c₀.2 * lam) := hz.2.2
    have hgt : c₀.2 * (θ.2 * z.2) < c₀.1 * (θ.1 * z.1) := by
      have h1 : (z.2 / z.1) * (c₀.2 * lam) < c₀.1 := (lt_div_iff₀ (mul_pos hc₀₂ hlam_pos)).1 hz_rat
      have h2 : c₀.2 * (θ.1 * lam * z.2) < c₀.1 * (θ.1 * z.1) := by
        have h3 : (z.2 / z.1) * (c₀.2 * lam) * (θ.1 * z.1) < c₀.1 * (θ.1 * z.1) :=
          mul_lt_mul_of_pos_right h1 (mul_pos hθ₁ hz₁)
        have h4 : (z.2 / z.1) * (c₀.2 * lam) * (θ.1 * z.1) = c₀.2 * (θ.1 * lam * z.2) := by
          field_simp [hz₁.ne']
        linarith
      rwa [← hθ₂_eq] at h2
    rw [scaleIre_apply_of_gt p₁ p₂ c₀ α hgt, scaleIre_apply_of_gt p₁ p₂ c₀ α₀ hgt,
      indicator_of_mem hz]
    simp only [weightedSqLoss_def]
    dsimp [v]
    rw [hθ₂_eq]
    field_simp [hp₂.ne', hz₁.ne']
    ring
  · have hle : c₀.1 * (θ.1 * z.1) ≤ c₀.2 * (θ.2 * z.2) := by
      have hnot : ¬ z.2 / z.1 < c₀.1 / (c₀.2 * lam) := fun h ↦ hz ⟨hz₁, hz₂, h⟩
      have h1 : c₀.1 ≤ (z.2 / z.1) * (c₀.2 * lam) :=
        (div_le_iff₀ (mul_pos hc₀₂ hlam_pos)).1 (not_lt.1 hnot)
      have h2 : c₀.1 * (θ.1 * z.1) ≤ (z.2 / z.1) * (c₀.2 * lam) * (θ.1 * z.1) :=
        mul_le_mul_of_nonneg_right h1 (mul_pos hθ₁ hz₁).le
      have h3 : (z.2 / z.1) * (c₀.2 * lam) * (θ.1 * z.1) = c₀.2 * (θ.1 * lam * z.2) := by
        field_simp [hz₁.ne']
      rw [hθ₂_eq]
      linarith
    rw [scaleIre_apply_of_le p₁ p₂ c₀ α hle, scaleIre_apply_of_le p₁ p₂ c₀ α₀ hle,
      indicator_of_notMem hz]
    ring

/-- **Quadratic risk deviation in scale family**: For any `θ ∈ Θ₀⁺` with `λ = θ₂ / θ₁`,
`R(θ, δ_α^M) - R(θ, δ_{α(λ)}^M) = A_{scale}(θ₁, λ) (α - α(λ))²`. -/
theorem scaleRisk_sub_min {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2) (α : ℝ)
    (hint_α : Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x))
      (scaleMeasure f θ))
    (hint_min : Integrable
      (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ (scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1)) x))
      (scaleMeasure f θ))
    (hint_v1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
      (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : IntegrableOn
      (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
      (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1)) :
    densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) θ -
      densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂)
        (scaleIre p₁ p₂ c₀ (scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1))) θ =
      scaleA p₁ p₂ f c₀ θ.1 (θ.2 / θ.1) * (α - scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1)) ^ 2 := by
  set lam := θ.2 / θ.1
  set α₀ := scaleAlpha p₁ p₂ f c₀ lam
  let S := scaleViolSet c₀ lam
  have hS : MeasurableSet S := measurableSet_scaleViolSet c₀ lam
  let v : ℝ × ℝ → ℝ := fun z ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1))
  have hloss_meas : ∀ β : ℝ, Measurable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ β x)) :=
    fun β ↦
      (((measurable_fst.comp (measurable_scaleIre p₁ p₂ c₀ β)).sub measurable_const).pow_const 2
        |>.const_mul p₁).add
      (((measurable_snd.comp (measurable_scaleIre p₁ p₂ c₀ β)).sub measurable_const).pow_const 2
        |>.const_mul p₂)
  rw [densityRisk_def, densityRisk_def, ← integral_sub hint_α hint_min]
  have h_ch := integral_scaleMeasure hf_meas hθ₁ hθ₂ ((hloss_meas α).sub (hloss_meas α₀))
    (hint_α.sub hint_min)
  change ∫ z : ℝ × ℝ, ((fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x)) -
      (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α₀ x))) z ∂(scaleMeasure f θ) = _
  rw [h_ch]
  have h_ae : (fun z : ℝ × ℝ ↦
      weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α (θ.1 * z.1, θ.2 * z.2)) -
        weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α₀ (θ.1 * z.1, θ.2 * z.2))) =ᵐ[
        densityMeasure volume f]
      fun z : ℝ × ℝ ↦ S.indicator (fun z ↦
        (θ.1 ^ 2 * ((p₁ * (p₁ + p₂) / p₂) * (α ^ 2 - α₀ ^ 2) -
          2 * p₁ * (p₁ / p₂) * (α - α₀))) * v z ^ 2 +
        (2 * θ.1 ^ 2 * p₁ * (α - α₀)) * ((lam - 1) * v z)) z := by
    filter_upwards [hsupp] with z hz
    rw [scale_pointwise_loss_diff hp₂ hc₀₂ hθ₁ hθ₂ hz.1 hz.2 α α₀]
    dsimp [S, lam]
    by_cases hzS : z ∈ scaleViolSet c₀ (θ.2 / θ.1)
    · simp only [hzS, indicator_of_mem, v]; ring
    · simp [hzS]
  change (∫ z : ℝ × ℝ, (weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α (θ.1 * z.1, θ.2 * z.2)) -
      weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α₀ (θ.1 * z.1, θ.2 * z.2)))
    ∂(densityMeasure volume f)) = _
  have hint_v1' : IntegrableOn (fun z ↦ v z) S (densityMeasure volume f) := hint_v1
  have hint_v2' : IntegrableOn (fun z ↦ v z ^ 2) S (densityMeasure volume f) := by
    simpa only [v, mul_pow] using hint_v2
  have hden_eq : (∫ x in S, v x ^ 2 ∂(densityMeasure volume f)) = scaleAlpha1Den f c₀ lam := by
    dsimp [scaleAlpha1Den, S, v, lam]; simp_rw [mul_pow]
  have hnum_eq : (lam - 1) * ∫ x in S, v x ∂(densityMeasure volume f) = scaleAlpha1Num f c₀ lam :=
    rfl
  rw [integral_congr_ae h_ae, integral_indicator hS,
    integral_add (hint_v2'.const_mul _) ((hint_v1'.const_mul (lam - 1)).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hden_eq, hnum_eq]
  set D := scaleAlpha1Den f c₀ lam
  set N := scaleAlpha1Num f c₀ lam
  have hD_ne : D ≠ 0 := hden_pos.ne'
  have hp12 : p₁ + p₂ ≠ 0 := (add_pos hp₁ hp₂).ne'
  have h_lin : θ.1 ^ 2 * p₁ * ((p₁ / p₂) * D - N) = scaleA p₁ p₂ f c₀ θ.1 lam * α₀ := by
    change θ.1 ^ 2 * p₁ * ((p₁ / p₂) * D - N) =
      (θ.1 ^ 2 * (p₁ * (p₁ + p₂) / p₂) * D) * (p₁ / (p₁ + p₂) - (p₂ / (p₁ + p₂)) * (N / D))
    field_simp [hp₂.ne', hp12, hD_ne]
  have h_expand : (θ.1 ^ 2 * ((p₁ * (p₁ + p₂) / p₂) * (α ^ 2 - α₀ ^ 2) -
    2 * p₁ * (p₁ / p₂) * (α - α₀))) * D + (2 * θ.1 ^ 2 * p₁ * (α - α₀)) * N =
    scaleA p₁ p₂ f c₀ θ.1 lam * (α ^ 2 - α₀ ^ 2) -
      2 * (θ.1 ^ 2 * p₁ * ((p₁ / p₂) * D - N)) * (α - α₀) := by
    change (θ.1 ^ 2 * ((p₁ * (p₁ + p₂) / p₂) * (α ^ 2 - α₀ ^ 2) -
      2 * p₁ * (p₁ / p₂) * (α - α₀))) * D + (2 * θ.1 ^ 2 * p₁ * (α - α₀)) * N =
      (θ.1 ^ 2 * (p₁ * (p₁ + p₂) / p₂) * D) * (α ^ 2 - α₀ ^ 2) -
        2 * (θ.1 ^ 2 * p₁ * ((p₁ / p₂) * D - N)) * (α - α₀)
    field_simp [hp₂.ne']
    ring
  rw [h_expand, h_lin]
  ring

end ScaleRisk

/-! ### Conditional-Moment Representation, Tilted Family `S_λ`, Lemma 5.1, and Theorem 5.1 -/

section ScaleAdmissibilityMain

/-- Kernel `k(t, λ) = ((λ - 1) h₁(c_{0,1} t / (c_{0,2} λ))) / ((1 - t) h₂(c_{0,1} t / (c_{0,2} λ)))`
(`\eqref{eq:5.6}`). -/
noncomputable def scaleKernel (h₁ h₂ : ℝ → ℝ) (c₀ : ℝ × ℝ) (t lam : ℝ) : ℝ :=
  ((lam - 1) * h₁ (c₀.1 * t / (c₀.2 * lam))) / ((1 - t) * h₂ (c₀.1 * t / (c₀.2 * lam)))

theorem scaleKernel_def (h₁ h₂ : ℝ → ℝ) (c₀ : ℝ × ℝ) (t lam : ℝ) :
    scaleKernel h₁ h₂ c₀ t lam =
      ((lam - 1) * h₁ (c₀.1 * t / (c₀.2 * lam))) / ((1 - t) * h₂ (c₀.1 * t / (c₀.2 * lam))) := rfl

/-- Tilted density `h_λ(t)` of `S_λ` supported on `(0, 1)` (`\eqref{eq:5.6}`). -/
noncomputable def scaleTiltPdf (h₂ f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam t : ℝ) : ℝ :=
  if 0 < t ∧ t < 1 then
    (1 - t) ^ 2 * h₂ (c₀.1 * t / (c₀.2 * lam)) * f_Z (c₀.1 * t / (c₀.2 * lam)) /
      ∫ s in Ioo (0 : ℝ) 1,
        (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam))
  else 0

theorem scaleTiltPdf_def (h₂ f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam t : ℝ) :
    scaleTiltPdf h₂ f_Z c₀ lam t =
      if 0 < t ∧ t < 1 then
        (1 - t) ^ 2 * h₂ (c₀.1 * t / (c₀.2 * lam)) * f_Z (c₀.1 * t / (c₀.2 * lam)) /
          ∫ s in Ioo (0 : ℝ) 1,
            (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam))
      else 0 := rfl

/-- Tilted probability measure of `S_λ` induced by `scaleTiltPdf h₂ f_Z c₀ lam`. -/
noncomputable def scaleTiltMeasure (h₂ f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) : Measure ℝ :=
  densityMeasure volume (scaleTiltPdf h₂ f_Z c₀ lam)

theorem scaleTiltMeasure_def (h₂ f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleTiltMeasure h₂ f_Z c₀ lam = densityMeasure volume (scaleTiltPdf h₂ f_Z c₀ lam) := rfl

theorem scaleTiltPdf_nonneg {h₂ f_Z : ℝ → ℝ}
    (hh₂ : ∀ z, 0 ≤ h₂ z) (hf_Z : ∀ z, 0 ≤ f_Z z)
    (c₀ : ℝ × ℝ) (lam t : ℝ) :
    0 ≤ scaleTiltPdf h₂ f_Z c₀ lam t := by
  dsimp [scaleTiltPdf]
  split_ifs
  · refine div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hh₂ _)) (hf_Z _)) ?_
    exact setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hh₂ _)) (hf_Z _)
  · exact le_rfl

theorem measurable_scaleTiltPdf {h₂ f_Z : ℝ → ℝ}
    (hh₂_meas : Measurable h₂) (hf_meas : Measurable f_Z)
    (c₀ : ℝ × ℝ) (lam : ℝ) :
    Measurable (scaleTiltPdf h₂ f_Z c₀ lam) := by
  unfold scaleTiltPdf
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  have harg : Measurable (fun t : ℝ ↦ c₀.1 * t / (c₀.2 * lam)) :=
    (measurable_const.mul measurable_id).div_const _
  exact ((((measurable_const.sub measurable_id).pow_const 2).mul (hh₂_meas.comp harg)).mul
    (hf_meas.comp harg)).div_const _

/-- `scaleTiltMeasure h₂ f_Z c₀ lam` is a probability measure whenever its normalizing integral on
`(0, 1)` is strictly positive and integrable. -/
theorem isProbabilityMeasure_scaleTiltMeasure {h₂ f_Z : ℝ → ℝ}
    (hh₂ : ∀ z, 0 ≤ h₂ z) (hf_Z : ∀ z, 0 ≤ f_Z z)
    (c₀ : ℝ × ℝ) (lam : ℝ)
    (hden_pos : 0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam)))
    (hint_den : IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam)))
      (Ioo 0 1) volume) :
    IsProbabilityMeasure (scaleTiltMeasure h₂ f_Z c₀ lam) := by
  refine ⟨?_⟩
  have h_ind : scaleTiltPdf h₂ f_Z c₀ lam =
      (Ioo (0 : ℝ) 1).indicator (fun t ↦
        (1 - t) ^ 2 * h₂ (c₀.1 * t / (c₀.2 * lam)) * f_Z (c₀.1 * t / (c₀.2 * lam)) /
          ∫ s in Ioo (0 : ℝ) 1,
            (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam))) := by
    ext t
    dsimp [scaleTiltPdf]
    split_ifs with h
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
  rw [scaleTiltMeasure, densityMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal _
      (ae_of_all _ fun t ↦ scaleTiltPdf_nonneg hh₂ hf_Z c₀ lam t)]
  · rw [h_ind, integral_indicator measurableSet_Ioo, integral_div, div_self hden_pos.ne',
      ENNReal.ofReal_one]
  · rw [h_ind, integrable_indicator_iff measurableSet_Ioo]
    exact hint_den.div_const _

/-- **Equation (5.5), conditional-moment representation**: When `h₁(z) = E[Z₁ | Z = z]`,
`h₂(z) = E[Z₁² | Z = z]`, and `f_Z(z)` is the p.d.f. of `Z = Z₂ / Z₁`, `α₁(λ)` equals
`(1 / c_{0,1}) E_λ[k(S_λ, λ)]`. -/
theorem scaleAlpha1_eq_expectation_scaleKernel {f : ℝ × ℝ → ℝ}
    {h₁ h₂ f_Z : ℝ → ℝ} (hh₂ : ∀ z, 0 ≤ h₂ z) (hf_Z : ∀ z, 0 ≤ f_Z z)
    (hh₂_meas : Measurable h₂) (hf_meas : Measurable f_Z)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {lam : ℝ} (hlam : 0 < lam)
    (h_num_eq : scaleAlpha1Num f c₀ lam =
      (lam - 1) * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          h₁ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) * f_Z (c₀.1 * t / (c₀.2 * lam)))
    (h_den_eq : scaleAlpha1Den f c₀ lam =
      c₀.1 * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          h₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 * f_Z (c₀.1 * t / (c₀.2 * lam)))
    (h_nonvanish : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * h₂ (c₀.1 * t / (c₀.2 * lam)) ≠ 0) :
    scaleAlpha1 f c₀ lam =
      (1 / c₀.1) * ∫ t : ℝ, scaleKernel h₁ h₂ c₀ t lam ∂(scaleTiltMeasure h₂ f_Z c₀ lam) := by
  rw [scaleTiltMeasure, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_scaleTiltPdf hh₂_meas hf_meas c₀ lam).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_ind : ∀ t : ℝ,
      (ENNReal.ofReal (scaleTiltPdf h₂ f_Z c₀ lam t)).toReal • scaleKernel h₁ h₂ c₀ t lam =
        (Ioo (0 : ℝ) 1).indicator (fun t ↦
          ((lam - 1) * (h₁ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) * f_Z (c₀.1 * t / (c₀.2 * lam)))) /
            ∫ s in Ioo (0 : ℝ) 1,
              (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam))) t := by
    intro t
    rw [ENNReal.toReal_ofReal (scaleTiltPdf_nonneg hh₂ hf_Z c₀ lam t), smul_eq_mul]
    dsimp [scaleTiltPdf, scaleKernel]
    split_ifs with ht
    · have hne := h_nonvanish t ht
      have hmul : (1 - t) ^ 2 * h₂ (c₀.1 * t / (c₀.2 * lam)) * f_Z (c₀.1 * t / (c₀.2 * lam)) *
          ((lam - 1) * h₁ (c₀.1 * t / (c₀.2 * lam))) =
          (lam - 1) * (h₁ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) * f_Z (c₀.1 * t / (c₀.2 * lam))) *
            ((1 - t) * h₂ (c₀.1 * t / (c₀.2 * lam))) := by ring
      rw [indicator_of_mem ht, div_mul_div_comm, hmul, mul_div_mul_right _ _ hne]
    · rw [indicator_of_notMem ht, zero_mul]
  simp_rw [h_ind]
  rw [integral_indicator measurableSet_Ioo, integral_div, integral_const_mul,
    scaleAlpha1, h_num_eq, h_den_eq]
  have hscale_ne : c₀.1 ^ 2 / (c₀.2 * lam) ≠ 0 := by positivity
  have h_den_comm : (∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam))) =
      ∫ t in Ioo (0 : ℝ) 1,
        h₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 * f_Z (c₀.1 * t / (c₀.2 * lam)) := by
    congr 1 with s
    ring
  rw [h_den_comm]
  field_simp [hc₀₁.ne', hscale_ne]


end ScaleAdmissibilityMain

end Papers.arxiv_2301_00690
