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

public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility
public import Papers.arxiv_2301_00690.LocationAdmissibility
public import Papers.arxiv_2301_00690.ScaleAdmissibility

/-!
# Shared Integrability, Marginal-Reduction, and Definition-Unfolding Bridges for Examples

Provides reusable 2D-to-1D scale measure/moment reduction lemmas (`densityMeasure_prod_of_nonneg`,
`isProbabilityMeasure_scaleMeasure`, `scaleIre_integrable_weightedSqLoss`,
`scaleEquivEst_integrable_weightedSqLoss`, `scaleAlpha1_num_den_eq_integral_Ioo`) and explicit
definitional unfolding equations (`*_eq_def`) for the location and scale isotonic regression
operators used in Sections 4.1 and 5.1 of Garg and Misra (`arXiv:2301.00690v1`).
-/

public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

section APIBridges

theorem mixedPoint_eq_def (p₁ p₂ α : ℝ) (d : ℝ × ℝ) :
    mixedPoint p₁ p₂ α d =
      (α * d.1 + (1 - α) * d.2,
        (p₁ / p₂) * (1 - α) * d.1 + (1 - (p₁ / p₂) * (1 - α)) * d.2) := rfl

theorem mixedEstimator_eq_def (p₁ p₂ α : ℝ) (δ : ℝ × ℝ → ℝ × ℝ) (x : ℝ × ℝ) :
    mixedEstimator p₁ p₂ α δ x =
      if (δ x).1 ≤ (δ x).2 then δ x else mixedPoint p₁ p₂ α (δ x) := rfl

theorem locEquivEst_eq_def (c x : ℝ × ℝ) :
    locEquivEst c x = (x.1 - c.1, x.2 - c.2) := rfl

theorem locIre_eq_def (p₁ p₂ : ℝ) (c₀ : ℝ × ℝ) (α : ℝ) :
    locIre p₁ p₂ c₀ α = mixedEstimator p₁ p₂ α (locEquivEst c₀) := rfl

theorem locViolSet_eq_def (c₀ : ℝ × ℝ) (lam : ℝ) :
    locViolSet c₀ lam = {z : ℝ × ℝ | z.2 - z.1 < c₀.2 - c₀.1 - lam} := rfl

theorem locStarDen_eq_def (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    locStarDen f c₀ lam =
      ∫ z in locViolSet c₀ lam, (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 ∂(densityMeasure volume f) :=
  rfl

theorem locTiltMeasure_eq_def (f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    locTiltMeasure f_Z c₀ lam = densityMeasure volume (locTiltPdf f_Z c₀ lam) := rfl

theorem locTiltPdf_eq_def (f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam z : ℝ) :
    locTiltPdf f_Z c₀ lam z =
      if z < 0 then
        z ^ 2 * f_Z (z + c₀.2 - c₀.1 - lam) /
          ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)
      else 0 := rfl

theorem locAlpha1_eq_def (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    locAlpha1 p₁ p₂ f c₀ lam =
      p₁ / (p₁ + p₂) + (p₂ / (p₁ + p₂)) * locAlphaStar f c₀ lam := rfl

theorem scaleKernel_eq_def (h₁ h₂ : ℝ → ℝ) (c₀ : ℝ × ℝ) (t lam : ℝ) :
    scaleKernel h₁ h₂ c₀ t lam =
      ((lam - 1) * h₁ (c₀.1 * t / (c₀.2 * lam))) /
        ((1 - t) * h₂ (c₀.1 * t / (c₀.2 * lam))) := rfl

theorem scaleTiltMeasure_eq_def (h₂ f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleTiltMeasure h₂ f_Z c₀ lam = densityMeasure volume (scaleTiltPdf h₂ f_Z c₀ lam) := rfl

theorem scaleTiltPdf_eq_def (h₂ f_Z : ℝ → ℝ) (c₀ : ℝ × ℝ) (lam t : ℝ) :
    scaleTiltPdf h₂ f_Z c₀ lam t =
      if 0 < t ∧ t < 1 then
        (1 - t) ^ 2 * h₂ (c₀.1 * t / (c₀.2 * lam)) * f_Z (c₀.1 * t / (c₀.2 * lam)) /
          ∫ s in Ioo (0 : ℝ) 1,
            (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam))
      else 0 := rfl

theorem scaleAlpha1_eq_def (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleAlpha1 f c₀ lam = scaleAlpha1Num f c₀ lam / scaleAlpha1Den f c₀ lam := rfl

theorem scaleAlpha_eq_def (p₁ p₂ : ℝ) (f : ℝ × ℝ → ℝ) (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleAlpha p₁ p₂ f c₀ lam = p₁ / (p₁ + p₂) - (p₂ / (p₁ + p₂)) * scaleAlpha1 f c₀ lam := rfl

end APIBridges

section ScaleExampleReductions

/-- Product of two nonnegative measurable univariate densities induces the product measure of
their individual `densityMeasure`s. -/
theorem densityMeasure_prod_of_nonneg {f₁ f₂ : ℝ → ℝ}
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (_hf₂_nn : ∀ y, 0 ≤ f₂ y)
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂) :
    densityMeasure volume (fun z : ℝ × ℝ ↦ f₁ z.1 * f₂ z.2) =
      (densityMeasure volume f₁).prod (densityMeasure volume f₂) := by
  rw [densityMeasure_def, densityMeasure_def, densityMeasure_def,
    prod_withDensity hf₁_meas.ennreal_ofReal hf₂_meas.ennreal_ofReal, ← Measure.volume_eq_prod]
  congr 1 with z
  exact ENNReal.ofReal_mul (hf₁_nn z.1)

/-- Scaling a probability density by positive `(θ₁, θ₂)` preserves total mass `1`. -/
theorem isProbabilityMeasure_scaleMeasure {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    [IsProbabilityMeasure (densityMeasure volume f)]
    {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2) :
    IsProbabilityMeasure (scaleMeasure f θ) := by
  refine ⟨?_⟩
  have hmeas_θ : Measurable (scalePdf f θ) :=
    measurable_const.mul
      (hf_meas.comp ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)))
  have h1 : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (scaleMeasure f θ) := by
    rw [scaleMeasure_def, densityMeasure_def,
      integrable_withDensity_iff hmeas_θ.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_eq : (fun x : ℝ × ℝ ↦
        (1 : ℝ) * (ENNReal.ofReal (scalePdf f θ x)).toReal) =
        fun x : ℝ × ℝ ↦ (1 / (θ.1 * θ.2)) *
          (ENNReal.ofReal (f (x.1 / θ.1, x.2 / θ.2))).toReal := by
      ext x
      rw [scalePdf_def, ENNReal.ofReal_mul (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), one_mul]
    rw [h_eq]
    have hint_one_f : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f) :=
      integrable_const (1 : ℝ)
    have hint_f : Integrable (fun z : ℝ × ℝ ↦ (ENNReal.ofReal (f z)).toReal) volume := by
      rw [densityMeasure_def, integrable_withDensity_iff hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_one_f
      simpa only [one_mul] using hint_one_f
    rw [Measure.volume_eq_prod] at hint_f ⊢
    rcases (integrable_prod_iff hint_f.aestronglyMeasurable).1 hint_f with ⟨h_step1_1, h_step1_2⟩
    let ψ : ℝ × ℝ → ℝ := fun p ↦ (ENNReal.ofReal (f (p.1 / θ.1, p.2))).toReal
    have hψ_meas : Measurable ψ :=
      ENNReal.measurable_toReal.comp
        ((hf_meas.comp ((measurable_fst.div_const _).prodMk measurable_snd)).ennreal_ofReal)
    have h_int_ψ : Integrable ψ (volume.prod volume) := by
      refine (integrable_prod_iff hψ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · have hqmp : QuasiMeasurePreserving (fun x₁ : ℝ ↦ x₁ / θ.1) volume volume := by
          refine ⟨(measurable_id.div_const _).aemeasurable, ?_⟩
          have hsmul : (fun x₁ : ℝ ↦ x₁ / θ.1) = (fun x : ℝ ↦ θ.1⁻¹ • x) :=
            funext fun x ↦ by simp [div_eq_inv_mul, smul_eq_mul]
          rw [hsmul]
          exact (Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hθ₁.ne')).symm ▸
            Measure.smul_absolutelyContinuous
        exact QuasiMeasurePreserving.ae hqmp h_step1_1
      · have hnorm : (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖ψ (x₁, x₂)‖) =
            fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖(ENNReal.ofReal (f (x₁ / θ.1, x₂))).toReal‖ :=
          funext fun _ ↦ rfl
        rw [hnorm]
        have h_s12 : Integrable (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖(ENNReal.ofReal (f (x₁, x₂))).toReal‖)
            volume := ⟨h_step1_2.1, h_step1_2.2⟩
        simpa [div_eq_inv_mul] using h_s12.comp_mul_left' (inv_ne_zero hθ₁.ne')
    rcases (integrable_prod_iff hψ_meas.aestronglyMeasurable).1 h_int_ψ with ⟨h_step2_1, h_step2_2⟩
    let χ : ℝ × ℝ → ℝ := fun x ↦ (1 / (θ.1 * θ.2)) * ψ (x.1, x.2 / θ.2)
    have hχ_meas : Measurable χ :=
      measurable_const.mul (hψ_meas.comp (measurable_fst.prodMk (measurable_snd.div_const _)))
    refine (integrable_prod_iff hχ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [h_step2_1] with x₁ hx₁
      have hx₁' : Integrable (fun y ↦ ψ (x₁, y)) volume := ⟨hx₁.1, hx₁.2⟩
      have hx₁_div : Integrable (fun y ↦ ψ (x₁, y / θ.2)) volume := by
        simpa [div_eq_inv_mul] using hx₁'.comp_mul_left' (inv_ne_zero hθ₂.ne')
      exact hx₁_div.const_mul _
    · have h_s22 : Integrable (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖ψ (x₁, x₂)‖) volume :=
        ⟨h_step2_2.1, h_step2_2.2⟩
      have hnorm2 : (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖χ (x₁, x₂)‖) =
          fun x₁ : ℝ ↦ (1 / (θ.1 * θ.2)) * (θ.2 * ∫ x₂ : ℝ, ‖ψ (x₁, x₂)‖) := by
        ext x₁
        have hpt : ∀ x₂ : ℝ, ‖χ (x₁, x₂)‖ = (1 / (θ.1 * θ.2)) * ‖ψ (x₁, x₂ / θ.2)‖ := by
          intro x₂
          dsimp [χ]
          rw [abs_mul, abs_of_pos (by positivity)]
        have hdiv := Measure.integral_comp_div (fun y ↦ ‖ψ (x₁, y)‖) θ.2
        rw [abs_of_pos hθ₂, smul_eq_mul] at hdiv
        simp_rw [hpt, integral_const_mul, hdiv]
      rw [hnorm2]
      exact (h_s22.const_mul _).const_mul _
  have h_f_mass : ∫ _x : ℝ × ℝ, (1 : ℝ) ∂(densityMeasure volume f) = 1 := by
    rw [integral_const, Measure.real, measure_univ]
    simp
  have h_mass_real : ∫ _x : ℝ × ℝ, (1 : ℝ) ∂(scaleMeasure f θ) = 1 := by
    rw [integral_scaleMeasure hf_meas hθ₁ hθ₂ measurable_const h1, h_f_mass]
  rw [← ENNReal.ofReal_one, ← h_mass_real,
    ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun _ ↦ zero_le_one)]
  simp

/-- Integrability of weighted squared error loss at `scaleIre p₁ p₂ c₀ α` under
`scaleMeasure f θ`. -/
theorem scaleIre_integrable_weightedSqLoss {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (_hf_nn : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    (c₀ : ℝ × ℝ) (α : ℝ) {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    (hint_one : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f))
    (hint₁_sq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume f))
    (hint₂_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume f)) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x))
      (scaleMeasure f θ) := by
  let g : ℝ × ℝ → ℝ := fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ weightedSqLoss_nonneg hp₁.le hp₂.le θ _
  have hg_meas : Measurable g :=
    (((measurable_fst.comp (measurable_scaleIre p₁ p₂ c₀ α)).sub measurable_const).pow_const 2
      |>.const_mul p₁).add
    (((measurable_snd.comp (measurable_scaleIre p₁ p₂ c₀ α)).sub measurable_const).pow_const 2
      |>.const_mul p₂)
  let A : ℝ := max (|c₀.1|) (max (|α * c₀.1|) (|(p₁ / p₂) * (1 - α) * c₀.1|))
  let B : ℝ := max (|c₀.2|) (max (|(1 - α) * c₀.2|) (|(1 - (p₁ / p₂) * (1 - α)) * c₀.2|))
  let C₁ : ℝ := 2 * p₁ * (2 * A ^ 2 * θ.1 ^ 2)
  let C₂ : ℝ := 2 * p₁ * (2 * B ^ 2 * θ.2 ^ 2) + 2 * p₂ * (2 * B ^ 2 * θ.2 ^ 2)
  let C₃ : ℝ := 2 * p₂ * (2 * A ^ 2 * θ.1 ^ 2)
  let C₀ : ℝ := 2 * p₁ * θ.1 ^ 2 + 2 * p₂ * θ.2 ^ 2
  have h_dom : ∀ z : ℝ × ℝ, g (θ.1 * z.1, θ.2 * z.2) ≤
      (C₁ + C₃) * z.1 ^ 2 + C₂ * z.2 ^ 2 + C₀ * 1 := by
    intro z
    have h_comp1 : |(scaleIre p₁ p₂ c₀ α (θ.1 * z.1, θ.2 * z.2)).1| ≤
        A * |θ.1 * z.1| + B * |θ.2 * z.2| := by
      have hA1 : |c₀.1| ≤ A := le_max_left _ _
      have hA2 : |α * c₀.1| ≤ A := (le_max_left _ _).trans (le_max_right _ _)
      have hB2 : |(1 - α) * c₀.2| ≤ B := (le_max_left _ _).trans (le_max_right _ _)
      by_cases hle : c₀.1 * (θ.1 * z.1) ≤ c₀.2 * (θ.2 * z.2)
      · rw [scaleIre_apply_of_le p₁ p₂ c₀ α hle, abs_mul]
        have h1 : |c₀.1| * |θ.1 * z.1| ≤ A * |θ.1 * z.1| :=
          mul_le_mul_of_nonneg_right hA1 (abs_nonneg _)
        have h2 : 0 ≤ B * |θ.2 * z.2| := by positivity
        linarith
      · rw [scaleIre_apply_of_gt p₁ p₂ c₀ α (not_le.1 hle)]
        calc |α * (c₀.1 * (θ.1 * z.1)) + (1 - α) * (c₀.2 * (θ.2 * z.2))|
            ≤ |α * (c₀.1 * (θ.1 * z.1))| + |(1 - α) * (c₀.2 * (θ.2 * z.2))| := abs_add_le _ _
          _ = |α * c₀.1| * |θ.1 * z.1| + |(1 - α) * c₀.2| * |θ.2 * z.2| := by
              rw [← mul_assoc α, ← mul_assoc (1 - α), abs_mul (α * c₀.1), abs_mul ((1 - α) * c₀.2)]
          _ ≤ A * |θ.1 * z.1| + B * |θ.2 * z.2| :=
              add_le_add (mul_le_mul_of_nonneg_right hA2 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hB2 (abs_nonneg _))
    have h_comp2 : |(scaleIre p₁ p₂ c₀ α (θ.1 * z.1, θ.2 * z.2)).2| ≤
        A * |θ.1 * z.1| + B * |θ.2 * z.2| := by
      have hB1 : |c₀.2| ≤ B := le_max_left _ _
      have hA3 : |(p₁ / p₂) * (1 - α) * c₀.1| ≤ A :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hB3 : |(1 - (p₁ / p₂) * (1 - α)) * c₀.2| ≤ B :=
        (le_max_right _ _).trans (le_max_right _ _)
      by_cases hle : c₀.1 * (θ.1 * z.1) ≤ c₀.2 * (θ.2 * z.2)
      · rw [scaleIre_apply_of_le p₁ p₂ c₀ α hle, abs_mul]
        have h1 : 0 ≤ A * |θ.1 * z.1| := by positivity
        have h2 : |c₀.2| * |θ.2 * z.2| ≤ B * |θ.2 * z.2| :=
          mul_le_mul_of_nonneg_right hB1 (abs_nonneg _)
        linarith
      · rw [scaleIre_apply_of_gt p₁ p₂ c₀ α (not_le.1 hle)]
        calc |(p₁ / p₂) * (1 - α) * (c₀.1 * (θ.1 * z.1)) +
              (1 - (p₁ / p₂) * (1 - α)) * (c₀.2 * (θ.2 * z.2))|
            ≤ |(p₁ / p₂) * (1 - α) * (c₀.1 * (θ.1 * z.1))| +
                |(1 - (p₁ / p₂) * (1 - α)) * (c₀.2 * (θ.2 * z.2))| := abs_add_le _ _
          _ = |(p₁ / p₂) * (1 - α) * c₀.1| * |θ.1 * z.1| +
                |(1 - (p₁ / p₂) * (1 - α)) * c₀.2| * |θ.2 * z.2| := by
              have ha1 : (p₁ / p₂) * (1 - α) * (c₀.1 * (θ.1 * z.1)) =
                  ((p₁ / p₂) * (1 - α) * c₀.1) * (θ.1 * z.1) := by ring
              have ha2 : (1 - (p₁ / p₂) * (1 - α)) * (c₀.2 * (θ.2 * z.2)) =
                  ((1 - (p₁ / p₂) * (1 - α)) * c₀.2) * (θ.2 * z.2) := by ring
              rw [ha1, ha2, abs_mul ((p₁ / p₂) * (1 - α) * c₀.1),
                abs_mul ((1 - (p₁ / p₂) * (1 - α)) * c₀.2)]
          _ ≤ A * |θ.1 * z.1| + B * |θ.2 * z.2| :=
              add_le_add (mul_le_mul_of_nonneg_right hA3 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hB3 (abs_nonneg _))
    have h_sq_est : ∀ u : ℝ, u ^ 2 ≤ 2 * (A ^ 2 * θ.1 ^ 2 * z.1 ^ 2 + B ^ 2 * θ.2 ^ 2 * z.2 ^ 2) →
        ∀ t : ℝ, (u - t) ^ 2 ≤ 4 * A ^ 2 * θ.1 ^ 2 * z.1 ^ 2 + 4 * B ^ 2 * θ.2 ^ 2 * z.2 ^ 2 +
          2 * t ^ 2 := by
      intro u hu t
      have h1 : (u - t) ^ 2 ≤ 2 * u ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (u + t)]
      linarith
    have h_norm_sq : ∀ u : ℝ, |u| ≤ A * |θ.1 * z.1| + B * |θ.2 * z.2| →
        u ^ 2 ≤ 2 * (A ^ 2 * θ.1 ^ 2 * z.1 ^ 2 + B ^ 2 * θ.2 ^ 2 * z.2 ^ 2) := by
      intro u hu
      have h1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      have h2 : |u| ^ 2 ≤ (A * |θ.1 * z.1| + B * |θ.2 * z.2|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hu 2
      have h3 : (A * |θ.1 * z.1| + B * |θ.2 * z.2|) ^ 2 ≤
          2 * ((A * |θ.1 * z.1|) ^ 2 + (B * |θ.2 * z.2|) ^ 2) := by
        nlinarith [sq_nonneg (A * |θ.1 * z.1| - B * |θ.2 * z.2|)]
      have h4 : (A * |θ.1 * z.1|) ^ 2 = A ^ 2 * θ.1 ^ 2 * z.1 ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      have h5 : (B * |θ.2 * z.2|) ^ 2 = B ^ 2 * θ.2 ^ 2 * z.2 ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      linarith
    have hb1 := h_sq_est _ (h_norm_sq _ h_comp1) θ.1
    have hb2 := h_sq_est _ (h_norm_sq _ h_comp2) θ.2
    dsimp [g, C₁, C₂, C₃, C₀]
    simp only [scaleIre_def] at hb1 hb2
    nlinarith [hp₁.le, hp₂.le]
  let bound : ℝ × ℝ → ℝ := fun z ↦ (C₁ + C₃) * z.1 ^ 2 + C₂ * z.2 ^ 2 + C₀ * 1
  have hbound_int : Integrable bound (densityMeasure volume f) :=
    ((hint₁_sq.const_mul (C₁ + C₃)).add (hint₂_sq.const_mul C₂)).add (hint_one.const_mul C₀)
  have hg_z_int : Integrable (fun z : ℝ × ℝ ↦ g (θ.1 * z.1, θ.2 * z.2))
      (densityMeasure volume f) := by
    refine hbound_int.mono' (hg_meas.comp ((measurable_const.mul measurable_fst).prodMk
      (measurable_const.mul measurable_snd))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (hg_nn _)]
    exact h_dom z
  have hmeas_θ : Measurable (scalePdf f θ) :=
    measurable_const.mul
      (hf_meas.comp ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _)))
  rw [scaleMeasure_def, densityMeasure_def,
    integrable_withDensity_iff hmeas_θ.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [densityMeasure_def, integrable_withDensity_iff hf_meas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hg_z_int
  have h_eq : (fun x : ℝ × ℝ ↦ g x * (ENNReal.ofReal (scalePdf f θ x)).toReal) =
      fun x : ℝ × ℝ ↦ (1 / (θ.1 * θ.2)) *
        (g (θ.1 * (x.1 / θ.1), θ.2 * (x.2 / θ.2)) *
          (ENNReal.ofReal (f (x.1 / θ.1, x.2 / θ.2))).toReal) := by
    ext x
    rw [scalePdf_def, ENNReal.ofReal_mul (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_div_cancel₀ _ hθ₁.ne',
      mul_div_cancel₀ _ hθ₂.ne']
    ring
  rw [h_eq]
  have h_meas_prod : Measurable (fun z : ℝ × ℝ ↦
      g (θ.1 * z.1, θ.2 * z.2) * (ENNReal.ofReal (f z)).toReal) :=
    (hg_meas.comp ((measurable_const.mul measurable_fst).prodMk
      (measurable_const.mul measurable_snd))).mul
      (ENNReal.measurable_toReal.comp hf_meas.ennreal_ofReal)
  rw [Measure.volume_eq_prod] at hg_z_int ⊢
  rcases (integrable_prod_iff h_meas_prod.aestronglyMeasurable).1 hg_z_int with
    ⟨h_step1_1, h_step1_2⟩
  let ψ : ℝ × ℝ → ℝ := fun p ↦
    g (θ.1 * (p.1 / θ.1), θ.2 * p.2) * (ENNReal.ofReal (f (p.1 / θ.1, p.2))).toReal
  have hψ_meas : Measurable ψ :=
    (hg_meas.comp ((measurable_const.mul (measurable_fst.div_const _)).prodMk
      (measurable_const.mul measurable_snd))).mul
      (ENNReal.measurable_toReal.comp
        ((hf_meas.comp ((measurable_fst.div_const _).prodMk measurable_snd)).ennreal_ofReal))
  have h_int_ψ : Integrable ψ (volume.prod volume) := by
    refine (integrable_prod_iff hψ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · have hqmp : QuasiMeasurePreserving (fun x₁ : ℝ ↦ x₁ / θ.1) volume volume := by
        refine ⟨(measurable_id.div_const _).aemeasurable, ?_⟩
        have hsmul : (fun x₁ : ℝ ↦ x₁ / θ.1) = (fun x : ℝ ↦ θ.1⁻¹ • x) :=
          funext fun x ↦ by simp [div_eq_inv_mul, smul_eq_mul]
        rw [hsmul]
        exact (Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hθ₁.ne')).symm ▸
          Measure.smul_absolutelyContinuous
      exact QuasiMeasurePreserving.ae hqmp h_step1_1
    · have hnorm : (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖ψ (x₁, x₂)‖) =
          fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖g (θ.1 * (x₁ / θ.1), θ.2 * x₂) *
            (ENNReal.ofReal (f (x₁ / θ.1, x₂))).toReal‖ := funext fun _ ↦ rfl
      rw [hnorm]
      have h_s12 : Integrable (fun x₁ : ℝ ↦ ∫ x₂ : ℝ,
          ‖g (θ.1 * x₁, θ.2 * x₂) * (ENNReal.ofReal (f (x₁, x₂))).toReal‖) volume :=
        ⟨h_step1_2.1, h_step1_2.2⟩
      simpa [div_eq_inv_mul] using h_s12.comp_mul_left' (inv_ne_zero hθ₁.ne')
  rcases (integrable_prod_iff hψ_meas.aestronglyMeasurable).1 h_int_ψ with ⟨h_step2_1, h_step2_2⟩
  let χ : ℝ × ℝ → ℝ := fun x ↦ (1 / (θ.1 * θ.2)) * ψ (x.1, x.2 / θ.2)
  have hχ_meas : Measurable χ :=
    measurable_const.mul (hψ_meas.comp (measurable_fst.prodMk (measurable_snd.div_const _)))
  refine (integrable_prod_iff hχ_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [h_step2_1] with x₁ hx₁
    have hx₁' : Integrable (fun y ↦ ψ (x₁, y)) volume := ⟨hx₁.1, hx₁.2⟩
    have hx₁_div : Integrable (fun y ↦ ψ (x₁, y / θ.2)) volume := by
      simpa [div_eq_inv_mul] using hx₁'.comp_mul_left' (inv_ne_zero hθ₂.ne')
    exact hx₁_div.const_mul _
  · have h_s22 : Integrable (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖ψ (x₁, x₂)‖) volume :=
      ⟨h_step2_2.1, h_step2_2.2⟩
    have hnorm2 : (fun x₁ : ℝ ↦ ∫ x₂ : ℝ, ‖χ (x₁, x₂)‖) =
        fun x₁ : ℝ ↦ (1 / (θ.1 * θ.2)) * (θ.2 * ∫ x₂ : ℝ, ‖ψ (x₁, x₂)‖) := by
      ext x₁
      have hpt : ∀ x₂ : ℝ, ‖χ (x₁, x₂)‖ = (1 / (θ.1 * θ.2)) * ‖ψ (x₁, x₂ / θ.2)‖ := by
        intro x₂
        dsimp [χ]
        rw [abs_mul, abs_of_pos (by positivity)]
      have hdiv := Measure.integral_comp_div (fun y ↦ ‖ψ (x₁, y)‖) θ.2
      rw [abs_of_pos hθ₂, smul_eq_mul] at hdiv
      simp_rw [hpt, integral_const_mul, hdiv]
    rw [hnorm2]
    exact (h_s22.const_mul _).const_mul _

/-- Integrability of weighted squared error loss at the BSEE `scaleEquivEst c₀` under
`scaleMeasure f θ`. -/
theorem scaleEquivEst_integrable_weightedSqLoss {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_nn : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    (c₀ : ℝ × ℝ) {θ : ℝ × ℝ} (hθ₁ : 0 < θ.1) (hθ₂ : 0 < θ.2)
    (hint_one : Integrable (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f))
    (hint₁_sq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume f))
    (hint₂_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume f)) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleEquivEst c₀ x)) (scaleMeasure f θ) := by
  have h1 : scaleEquivEst c₀ = scaleIre p₁ p₂ c₀ 1 := by
    rw [scaleIre_def, mixedEstimator_one]
  rw [h1]
  exact scaleIre_integrable_weightedSqLoss hp₁ hp₂ hf_nn hf_meas c₀ 1 hθ₁ hθ₂
    hint_one hint₁_sq hint₂_sq

/-- Reduction of the 2D violation-set numerator and denominator integrals of `scaleAlpha1` to
1D integrals on `(0, 1)` (`\eqref{eq:5.5}`). -/
theorem scaleAlpha1_num_den_eq_integral_Ioo {f : ℝ × ℝ → ℝ}
    (hf_nn : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    {h₁ h₂ f_Z : ℝ → ℝ} (hh₁_nn : ∀ z, 0 ≤ h₁ z) (hh₂_nn : ∀ z, 0 ≤ h₂ z)
    (_hfZ_nn : ∀ z, 0 ≤ f_Z z)
    (hh₁_int : ∀ z > 0, ∫ u in Ioi (0 : ℝ), u ^ 2 * f (u, u * z) = h₁ z * f_Z z)
    (hh₂_int : ∀ z > 0, ∫ u in Ioi (0 : ℝ), u ^ 3 * f (u, u * z) = h₂ z * f_Z z)
    (hh₁_u_int : ∀ z > 0, IntegrableOn (fun u : ℝ ↦ u ^ 2 * f (u, u * z)) (Ioi 0) volume)
    (hh₂_u_int : ∀ z > 0, IntegrableOn (fun u : ℝ ↦ u ^ 3 * f (u, u * z)) (Ioi 0) volume)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    {lam : ℝ} (hlam : 0 < lam)
    (hint_1d_1 : IntegrableOn (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) * (h₁ s * f_Z s))
      (Ioo 0 (c₀.1 / (c₀.2 * lam))) volume)
    (hint_1d_2 : IntegrableOn (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) ^ 2 * (h₂ s * f_Z s))
      (Ioo 0 (c₀.1 / (c₀.2 * lam))) volume) :
    scaleAlpha1Num f c₀ lam =
      (lam - 1) * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          h₁ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) * f_Z (c₀.1 * t / (c₀.2 * lam)) ∧
    scaleAlpha1Den f c₀ lam =
      c₀.1 * (c₀.1 ^ 2 / (c₀.2 * lam)) *
        ∫ t in Ioo (0 : ℝ) 1,
          h₂ (c₀.1 * t / (c₀.2 * lam)) * (1 - t) ^ 2 * f_Z (c₀.1 * t / (c₀.2 * lam)) := by
  let B : ℝ := c₀.1 / (c₀.2 * lam)
  have hB_pos : 0 < B := div_pos hc₀₁ (mul_pos hc₀₂ hlam)
  have h_step : ∀ (k : ℕ) (hk : 1 ≤ k) (hk_le : k ≤ 2) (h_m : ℝ → ℝ)
      (hh_nn : ∀ z, 0 ≤ h_m z)
      (hh_int : ∀ z > 0, ∫ u in Ioi (0 : ℝ), u ^ (k + 1) * f (u, u * z) = h_m z * f_Z z)
      (hh_u_int : ∀ z > 0, IntegrableOn (fun u : ℝ ↦ u ^ (k + 1) * f (u, u * z)) (Ioi 0) volume)
      (hint_1d : IntegrableOn (fun s : ℝ ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (h_m s * f_Z s))
        (Ioo 0 B) volume),
      (∫ z in scaleViolSet c₀ lam,
        z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k ∂(densityMeasure volume f)) =
        c₀.1 ^ k * B * ∫ t in Ioo (0 : ℝ) 1, h_m (B * t) * (1 - t) ^ k * f_Z (B * t) := by
    intro k hk hk_le h_m hh_nn hh_int hh_u_int hint_1d
    rw [densityMeasure_def, ← integral_indicator (measurableSet_scaleViolSet c₀ lam),
      integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have h_toReal : ∀ z : ℝ × ℝ,
        (ENNReal.ofReal (f z)).toReal •
          (scaleViolSet c₀ lam).indicator
            (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k) z =
        (scaleViolSet c₀ lam).indicator
          (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) z := by
      intro z
      by_cases hz : z ∈ scaleViolSet c₀ lam
      · rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.toReal_ofReal (hf_nn z),
          smul_eq_mul, mul_comm]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]
    simp_rw [h_toReal]
    let G : ℝ × ℝ → ℝ := fun p ↦ (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) B).indicator
      (fun p ↦ (c₀.1 - c₀.2 * lam * p.2) ^ k * (p.1 ^ (k + 1) * f (p.1, p.1 * p.2))) p
    have hG_meas : Measurable G := by
      refine Measurable.indicator ?_ (measurableSet_Ioi.prod measurableSet_Ioo)
      exact ((measurable_const.sub (measurable_const.mul measurable_snd)).pow_const k).mul
        ((measurable_fst.pow_const (k + 1)).mul
          (hf_meas.comp (measurable_fst.prodMk (measurable_fst.mul measurable_snd))))
    have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ G p := by
      intro p
      dsimp [G]
      by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) B
      · rw [indicator_of_mem hp]
        rcases hp with ⟨hp1, hp20, hp2B⟩
        have h_lin : 0 < c₀.1 - c₀.2 * lam * p.2 := by
          have h1 : p.2 * (c₀.2 * lam) < c₀.1 := (lt_div_iff₀ (mul_pos hc₀₂ hlam)).1 hp2B
          linarith
        exact mul_nonneg (pow_nonneg h_lin.le k)
          (mul_nonneg (pow_nonneg hp1.le (k + 1)) (hf_nn _))
      · rw [indicator_of_notMem hp]
    have hG_int : Integrable G (volume.prod volume) := by
      refine (integrable_prod_iff' hG_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · refine Filter.Eventually.of_forall fun s ↦ ?_
        by_cases hs : s ∈ Ioo (0 : ℝ) B
        · have h_eq_u : (fun u : ℝ ↦ G (u, s)) =
              (Ioi (0 : ℝ)).indicator
                (fun u ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (u ^ (k + 1) * f (u, u * s))) := by
            ext u
            dsimp [G]
            by_cases hu : u ∈ Ioi (0 : ℝ)
            · rw [indicator_of_mem (mk_mem_prod hu hs), indicator_of_mem hu]
            · rw [indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hu h.1),
                indicator_of_notMem hu]
          rw [h_eq_u, integrable_indicator_iff measurableSet_Ioi]
          exact (hh_u_int s hs.1).const_mul _
        · have h_eq_u : (fun u : ℝ ↦ G (u, s)) = 0 := by
            ext u
            dsimp [G]
            exact indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hs h.2) _
          rw [h_eq_u]
          exact integrable_zero _ _ _
      · have h_norm_s : (fun s : ℝ ↦ ∫ u : ℝ, ‖G (u, s)‖) =
            (Ioo (0 : ℝ) B).indicator
              (fun s ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (h_m s * f_Z s)) := by
          ext s
          by_cases hs : s ∈ Ioo (0 : ℝ) B
          · rw [indicator_of_mem hs]
            have h_eq_u : (fun u : ℝ ↦ ‖G (u, s)‖) =
                (Ioi (0 : ℝ)).indicator
                  (fun u ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (u ^ (k + 1) * f (u, u * s))) := by
              ext u
              rw [Real.norm_of_nonneg (hG_nn (u, s))]
              dsimp [G]
              by_cases hu : u ∈ Ioi (0 : ℝ)
              · rw [indicator_of_mem (mk_mem_prod hu hs), indicator_of_mem hu]
              · rw [indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hu h.1),
                  indicator_of_notMem hu]
            rw [h_eq_u, integral_indicator measurableSet_Ioi, integral_const_mul, hh_int s hs.1]
          · rw [indicator_of_notMem hs]
            have h_eq_u : (fun u : ℝ ↦ ‖G (u, s)‖) = 0 := by
              ext u
              rw [Pi.zero_apply, norm_eq_zero]
              dsimp [G]
              exact indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hs h.2) _
            change ∫ u : ℝ, ‖G (u, s)‖ = 0
            rw [h_eq_u]
            exact integral_zero ℝ ℝ
        rw [h_norm_s, integrable_indicator_iff measurableSet_Ioo]
        exact hint_1d
    have hF_meas : Measurable (fun z : ℝ × ℝ ↦ (scaleViolSet c₀ lam).indicator
        (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) z) :=
      (Measurable.mul
        (Measurable.mul (measurable_fst.pow_const k)
          (Measurable.pow_const
            (measurable_const.sub (measurable_const.mul (measurable_snd.div measurable_fst))) k))
        hf_meas).indicator (measurableSet_scaleViolSet c₀ lam)
    have hF_nn : ∀ z : ℝ × ℝ, 0 ≤ (scaleViolSet c₀ lam).indicator
        (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) z := by
      intro z
      by_cases hz : z ∈ scaleViolSet c₀ lam
      · rw [indicator_of_mem hz]
        have h1 : 0 < c₀.1 - c₀.2 * lam * (z.2 / z.1) := by
          have h2 : (z.2 / z.1) * (c₀.2 * lam) < c₀.1 :=
            (lt_div_iff₀ (mul_pos hc₀₂ hlam)).1 hz.2.2
          linarith
        exact mul_nonneg (mul_nonneg (pow_nonneg hz.1.le k) (pow_nonneg h1.le k)) (hf_nn z)
      · rw [indicator_of_notMem hz]
    have h_inner_u : ∀ u : ℝ,
        (∫ z₂ : ℝ, (scaleViolSet c₀ lam).indicator
          (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) (u, z₂)) =
        ∫ s : ℝ, G (u, s) := by
      intro u
      by_cases hu : 0 < u
      · have h_sub := Measure.integral_comp_mul_left
          (fun z₂ : ℝ ↦ (scaleViolSet c₀ lam).indicator
            (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) (u, z₂)) u
        rw [abs_inv, abs_of_pos hu, smul_eq_mul] at h_sub
        have h_mul := congr_arg (fun r ↦ u * r) h_sub
        rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul, ← integral_const_mul] at h_mul
        rw [← h_mul]
        congr 1 with s
        by_cases hs : s ∈ Ioo (0 : ℝ) B
        · have hz_mem : (u, u * s) ∈ scaleViolSet c₀ lam := by
            refine ⟨hu, mul_pos hu hs.1, ?_⟩
            rw [mul_div_cancel_left₀ s hu.ne']
            exact hs.2
          dsimp [G]
          rw [indicator_of_mem hz_mem, indicator_of_mem (mk_mem_prod (mem_Ioi.2 hu) hs),
            mul_div_cancel_left₀ s hu.ne', pow_succ]
          ring
        · have hz_nmem : (u, u * s) ∉ scaleViolSet c₀ lam := by
            intro hmem
            apply hs
            refine ⟨?_, ?_⟩
            · exact (mul_pos_iff_of_pos_left hu).1 hmem.2.1
            · have h2 := hmem.2.2
              rwa [mul_div_cancel_left₀ s hu.ne'] at h2
          dsimp [G]
          rw [indicator_of_notMem hz_nmem,
            indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hs h.2), mul_zero]
      · have h_lhs : (fun z₂ : ℝ ↦ (scaleViolSet c₀ lam).indicator
            (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) (u, z₂)) = 0 := by
          ext z₂
          exact indicator_of_notMem (fun h : (u, z₂) ∈ scaleViolSet c₀ lam ↦ hu h.1) _
        have h_rhs : (fun s : ℝ ↦ G (u, s)) = 0 := by
          ext s
          dsimp [G]
          exact indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hu h.1) _
        simp [h_lhs, h_rhs]
    have hGu_prod := (integrable_prod_iff hG_meas.aestronglyMeasurable).1 hG_int
    have hF_int : Integrable (fun z : ℝ × ℝ ↦ (scaleViolSet c₀ lam).indicator
        (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) z)
        (volume.prod volume) := by
      refine (integrable_prod_iff hF_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · filter_upwards [hGu_prod.1] with u hGu_u
        by_cases hu : 0 < u
        · have h_eq_z2 : (fun z₂ : ℝ ↦ (scaleViolSet c₀ lam).indicator
              (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) (u, z₂)) =
              fun z₂ : ℝ ↦ (1 / u) * G (u, u⁻¹ * z₂) := by
            ext z₂
            by_cases hz₂ : (u, z₂) ∈ scaleViolSet c₀ lam
            · have hs_mem : u⁻¹ * z₂ ∈ Ioo (0 : ℝ) B := by
                refine ⟨mul_pos (inv_pos.2 hu) hz₂.2.1, ?_⟩
                have h2 : z₂ / u < B := hz₂.2.2
                rwa [div_eq_inv_mul] at h2
              dsimp [G]
              rw [indicator_of_mem hz₂, indicator_of_mem (mk_mem_prod (mem_Ioi.2 hu) hs_mem)]
              dsimp only
              rw [mul_inv_cancel_left₀ hu.ne', div_eq_inv_mul, pow_succ]
              field_simp [hu.ne']
            · have hs_nmem : u⁻¹ * z₂ ∉ Ioo (0 : ℝ) B := by
                intro hs_mem
                apply hz₂
                refine ⟨hu, ?_, ?_⟩
                · exact (mul_pos_iff_of_pos_left (inv_pos.2 hu)).1 hs_mem.1
                · change z₂ / u < B
                  rw [div_eq_inv_mul]
                  exact hs_mem.2
              dsimp [G]
              rw [indicator_of_notMem hz₂,
                indicator_of_notMem (fun h : (u, u⁻¹ * z₂) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hs_nmem h.2),
                mul_zero]
          rw [h_eq_z2]
          exact (hGu_u.comp_mul_left' (inv_ne_zero hu.ne')).const_mul _
        · have h_lhs : (fun z₂ : ℝ ↦ (scaleViolSet c₀ lam).indicator
              (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) (u, z₂)) = 0 := by
            ext z₂
            exact indicator_of_notMem (fun h : (u, z₂) ∈ scaleViolSet c₀ lam ↦ hu h.1) _
          rw [h_lhs]
          exact integrable_zero _ _ _
      · have h_norm_eq : (fun u : ℝ ↦ ∫ z₂ : ℝ, ‖(scaleViolSet c₀ lam).indicator
            (fun z ↦ z.1 ^ k * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ k * f z) (u, z₂)‖) =
            fun u : ℝ ↦ ∫ s : ℝ, ‖G (u, s)‖ := by
          ext u
          simp_rw [Real.norm_of_nonneg (hF_nn (u, _)), Real.norm_of_nonneg (hG_nn (u, _))]
          exact h_inner_u u
        rw [h_norm_eq]
        exact hGu_prod.2
    rw [Measure.volume_eq_prod, integral_prod _ hF_int]
    simp_rw [h_inner_u]
    rw [integral_integral_swap hG_int]
    have h_outer_s : (fun s : ℝ ↦ ∫ u : ℝ, G (u, s)) =
        (Ioo (0 : ℝ) B).indicator
          (fun s ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (h_m s * f_Z s)) := by
      ext s
      by_cases hs : s ∈ Ioo (0 : ℝ) B
      · rw [indicator_of_mem hs]
        have h_eq_u : (fun u : ℝ ↦ G (u, s)) =
            (Ioi (0 : ℝ)).indicator
              (fun u ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (u ^ (k + 1) * f (u, u * s))) := by
          ext u
          dsimp [G]
          by_cases hu : u ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem (mk_mem_prod hu hs), indicator_of_mem hu]
          · rw [indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hu h.1),
              indicator_of_notMem hu]
        rw [h_eq_u, integral_indicator measurableSet_Ioi, integral_const_mul, hh_int s hs.1]
      · rw [indicator_of_notMem hs]
        have h_eq_u : (fun u : ℝ ↦ G (u, s)) = 0 := by
          ext u
          dsimp [G]
          exact indicator_of_notMem (fun h : (u, s) ∈ Ioi 0 ×ˢ Ioo 0 B ↦ hs h.2) _
        simp [h_eq_u]
    rw [h_outer_s]
    have h_sub_B := Measure.integral_comp_mul_left
      (fun s : ℝ ↦ (Ioo (0 : ℝ) B).indicator
        (fun s ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (h_m s * f_Z s)) s) B
    rw [abs_inv, abs_of_pos hB_pos, smul_eq_mul] at h_sub_B
    have h_mul_B := congr_arg (fun r : ℝ ↦ B * r) h_sub_B
    rw [← mul_assoc, mul_inv_cancel₀ hB_pos.ne', one_mul] at h_mul_B
    rw [← h_mul_B]
    have h_ind_t : (fun t : ℝ ↦ (Ioo (0 : ℝ) B).indicator
        (fun s ↦ (c₀.1 - c₀.2 * lam * s) ^ k * (h_m s * f_Z s)) (B * t)) =
        fun t : ℝ ↦ c₀.1 ^ k * (Ioo (0 : ℝ) 1).indicator
          (fun t ↦ h_m (B * t) * (1 - t) ^ k * f_Z (B * t)) t := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · have hBt : B * t ∈ Ioo (0 : ℝ) B :=
          ⟨mul_pos hB_pos ht.1, by simpa using mul_lt_mul_of_pos_left ht.2 hB_pos⟩
        rw [indicator_of_mem hBt, indicator_of_mem ht]
        have hlin : c₀.1 - c₀.2 * lam * (B * t) = c₀.1 * (1 - t) := by
          dsimp [B]
          have hden : c₀.2 * lam ≠ 0 := mul_ne_zero hc₀₂.ne' hlam.ne'
          field_simp [hden]
        rw [hlin, mul_pow]
        ring
      · have hBt : B * t ∉ Ioo (0 : ℝ) B := by
          intro hmem
          apply ht
          refine ⟨(mul_pos_iff_of_pos_left hB_pos).1 hmem.1, ?_⟩
          have hlt := hmem.2
          nth_rw 2 [← mul_one B] at hlt
          exact (mul_lt_mul_iff_right₀ hB_pos).1 hlt
        rw [indicator_of_notMem hBt, indicator_of_notMem ht, mul_zero]
    rw [h_ind_t, integral_const_mul, integral_indicator measurableSet_Ioo]
    ring
  have hnum_def : scaleAlpha1Num f c₀ lam = (lam - 1) * ∫ z in scaleViolSet c₀ lam,
      z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ∂(densityMeasure volume f) := rfl
  have hden_def : scaleAlpha1Den f c₀ lam = ∫ z in scaleViolSet c₀ lam,
      z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2 ∂(densityMeasure volume f) := rfl
  refine ⟨?_, ?_⟩
  · have h1 := h_step 1 le_rfl (by omega) h₁ hh₁_nn hh₁_int hh₁_u_int
      (by simpa only [pow_one] using hint_1d_1)
    simp only [pow_one] at h1
    rw [hnum_def, h1]
    dsimp [B]
    have hden : c₀.2 * lam ≠ 0 := mul_ne_zero hc₀₂.ne' hlam.ne'
    field_simp [hden]
  · have h2 := h_step 2 (by omega) le_rfl h₂ hh₂_nn hh₂_int hh₂_u_int hint_1d_2
    rw [hden_def, h2]
    dsimp [B]
    have hden : c₀.2 * lam ≠ 0 := mul_ne_zero hc₀₂.ne' hlam.ne'
    field_simp [hden]

end ScaleExampleReductions

end Papers.arxiv_2301_00690
