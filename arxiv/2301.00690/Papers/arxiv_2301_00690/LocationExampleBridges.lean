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

public import TauCeti.Probability.Distributions.Exponential.Basic
public import Papers.arxiv_2301_00690.Preliminaries
public import Papers.arxiv_2301_00690.GeneralInadmissibility
public import Papers.arxiv_2301_00690.LocationAdmissibility
public import Papers.arxiv_2301_00690.ScaleExampleBridges

/-!
# Shared Integrability and Continuity Bridges for Location Examples

Provides reusable second-moment integrability bounds, violation-set moment integrability,
denominator positivity, and dominated-convergence continuity bridges for bivariate location
families (`Section 4.1`, `Paper5.tex:370-411`) of Garg and Misra (`arXiv:2301.00690v1`).

## Main declarations

- `Papers.«arxiv-2301.00690».integrable_weightedSqLoss_locIre`
- `Papers.«arxiv-2301.00690».integrable_weightedSqLoss_locEquivEst`
- `Papers.«arxiv-2301.00690».integrable_viol_moments`
- `Papers.«arxiv-2301.00690».locStarDen_pos_of_open_pos`
- `Papers.«arxiv-2301.00690».locationMeasure_viol_pos_of_locStarDen_pos`
- `Papers.«arxiv-2301.00690».integrableOn_abs_pow_mul_exp_Iio`
- `Papers.«arxiv-2301.00690».locTilt_integrable_and_continuousOn_of_exp_bound`

## Source correspondence

- Shared analytic prerequisites for `Example 4.1.1` and `Example 4.1.2` (`Paper5.tex:370-411`):
  all declarations in this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

/-! ### Shared Integrability and Continuity Helpers for Location Examples -/

section LocationExampleHelpers

private lemma quad_bound_of_affine (a b d : ℝ) (z : ℝ × ℝ) :
    (a * z.1 + b * z.2 + d) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + d ^ 2) * (z.1 ^ 2 + z.2 ^ 2 + 1) := by
  have hsq : 0 ≤ (a * z.1 - b * z.2) ^ 2 + (b * z.2 - d) ^ 2 + (d - a * z.1) ^ 2 := by positivity
  have h1 : (a * z.1 + b * z.2 + d) ^ 2 ≤ 3 * (a ^ 2 * z.1 ^ 2 + b ^ 2 * z.2 ^ 2 + d ^ 2) := by
    linarith [show 3 * (a ^ 2 * z.1 ^ 2 + b ^ 2 * z.2 ^ 2 + d ^ 2) - (a * z.1 + b * z.2 + d) ^ 2 =
      (a * z.1 - b * z.2) ^ 2 + (b * z.2 - d) ^ 2 + (d - a * z.1) ^ 2 by ring]
  let S : ℝ := a ^ 2 + b ^ 2 + d ^ 2
  have ha : a ^ 2 * z.1 ^ 2 ≤ S * z.1 ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp [S]; linarith [sq_nonneg b, sq_nonneg d]) (sq_nonneg _)
  have hb : b ^ 2 * z.2 ^ 2 ≤ S * z.2 ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp [S]; linarith [sq_nonneg a, sq_nonneg d]) (sq_nonneg _)
  have hd : d ^ 2 ≤ S * 1 := by dsimp [S]; linarith [sq_nonneg a, sq_nonneg b]
  linarith [show 3 * (S * (z.1 ^ 2 + z.2 ^ 2 + 1)) =
    3 * (S * z.1 ^ 2 + S * z.2 ^ 2 + S * 1) by ring]

/-- Quadratic upper bound on `weightedSqLoss` at `locIre` in terms of `z = x - θ`. -/
private lemma exists_weightedSqLoss_locIre_bound {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (c₀ θ : ℝ × ℝ) (α : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℝ × ℝ,
      weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α (z.1 + θ.1, z.2 + θ.2)) ≤
        K * (z.1 ^ 2 + z.2 ^ 2 + 1) := by
  let d₁ : ℝ := -c₀.1
  let d₂ : ℝ := -c₀.2
  let e₁ : ℝ := (1 - α) * (θ.2 - θ.1) - (α * c₀.1 + (1 - α) * c₀.2)
  let c : ℝ := (p₁ / p₂) * (1 - α)
  let d : ℝ := 1 - (p₁ / p₂) * (1 - α)
  let e₂ : ℝ := -c * (θ.2 - θ.1) - (c * c₀.1 + d * c₀.2)
  let K₁ : ℝ := 3 * (1 + d₁ ^ 2 + d₂ ^ 2)
  let K₂ : ℝ := 3 * (α ^ 2 + (1 - α) ^ 2 + e₁ ^ 2)
  let K₃ : ℝ := 3 * (c ^ 2 + d ^ 2 + e₂ ^ 2)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  refine ⟨p₁ * (K₁ + K₂) + p₂ * (K₁ + K₃), by positivity, fun z ↦ ?_⟩
  have hZ : 0 ≤ z.1 ^ 2 + z.2 ^ 2 + 1 := by positivity
  have hcomb : ∀ {u v : ℝ}, u ^ 2 ≤ (K₁ + K₂) * (z.1 ^ 2 + z.2 ^ 2 + 1) →
      v ^ 2 ≤ (K₁ + K₃) * (z.1 ^ 2 + z.2 ^ 2 + 1) →
      p₁ * u ^ 2 + p₂ * v ^ 2 ≤ (p₁ * (K₁ + K₂) + p₂ * (K₁ + K₃)) * (z.1 ^ 2 + z.2 ^ 2 + 1) := by
    intro u v hu hv
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hu hp₁) (mul_le_mul_of_nonneg_left hv hp₂)
    linarith [show p₁ * ((K₁ + K₂) * (z.1 ^ 2 + z.2 ^ 2 + 1)) +
        p₂ * ((K₁ + K₃) * (z.1 ^ 2 + z.2 ^ 2 + 1)) =
      (p₁ * (K₁ + K₂) + p₂ * (K₁ + K₃)) * (z.1 ^ 2 + z.2 ^ 2 + 1) by ring]
  by_cases hle : (z.1 + θ.1) - c₀.1 ≤ (z.2 + θ.2) - c₀.2
  · rw [locIre_apply_of_le p₁ p₂ c₀ α hle, weightedSqLoss_def]
    refine hcomb ?_ ?_
    · rw [show z.1 + θ.1 - c₀.1 - θ.1 = 1 * z.1 + 0 * z.2 + d₁ by dsimp [d₁]; ring]
      exact (quad_bound_of_affine 1 0 d₁ z).trans
        (mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith [sq_nonneg d₂]) hZ)
    · rw [show z.2 + θ.2 - c₀.2 - θ.2 = 0 * z.1 + 1 * z.2 + d₂ by dsimp [d₂]; ring]
      exact (quad_bound_of_affine 0 1 d₂ z).trans
        (mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith [sq_nonneg d₁]) hZ)
  · rw [locIre_apply_of_gt p₁ p₂ c₀ α (not_le.1 hle), weightedSqLoss_def]
    refine hcomb ?_ ?_
    · rw [show α * (z.1 + θ.1 - c₀.1) + (1 - α) * (z.2 + θ.2 - c₀.2) - θ.1 =
        α * z.1 + (1 - α) * z.2 + e₁ by dsimp [e₁]; ring]
      exact (quad_bound_of_affine α (1 - α) e₁ z).trans
        (mul_le_mul_of_nonneg_right (by linarith) hZ)
    · rw [show (p₁ / p₂) * (1 - α) * (z.1 + θ.1 - c₀.1) +
        (1 - (p₁ / p₂) * (1 - α)) * (z.2 + θ.2 - c₀.2) - θ.2 =
        c * z.1 + d * z.2 + e₂ by dsimp [c, d, e₂]; ring]
      exact (quad_bound_of_affine c d e₂ z).trans
        (mul_le_mul_of_nonneg_right (by linarith) hZ)

/-- Integrability of `weightedSqLoss` at `locIre` under `locationMeasure f θ` when `f` has finite
second moments. -/
theorem integrable_weightedSqLoss_locIre {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    {f : ℝ × ℝ → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    (hint_one : Integrable (fun _z : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f))
    (hint_sq1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume f))
    (hint_sq2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume f))
    (c₀ θ : ℝ × ℝ) (α : ℝ) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α x))
      (locationMeasure f θ) := by
  have hmeas_θ : Measurable (locationPdf f θ) :=
    hf_meas.comp ((measurable_fst.sub measurable_const).prodMk
      (measurable_snd.sub measurable_const))
  have hmeas_loss : Measurable (fun x ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α x)) := by
    have h1 := measurable_fst.comp (measurable_locIre p₁ p₂ c₀ α)
    have h2 := measurable_snd.comp (measurable_locIre p₁ p₂ c₀ α)
    exact ((h1.sub measurable_const).pow_const 2 |>.const_mul p₁).add
      ((h2.sub measurable_const).pow_const 2 |>.const_mul p₂)
  rw [locationMeasure_def, densityMeasure_def,
    integrable_withDensity_iff hmeas_θ.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let g : ℝ × ℝ → ℝ := fun z ↦
    weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α (z.1 + θ.1, z.2 + θ.2)) * f z
  have h_eq : (fun x : ℝ × ℝ ↦ weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α x) *
      (ENNReal.ofReal (locationPdf f θ x)).toReal) = g ∘ (fun x : ℝ × ℝ ↦ x - θ) := by
    ext x
    have hx : ((x - θ).1 + θ.1, (x - θ).2 + θ.2) = x :=
      Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
    simp only [Function.comp_apply, g]
    rw [hx, locationPdf_def, ENNReal.toReal_ofReal (hf_nonneg _)]
    rfl
  rw [h_eq, Measure.volume_eq_prod]
  have hmp : MeasurePreserving (fun x : ℝ × ℝ ↦ x - θ) (volume.prod volume) (volume.prod volume) :=
    measurePreserving_sub_right (volume.prod volume) θ
  refine (hmp.integrable_comp_emb (MeasurableEquiv.subRight θ).measurableEmbedding).2 ?_
  obtain ⟨K, _, hbound⟩ := exists_weightedSqLoss_locIre_bound hp₁ hp₂ c₀ θ α
  have hdom : Integrable (fun z : ℝ × ℝ ↦ K * (z.1 ^ 2 + z.2 ^ 2 + 1) * f z)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hsum : Integrable (fun z : ℝ × ℝ ↦ K * (z.1 ^ 2 + z.2 ^ 2 + 1))
        (densityMeasure volume f) := ((hint_sq1.add hint_sq2).add hint_one).const_mul K
    rw [densityMeasure_def,
      integrable_withDensity_iff hf_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsum
    exact hsum.congr (ae_of_all _ fun z ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hf_nonneg z)])
  have hg_meas : Measurable g :=
    (hmeas_loss.comp ((measurable_fst.add measurable_const).prodMk
      (measurable_snd.add measurable_const))).mul hf_meas
  refine hdom.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  change ‖weightedSqLoss p₁ p₂ θ (locIre p₁ p₂ c₀ α (z.1 + θ.1, z.2 + θ.2)) * f z‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (weightedSqLoss_nonneg hp₁ hp₂ _ _) (hf_nonneg z))]
  exact mul_le_mul_of_nonneg_right (hbound z) (hf_nonneg z)

/-- Integrability of `weightedSqLoss` at `locEquivEst c₀` under `locationMeasure f θ`. -/
theorem integrable_weightedSqLoss_locEquivEst {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    {f : ℝ × ℝ → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    (hint_one : Integrable (fun _z : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f))
    (hint_sq1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume f))
    (hint_sq2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume f))
    (c₀ θ : ℝ × ℝ) :
    Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (locEquivEst c₀ x)) (locationMeasure f θ) := by
  have h_eq : locEquivEst c₀ = locIre p₁ p₂ c₀ 1 := by
    funext x
    rw [locEquivEst_eq_def, locIre_eq_def, mixedEstimator_eq_def, locEquivEst_eq_def,
      mixedPoint_eq_def]
    split_ifs <;> simp
  rw [h_eq]
  exact integrable_weightedSqLoss_locIre hp₁ hp₂ hf_nonneg hf_meas hint_one hint_sq1 hint_sq2 c₀ θ 1

/-- Integrability of violation-set polynomial moments for densities with finite second moments. -/
theorem integrable_viol_moments {f : ℝ × ℝ → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    (hint_one : Integrable (fun _z : ℝ × ℝ ↦ (1 : ℝ)) (densityMeasure volume f))
    (hint_sq1 : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) (densityMeasure volume f))
    (hint_sq2 : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) (densityMeasure volume f))
    (c₀ : ℝ × ℝ) (lam : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) * f z) z) volume ∧
    Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 * f z) z) volume ∧
    IntegrableOn (fun z : ℝ × ℝ ↦ z.2 - z.1 + lam + c₀.1 - c₀.2)
      (locViolSet c₀ lam) (densityMeasure volume f) ∧
    IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2)
      (locViolSet c₀ lam) (densityMeasure volume f) := by
  let d : ℝ := lam + c₀.1 - c₀.2
  have hquad : ∀ z : ℝ × ℝ, (z.2 - z.1 + d) ^ 2 ≤ 4 * (1 + d ^ 2) * (z.1 ^ 2 + z.2 ^ 2 + 1) := by
    intro z
    have h1 : (z.2 - z.1 + d) ^ 2 ≤ 2 * ((z.2 - z.1) ^ 2 + d ^ 2) := by
      linarith [sq_nonneg (z.2 - z.1 - d),
        show 2 * ((z.2 - z.1) ^ 2 + d ^ 2) - (z.2 - z.1 + d) ^ 2 = (z.2 - z.1 - d) ^ 2 by ring]
    have h2 : (z.2 - z.1) ^ 2 ≤ 2 * (z.2 ^ 2 + z.1 ^ 2) := by
      linarith [sq_nonneg (z.2 + z.1),
        show 2 * (z.2 ^ 2 + z.1 ^ 2) - (z.2 - z.1) ^ 2 = (z.2 + z.1) ^ 2 by ring]
    have h3 : z.1 ^ 2 + z.2 ^ 2 + d ^ 2 ≤ (1 + d ^ 2) * (z.1 ^ 2 + z.2 ^ 2 + 1) := by
      nlinarith [sq_nonneg d, sq_nonneg z.1, sq_nonneg z.2]
    linarith [sq_nonneg d]
  have hlin : ∀ z : ℝ × ℝ, |z.2 - z.1 + d| ≤ (1 + 4 * (1 + d ^ 2)) * (z.1 ^ 2 + z.2 ^ 2 + 1) := by
    intro z
    have h_abs : |z.2 - z.1 + d| ≤ (z.2 - z.1 + d) ^ 2 + 1 := by
      nlinarith [sq_abs (z.2 - z.1 + d), sq_nonneg (|z.2 - z.1 + d| - 1)]
    have h4 := hquad z
    have hZ : 1 ≤ z.1 ^ 2 + z.2 ^ 2 + 1 := by linarith [sq_nonneg z.1, sq_nonneg z.2]
    nlinarith
  have hdom_f : Integrable (fun z : ℝ × ℝ ↦ (z.1 ^ 2 + z.2 ^ 2 + 1) * f z) volume := by
    have hsum : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2 + 1) (densityMeasure volume f) :=
      (hint_sq1.add hint_sq2).add hint_one
    rw [densityMeasure_def, integrable_withDensity_iff hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsum
    exact hsum.congr (ae_of_all _ fun z ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hf_nonneg z)])
  have hS : MeasurableSet (locViolSet c₀ lam) := measurableSet_locViolSet c₀ lam
  have hm_u : Measurable (fun z : ℝ × ℝ ↦ z.2 - z.1 + lam + c₀.1 - c₀.2) :=
    (((measurable_snd.sub measurable_fst).add measurable_const).add measurable_const).sub
      measurable_const
  have hind_dom : ∀ {C : ℝ} {g : ℝ × ℝ → ℝ}, 0 ≤ C → Measurable g →
      (∀ z, ‖g z‖ ≤ C * (z.1 ^ 2 + z.2 ^ 2 + 1)) →
      Integrable (fun z ↦ (locViolSet c₀ lam).indicator (fun z ↦ g z * f z) z) volume := by
    intro C g hC hmg hbd
    refine (hdom_f.const_mul C).mono' ((hmg.mul hf_meas).indicator hS).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ locViolSet c₀ lam
    · rw [indicator_of_mem hz, norm_mul, Real.norm_of_nonneg (hf_nonneg z), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hbd z) (hf_nonneg z)
    · rw [indicator_of_notMem hz, norm_zero]
      exact mul_nonneg hC (mul_nonneg (by linarith [sq_nonneg z.1, sq_nonneg z.2]) (hf_nonneg z))
  have hint1 : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) * f z) z) volume :=
    hind_dom (C := 1 + 4 * (1 + d ^ 2)) (by positivity) hm_u fun z ↦ by
      rw [Real.norm_eq_abs, show z.2 - z.1 + lam + c₀.1 - c₀.2 = z.2 - z.1 + d by dsimp [d]; ring]
      exact hlin z
  have hint2 : Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 * f z) z) volume :=
    hind_dom (C := 4 * (1 + d ^ 2)) (by positivity) (hm_u.pow_const 2) fun z ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _),
        show z.2 - z.1 + lam + c₀.1 - c₀.2 = z.2 - z.1 + d by dsimp [d]; ring]
      exact hquad z
  have h_on : ∀ {g : ℝ × ℝ → ℝ},
      Integrable (fun z ↦ (locViolSet c₀ lam).indicator (fun z ↦ g z * f z) z) volume →
      IntegrableOn g (locViolSet c₀ lam) (densityMeasure volume f) := by
    intro g hg
    rw [IntegrableOn, densityMeasure_def, restrict_withDensity hS,
      integrable_withDensity_iff hf_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    change IntegrableOn (fun x ↦ g x * (ENNReal.ofReal (f x)).toReal) (locViolSet c₀ lam) volume
    rw [← integrable_indicator_iff hS]
    refine hg.congr (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ locViolSet c₀ lam
    · rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.toReal_ofReal (hf_nonneg z)]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  exact ⟨hint1, hint2, h_on hint1, h_on hint2⟩

/-- Positivity of the 1D denominator and `locStarDen` when `f_Z` is positive on `Iio (c₀.2 - c₀.1)`
and `f` is positive on an open set `U` intersecting `locViolSet c₀ lam`. -/
theorem locStarDen_pos_of_open_pos {f : ℝ × ℝ → ℝ}
    (_hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    {f_Z : ℝ → ℝ} (hf_Z_nn : ∀ z, 0 ≤ f_Z z)
    (c₀ : ℝ × ℝ) (lam : ℝ)
    (hf_Z_pos : ∀ z ∈ Iio (c₀.2 - c₀.1), 0 < f_Z z)
    (hint_on2 : IntegrableOn (fun z : ℝ × ℝ ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2)
      (locViolSet c₀ lam) (densityMeasure volume f))
    (hint_den : IntegrableOn (fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) (Iio 0) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_pos : ∀ z ∈ U, 0 < f z)
    (hne : (locViolSet c₀ lam ∩ U).Nonempty) (hlam : 0 ≤ lam) :
    0 < ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam) ∧ 0 < locStarDen f c₀ lam := by
  have h1d : 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun s ↦ mul_nonneg (sq_nonneg _) (hf_Z_nn _)) hint_den]
    have hsub : Iio (0 : ℝ) ⊆ Function.support (fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) :=
      fun s hs ↦ Function.mem_support.2 (mul_ne_zero (pow_ne_zero 2 (mem_Iio.1 hs).ne)
        (hf_Z_pos _ (mem_Iio.2 (by linarith [mem_Iio.1 hs, hlam]))).ne')
    calc (0 : ℝ≥0∞) < volume (Iio (0 : ℝ)) := by simp
      _ = Measure.restrict volume (Iio (0 : ℝ)) (Iio (0 : ℝ)) := by
          rw [Measure.restrict_apply measurableSet_Iio, inter_self]
      _ ≤ Measure.restrict volume (Iio (0 : ℝ))
            (Function.support fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) :=
          measure_mono hsub
  have hopen_viol : IsOpen (locViolSet c₀ lam ∩ U) := by
    rw [locViolSet_eq_def]
    exact (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const).inter hU_open
  have hmeas_pos : 0 < densityMeasure volume f (locViolSet c₀ lam) := by
    refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_left (t := U)))
    rw [densityMeasure_def, withDensity_apply _ hopen_viol.measurableSet,
      setLIntegral_pos_iff hf_meas.ennreal_ofReal]
    refine lt_of_lt_of_le (hopen_viol.measure_pos volume hne) (measure_mono fun z hz ↦ ⟨?_, hz⟩)
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact hU_pos z hz.2
  exact ⟨h1d, locStarDen_pos hint_on2 hmeas_pos⟩

/-- Positive violation probability at `θ = (0, lam)` whenever `0 < locStarDen f c₀ lam`. -/
theorem locationMeasure_viol_pos_of_locStarDen_pos {f : ℝ × ℝ → ℝ}
    (_hf_nonneg : ∀ z, 0 ≤ f z) (_hf_meas : Measurable f) (c₀ : ℝ × ℝ) (lam : ℝ)
    (hden_pos : 0 < locStarDen f c₀ lam) :
    0 < locationMeasure f (0, lam) {x : ℝ × ℝ | x.2 - c₀.2 < x.1 - c₀.1} := by
  by_contra hnot
  have hzero : locationMeasure f (0, lam) {x : ℝ × ℝ | x.2 - c₀.2 < x.1 - c₀.1} = 0 :=
    nonpos_iff_eq_zero.1 (not_lt.1 hnot)
  let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.2 - c₀.2 < x.1 - c₀.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_snd.sub measurable_const) (measurable_fst.sub measurable_const)
  have hviol_zero : densityMeasure volume f (locViolSet c₀ lam) = 0 := by
    have hmp : MeasurePreserving (fun x : ℝ × ℝ ↦ x - ((0 : ℝ), lam)) volume volume := by
      rw [Measure.volume_eq_prod]
      exact measurePreserving_sub_right (volume.prod volume) ((0 : ℝ), lam)
    have hpre : (fun x : ℝ × ℝ ↦ x - ((0 : ℝ), lam)) ⁻¹' locViolSet c₀ lam = S := by
      ext x
      change (x - ((0 : ℝ), lam)) ∈ locViolSet c₀ lam ↔ x ∈ S
      rw [locViolSet_eq_def]
      change (x - ((0 : ℝ), lam)).2 - (x - ((0 : ℝ), lam)).1 < c₀.2 - c₀.1 - lam ↔
        x.2 - c₀.2 < x.1 - c₀.1
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
      constructor <;> intro h <;> linarith
    rw [densityMeasure_def, withDensity_apply _ (measurableSet_locViolSet c₀ lam),
      ← lintegral_indicator (measurableSet_locViolSet c₀ lam)]
    rw [locationMeasure_def, densityMeasure_def, withDensity_apply _ hS,
      ← lintegral_indicator hS] at hzero
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.subRight ((0 : ℝ), lam)).measurableEmbedding]
    refine Eq.trans (lintegral_congr fun x ↦ ?_) hzero
    by_cases hx : x ∈ S
    · have hx' : x - ((0 : ℝ), lam) ∈ locViolSet c₀ lam := (Set.ext_iff.1 hpre x).2 hx
      rw [indicator_of_mem hx', indicator_of_mem hx, locationPdf_def]; rfl
    · have hx' : x - ((0 : ℝ), lam) ∉ locViolSet c₀ lam :=
        fun h ↦ hx ((Set.ext_iff.1 hpre x).1 h)
      rw [indicator_of_notMem hx', indicator_of_notMem hx]
  have hden_zero : locStarDen f c₀ lam = 0 := by
    rw [locStarDen_eq_def, Measure.restrict_eq_zero.2 hviol_zero, integral_zero_measure]
  linarith

/-- On `Iio 0`, `|s| ^ n * exp (a * s)` is integrable for `a > 0`. -/
theorem integrableOn_abs_pow_mul_exp_Iio {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ |s| ^ n * Real.exp (a * s)) (Iio 0) volume := by
  have hexp := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi ha
    (fun u : ℝ ↦ u ^ n)).1 (TauCeti.Probability.integrable_pow_expMeasure ha n)
  have hexp_mul : IntegrableOn (fun u : ℝ ↦ a⁻¹ * ((a * Real.exp (-(a * u))) • u ^ n))
      (Ioi 0) volume := Integrable.const_mul hexp a⁻¹
  have hexp' : IntegrableOn (fun u : ℝ ↦ u ^ n * Real.exp (-a * u)) (Ioi 0) volume := by
    refine hexp_mul.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only; simp only [smul_eq_mul]; field_simp [ha.ne']
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  rw [← integrable_indicator_iff measurableSet_Ioi] at hexp'
  rw [← integrable_indicator_iff measurableSet_Iio,
    ← hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
  refine hexp'.congr (ae_of_all _ fun s ↦ ?_)
  by_cases hs : s ∈ Ioi (0 : ℝ)
  · have hmem : -s ∈ Iio (0 : ℝ) := mem_Iio.2 (neg_lt_zero.2 (mem_Ioi.1 hs))
    simp only [Function.comp_apply, MeasurableEquiv.neg_apply, indicator_of_mem hs,
      indicator_of_mem hmem, abs_of_neg (neg_lt_zero.2 (mem_Ioi.1 hs))]
    ring_nf
  · have hmem : -s ∉ Iio (0 : ℝ) := by simp only [mem_Iio, Left.neg_neg_iff]; exact hs
    simp [indicator_of_notMem hs, indicator_of_notMem hmem]

/-- Uniform exponential tail bound on `f_Z (s + c₀.2 - c₀.1 - lam)` for `s < 0, lam ≥ 0` implies
integrability of `locTiltMeasure` expectations, `locStarDen` integrability, and `ContinuousOn`
of `locAlpha1` on `[0, ∞)`. -/
theorem locTilt_integrable_and_continuousOn_of_exp_bound {f : ℝ × ℝ → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f z) (hf_meas : Measurable f)
    {f_Z : ℝ → ℝ} (hf_Z_nn : ∀ z, 0 ≤ f_Z z) (hf_Z_cont : Continuous f_Z)
    (hf_Z : ∀ z : ℝ, f_Z z = ∫ s : ℝ, f (s, s + z))
    (c₀ : ℝ × ℝ) {B a : ℝ} (_hB : 0 < B) (ha : 0 < a)
    (hbound : ∀ lam ≥ 0, ∀ s < 0, f_Z (s + c₀.2 - c₀.1 - lam) ≤ B * Real.exp (a * s))
    (hint₁ : ∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) * f z) z) volume)
    (hint₂ : ∀ lam ≥ 0, Integrable (fun z : ℝ × ℝ ↦ (locViolSet c₀ lam).indicator
      (fun z ↦ (z.2 - z.1 + lam + c₀.1 - c₀.2) ^ 2 * f z) z) volume)
    (hden_pos : ∀ lam ≥ 0, 0 < ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) :
    (∀ lam ≥ 0, IntegrableOn (fun s : ℝ ↦ s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) (Iio 0) volume) ∧
    (∀ lam₁ ≥ 0, ∀ lam₂ ≥ 0,
      Integrable (fun z : ℝ ↦ lam₁ / z) (locTiltMeasure f_Z c₀ lam₂)) ∧
    (∀ p₁ p₂ : ℝ, ContinuousOn (locAlpha1 p₁ p₂ f c₀) (Ici 0)) := by
  have hm_shift : ∀ (n : ℕ) (lam : ℝ),
      AEStronglyMeasurable (fun s : ℝ ↦ s ^ n * f_Z (s + c₀.2 - c₀.1 - lam))
        (Measure.restrict volume (Iio 0)) := fun n lam ↦
    ((measurable_id'.pow_const n).mul (hf_Z_cont.measurable.comp
      (((measurable_id'.add_const _).sub_const _).sub_const _))).aestronglyMeasurable
  have hnorm_le : ∀ (n : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ᵐ s ∂(Measure.restrict volume (Iio 0)),
        ‖s ^ n * f_Z (s + c₀.2 - c₀.1 - lam)‖ ≤ B * (|s| ^ n * Real.exp (a * s)) := by
    intro n lam hlam
    rw [ae_restrict_iff' measurableSet_Iio]
    refine ae_of_all _ fun s hs ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hf_Z_nn _)]
    have h1 := mul_le_mul_of_nonneg_left (hbound lam hlam s (mem_Iio.1 hs))
      (pow_nonneg (abs_nonneg s) n)
    linarith [show B * (|s| ^ n * Real.exp (a * s)) = |s| ^ n * (B * Real.exp (a * s)) by ring]
  have hint_pow : ∀ (n : ℕ) (lam : ℝ), 0 ≤ lam →
      IntegrableOn (fun s : ℝ ↦ s ^ n * f_Z (s + c₀.2 - c₀.1 - lam)) (Iio 0) volume :=
    fun n lam hlam ↦
      ((integrableOn_abs_pow_mul_exp_Iio ha n).const_mul B).mono' (hm_shift n lam)
        (hnorm_le n lam hlam)
  refine ⟨fun lam hlam ↦ hint_pow 2 lam hlam, ?_, ?_⟩
  · intro lam₁ _ lam₂ hlam₂
    rw [locTiltMeasure_eq_def, densityMeasure_def,
      integrable_withDensity_iff (measurable_locTiltPdf hf_Z_cont.measurable c₀ lam₂).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let D := ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam₂)
    have h_eq : (fun z : ℝ ↦ (lam₁ / z) * (ENNReal.ofReal (locTiltPdf f_Z c₀ lam₂ z)).toReal) =
        (Iio (0 : ℝ)).indicator
          (fun z : ℝ ↦ (lam₁ / D) * (z ^ 1 * f_Z (z + c₀.2 - c₀.1 - lam₂))) := by
      ext z
      rw [ENNReal.toReal_ofReal (locTiltPdf_nonneg hf_Z_nn c₀ lam₂ z), locTiltPdf_eq_def]
      split_ifs with hz
      · rw [indicator_of_mem hz]
        have hz0 : z ≠ 0 := (mem_Iio.1 hz).ne
        dsimp [D]
        field_simp [hz0]
      · rw [indicator_of_notMem hz, mul_zero]
    rw [h_eq, integrable_indicator_iff measurableSet_Iio]
    exact (hint_pow 1 lam₂ hlam₂).const_mul (lam₁ / D)
  · intro p₁ p₂
    have hcont_pow : ∀ n : ℕ, ContinuousOn
        (fun lam : ℝ ↦ ∫ s in Iio (0 : ℝ), s ^ n * f_Z (s + c₀.2 - c₀.1 - lam)) (Ici 0) := fun n ↦
      continuousOn_of_dominated
        (bound := fun s : ℝ ↦ B * (|s| ^ n * Real.exp (a * s)))
        (fun lam _ ↦ hm_shift n lam) (fun lam hlam ↦ hnorm_le n lam hlam)
        ((integrableOn_abs_pow_mul_exp_Iio ha n).const_mul B)
        (ae_of_all _ fun s ↦ (continuous_const.mul
          (hf_Z_cont.comp (continuous_const.sub continuous_id))).continuousOn)
    have hcont_star : ContinuousOn (locAlphaStar f c₀) (Ici 0) := by
      have h_eq : EqOn (locAlphaStar f c₀)
          (fun lam : ℝ ↦ (lam * ∫ s in Iio (0 : ℝ), s ^ 1 * f_Z (s + c₀.2 - c₀.1 - lam)) /
            ∫ s in Iio (0 : ℝ), s ^ 2 * f_Z (s + c₀.2 - c₀.1 - lam)) (Ici 0) := by
        intro lam hlam
        rw [locAlphaStar_eq_marginal_integral hf_nonneg hf_meas hf_Z c₀ lam
          (hint₁ lam hlam) (hint₂ lam hlam)]
        simp only [pow_one]
      exact ContinuousOn.congr ((continuousOn_id.mul (hcont_pow 1)).div (hcont_pow 2)
        fun lam hlam ↦ (hden_pos lam hlam).ne') h_eq
    have hα_eq : locAlpha1 p₁ p₂ f c₀ =
        fun lam ↦ p₁ / (p₁ + p₂) + (p₂ / (p₁ + p₂)) * locAlphaStar f c₀ lam :=
      funext fun lam ↦ locAlpha1_eq_def p₁ p₂ f c₀ lam
    rw [hα_eq]
    exact continuousOn_const.add (continuousOn_const.mul hcont_star)

end LocationExampleHelpers

end Papers.arxiv_2301_00690
