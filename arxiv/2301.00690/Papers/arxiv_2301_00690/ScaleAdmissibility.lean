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

public import Papers.arxiv_2301_00690.ScaleRisk

/-!
# Admissibility of Isotonic Regression Estimators of Scale Parameters

This module formalizes the second half of Section 5 of Garg and Misra (2023), *Isotonic
Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale Parameters of a
Bivariate Distribution: A Unified Study* (`arXiv:2301.00690v1`), building on
`Papers.«arxiv-2301.00690».ScaleRisk`:

* Likelihood-ratio and stochastic dominance of the tilted family `S_λ` (`\eqref{eq:5.6}`).
* **Lemma 5.1 (a)**: monotonicity of `α₁(λ)` and `α(λ)`, plus `sSup` and `sInf` of `α(λ)`.
* **Theorem 5.1 (a)**: characterization of admissibility and dominance within `𝒟`
  for both finite and `-∞` `α_∞` regimes.
* **Refutations of Lemma 5.1 (b) and Theorem 5.1 (b)** (`Paper5.tex:746-758`):
  on the positive-support scale domain (`Paper5.tex:663`), `scaleAlpha1 > 0` and
  `scaleAlpha < p₁ / (p₁ + p₂)` for all `λ > 1`, refuting decreasing `α₁` / increasing `α`,
  `α(λ) → +∞`, and admissibility of any `α > p₁ / (p₁ + p₂)`.
-/

@[expose] public section

namespace Papers.arxiv_2301_00690

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal

/-! ### Tilted Family Dominance, Lemma 5.1, and Theorem 5.1 -/

section ScaleAdmissibilityMain
/-- Likelihood-ratio and stochastic dominance `S_{λ₁} ≤_{lr} S_{λ₂}` (and `S_{λ₁} ≤_{st} S_{λ₂}`)
for `1 ≤ λ₁ < λ₂` when `z ↦ h₂(θ z) f_Z(θ z) / (h₂(z) f_Z(z))` is increasing on
`(0, c_{0,1} / c_{0,2})` for every `θ ∈ (0, 1)`. -/
theorem scaleTiltMeasure_isLikelihoodRatioDominated_of_monotoneOn {h₂ f_Z : ℝ → ℝ}
    (hh₂ : ∀ z, 0 ≤ h₂ z) (hf_Z : ∀ z, 0 ≤ f_Z z)
    (hh₂_meas : Measurable h₂) (hf_meas : Measurable f_Z)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    (h_pos_wf : ∀ z ∈ Ioo (0 : ℝ) (c₀.1 / c₀.2), 0 < h₂ z * f_Z z)
    (h_mono : ∀ θ ∈ Ioo (0 : ℝ) 1,
      MonotoneOn (fun z : ℝ ↦ (h₂ (θ * z) * f_Z (θ * z)) / (h₂ z * f_Z z))
        (Ioo (0 : ℝ) (c₀.1 / c₀.2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ < lam₂)
    (hden₁ : 0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁)))
    (hden₂ : 0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂)))
    (hint₁ : IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁)))
      (Ioo 0 1) volume)
    (hint₂ : IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂)))
      (Ioo 0 1) volume) :
    IsLikelihoodRatioDominated (scaleTiltPdf h₂ f_Z c₀ lam₁) (scaleTiltPdf h₂ f_Z c₀ lam₂) ∧
      IsStochasticallyDominated (scaleTiltMeasure h₂ f_Z c₀ lam₁)
        (scaleTiltMeasure h₂ f_Z c₀ lam₂) := by
  have hprob₁ : IsProbabilityMeasure (scaleTiltMeasure h₂ f_Z c₀ lam₁) :=
    isProbabilityMeasure_scaleTiltMeasure hh₂ hf_Z c₀ lam₁ hden₁ hint₁
  have hprob₂ : IsProbabilityMeasure (scaleTiltMeasure h₂ f_Z c₀ lam₂) :=
    isProbabilityMeasure_scaleTiltMeasure hh₂ hf_Z c₀ lam₂ hden₂ hint₂
  have hlr : IsLikelihoodRatioDominated (scaleTiltPdf h₂ f_Z c₀ lam₁)
      (scaleTiltPdf h₂ f_Z c₀ lam₂) := by
    rw [isLikelihoodRatioDominated_iff]
    refine ⟨fun t ↦ scaleTiltPdf_nonneg hh₂ hf_Z c₀ lam₁ t,
      fun t ↦ scaleTiltPdf_nonneg hh₂ hf_Z c₀ lam₂ t, ?_⟩
    intro x y hxy
    simp_rw [scaleTiltPdf_def]
    split_ifs with hy hx hx
    · have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have hy0 : 0 < y := hy.1
      have hy1 : y < 1 := hy.2
      have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
      have hlam₂_pos : 0 < lam₂ := hlam₁_pos.trans hlam₁₂
      set θ : ℝ := lam₁ / lam₂
      have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hlam₁_pos hlam₂_pos, (div_lt_one hlam₂_pos).2 hlam₁₂⟩
      set z₁ : ℝ := c₀.1 * x / (c₀.2 * lam₁)
      set z₂ : ℝ := c₀.1 * y / (c₀.2 * lam₁)
      have hz₁_mem : z₁ ∈ Ioo (0 : ℝ) (c₀.1 / c₀.2) := by
        refine ⟨by dsimp [z₁]; positivity, ?_⟩
        dsimp [z₁]
        rw [div_lt_div_iff₀ (mul_pos hc₀₂ hlam₁_pos) hc₀₂]
        nlinarith [mul_pos hc₀₁ hc₀₂]
      have hz₂_mem : z₂ ∈ Ioo (0 : ℝ) (c₀.1 / c₀.2) := by
        refine ⟨by dsimp [z₂]; positivity, ?_⟩
        dsimp [z₂]
        rw [div_lt_div_iff₀ (mul_pos hc₀₂ hlam₁_pos) hc₀₂]
        nlinarith [mul_pos hc₀₁ hc₀₂]
      have hz₁₂ : z₁ ≤ z₂ := by
        dsimp [z₁, z₂]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hc₀₁.le)
          (mul_pos hc₀₂ hlam₁_pos).le
      have h_θz₁ : θ * z₁ = c₀.1 * x / (c₀.2 * lam₂) := by
        dsimp [θ, z₁]
        field_simp [hlam₁_pos.ne', hlam₂_pos.ne', hc₀₂.ne']
      have h_θz₂ : θ * z₂ = c₀.1 * y / (c₀.2 * lam₂) := by
        dsimp [θ, z₂]
        field_simp [hlam₁_pos.ne', hlam₂_pos.ne', hc₀₂.ne']
      have h_ratio := h_mono θ hθ_mem hz₁_mem hz₂_mem hz₁₂
      dsimp only at h_ratio
      rw [h_θz₁, h_θz₂,
        div_le_div_iff₀ (h_pos_wf z₁ hz₁_mem) (h_pos_wf z₂ hz₂_mem)] at h_ratio
      have hc1 : 0 ≤ (1 - x) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
          (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁)) :=
        div_nonneg (sq_nonneg _) hden₁.le
      have hc2 : 0 ≤ (1 - y) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
          (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂)) :=
        div_nonneg (sq_nonneg _) hden₂.le
      have h_prod := mul_le_mul_of_nonneg_left h_ratio (mul_nonneg hc1 hc2)
      dsimp [z₁, z₂] at h_prod
      calc ((1 - y) ^ 2 * h₂ (c₀.1 * y / (c₀.2 * lam₁)) * f_Z (c₀.1 * y / (c₀.2 * lam₁)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁))) *
            ((1 - x) ^ 2 * h₂ (c₀.1 * x / (c₀.2 * lam₂)) * f_Z (c₀.1 * x / (c₀.2 * lam₂)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂)))
          = ((1 - x) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁))) *
              ((1 - y) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂))) *
              (h₂ (c₀.1 * x / (c₀.2 * lam₂)) * f_Z (c₀.1 * x / (c₀.2 * lam₂)) *
                (h₂ (c₀.1 * y / (c₀.2 * lam₁)) * f_Z (c₀.1 * y / (c₀.2 * lam₁)))) := by ring
        _ ≤ ((1 - x) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁))) *
              ((1 - y) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂))) *
              (h₂ (c₀.1 * y / (c₀.2 * lam₂)) * f_Z (c₀.1 * y / (c₀.2 * lam₂)) *
                (h₂ (c₀.1 * x / (c₀.2 * lam₁)) * f_Z (c₀.1 * x / (c₀.2 * lam₁)))) := h_prod
        _ = ((1 - x) ^ 2 * h₂ (c₀.1 * x / (c₀.2 * lam₁)) * f_Z (c₀.1 * x / (c₀.2 * lam₁)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁))) *
            ((1 - y) ^ 2 * h₂ (c₀.1 * y / (c₀.2 * lam₂)) * f_Z (c₀.1 * y / (c₀.2 * lam₂)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) *
                  f_Z (c₀.1 * s / (c₀.2 * lam₂))) := by ring
    · simp
    · simp
    · simp
  refine ⟨hlr, ?_⟩
  have : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaleTiltPdf h₂ f_Z c₀ lam₁ x)) := hprob₁
  have : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaleTiltPdf h₂ f_Z c₀ lam₂ x)) := hprob₂
  have hst := hlr.isStochasticallyDominated_volume_withDensity
    (measurable_scaleTiltPdf hh₂_meas hf_meas c₀ lam₁)
    (measurable_scaleTiltPdf hh₂_meas hf_meas c₀ lam₂)
  simpa only [scaleTiltMeasure_def, densityMeasure_def] using hst

/-- Likelihood-ratio and stochastic dominance `S_{λ₂} ≤_{lr} S_{λ₁}` (and `S_{λ₂} ≤_{st} S_{λ₁}`)
for `1 ≤ λ₁ < λ₂` when `z ↦ h₂(θ z) f_Z(θ z) / (h₂(z) f_Z(z))` is decreasing on
`(0, c_{0,1} / c_{0,2})` for every `θ ∈ (0, 1)`. -/
theorem scaleTiltMeasure_isLikelihoodRatioDominated_of_antitoneOn {h₂ f_Z : ℝ → ℝ}
    (hh₂ : ∀ z, 0 ≤ h₂ z) (hf_Z : ∀ z, 0 ≤ f_Z z)
    (hh₂_meas : Measurable h₂) (hf_meas : Measurable f_Z)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    (h_pos_wf : ∀ z ∈ Ioo (0 : ℝ) (c₀.1 / c₀.2), 0 < h₂ z * f_Z z)
    (h_anti : ∀ θ ∈ Ioo (0 : ℝ) 1,
      AntitoneOn (fun z : ℝ ↦ (h₂ (θ * z) * f_Z (θ * z)) / (h₂ z * f_Z z))
        (Ioo (0 : ℝ) (c₀.1 / c₀.2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ < lam₂)
    (hden₁ : 0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁)))
    (hden₂ : 0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂)))
    (hint₁ : IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁)))
      (Ioo 0 1) volume)
    (hint₂ : IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂)))
      (Ioo 0 1) volume) :
    IsLikelihoodRatioDominated (scaleTiltPdf h₂ f_Z c₀ lam₂) (scaleTiltPdf h₂ f_Z c₀ lam₁) ∧
      IsStochasticallyDominated (scaleTiltMeasure h₂ f_Z c₀ lam₂)
        (scaleTiltMeasure h₂ f_Z c₀ lam₁) := by
  have hprob₁ : IsProbabilityMeasure (scaleTiltMeasure h₂ f_Z c₀ lam₁) :=
    isProbabilityMeasure_scaleTiltMeasure hh₂ hf_Z c₀ lam₁ hden₁ hint₁
  have hprob₂ : IsProbabilityMeasure (scaleTiltMeasure h₂ f_Z c₀ lam₂) :=
    isProbabilityMeasure_scaleTiltMeasure hh₂ hf_Z c₀ lam₂ hden₂ hint₂
  have hlr : IsLikelihoodRatioDominated (scaleTiltPdf h₂ f_Z c₀ lam₂)
      (scaleTiltPdf h₂ f_Z c₀ lam₁) := by
    rw [isLikelihoodRatioDominated_iff]
    refine ⟨fun t ↦ scaleTiltPdf_nonneg hh₂ hf_Z c₀ lam₂ t,
      fun t ↦ scaleTiltPdf_nonneg hh₂ hf_Z c₀ lam₁ t, ?_⟩
    intro x y hxy
    simp_rw [scaleTiltPdf_def]
    split_ifs with hy hx hx
    · have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      have hy0 : 0 < y := hy.1
      have hy1 : y < 1 := hy.2
      have hlam₁_pos : 0 < lam₁ := zero_lt_one.trans_le hlam₁
      have hlam₂_pos : 0 < lam₂ := hlam₁_pos.trans hlam₁₂
      set θ : ℝ := lam₁ / lam₂
      have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hlam₁_pos hlam₂_pos, (div_lt_one hlam₂_pos).2 hlam₁₂⟩
      set z₁ : ℝ := c₀.1 * x / (c₀.2 * lam₁)
      set z₂ : ℝ := c₀.1 * y / (c₀.2 * lam₁)
      have hz₁_mem : z₁ ∈ Ioo (0 : ℝ) (c₀.1 / c₀.2) := by
        refine ⟨by dsimp [z₁]; positivity, ?_⟩
        dsimp [z₁]
        rw [div_lt_div_iff₀ (mul_pos hc₀₂ hlam₁_pos) hc₀₂]
        nlinarith [mul_pos hc₀₁ hc₀₂]
      have hz₂_mem : z₂ ∈ Ioo (0 : ℝ) (c₀.1 / c₀.2) := by
        refine ⟨by dsimp [z₂]; positivity, ?_⟩
        dsimp [z₂]
        rw [div_lt_div_iff₀ (mul_pos hc₀₂ hlam₁_pos) hc₀₂]
        nlinarith [mul_pos hc₀₁ hc₀₂]
      have hz₁₂ : z₁ ≤ z₂ := by
        dsimp [z₁, z₂]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hc₀₁.le)
          (mul_pos hc₀₂ hlam₁_pos).le
      have h_θz₁ : θ * z₁ = c₀.1 * x / (c₀.2 * lam₂) := by
        dsimp [θ, z₁]
        field_simp [hlam₁_pos.ne', hlam₂_pos.ne', hc₀₂.ne']
      have h_θz₂ : θ * z₂ = c₀.1 * y / (c₀.2 * lam₂) := by
        dsimp [θ, z₂]
        field_simp [hlam₁_pos.ne', hlam₂_pos.ne', hc₀₂.ne']
      have h_ratio := h_anti θ hθ_mem hz₁_mem hz₂_mem hz₁₂
      dsimp only at h_ratio
      rw [h_θz₁, h_θz₂,
        div_le_div_iff₀ (h_pos_wf z₂ hz₂_mem) (h_pos_wf z₁ hz₁_mem)] at h_ratio
      have hc1 : 0 ≤ (1 - x) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
          (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁)) :=
        div_nonneg (sq_nonneg _) hden₁.le
      have hc2 : 0 ≤ (1 - y) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
          (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂)) :=
        div_nonneg (sq_nonneg _) hden₂.le
      have h_prod := mul_le_mul_of_nonneg_left h_ratio (mul_nonneg hc1 hc2)
      dsimp [z₁, z₂] at h_prod
      calc ((1 - y) ^ 2 * h₂ (c₀.1 * y / (c₀.2 * lam₂)) * f_Z (c₀.1 * y / (c₀.2 * lam₂)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂))) *
            ((1 - x) ^ 2 * h₂ (c₀.1 * x / (c₀.2 * lam₁)) * f_Z (c₀.1 * x / (c₀.2 * lam₁)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁)))
          = ((1 - x) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁))) *
              ((1 - y) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂))) *
              (h₂ (c₀.1 * y / (c₀.2 * lam₂)) * f_Z (c₀.1 * y / (c₀.2 * lam₂)) *
                (h₂ (c₀.1 * x / (c₀.2 * lam₁)) * f_Z (c₀.1 * x / (c₀.2 * lam₁)))) := by ring
        _ ≤ ((1 - x) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) * f_Z (c₀.1 * s / (c₀.2 * lam₁))) *
              ((1 - y) ^ 2 / ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂))) *
              (h₂ (c₀.1 * x / (c₀.2 * lam₂)) * f_Z (c₀.1 * x / (c₀.2 * lam₂)) *
                (h₂ (c₀.1 * y / (c₀.2 * lam₁)) * f_Z (c₀.1 * y / (c₀.2 * lam₁)))) := h_prod
        _ = ((1 - x) ^ 2 * h₂ (c₀.1 * x / (c₀.2 * lam₂)) * f_Z (c₀.1 * x / (c₀.2 * lam₂)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₂)) * f_Z (c₀.1 * s / (c₀.2 * lam₂))) *
            ((1 - y) ^ 2 * h₂ (c₀.1 * y / (c₀.2 * lam₁)) * f_Z (c₀.1 * y / (c₀.2 * lam₁)) /
              ∫ s in Ioo (0 : ℝ) 1,
                (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam₁)) *
                  f_Z (c₀.1 * s / (c₀.2 * lam₁))) := by ring
    · simp
    · simp
    · simp
  refine ⟨hlr, ?_⟩
  have : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaleTiltPdf h₂ f_Z c₀ lam₂ x)) := hprob₂
  have : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (scaleTiltPdf h₂ f_Z c₀ lam₁ x)) := hprob₁
  have hst := hlr.isStochasticallyDominated_volume_withDensity
    (measurable_scaleTiltPdf hh₂_meas hf_meas c₀ lam₂)
    (measurable_scaleTiltPdf hh₂_meas hf_meas c₀ lam₁)
  simpa only [scaleTiltMeasure_def, densityMeasure_def] using hst

private lemma scaleTiltMeasure_compl_Ioo_eq_zero {h₂ f_Z : ℝ → ℝ} (c₀ : ℝ × ℝ) (lam : ℝ) :
    scaleTiltMeasure h₂ f_Z c₀ lam (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [scaleTiltMeasure_def, densityMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun t ht ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_Ioo] at ht
  simp [scaleTiltPdf_def, ht]

private lemma scaleAlpha1_le_of_expectation_le {f : ℝ × ℝ → ℝ} {h₁ h₂ f_Z : ℝ → ℝ}
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1) {lam₁ lam₂ : ℝ}
    (heq₁ : scaleAlpha1 f c₀ lam₁ =
      (1 / c₀.1) * ∫ t : ℝ, scaleKernel h₁ h₂ c₀ t lam₁ ∂(scaleTiltMeasure h₂ f_Z c₀ lam₁))
    (heq₂ : scaleAlpha1 f c₀ lam₂ =
      (1 / c₀.1) * ∫ t : ℝ, scaleKernel h₁ h₂ c₀ t lam₂ ∂(scaleTiltMeasure h₂ f_Z c₀ lam₂))
    (hint_le : (∫ t : ℝ, scaleKernel h₁ h₂ c₀ t lam₁ ∂(scaleTiltMeasure h₂ f_Z c₀ lam₁)) ≤
      ∫ t : ℝ, scaleKernel h₁ h₂ c₀ t lam₂ ∂(scaleTiltMeasure h₂ f_Z c₀ lam₂)) :
    scaleAlpha1 f c₀ lam₁ ≤ scaleAlpha1 f c₀ lam₂ := by
  rw [heq₁, heq₂]
  exact mul_le_mul_of_nonneg_left hint_le (by positivity)

private lemma scaleAlpha1_monotone_of_step {f : ℝ × ℝ → ℝ} {h₂ f_Z : ℝ → ℝ}
    (hh₂ : ∀ z, 0 ≤ h₂ z) (hf_Z : ∀ z, 0 ≤ f_Z z) (c₀ : ℝ × ℝ)
    (hden_pos : ∀ lam ≥ 1, 0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam)))
    (hint_den : ∀ lam ≥ 1, IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam)))
      (Ioo 0 1) volume)
    (hstep : ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b → a < b →
      IsProbabilityMeasure (scaleTiltMeasure h₂ f_Z c₀ a) →
      IsProbabilityMeasure (scaleTiltMeasure h₂ f_Z c₀ b) →
      scaleAlpha1 f c₀ a ≤ scaleAlpha1 f c₀ b) :
    MonotoneOn (scaleAlpha1 f c₀) (Ici 1) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hstep hlam₁ hlam₂ hlt
      (isProbabilityMeasure_scaleTiltMeasure hh₂ hf_Z c₀ lam₁
        (hden_pos lam₁ hlam₁) (hint_den lam₁ hlam₁))
      (isProbabilityMeasure_scaleTiltMeasure hh₂ hf_Z c₀ lam₂
        (hden_pos lam₂ hlam₂) (hint_den lam₂ hlam₂))

/-- **Lemma 5.1 (a) (main branch)**: When `S_{λ₁} ≤_{st} S_{λ₂}`, `k(t, λ)` is increasing in
`λ ∈ [1, ∞)`, and `k(t, λ)` is increasing in `t ∈ (0, 1)`, `α₁(λ)` is increasing on `[1, ∞)`. -/
theorem scaleAlpha1_monotoneOn {f : ℝ × ℝ → ℝ} {h₁ h₂ f_Z : ℝ → ℝ}
    (hh₂ : ∀ z, 0 ≤ h₂ z) (hf_Z : ∀ z, 0 ≤ f_Z z)
    {c₀ : ℝ × ℝ} (hc₀₁ : 0 < c₀.1)
    (heq : ∀ lam ≥ 1, scaleAlpha1 f c₀ lam =
      (1 / c₀.1) * ∫ t : ℝ, scaleKernel h₁ h₂ c₀ t lam ∂(scaleTiltMeasure h₂ f_Z c₀ lam))
    (hst : ∀ {lam₁ lam₂ : ℝ}, 1 ≤ lam₁ → lam₁ < lam₂ →
      IsStochasticallyDominated (scaleTiltMeasure h₂ f_Z c₀ lam₁)
        (scaleTiltMeasure h₂ f_Z c₀ lam₂))
    (hk_lam : ∀ t ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun lam : ℝ ↦ scaleKernel h₁ h₂ c₀ t lam) (Ici 1))
    (hk_t : ∀ lam ≥ 1, MonotoneOn (fun t : ℝ ↦ scaleKernel h₁ h₂ c₀ t lam) (Ioo 0 1))
    (hk_meas : ∀ lam ≥ 1, Measurable (fun t : ℝ ↦ scaleKernel h₁ h₂ c₀ t lam))
    (hden_pos : ∀ lam ≥ 1, 0 < ∫ s in Ioo (0 : ℝ) 1,
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam)))
    (hint_den : ∀ lam ≥ 1, IntegrableOn (fun s : ℝ ↦
      (1 - s) ^ 2 * h₂ (c₀.1 * s / (c₀.2 * lam)) * f_Z (c₀.1 * s / (c₀.2 * lam)))
      (Ioo 0 1) volume)
    (hint_k : ∀ lam₁ ≥ 1, ∀ lam₂ ≥ 1,
      Integrable (fun t : ℝ ↦ scaleKernel h₁ h₂ c₀ t lam₁) (scaleTiltMeasure h₂ f_Z c₀ lam₂)) :
    MonotoneOn (scaleAlpha1 f c₀) (Ici 1) :=
  scaleAlpha1_monotone_of_step hh₂ hf_Z c₀ hden_pos hint_den
    fun {a b} ha hb hab _ _ ↦
      scaleAlpha1_le_of_expectation_le hc₀₁ (heq a ha) (heq b hb)
        (integral_le_of_isStochasticallyDominated_left_mono (hst ha hab)
          (measurableSet_Ioo (a := (0 : ℝ)) (b := (1 : ℝ)))
          (scaleTiltMeasure_compl_Ioo_eq_zero c₀ a) (scaleTiltMeasure_compl_Ioo_eq_zero c₀ b)
          (fun t ht ↦ hk_lam t ht ha hb hab.le) (hk_t a ha) (hk_meas a ha)
          (hint_k a ha a ha) (hint_k a ha b hb) (hint_k b hb b hb))

/-- **Lemma 5.1 (a) (antitonicity of `α(λ)`)**: When `α₁(λ)` is increasing on `[1, ∞)` and
`p₁, p₂ > 0`, `α(λ) = p₁ / (p₁ + p₂) - (p₂ / (p₁ + p₂)) α₁(λ)` is decreasing on `[1, ∞)`. -/
theorem scaleAlpha_antitoneOn {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hmono : MonotoneOn (scaleAlpha1 f c₀) (Ici 1)) :
    AntitoneOn (scaleAlpha p₁ p₂ f c₀) (Ici 1) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hcoeff : 0 ≤ p₂ / (p₁ + p₂) := div_nonneg hp₂.le hp12.le
  rw [scaleAlpha_def, scaleAlpha_def]
  linarith [mul_le_mul_of_nonneg_left (hmono hlam₁ hlam₂ hle) hcoeff]

/-- **Lemma 5.1 (a) (supremum of `α(λ)`)**: When `α` is decreasing on `[1, ∞)`,
`sup_{λ ≥ 1} α(λ) = α(1) = p₁ / (p₁ + p₂)`. -/
theorem scaleAlpha_sSup_of_antitoneOn {p₁ p₂ : ℝ} {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hanti : AntitoneOn (scaleAlpha p₁ p₂ f c₀) (Ici 1)) :
    sSup (scaleAlpha p₁ p₂ f c₀ '' Ici 1) = p₁ / (p₁ + p₂) := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, mem_image_of_mem _ self_mem_Ici⟩ ?_ ?_
  · rintro _ ⟨lam, hlam, rfl⟩
    calc scaleAlpha p₁ p₂ f c₀ lam ≤ scaleAlpha p₁ p₂ f c₀ 1 := hanti self_mem_Ici hlam hlam
      _ = p₁ / (p₁ + p₂) := scaleAlpha_one p₁ p₂ f c₀
  · intro w hw
    exact ⟨p₁ / (p₁ + p₂), ⟨1, self_mem_Ici, scaleAlpha_one p₁ p₂ f c₀⟩, hw⟩

/-- **Lemma 5.1 (a) (infimum of `α(λ)` when `α_∞ > -∞`)**: When `α` is decreasing on `[1, ∞)`
and `α(λ) → α_∞` as `λ → ∞`, `inf_{λ ≥ 1} α(λ) = α_∞`. -/
theorem scaleAlpha_sInf_of_antitoneOn {p₁ p₂ : ℝ} {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hanti : AntitoneOn (scaleAlpha p₁ p₂ f c₀) (Ici 1))
    {α_inf : ℝ} (htend : Tendsto (scaleAlpha p₁ p₂ f c₀) atTop (nhds α_inf)) :
    sInf (scaleAlpha p₁ p₂ f c₀ '' Ici 1) = α_inf := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, mem_image_of_mem _ self_mem_Ici⟩ ?_ ?_
  · rintro _ ⟨lam, hlam, rfl⟩
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop lam] with b hlb
    exact hanti hlam (hlam.trans hlb) hlb
  · intro w hw
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (eventually_ge_atTop (1 : ℝ) |>.and ((tendsto_order.1 htend).2 w hw))
    exact ⟨scaleAlpha p₁ p₂ f c₀ N, ⟨N, (hN N le_rfl).1, rfl⟩, (hN N le_rfl).2⟩

/-- **Theorem 5.1 (interior admissibility)**: Any `α` realized as `α(λ₀)` for some `λ₀ ≥ 1`
yields an estimator `δ_α^M` admissible within the class `𝒟` of scale IREs over `Θ₀⁺`. -/
theorem scaleIre_isAdmissibleInClass_of_eq_scaleAlpha {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    {lam₀ : ℝ} (hlam₀ : 1 ≤ lam₀)
    (hint : ∀ α : ℝ, Integrable (fun x ↦ weightedSqLoss p₁ p₂ (1, lam₀) (scaleIre p₁ p₂ c₀ α x))
      (scaleMeasure f (1, lam₀)))
    (hint_v1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam₀ * (z.2 / z.1)))
      (scaleViolSet c₀ lam₀) (densityMeasure volume f))
    (hint_v2 : IntegrableOn
      (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * lam₀ * (z.2 / z.1)) ^ 2)
      (scaleViolSet c₀ lam₀) (densityMeasure volume f))
    (hden_pos : 0 < scaleAlpha1Den f c₀ lam₀)
    {α : ℝ} (hα : scaleAlpha p₁ p₂ f c₀ lam₀ = α) :
    IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
      (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) := by
  have hlam₀_pos : 0 < lam₀ := zero_lt_one.trans_le hlam₀
  refine ⟨⟨α, rfl⟩, ?_⟩
  rintro ⟨_, ⟨α', rfl⟩, hdom⟩
  have hθ₀ : (1, lam₀) ∈ posOrderedParamSpace := ⟨zero_lt_one, hlam₀⟩
  have hle := hdom.1 (1, lam₀) hθ₀
  have hsub := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ zero_lt_one hlam₀_pos hsupp α'
    (hint α') (hint _)
    (by simpa only [div_one] using hint_v1)
    (by simpa only [div_one] using hint_v2)
    (by simpa only [div_one] using hden_pos)
  simp only [div_one, hα] at hsub
  have hA : 0 < scaleA p₁ p₂ f c₀ 1 lam₀ := scaleA_pos hp₁ hp₂ zero_lt_one hden_pos
  have hne : α' ≠ α := by
    rintro rfl
    obtain ⟨θ₁, _, hlt⟩ := hdom.2
    exact lt_irrefl _ hlt
  have hpos : 0 < scaleA p₁ p₂ f c₀ 1 lam₀ * (α' - α) ^ 2 :=
    mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.2 hne))
  linarith

/-- **Theorem 5.1 (a), `α_∞ = -∞` half-line `(-∞, p₁ / (p₁ + p₂)]`**: When `α(λ)` is continuous
on `[1, ∞)` and `α(λ) → -∞` as `λ → ∞`, every `α ≤ p₁ / (p₁ + p₂)` gives `δ_α^M` admissible within
`𝒟`. -/
theorem scaleIre_isAdmissibleInClass_of_tendsto_atBot_a {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    (hcont : ContinuousOn (scaleAlpha p₁ p₂ f c₀) (Ici 1))
    (htend : Tendsto (scaleAlpha p₁ p₂ f c₀) atTop atBot)
    (hint : ∀ lam ≥ 1, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ (1, lam) (scaleIre p₁ p₂ c₀ α x))
        (scaleMeasure f (1, lam)))
    (hint_v1 : ∀ lam ≥ 1, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)))
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hint_v2 : ∀ lam ≥ 1, IntegrableOn
      (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2)
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hden_pos : ∀ lam ≥ 1, 0 < scaleAlpha1Den f c₀ lam)
    {α : ℝ} (hα_hi : α ≤ p₁ / (p₁ + p₂)) :
    IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
      (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (eventually_ge_atTop (1 : ℝ) |>.and (tendsto_atBot.1 htend α))
  have hmem : α ∈ Icc (scaleAlpha p₁ p₂ f c₀ N) (scaleAlpha p₁ p₂ f c₀ 1) := by
    rw [scaleAlpha_one]
    exact ⟨(hN N le_rfl).2, hα_hi⟩
  obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := intermediate_value_Icc' (hN N le_rfl).1
    (hcont.mono (Icc_subset_Ici_self)) hmem
  exact scaleIre_isAdmissibleInClass_of_eq_scaleAlpha hp₁ hp₂ hf_meas hc₀₂ hsupp hlam₀_mem.1
    (hint lam₀ hlam₀_mem.1) (hint_v1 lam₀ hlam₀_mem.1) (hint_v2 lam₀ hlam₀_mem.1)
    (hden_pos lam₀ hlam₀_mem.1) hlam₀_eq

/-- **Theorem 5.1 (a), finite-`α_∞` interval `[α_∞, p₁ / (p₁ + p₂)]`**: When `α(λ)` is continuous
on `[1, ∞)` and converges to `α_∞` as `λ → ∞`, every `α ∈ [α_∞, p₁ / (p₁ + p₂)]` gives `δ_α^M`
admissible within `𝒟`. -/
theorem scaleIre_isAdmissibleInClass_of_mem_Icc_a {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    (hcont : ContinuousOn (scaleAlpha p₁ p₂ f c₀) (Ici 1))
    {α_inf : ℝ} (htend : Tendsto (scaleAlpha p₁ p₂ f c₀) atTop (nhds α_inf))
    (hint : ∀ lam ≥ 1, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ (1, lam) (scaleIre p₁ p₂ c₀ α x))
        (scaleMeasure f (1, lam)))
    (hint_v1 : ∀ lam ≥ 1, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)))
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hint_v2 : ∀ lam ≥ 1, IntegrableOn
      (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)) ^ 2)
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hden_pos : ∀ lam ≥ 1, 0 < scaleAlpha1Den f c₀ lam)
    {α : ℝ} (hα_lo : α_inf ≤ α) (hα_hi : α ≤ p₁ / (p₁ + p₂)) :
    IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
      (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) := by
  rcases hα_lo.eq_or_lt with rfl | hα_gt
  · refine ⟨⟨α_inf, rfl⟩, ?_⟩
    rintro ⟨_, ⟨α', rfl⟩, hdom⟩
    have hne : α' ≠ α_inf := by
      rintro rfl
      obtain ⟨θ₁, _, hlt⟩ := hdom.2
      exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hθ₀ : (1, (1 : ℝ)) ∈ posOrderedParamSpace := ⟨zero_lt_one, le_rfl⟩
      have hle := hdom.1 (1, 1) hθ₀
      have hsub1 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ zero_lt_one zero_lt_one hsupp α_inf
        (hint 1 le_rfl α_inf) (hint 1 le_rfl _)
        (by simpa only [div_one] using hint_v1 1 le_rfl)
        (by simpa only [div_one] using hint_v2 1 le_rfl)
        (by simpa only [div_one] using hden_pos 1 le_rfl)
      have hsub2 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ zero_lt_one zero_lt_one hsupp α'
        (hint 1 le_rfl α') (hint 1 le_rfl _)
        (by simpa only [div_one] using hint_v1 1 le_rfl)
        (by simpa only [div_one] using hint_v2 1 le_rfl)
        (by simpa only [div_one] using hden_pos 1 le_rfl)
      simp only [div_one, scaleAlpha_one] at hsub1 hsub2
      have hA : 0 < scaleA p₁ p₂ f c₀ 1 1 := scaleA_pos hp₁ hp₂ zero_lt_one (hden_pos 1 le_rfl)
      have hsq : (α_inf - p₁ / (p₁ + p₂)) ^ 2 < (α' - p₁ / (p₁ + p₂)) ^ 2 := by
        nlinarith [hα_hi]
      have hmul := mul_lt_mul_of_pos_left hsq hA
      linarith
    · set mid := (α_inf + α') / 2
      have hmid : α_inf < mid := by dsimp [mid]; linarith
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
        (eventually_ge_atTop (1 : ℝ) |>.and ((tendsto_order.1 htend).2 mid hmid))
      set lam₀ := N
      have hlam₀_ge : 1 ≤ lam₀ := (hN N le_rfl).1
      have hlam₀_lt : scaleAlpha p₁ p₂ f c₀ lam₀ < mid := (hN N le_rfl).2
      have hlam₀_pos : 0 < lam₀ := zero_lt_one.trans_le hlam₀_ge
      have hθ₀ : (1, lam₀) ∈ posOrderedParamSpace := ⟨zero_lt_one, hlam₀_ge⟩
      have hle := hdom.1 (1, lam₀) hθ₀
      have hsub1 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ zero_lt_one hlam₀_pos hsupp α_inf
        (hint lam₀ hlam₀_ge α_inf) (hint lam₀ hlam₀_ge _)
        (by simpa only [div_one] using hint_v1 lam₀ hlam₀_ge)
        (by simpa only [div_one] using hint_v2 lam₀ hlam₀_ge)
        (by simpa only [div_one] using hden_pos lam₀ hlam₀_ge)
      have hsub2 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ zero_lt_one hlam₀_pos hsupp α'
        (hint lam₀ hlam₀_ge α') (hint lam₀ hlam₀_ge _)
        (by simpa only [div_one] using hint_v1 lam₀ hlam₀_ge)
        (by simpa only [div_one] using hint_v2 lam₀ hlam₀_ge)
        (by simpa only [div_one] using hden_pos lam₀ hlam₀_ge)
      simp only [div_one] at hsub1 hsub2
      have hA : 0 < scaleA p₁ p₂ f c₀ 1 lam₀ :=
        scaleA_pos hp₁ hp₂ zero_lt_one (hden_pos lam₀ hlam₀_ge)
      have hsq : (α_inf - scaleAlpha p₁ p₂ f c₀ lam₀) ^ 2 <
          (α' - scaleAlpha p₁ p₂ f c₀ lam₀) ^ 2 := by
        dsimp [mid] at hlam₀_lt
        nlinarith
      have hmul := mul_lt_mul_of_pos_left hsq hA
      linarith
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (eventually_ge_atTop (1 : ℝ) |>.and ((tendsto_order.1 htend).2 α hα_gt))
    have hmem : α ∈ Icc (scaleAlpha p₁ p₂ f c₀ N) (scaleAlpha p₁ p₂ f c₀ 1) := by
      rw [scaleAlpha_one]
      exact ⟨(hN N le_rfl).2.le, hα_hi⟩
    obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ := intermediate_value_Icc' (hN N le_rfl).1
      (hcont.mono (Icc_subset_Ici_self)) hmem
    exact scaleIre_isAdmissibleInClass_of_eq_scaleAlpha hp₁ hp₂ hf_meas hc₀₂ hsupp hlam₀_mem.1
      (hint lam₀ hlam₀_mem.1) (hint_v1 lam₀ hlam₀_mem.1) (hint_v2 lam₀ hlam₀_mem.1)
      (hden_pos lam₀ hlam₀_mem.1) hlam₀_eq

/-- **Theorem 5.1 (a), dominance on the left (`α₁ < α₂ ≤ α_lo`)**: When `α_lo ≤ α(λ)`
for all `λ ≥ 1` and `α₁ < α₂ ≤ α_lo`, `δ_{α₂}^M` strictly risk-dominates `δ_{α₁}^M` on `Θ₀⁺`. -/
theorem scaleIre_strictlyDominatesOn_left {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    {α_lo : ℝ} (h_lower : ∀ lam ≥ 1, α_lo ≤ scaleAlpha p₁ p₂ f c₀ lam)
    {α₁ α₂ : ℝ} (hα₁₂ : α₁ < α₂) (hα₂ : α₂ ≤ α_lo)
    (hint : ∀ θ ∈ posOrderedParamSpace, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x))
        (scaleMeasure f θ))
    (hint_v1 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ posOrderedParamSpace, 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1)) :
    StrictlyDominatesOn posOrderedParamSpace (scaleMeasure f) (weightedSqLoss p₁ p₂)
      (scaleIre p₁ p₂ c₀ α₂) (scaleIre p₁ p₂ c₀ α₁) := by
  have hlt_all : ∀ θ ∈ posOrderedParamSpace,
      densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α₂) θ <
        densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α₁) θ := by
    intro θ hθ
    have hθ₁ : 0 < θ.1 := hθ.1
    have hθ₂ : 0 < θ.2 := hθ₁.trans_le hθ.2
    have hlam : 1 ≤ θ.2 / θ.1 := (one_le_div hθ₁).2 hθ.2
    have hsub1 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ hθ₁ hθ₂ hsupp α₁
      (hint θ hθ α₁) (hint θ hθ _) (hint_v1 θ hθ) (hint_v2 θ hθ) (hden_pos θ hθ)
    have hsub2 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ hθ₁ hθ₂ hsupp α₂
      (hint θ hθ α₂) (hint θ hθ _) (hint_v1 θ hθ) (hint_v2 θ hθ) (hden_pos θ hθ)
    have hA : 0 < scaleA p₁ p₂ f c₀ θ.1 (θ.2 / θ.1) :=
      scaleA_pos hp₁ hp₂ hθ₁ (hden_pos θ hθ)
    have hmin_le : α₂ ≤ scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1) := hα₂.trans (h_lower _ hlam)
    have hsq : (α₂ - scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1)) ^ 2 <
        (α₁ - scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1)) ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hsq hA
    linarith
  have h11 : (1, (1 : ℝ)) ∈ posOrderedParamSpace := ⟨zero_lt_one, le_rfl⟩
  exact ⟨fun θ hθ ↦ (hlt_all θ hθ).le, ⟨(1, 1), h11, hlt_all (1, 1) h11⟩⟩

/-- **Theorem 5.1 (a) & (b), dominance on the right (`α_hi ≤ α₂ < α₁`)**: When `α(λ) ≤ α_hi`
for all `λ ≥ 1` and `α_hi ≤ α₂ < α₁`, `δ_{α₂}^M` strictly risk-dominates `δ_{α₁}^M` on `Θ₀⁺`. -/
theorem scaleIre_strictlyDominatesOn_right {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    {α_hi : ℝ} (h_upper : ∀ lam ≥ 1, scaleAlpha p₁ p₂ f c₀ lam ≤ α_hi)
    {α₁ α₂ : ℝ} (hα₂ : α_hi ≤ α₂) (hα₂₁ : α₂ < α₁)
    (hint : ∀ θ ∈ posOrderedParamSpace, ∀ α : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ α x))
        (scaleMeasure f θ))
    (hint_v1 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ posOrderedParamSpace, 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1)) :
    StrictlyDominatesOn posOrderedParamSpace (scaleMeasure f) (weightedSqLoss p₁ p₂)
      (scaleIre p₁ p₂ c₀ α₂) (scaleIre p₁ p₂ c₀ α₁) := by
  have hlt_all : ∀ θ ∈ posOrderedParamSpace,
      densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α₂) θ <
        densityRisk (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α₁) θ := by
    intro θ hθ
    have hθ₁ : 0 < θ.1 := hθ.1
    have hθ₂ : 0 < θ.2 := hθ₁.trans_le hθ.2
    have hlam : 1 ≤ θ.2 / θ.1 := (one_le_div hθ₁).2 hθ.2
    have hsub1 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ hθ₁ hθ₂ hsupp α₁
      (hint θ hθ α₁) (hint θ hθ _) (hint_v1 θ hθ) (hint_v2 θ hθ) (hden_pos θ hθ)
    have hsub2 := scaleRisk_sub_min hp₁ hp₂ hf_meas hc₀₂ hθ₁ hθ₂ hsupp α₂
      (hint θ hθ α₂) (hint θ hθ _) (hint_v1 θ hθ) (hint_v2 θ hθ) (hden_pos θ hθ)
    have hA : 0 < scaleA p₁ p₂ f c₀ θ.1 (θ.2 / θ.1) :=
      scaleA_pos hp₁ hp₂ hθ₁ (hden_pos θ hθ)
    have hmax_ge : scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1) ≤ α₂ := (h_upper _ hlam).trans hα₂
    have hsq : (α₂ - scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1)) ^ 2 <
        (α₁ - scaleAlpha p₁ p₂ f c₀ (θ.2 / θ.1)) ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hsq hA
    linarith
  have h11 : (1, (1 : ℝ)) ∈ posOrderedParamSpace := ⟨zero_lt_one, le_rfl⟩
  exact ⟨fun θ hθ ↦ (hlt_all θ hθ).le, ⟨(1, 1), h11, hlt_all (1, 1) h11⟩⟩

/-- **Theorem 5.1 (a), inadmissibility on the left (`α < α_lo`)**: When `α_lo ≤ α(λ)` for
all `λ ≥ 1`, `δ_α^M` is inadmissible within `𝒟` whenever `α < α_lo`. -/
theorem scaleIre_not_isAdmissibleInClass_left {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    {α_lo : ℝ} (h_lower : ∀ lam ≥ 1, α_lo ≤ scaleAlpha p₁ p₂ f c₀ lam)
    {α : ℝ} (hα : α < α_lo)
    (hint : ∀ θ ∈ posOrderedParamSpace, ∀ β : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ β x))
        (scaleMeasure f θ))
    (hint_v1 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ posOrderedParamSpace, 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1)) :
    ¬ IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
        (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) :=
  fun hadm ↦ hadm.2 ⟨scaleIre p₁ p₂ c₀ α_lo, ⟨α_lo, rfl⟩,
    scaleIre_strictlyDominatesOn_left hp₁ hp₂ hf_meas hc₀₂ hsupp h_lower hα le_rfl
      hint hint_v1 hint_v2 hden_pos⟩

/-- **Theorem 5.1 (a), inadmissibility on the right (`α_hi < α`)**: When `α(λ) ≤ α_hi` for
all `λ ≥ 1`, `δ_α^M` is inadmissible within `𝒟` whenever `α_hi < α`. -/
theorem scaleIre_not_isAdmissibleInClass_right {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    {α_hi : ℝ} (h_upper : ∀ lam ≥ 1, scaleAlpha p₁ p₂ f c₀ lam ≤ α_hi)
    {α : ℝ} (hα : α_hi < α)
    (hint : ∀ θ ∈ posOrderedParamSpace, ∀ β : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ β x))
        (scaleMeasure f θ))
    (hint_v1 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ posOrderedParamSpace, 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1)) :
    ¬ IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
        (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) :=
  fun hadm ↦ hadm.2 ⟨scaleIre p₁ p₂ c₀ α_hi, ⟨α_hi, rfl⟩,
    scaleIre_strictlyDominatesOn_right hp₁ hp₂ hf_meas hc₀₂ hsupp h_upper le_rfl hα
      hint hint_v1 hint_v2 hden_pos⟩

/-- **Theorem 5.1 (a), finite-`α_∞` characterization**: Under the assumptions of Lemma 5.1 (a) with
finite limit `α_∞`, `δ_α^M` is admissible within `𝒟` if and only if `α ∈ [α_∞, p₁ / (p₁ + p₂)]`. -/
theorem scaleIre_isAdmissibleInClass_iff_a {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    (hanti : AntitoneOn (scaleAlpha p₁ p₂ f c₀) (Ici 1))
    (hcont : ContinuousOn (scaleAlpha p₁ p₂ f c₀) (Ici 1))
    {α_inf : ℝ} (htend : Tendsto (scaleAlpha p₁ p₂ f c₀) atTop (nhds α_inf))
    (hint : ∀ θ ∈ posOrderedParamSpace, ∀ β : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ β x))
        (scaleMeasure f θ))
    (hint_v1 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ posOrderedParamSpace, 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1))
    (α : ℝ) :
    IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
        (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) ↔
      α_inf ≤ α ∧ α ≤ p₁ / (p₁ + p₂) := by
  have h_lower : ∀ lam ≥ 1, α_inf ≤ scaleAlpha p₁ p₂ f c₀ lam := fun lam hlam ↦
    le_of_tendsto htend (by
      filter_upwards [eventually_ge_atTop lam] with b hlb
      exact hanti hlam (hlam.trans hlb) hlb)
  have h_upper : ∀ lam ≥ 1, scaleAlpha p₁ p₂ f c₀ lam ≤ p₁ / (p₁ + p₂) := fun lam hlam ↦
    (hanti self_mem_Ici hlam hlam).trans_eq (scaleAlpha_one p₁ p₂ f c₀)
  constructor
  · intro hadm
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · exact scaleIre_not_isAdmissibleInClass_left hp₁ hp₂ hf_meas hc₀₂ hsupp h_lower hlt
        hint hint_v1 hint_v2 hden_pos hadm
    · exact scaleIre_not_isAdmissibleInClass_right hp₁ hp₂ hf_meas hc₀₂ hsupp h_upper hgt
        hint hint_v1 hint_v2 hden_pos hadm
  · rintro ⟨hα_lo, hα_hi⟩
    exact scaleIre_isAdmissibleInClass_of_mem_Icc_a hp₁ hp₂ hf_meas hc₀₂ hsupp hcont htend
      (fun lam hlam ↦ hint (1, lam) ⟨zero_lt_one, hlam⟩)
      (fun lam hlam ↦ by simpa only [div_one] using hint_v1 (1, lam) ⟨zero_lt_one, hlam⟩)
      (fun lam hlam ↦ by simpa only [div_one] using hint_v2 (1, lam) ⟨zero_lt_one, hlam⟩)
      (fun lam hlam ↦ by simpa only [div_one] using hden_pos (1, lam) ⟨zero_lt_one, hlam⟩)
      hα_lo hα_hi

/-- **Theorem 5.1 (a), `α_∞ = -∞` characterization**: Under the assumptions of Lemma 5.1 (a) with
`α(λ) → -∞`, `δ_α^M` is admissible within `𝒟` if and only if `α ≤ p₁ / (p₁ + p₂)`. -/
theorem scaleIre_isAdmissibleInClass_iff_a_atBot {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    (hanti : AntitoneOn (scaleAlpha p₁ p₂ f c₀) (Ici 1))
    (hcont : ContinuousOn (scaleAlpha p₁ p₂ f c₀) (Ici 1))
    (htend : Tendsto (scaleAlpha p₁ p₂ f c₀) atTop atBot)
    (hint : ∀ θ ∈ posOrderedParamSpace, ∀ β : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ β x))
        (scaleMeasure f θ))
    (hint_v1 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ posOrderedParamSpace, 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1))
    (α : ℝ) :
    IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
        (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) ↔
      α ≤ p₁ / (p₁ + p₂) := by
  have h_upper : ∀ lam ≥ 1, scaleAlpha p₁ p₂ f c₀ lam ≤ p₁ / (p₁ + p₂) := fun lam hlam ↦
    (hanti self_mem_Ici hlam hlam).trans_eq (scaleAlpha_one p₁ p₂ f c₀)
  constructor
  · intro hadm
    by_contra hnot
    exact scaleIre_not_isAdmissibleInClass_right hp₁ hp₂ hf_meas hc₀₂ hsupp h_upper (not_le.1 hnot)
      hint hint_v1 hint_v2 hden_pos hadm
  · intro hα_hi
    exact scaleIre_isAdmissibleInClass_of_tendsto_atBot_a hp₁ hp₂ hf_meas hc₀₂ hsupp hcont htend
      (fun lam hlam ↦ hint (1, lam) ⟨zero_lt_one, hlam⟩)
      (fun lam hlam ↦ by simpa only [div_one] using hint_v1 (1, lam) ⟨zero_lt_one, hlam⟩)
      (fun lam hlam ↦ by simpa only [div_one] using hint_v2 (1, lam) ⟨zero_lt_one, hlam⟩)
      (fun lam hlam ↦ by simpa only [div_one] using hden_pos (1, lam) ⟨zero_lt_one, hlam⟩)
      hα_hi

/-! ### Refutations of `Lemma 5.1 (b)` and `Theorem 5.1 (b)` (`Paper5.tex:746-758`) -/

/-- **Refutation of `Lemma 5.1 (b)` kernel-antitonicity premise (`Paper5.tex:746`)**:
Because `scaleKernel h₁ h₂ c₀ t 1 = 0`, if `0 ≤ h₁` and `0 < h₂` on `(0, c₀.1 / c₀.2)` with
`0 < c₀.1, 0 < c₀.2`, then `AntitoneOn (fun lam ↦ scaleKernel h₁ h₂ c₀ t lam) (Ici 1)` for all
`t ∈ (0, 1)` forces `h₁ = 0` everywhere on `(0, c₀.1 / c₀.2)`. -/
theorem scaleKernel_antitoneOn_lam_forces_zero {h₁ h₂ : ℝ → ℝ} {c₀ : ℝ × ℝ}
    (hc₀₁ : 0 < c₀.1) (hc₀₂ : 0 < c₀.2)
    (hh₁ : ∀ z ∈ Ioo 0 (c₀.1 / c₀.2), 0 ≤ h₁ z)
    (hh₂ : ∀ z ∈ Ioo 0 (c₀.1 / c₀.2), 0 < h₂ z)
    (hk_lam : ∀ t ∈ Ioo (0 : ℝ) 1,
      AntitoneOn (fun lam : ℝ ↦ scaleKernel h₁ h₂ c₀ t lam) (Ici 1)) :
    ∀ z ∈ Ioo 0 (c₀.1 / c₀.2), h₁ z = 0 := by
  intro z hz
  set r : ℝ := c₀.2 * z / c₀.1
  have hr0 : 0 < r := by dsimp [r]; positivity [hz.1]
  have hr1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one hc₀₁]
    exact (lt_div_iff₀ hc₀₂).1 hz.2 |>.trans_eq' (mul_comm _ _)
  set t : ℝ := (r + 1) / 2
  have ht_mem : t ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hrt : r < t := by dsimp [t]; linarith
  set lam : ℝ := t / r
  have hlam : 1 < lam := (one_lt_div hr0).2 hrt
  have harg : c₀.1 * t / (c₀.2 * lam) = z := by
    dsimp [lam, r]
    field_simp [hc₀₁.ne', hc₀₂.ne', ht_mem.1.ne', hz.1.ne']
  have hk1 : scaleKernel h₁ h₂ c₀ t 1 = 0 := by
    rw [scaleKernel_def, sub_self, zero_mul, zero_div]
  have hk_le : scaleKernel h₁ h₂ c₀ t lam ≤ 0 := by
    rw [← hk1]
    exact hk_lam t ht_mem self_mem_Ici hlam.le hlam.le
  have hk_eq : scaleKernel h₁ h₂ c₀ t lam = ((lam - 1) * h₁ z) / ((1 - t) * h₂ z) := by
    rw [scaleKernel_def, harg]
  have hden_pos : 0 < (1 - t) * h₂ z := mul_pos (sub_pos.2 ht_mem.2) (hh₂ z hz)
  have hk_nn : 0 ≤ scaleKernel h₁ h₂ c₀ t lam := by
    rw [hk_eq]
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hlam.le) (hh₁ z hz)) hden_pos.le
  have hk_zero : scaleKernel h₁ h₂ c₀ t lam = 0 := le_antisymm hk_le hk_nn
  rw [hk_eq, div_eq_zero_iff] at hk_zero
  rcases hk_zero with hnum | hden
  · exact (mul_eq_zero.1 hnum).resolve_left (sub_pos.2 hlam).ne'
  · exact absurd hden hden_pos.ne'

/-- **Positivity of `α₁(λ)` for `λ > 1` on positive-support scale models**: Under `0 < c₀.2`,
`1 < λ`, integrable violation moment `hint_v1`, and `0 < scaleAlpha1Den f c₀ λ`, we have
`0 < scaleAlpha1 f c₀ λ` (strictly larger than `scaleAlpha1 f c₀ 1 = 0`). -/
theorem scaleAlpha1_pos_of_gt_one {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {lam : ℝ}
    (hc₀₂ : 0 < c₀.2) (hlam : 1 < lam)
    (hint_v1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)))
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hden_pos : 0 < scaleAlpha1Den f c₀ lam) :
    0 < scaleAlpha1 f c₀ lam := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  have hS : MeasurableSet (scaleViolSet c₀ lam) := measurableSet_scaleViolSet c₀ lam
  have hmeas_pos : 0 < densityMeasure volume f (scaleViolSet c₀ lam) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hden0 : scaleAlpha1Den f c₀ lam = 0 := by
      rw [← Measure.restrict_eq_zero] at hzero
      rw [scaleAlpha1Den_def, hzero, integral_zero_measure]
    exact hden_pos.ne' hden0
  let φ : ℝ × ℝ → ℝ := fun z ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1))
  have hφ_pos : ∀ z ∈ scaleViolSet c₀ lam, 0 < φ z := by
    intro z hz
    rw [scaleViolSet_def] at hz
    have h1 : c₀.2 * lam * (z.2 / z.1) < c₀.1 := (lt_div_iff₀' (mul_pos hc₀₂ hlam0)).1 hz.2.2
    exact mul_pos hz.1 (sub_pos.2 h1)
  have hφ_nn_ae : ∀ᵐ z ∂((densityMeasure volume f).restrict (scaleViolSet c₀ lam)), 0 ≤ φ z :=
    (ae_restrict_mem hS).mono fun z hz ↦ (hφ_pos z hz).le
  have hsupp_pos : 0 < (densityMeasure volume f).restrict (scaleViolSet c₀ lam)
      (Function.support φ) := by
    rw [Measure.restrict_apply' hS]
    refine lt_of_lt_of_le hmeas_pos (measure_mono fun z hz ↦ ⟨?_, hz⟩)
    exact Function.mem_support.2 (hφ_pos z hz).ne'
  have hint_pos : 0 < ∫ z in scaleViolSet c₀ lam, φ z ∂(densityMeasure volume f) :=
    (integral_pos_iff_support_of_nonneg_ae hφ_nn_ae hint_v1).2 hsupp_pos
  have hnum_pos : 0 < scaleAlpha1Num f c₀ lam := by
    rw [scaleAlpha1Num_def]
    exact mul_pos (sub_pos.2 hlam) hint_pos
  rw [scaleAlpha1_def]
  exact div_pos hnum_pos hden_pos

/-- **Upper bound `α(λ) < p₁ / (p₁ + p₂)` for `λ > 1` on positive-support scale models**:
Whenever `0 < p₁, 0 < p₂, 0 < c₀.2`, `1 < λ`, `hint_v1`, and `0 < scaleAlpha1Den f c₀ λ`,
`scaleAlpha p₁ p₂ f c₀ lam < p₁ / (p₁ + p₂) = scaleAlpha p₁ p₂ f c₀ 1`. -/
theorem scaleAlpha_lt_of_gt_one {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {lam : ℝ}
    (hc₀₂ : 0 < c₀.2) (hlam : 1 < lam)
    (hint_v1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)))
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hden_pos : 0 < scaleAlpha1Den f c₀ lam) :
    scaleAlpha p₁ p₂ f c₀ lam < p₁ / (p₁ + p₂) := by
  have hp12 : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hα₁_pos : 0 < scaleAlpha1 f c₀ lam := scaleAlpha1_pos_of_gt_one hc₀₂ hlam hint_v1 hden_pos
  have hterm_pos : 0 < (p₂ / (p₁ + p₂)) * scaleAlpha1 f c₀ lam :=
    mul_pos (div_pos hp₂ hp12) hα₁_pos
  rw [scaleAlpha_def]
  linarith

/-- **Refutation of `Lemma 5.1 (b)` (`Paper5.tex:746-748`, `α₁` antitone)**: Under `0 < c₀.2` and
a single `λ₀ > 1` with `hint_v1` and `0 < scaleAlpha1Den f c₀ λ₀`, `scaleAlpha1 f c₀` is NOT
antitone on `[1, ∞)`. -/
theorem not_antitoneOn_scaleAlpha1 {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {lam₀ : ℝ}
    (hc₀₂ : 0 < c₀.2) (hlam₀ : 1 < lam₀)
    (hint_v1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam₀ * (z.2 / z.1)))
      (scaleViolSet c₀ lam₀) (densityMeasure volume f))
    (hden_pos : 0 < scaleAlpha1Den f c₀ lam₀) :
    ¬ AntitoneOn (scaleAlpha1 f c₀) (Ici 1) := by
  intro hanti
  have hle : scaleAlpha1 f c₀ lam₀ ≤ scaleAlpha1 f c₀ 1 :=
    hanti self_mem_Ici hlam₀.le hlam₀.le
  rw [scaleAlpha1_one] at hle
  exact (scaleAlpha1_pos_of_gt_one hc₀₂ hlam₀ hint_v1 hden_pos).not_ge hle

/-- **Refutation of `Lemma 5.1 (b)` (`Paper5.tex:746-748`, `α` monotone)**: Under `0 < p₁, 0 < p₂`,
`0 < c₀.2`, and a single `λ₀ > 1` with `hint_v1` and `0 < scaleAlpha1Den f c₀ λ₀`,
`scaleAlpha p₁ p₂ f c₀` is NOT monotone on `[1, ∞)`. -/
theorem not_monotoneOn_scaleAlpha {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} {lam₀ : ℝ}
    (hc₀₂ : 0 < c₀.2) (hlam₀ : 1 < lam₀)
    (hint_v1 : IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam₀ * (z.2 / z.1)))
      (scaleViolSet c₀ lam₀) (densityMeasure volume f))
    (hden_pos : 0 < scaleAlpha1Den f c₀ lam₀) :
    ¬ MonotoneOn (scaleAlpha p₁ p₂ f c₀) (Ici 1) := by
  intro hmono
  have hle : scaleAlpha p₁ p₂ f c₀ 1 ≤ scaleAlpha p₁ p₂ f c₀ lam₀ :=
    hmono self_mem_Ici hlam₀.le hlam₀.le
  rw [scaleAlpha_one] at hle
  exact (scaleAlpha_lt_of_gt_one hp₁ hp₂ hc₀₂ hlam₀ hint_v1 hden_pos).not_ge hle

/-- **Refutation of `Theorem 5.1 (b)` (`α_∞ = +∞` divergence, `Paper5.tex:751, 758`)**: On any
positive-support scale model satisfying `hint_v1` and `0 < scaleAlpha1Den` for all `λ > 1`,
`scaleAlpha p₁ p₂ f c₀` cannot tend to `+∞` as `λ → ∞`. -/
theorem not_tendsto_scaleAlpha_atTop {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hint_v1 : ∀ lam > 1, IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * lam * (z.2 / z.1)))
      (scaleViolSet c₀ lam) (densityMeasure volume f))
    (hden_pos : ∀ lam > 1, 0 < scaleAlpha1Den f c₀ lam) :
    ¬ Tendsto (scaleAlpha p₁ p₂ f c₀) atTop atTop := by
  intro htend
  have hev : ∀ᶠ lam in atTop, (1 : ℝ) < lam ∧ p₁ / (p₁ + p₂) ≤ scaleAlpha p₁ p₂ f c₀ lam :=
    (eventually_gt_atTop (1 : ℝ)).and (tendsto_atTop.1 htend (p₁ / (p₁ + p₂)))
  obtain ⟨lam, hlam1, hge⟩ := hev.exists
  exact (scaleAlpha_lt_of_gt_one hp₁ hp₂ hc₀₂ hlam1 (hint_v1 lam hlam1) (hden_pos lam hlam1)).not_ge
    hge

/-- **Refutation of `Theorem 5.1 (b)` (`Paper5.tex:758`)**: Under standing §5 assumptions on a
positive-support scale model (`0 < p₁, 0 < p₂, 0 < c₀.2`, `hsupp`, risk/moment integrability, and
`0 < scaleAlpha1Den`), EVERY `α > p₁ / (p₁ + p₂)` is inadmissible within `𝒟` (strictly dominated by
`δ_{p₁/(p₁+p₂)}^M`), refuting the `Theorem 5.1 (b)` admissibility claim on `[p₁/(p₁+p₂), α_∞]`. -/
theorem scaleIre_not_isAdmissibleInClass_of_gt_split {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {c₀ : ℝ × ℝ} (hc₀₂ : 0 < c₀.2)
    (hsupp : ∀ᵐ z ∂(densityMeasure volume f), 0 < z.1 ∧ 0 < z.2)
    (hint : ∀ θ ∈ posOrderedParamSpace, ∀ β : ℝ,
      Integrable (fun x ↦ weightedSqLoss p₁ p₂ θ (scaleIre p₁ p₂ c₀ β x))
        (scaleMeasure f θ))
    (hint_v1 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)))
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hint_v2 : ∀ θ ∈ posOrderedParamSpace,
      IntegrableOn (fun z : ℝ × ℝ ↦ z.1 ^ 2 * (c₀.1 - c₀.2 * (θ.2 / θ.1) * (z.2 / z.1)) ^ 2)
        (scaleViolSet c₀ (θ.2 / θ.1)) (densityMeasure volume f))
    (hden_pos : ∀ θ ∈ posOrderedParamSpace, 0 < scaleAlpha1Den f c₀ (θ.2 / θ.1))
    {α : ℝ} (hα : p₁ / (p₁ + p₂) < α) :
    ¬ IsAdmissibleInClass posOrderedParamSpace (scaleIreClass p₁ p₂ c₀)
        (scaleMeasure f) (weightedSqLoss p₁ p₂) (scaleIre p₁ p₂ c₀ α) := by
  have h_upper : ∀ lam ≥ 1, scaleAlpha p₁ p₂ f c₀ lam ≤ p₁ / (p₁ + p₂) := by
    intro lam hlam
    rcases hlam.eq_or_lt with rfl | hgt
    · rw [scaleAlpha_one]
    · have h1 := hint_v1 (1, lam) ⟨zero_lt_one, hlam⟩
      have h2 := hden_pos (1, lam) ⟨zero_lt_one, hlam⟩
      simp only [div_one] at h1 h2
      exact (scaleAlpha_lt_of_gt_one hp₁ hp₂ hc₀₂ hgt h1 h2).le
  exact scaleIre_not_isAdmissibleInClass_right hp₁ hp₂ hf_meas hc₀₂ hsupp h_upper hα
    hint hint_v1 hint_v2 hden_pos

end ScaleAdmissibilityMain

end Papers.arxiv_2301_00690
