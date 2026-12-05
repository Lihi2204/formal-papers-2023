module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meilin Jiang, Seonjoo Lee, James O'Malley,
   Yaakov Stern, Zhigang Li, "A Novel Causal Mediation Analysis Approach for Zero-Inflated
   Mediators", arXiv:2301.10064 (v1), https://arxiv.org/abs/2301.10064. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10064.CausalMediation
public import Papers.arxiv_2301_10064.ZeroInflatedDistributions

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Closed-Form Mediation Effects for Zero-Inflated Mediators

This module formalizes Section 3.7 (and the ZINB and ZIP counterparts from Sections 3.4-3.5) of
Jiang, Lee, O'Malley, Stern, and Li (`arXiv:2301.10064 (v1)`) under standard Lean axioms:

1. General two-part linear-interaction decompositions for `NIE₁`, `NIE₂`, `NDE`, and `CDE`
   under the outcome regression model (eq. (5)) with zero-mean residuals.
2. `HasLaw` expectation and positive-indicator bridges for general two-part mixtures, ZILoN,
   ZINB, and ZIP laws.
3. Closed-form effect formulas `nieNumFormula`, `nieBinFormula`, `nieFormula`, `ndeFormula`,
   and `cdeFormula` for ZILoN mediators, together with the non-zero-inflated reduction
   `NIE₂ = 0` and `NIE = NIE₁` when `Δ₁ = Δ₂` (in particular `Δ₁ = Δ₂ = 0`).
4. Closed-form effect formulas for ZINB and ZIP mediators.
5. An explicit non-vacuous joint ZILoN probability space witness with non-vanishing `NIE₁`,
   `NIE₂`, `NIE`, `NDE`, and `TE`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_10064

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. General Two-Part Linear-Interaction Effects (Section 3.7) -/

section LinearPredictorEffects

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Composition of `mediatorPos` with a measurable random variable is integrable on a finite
measure space. -/
theorem integrable_mediatorPos_of_meas {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → ℝ}
    (hU : Measurable U) : Integrable (fun ω ↦ mediatorPos (U ω)) P :=
  Integrable.of_bound (measurable_mediatorPos.comp hU).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mediatorPos_nonneg _)]; exact mediatorPos_le_one _)

/-- Integrability of the linear predictor evaluated at `(a, U ω, mediatorPos (V ω))`. -/
theorem integrable_outcomeLinearPredictor_comp {P : Measure Ω} [IsProbabilityMeasure P]
    (β₀ β₁ β₂ β₃ β₄ β₅ a : ℝ) {U V : Ω → ℝ} (hU : Integrable U P) (hV : Measurable V) :
    Integrable (fun ω ↦
      outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ a (U ω) (mediatorPos (V ω))) P := by
  have heq : (fun ω ↦
      outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ a (U ω) (mediatorPos (V ω))) =
      fun ω ↦ (((β₀ + β₃ * a) + (β₁ + β₅ * a) * U ω) +
        (β₂ + β₄ * a) * mediatorPos (V ω)) := by
    ext ω; simp only [outcomeLinearPredictor_apply]; ring
  rw [heq]
  exact ((integrable_const _).add (hU.const_mul _)).add
    ((integrable_mediatorPos_of_meas hV).const_mul _)

/-- Integrability of counterfactual outcome `Y a (U ω) (mediatorPos (V ω)) ω` under the
linear-interaction outcome model. -/
theorem integrable_outcome_of_residual {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → ℝ → ℝ → Ω → ℝ} {ε : ℝ → ℝ → ℝ → Ω → ℝ} {β₀ β₁ β₂ β₃ β₄ β₅ a : ℝ} {U V : Ω → ℝ}
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hU : Integrable U P) (hV : Measurable V)
    (hε : Integrable (fun ω ↦ ε a (U ω) (mediatorPos (V ω)) ω) P) :
    Integrable (fun ω ↦ Y a (U ω) (mediatorPos (V ω)) ω) P := by
  have heq : (fun ω ↦ Y a (U ω) (mediatorPos (V ω)) ω) = fun ω ↦
      outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ a (U ω) (mediatorPos (V ω)) +
        ε a (U ω) (mediatorPos (V ω)) ω := by
    ext ω; exact hY a (U ω) (mediatorPos (V ω)) ω
  rw [heq]
  exact (integrable_outcomeLinearPredictor_comp β₀ β₁ β₂ β₃ β₄ β₅ a hU hV).add hε

/-- General two-part linear-interaction formula for `NIE₁`. -/
theorem naturalIndirectEffectNum_outcomeLinearPredictor {P : Measure Ω}
    {Y : ℝ → ℝ → ℝ → Ω → ℝ} {M : ℝ → Ω → ℝ} {ε : ℝ → ℝ → ℝ → Ω → ℝ}
    {β₀ β₁ β₂ β₃ β₄ β₅ x₁ x₂ : ℝ}
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁ : Integrable (M x₁) P) (hM₂ : Integrable (M x₂) P)
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₂_zero : ∫ ω, ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0) :
    naturalIndirectEffectNum P Y M x₁ x₂ =
      (β₁ + β₅ * x₂) * ((∫ ω, M x₂ ω ∂P) - (∫ ω, M x₁ ω ∂P)) := by
  have hdiff : (fun ω ↦ Y x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω -
      Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) =
      fun ω ↦ (β₁ + β₅ * x₂) * (M x₂ ω - M x₁ ω) +
        (ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω - ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) := by
    ext ω; rw [hY, hY]; simp only [outcomeLinearPredictor_apply]; ring
  have hint := integral_add ((hM₂.sub hM₁).const_mul (β₁ + β₅ * x₂)) (hε₂₂_int.sub hε₂₁₂_int)
  simp only [Pi.sub_apply] at hint
  rw [naturalIndirectEffectNum_apply, hdiff, hint, integral_const_mul, integral_sub hM₂ hM₁,
    integral_sub hε₂₂_int hε₂₁₂_int, hε₂₂_zero, hε₂₁₂_zero, sub_zero, add_zero]

/-- General two-part linear-interaction formula for `NIE₂`. -/
theorem naturalIndirectEffectBin_outcomeLinearPredictor {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → ℝ → ℝ → Ω → ℝ} {M : ℝ → Ω → ℝ} {ε : ℝ → ℝ → ℝ → Ω → ℝ}
    {β₀ β₁ β₂ β₃ β₄ β₅ x₁ x₂ : ℝ}
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalIndirectEffectBin P Y M x₁ x₂ =
      (β₂ + β₄ * x₂) * ((∫ ω, mediatorPos (M x₂ ω) ∂P) - (∫ ω, mediatorPos (M x₁ ω) ∂P)) := by
  have hd₁ := integrable_mediatorPos_of_meas (P := P) hM₁_meas
  have hd₂ := integrable_mediatorPos_of_meas (P := P) hM₂_meas
  have hdiff : (fun ω ↦ Y x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω -
      Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) =
      fun ω ↦ (β₂ + β₄ * x₂) * (mediatorPos (M x₂ ω) - mediatorPos (M x₁ ω)) +
        (ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω - ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) := by
    ext ω; rw [hY, hY]; simp only [outcomeLinearPredictor_apply]; ring
  have hint := integral_add ((hd₂.sub hd₁).const_mul (β₂ + β₄ * x₂)) (hε₂₁₂_int.sub hε₂₁₁_int)
  simp only [Pi.sub_apply] at hint
  rw [naturalIndirectEffectBin_apply, hdiff, hint, integral_const_mul, integral_sub hd₂ hd₁,
    integral_sub hε₂₁₂_int hε₂₁₁_int, hε₂₁₂_zero, hε₂₁₁_zero, sub_zero, add_zero]

/-- General two-part linear-interaction formula for `NDE`. -/
theorem naturalDirectEffect_outcomeLinearPredictor {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ → ℝ → ℝ → Ω → ℝ} {M : ℝ → Ω → ℝ} {ε : ℝ → ℝ → ℝ → Ω → ℝ}
    {β₀ β₁ β₂ β₃ β₄ β₅ x₁ x₂ : ℝ}
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁ : Integrable (M x₁) P) (hM₁_meas : Measurable (M x₁))
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₁₁₁_int : Integrable (fun ω ↦ ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hε₁₁₁_zero : ∫ ω, ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalDirectEffect P Y M x₁ x₂ =
      (x₂ - x₁) * (β₃ + β₄ * (∫ ω, mediatorPos (M x₁ ω) ∂P) + β₅ * (∫ ω, M x₁ ω ∂P)) := by
  have hd₁ := integrable_mediatorPos_of_meas (P := P) hM₁_meas
  have hinner : Integrable (fun ω ↦ β₃ + β₄ * mediatorPos (M x₁ ω) + β₅ * M x₁ ω) P :=
    ((integrable_const β₃).add (hd₁.const_mul β₄)).add (hM₁.const_mul β₅)
  have hdiff : (fun ω ↦ Y x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω -
      Y x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) =
      fun ω ↦ (x₂ - x₁) * (β₃ + β₄ * mediatorPos (M x₁ ω) + β₅ * M x₁ ω) +
        (ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω - ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) := by
    ext ω; rw [hY, hY]; simp only [outcomeLinearPredictor_apply]; ring
  have hint := integral_add (hinner.const_mul (x₂ - x₁)) (hε₂₁₁_int.sub hε₁₁₁_int)
  simp only [Pi.sub_apply] at hint
  have hint2 : ∫ ω, (β₃ + β₄ * mediatorPos (M x₁ ω) + β₅ * M x₁ ω) ∂P =
      β₃ + β₄ * (∫ ω, mediatorPos (M x₁ ω) ∂P) + β₅ * (∫ ω, M x₁ ω ∂P) := by
    have ha := integral_add ((integrable_const β₃).add (hd₁.const_mul β₄)) (hM₁.const_mul β₅)
    have hb := integral_add (integrable_const β₃) (hd₁.const_mul β₄)
    simp only [Pi.add_apply] at ha hb
    rw [ha, hb, integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul, integral_const_mul]
  rw [naturalDirectEffect_apply, hdiff, hint, integral_const_mul, hint2,
    integral_sub hε₂₁₁_int hε₁₁₁_int, hε₂₁₁_zero, hε₁₁₁_zero, sub_zero, add_zero]

/-- Controlled direct effect `CDE` under the linear-interaction outcome model with zero-mean
residuals. -/
theorem controlledDirectEffect_outcomeLinearPredictor_of_residual {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ → ℝ → ℝ → Ω → ℝ} {ε : ℝ → ℝ → ℝ → Ω → ℝ}
    {β₀ β₁ β₂ β₃ β₄ β₅ x₁ x₂ m : ℝ}
    (hY : ∀ x m' d ω, Y x m' d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m' d + ε x m' d ω)
    (hε₂_int : Integrable (fun ω ↦ ε x₂ m (mediatorPos m) ω) P)
    (hε₁_int : Integrable (fun ω ↦ ε x₁ m (mediatorPos m) ω) P)
    (hε₂_zero : ∫ ω, ε x₂ m (mediatorPos m) ω ∂P = 0)
    (hε₁_zero : ∫ ω, ε x₁ m (mediatorPos m) ω ∂P = 0) :
    controlledDirectEffect P Y x₁ x₂ m = (x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m) := by
  have hdiff : (fun ω ↦ Y x₂ m (mediatorPos m) ω - Y x₁ m (mediatorPos m) ω) =
      fun ω ↦ (x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m) +
        (ε x₂ m (mediatorPos m) ω - ε x₁ m (mediatorPos m) ω) := by
    ext ω; rw [hY, hY]; simp only [outcomeLinearPredictor_apply]; ring
  have hint := integral_add
    (integrable_const ((x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m))) (hε₂_int.sub hε₁_int)
  simp only [Pi.sub_apply] at hint
  rw [controlledDirectEffect_apply, hdiff, hint, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_sub hε₂_int hε₁_int, hε₂_zero, hε₁_zero, sub_zero, add_zero]

end LinearPredictorEffects

/-! ### 2. `HasLaw` Moment and Positive-Indicator Bridges -/

section HasLawBridges

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Integrability transfers from a law `μ` to a random variable `U` with `HasLaw U μ P`. -/
theorem integrable_of_hasLaw_id {U : Ω → ℝ} {μ : Measure ℝ} (hU : HasLaw U μ P)
    (hμ : Integrable id μ) : Integrable U P := hU.integrable_comp hμ

/-- Expectation transfers from a law `μ` to a random variable `U` with `HasLaw U μ P`. -/
theorem integral_of_hasLaw_id {U : Ω → ℝ} {μ : Measure ℝ} (hU : HasLaw U μ P)
    (hμ : Integrable id μ) : ∫ ω, U ω ∂P = ∫ m, m ∂μ := hU.integral_comp hμ.aestronglyMeasurable

/-- Expectation of `mediatorPos (U ω)` under `HasLaw U μ P`. -/
theorem integral_mediatorPos_of_hasLaw {U : Ω → ℝ} {μ : Measure ℝ} (hU : HasLaw U μ P) :
    ∫ ω, mediatorPos (U ω) ∂P = ∫ m, (Ioi (0 : ℝ)).indicator 1 m ∂μ := by
  rw [show (fun ω ↦ mediatorPos (U ω)) = mediatorPos ∘ U from rfl,
    hU.integral_comp measurable_mediatorPos.aestronglyMeasurable, mediatorPos_eq_indicator]; rfl

/-- Expectation of `mediatorPos (U ω)` when `U` follows `twoPartMeasure Δ G` with `G (Iic 0) = 0`.
-/
theorem integral_mediatorPos_of_hasLaw_twoPartMeasure {U : Ω → ℝ} {Δ : unitInterval}
    {G : Measure ℝ} [IsProbabilityMeasure G] (hG : G (Iic 0) = 0)
    (hU : HasLaw U (twoPartMeasure Δ G) P) : ∫ ω, mediatorPos (U ω) ∂P = 1 - (Δ : ℝ) := by
  rw [integral_mediatorPos_of_hasLaw hU, integral_indicator_Ioi_twoPartMeasure Δ G hG]

/-- Expectation of `U` when `U` follows `twoPartMeasure Δ G`. -/
theorem integral_of_hasLaw_twoPartMeasure {U : Ω → ℝ} {Δ : unitInterval} {G : Measure ℝ}
    (hG : Integrable id G) (hU : HasLaw U (twoPartMeasure Δ G) P) :
    ∫ ω, U ω ∂P = (1 - (Δ : ℝ)) * ∫ m, m ∂G := by
  rw [integral_of_hasLaw_id hU (integrable_twoPartMeasure Δ G hG),
    integral_id_twoPartMeasure Δ G hG]

/-- Integrability of a ZILoN random variable. -/
theorem integrable_of_hasLaw_zilon {U : Ω → ℝ} {Δ : unitInterval} {μ : ℝ} {v : ℝ≥0}
    (hU : HasLaw U (zilonMeasure Δ μ v) P) : Integrable U P :=
  integrable_of_hasLaw_id hU (integrable_id_zilonMeasure Δ μ v)

/-- Mean of a ZILoN random variable: `(1 - Δ) * exp (μ + v / 2)`. -/
theorem integral_of_hasLaw_zilon {U : Ω → ℝ} {Δ : unitInterval} {μ : ℝ} {v : ℝ≥0}
    (hU : HasLaw U (zilonMeasure Δ μ v) P) :
    ∫ ω, U ω ∂P = (1 - (Δ : ℝ)) * Real.exp (μ + (v : ℝ) / 2) := by
  rw [integral_of_hasLaw_id hU (integrable_id_zilonMeasure Δ μ v), integral_id_zilonMeasure]

/-- Mean of `1_{(U > 0)}` for a ZILoN random variable is `1 - Δ`. -/
theorem integral_mediatorPos_of_hasLaw_zilon {U : Ω → ℝ} {Δ : unitInterval} {μ : ℝ} {v : ℝ≥0}
    (hU : HasLaw U (zilonMeasure Δ μ v) P) : ∫ ω, mediatorPos (U ω) ∂P = 1 - (Δ : ℝ) := by
  rw [integral_mediatorPos_of_hasLaw hU, integral_indicator_Ioi_zilonMeasure]

/-- Integrability of a ZINB random variable for `0 < r` and `0 < μ`. -/
theorem integrable_of_hasLaw_zinb {U : Ω → ℝ} {ΔStar : unitInterval} {r μ : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hU : HasLaw U (zinbTwoPartMeasure ΔStar r μ) P) : Integrable U P :=
  integrable_of_hasLaw_id hU (integrable_id_zinbTwoPartMeasure ΔStar hr hμ)

/-- Mean of a ZINB random variable: `(1 - ΔStar) * μ`. -/
theorem integral_of_hasLaw_zinb {U : Ω → ℝ} {ΔStar : unitInterval} {r μ : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hU : HasLaw U (zinbTwoPartMeasure ΔStar r μ) P) :
    ∫ ω, U ω ∂P = (1 - (ΔStar : ℝ)) * μ := by
  rw [integral_of_hasLaw_id hU (integrable_id_zinbTwoPartMeasure ΔStar hr hμ),
    integral_id_zinbTwoPartMeasure ΔStar hr hμ]

/-- Mean of `1_{(U > 0)}` for a ZINB random variable is `1 - zinbDelta ΔStar r μ`. -/
theorem integral_mediatorPos_of_hasLaw_zinb {U : Ω → ℝ} {ΔStar : unitInterval} {r μ : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (hU : HasLaw U (zinbTwoPartMeasure ΔStar r μ) P) :
    ∫ ω, mediatorPos (U ω) ∂P = 1 - (zinbDelta ΔStar r μ : ℝ) := by
  rw [integral_mediatorPos_of_hasLaw hU, integral_indicator_Ioi_zinbTwoPartMeasure ΔStar hr hμ]

/-- Integrability of a ZIP random variable. -/
theorem integrable_of_hasLaw_zip {U : Ω → ℝ} {ΔStar : unitInterval} {lam : ℝ≥0}
    (hU : HasLaw U (zipTwoPartMeasure ΔStar lam) P) : Integrable U P :=
  integrable_of_hasLaw_id hU (integrable_id_zipTwoPartMeasure ΔStar lam)

/-- Mean of a ZIP random variable: `(1 - ΔStar) * lam`. -/
theorem integral_of_hasLaw_zip {U : Ω → ℝ} {ΔStar : unitInterval} {lam : ℝ≥0}
    (hU : HasLaw U (zipTwoPartMeasure ΔStar lam) P) :
    ∫ ω, U ω ∂P = (1 - (ΔStar : ℝ)) * lam := by
  rw [integral_of_hasLaw_id hU (integrable_id_zipTwoPartMeasure ΔStar lam),
    integral_id_zipTwoPartMeasure]

/-- Mean of `1_{(U > 0)}` for a ZIP random variable is `1 - zipDelta ΔStar lam`. -/
theorem integral_mediatorPos_of_hasLaw_zip {U : Ω → ℝ} {ΔStar : unitInterval} {lam : ℝ≥0}
    (hU : HasLaw U (zipTwoPartMeasure ΔStar lam) P) :
    ∫ ω, mediatorPos (U ω) ∂P = 1 - (zipDelta ΔStar lam : ℝ) := by
  rw [integral_mediatorPos_of_hasLaw hU, integral_indicator_Ioi_zipTwoPartMeasure]

end HasLawBridges

/-! ### 3. Closed-Form Mediation Formulas for ZILoN Mediators (Section 3.7) -/

section ZilonFormulas

/-- Closed-form numerical natural indirect effect `NIE₁` for a ZILoN mediator. -/
def nieNumFormula (β₁ β₅ α₀ α₁ γ₀ γ₁ : ℝ) (v : ℝ≥0) (x₁ x₂ : ℝ) : ℝ :=
  (β₁ + β₅ * x₂) * ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp ((α₀ + α₁ * x₂) + (v : ℝ) / 2) -
    (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp ((α₀ + α₁ * x₁) + (v : ℝ) / 2))

theorem nieNumFormula_def : nieNumFormula = fun β₁ β₅ α₀ α₁ γ₀ γ₁ (v : ℝ≥0) x₁ x₂ ↦
    (β₁ + β₅ * x₂) * ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp ((α₀ + α₁ * x₂) + (v : ℝ) / 2) -
      (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp ((α₀ + α₁ * x₁) + (v : ℝ) / 2)) := by rfl

@[simp] theorem nieNumFormula_apply (β₁ β₅ α₀ α₁ γ₀ γ₁ : ℝ) (v : ℝ≥0) (x₁ x₂ : ℝ) :
    nieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ = (β₁ + β₅ * x₂) *
      ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp ((α₀ + α₁ * x₂) + (v : ℝ) / 2) -
       (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp ((α₀ + α₁ * x₁) + (v : ℝ) / 2)) := by rfl

/-- Closed-form binary natural indirect effect `NIE₂` for a ZILoN mediator. -/
def nieBinFormula (β₂ β₄ γ₀ γ₁ x₁ x₂ : ℝ) : ℝ :=
  (β₂ + β₄ * x₂) * ((logisticProb γ₀ γ₁ x₁ : ℝ) - (logisticProb γ₀ γ₁ x₂ : ℝ))

theorem nieBinFormula_def : nieBinFormula = fun β₂ β₄ γ₀ γ₁ x₁ x₂ ↦
    (β₂ + β₄ * x₂) * ((logisticProb γ₀ γ₁ x₁ : ℝ) - (logisticProb γ₀ γ₁ x₂ : ℝ)) := by rfl

@[simp] theorem nieBinFormula_apply (β₂ β₄ γ₀ γ₁ x₁ x₂ : ℝ) : nieBinFormula β₂ β₄ γ₀ γ₁ x₁ x₂ =
    (β₂ + β₄ * x₂) * ((logisticProb γ₀ γ₁ x₁ : ℝ) - (logisticProb γ₀ γ₁ x₂ : ℝ)) := by rfl

/-- Closed-form total natural indirect effect `NIE = NIE₁ + NIE₂` for a ZILoN mediator. -/
def nieFormula (β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ : ℝ) (v : ℝ≥0) (x₁ x₂ : ℝ) : ℝ :=
  nieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ + nieBinFormula β₂ β₄ γ₀ γ₁ x₁ x₂

theorem nieFormula_def : nieFormula = fun β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ ↦
    nieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ + nieBinFormula β₂ β₄ γ₀ γ₁ x₁ x₂ := by rfl

@[simp] theorem nieFormula_apply (β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ : ℝ) (v : ℝ≥0) (x₁ x₂ : ℝ) :
    nieFormula β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ =
      nieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ + nieBinFormula β₂ β₄ γ₀ γ₁ x₁ x₂ := by rfl

/-- Closed-form natural direct effect `NDE` for a ZILoN mediator. -/
def ndeFormula (β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ : ℝ) (v : ℝ≥0) (x₁ x₂ : ℝ) : ℝ := (x₂ - x₁) *
  (β₃ + (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * (β₄ + β₅ * Real.exp ((α₀ + α₁ * x₁) + (v : ℝ) / 2)))

theorem ndeFormula_def : ndeFormula = fun β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ (v : ℝ≥0) x₁ x₂ ↦ (x₂ - x₁) *
    (β₃ + (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) *
      (β₄ + β₅ * Real.exp ((α₀ + α₁ * x₁) + (v : ℝ) / 2))) := by rfl

@[simp] theorem ndeFormula_apply (β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ : ℝ) (v : ℝ≥0) (x₁ x₂ : ℝ) :
    ndeFormula β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ = (x₂ - x₁) * (β₃ +
      (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * (β₄ + β₅ * Real.exp ((α₀ + α₁ * x₁) + (v : ℝ) / 2))) := by
  rfl

/-- Closed-form controlled direct effect `CDE` at mediator value `m`. -/
def cdeFormula (β₃ β₄ β₅ x₁ x₂ m : ℝ) : ℝ := (x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m)

theorem cdeFormula_def : cdeFormula = fun β₃ β₄ β₅ x₁ x₂ m ↦
    (x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m) := by rfl

@[simp] theorem cdeFormula_apply (β₃ β₄ β₅ x₁ x₂ m : ℝ) :
    cdeFormula β₃ β₄ β₅ x₁ x₂ m = (x₂ - x₁) * (β₃ + β₄ * mediatorPos m + β₅ * m) := by rfl

section ZilonTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℝ → ℝ → ℝ → Ω → ℝ} {M : ℝ → Ω → ℝ} {ε : ℝ → ℝ → ℝ → Ω → ℝ}
  {β₀ β₁ β₂ β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ} {v : ℝ≥0}

private lemma nie_eq_add_of_residual [IsProbabilityMeasure P]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_int : Integrable (M x₁) P) (hM₂_int : Integrable (M x₂) P)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P) :
    naturalIndirectEffect P Y M x₁ x₂ =
      naturalIndirectEffectNum P Y M x₁ x₂ + naturalIndirectEffectBin P Y M x₁ x₂ :=
  naturalIndirectEffect_eq_add (integrable_outcome_of_residual hY hM₂_int hM₂_meas hε₂₂_int)
    (integrable_outcome_of_residual hY hM₁_int hM₂_meas hε₂₁₂_int)
    (integrable_outcome_of_residual hY hM₁_int hM₁_meas hε₂₁₁_int)

/-- Closed-form `NIE₁` under a ZILoN mediator model. -/
theorem nieNum_zilon_eq
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zilon : HasLaw (M x₁) (zilonMeasure (logisticProb γ₀ γ₁ x₁) (α₀ + α₁ * x₁) v) P)
    (hM₂_zilon : HasLaw (M x₂) (zilonMeasure (logisticProb γ₀ γ₁ x₂) (α₀ + α₁ * x₂) v) P)
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₂_zero : ∫ ω, ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0) :
    naturalIndirectEffectNum P Y M x₁ x₂ = nieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ := by
  rw [naturalIndirectEffectNum_outcomeLinearPredictor hY (integrable_of_hasLaw_zilon hM₁_zilon)
      (integrable_of_hasLaw_zilon hM₂_zilon) hε₂₂_int hε₂₁₂_int hε₂₂_zero hε₂₁₂_zero,
    integral_of_hasLaw_zilon hM₂_zilon, integral_of_hasLaw_zilon hM₁_zilon, nieNumFormula_apply]

/-- Closed-form `NIE₂` under a ZILoN mediator model. -/
theorem nieBin_zilon_eq [IsProbabilityMeasure P]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zilon : HasLaw (M x₁) (zilonMeasure (logisticProb γ₀ γ₁ x₁) (α₀ + α₁ * x₁) v) P)
    (hM₂_zilon : HasLaw (M x₂) (zilonMeasure (logisticProb γ₀ γ₁ x₂) (α₀ + α₁ * x₂) v) P)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalIndirectEffectBin P Y M x₁ x₂ = nieBinFormula β₂ β₄ γ₀ γ₁ x₁ x₂ := by
  rw [naturalIndirectEffectBin_outcomeLinearPredictor hY hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int
      hε₂₁₂_zero hε₂₁₁_zero, integral_mediatorPos_of_hasLaw_zilon hM₂_zilon,
    integral_mediatorPos_of_hasLaw_zilon hM₁_zilon, nieBinFormula_apply]; ring

/-- Closed-form total `NIE` under a ZILoN mediator model (Section 3.7). -/
theorem nie_zilon_eq [IsProbabilityMeasure P]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zilon : HasLaw (M x₁) (zilonMeasure (logisticProb γ₀ γ₁ x₁) (α₀ + α₁ * x₁) v) P)
    (hM₂_zilon : HasLaw (M x₂) (zilonMeasure (logisticProb γ₀ γ₁ x₂) (α₀ + α₁ * x₂) v) P)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₂_zero : ∫ ω, ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalIndirectEffect P Y M x₁ x₂ = nieFormula β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ := by
  rw [nie_eq_add_of_residual hY (integrable_of_hasLaw_zilon hM₁_zilon)
      (integrable_of_hasLaw_zilon hM₂_zilon) hM₁_meas hM₂_meas hε₂₂_int hε₂₁₂_int hε₂₁₁_int,
    nieNum_zilon_eq hY hM₁_zilon hM₂_zilon hε₂₂_int hε₂₁₂_int hε₂₂_zero hε₂₁₂_zero,
    nieBin_zilon_eq hY hM₁_zilon hM₂_zilon hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int
      hε₂₁₂_zero hε₂₁₁_zero, nieFormula_apply]

/-- Closed-form `NDE` under a ZILoN mediator model. -/
theorem nde_zilon_eq [IsProbabilityMeasure P]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zilon : HasLaw (M x₁) (zilonMeasure (logisticProb γ₀ γ₁ x₁) (α₀ + α₁ * x₁) v) P)
    (hM₁_meas : Measurable (M x₁))
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₁₁₁_int : Integrable (fun ω ↦ ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hε₁₁₁_zero : ∫ ω, ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalDirectEffect P Y M x₁ x₂ = ndeFormula β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ := by
  rw [naturalDirectEffect_outcomeLinearPredictor hY (integrable_of_hasLaw_zilon hM₁_zilon)
      hM₁_meas hε₂₁₁_int hε₁₁₁_int hε₂₁₁_zero hε₁₁₁_zero,
    integral_mediatorPos_of_hasLaw_zilon hM₁_zilon,
    integral_of_hasLaw_zilon hM₁_zilon, ndeFormula_apply]; ring

/-- Closed-form `CDE` under the linear-interaction outcome model. -/
theorem cde_zilon_eq [IsProbabilityMeasure P] {m : ℝ}
    (hY : ∀ x m' d ω, Y x m' d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m' d + ε x m' d ω)
    (hε₂_int : Integrable (fun ω ↦ ε x₂ m (mediatorPos m) ω) P)
    (hε₁_int : Integrable (fun ω ↦ ε x₁ m (mediatorPos m) ω) P)
    (hε₂_zero : ∫ ω, ε x₂ m (mediatorPos m) ω ∂P = 0)
    (hε₁_zero : ∫ ω, ε x₁ m (mediatorPos m) ω ∂P = 0) :
    controlledDirectEffect P Y x₁ x₂ m = cdeFormula β₃ β₄ β₅ x₁ x₂ m := by
  rw [controlledDirectEffect_outcomeLinearPredictor_of_residual hY hε₂_int hε₁_int
    hε₂_zero hε₁_zero, cdeFormula_apply]

/-! #### Non-Zero-Inflated Specialization (Section 3.7) -/

/-- When the zero-inflation probability does not change (`Δ₁ = Δ₂`), `NIE₂ = 0`. -/
theorem nieBin_eq_zero_of_delta_eq [IsProbabilityMeasure P] {Δ₁ Δ₂ : unitInterval}
    {G₁ G₂ : Measure ℝ} [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hG₁ : G₁ (Iic 0) = 0) (hG₂ : G₂ (Iic 0) = 0)
    (hM₁_law : HasLaw (M x₁) (twoPartMeasure Δ₁ G₁) P)
    (hM₂_law : HasLaw (M x₂) (twoPartMeasure Δ₂ G₂) P)
    (hΔ : (Δ₁ : ℝ) = (Δ₂ : ℝ)) : naturalIndirectEffectBin P Y M x₁ x₂ = 0 := by
  rw [naturalIndirectEffectBin_outcomeLinearPredictor hY hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int
      hε₂₁₂_zero hε₂₁₁_zero, integral_mediatorPos_of_hasLaw_twoPartMeasure hG₂ hM₂_law,
    integral_mediatorPos_of_hasLaw_twoPartMeasure hG₁ hM₁_law, hΔ, sub_self, mul_zero]

/-- When `Δ₁ = Δ₂`, the total natural indirect effect reduces to `NIE₁`. -/
theorem nie_eq_nieNum_of_delta_eq [IsProbabilityMeasure P] {Δ₁ Δ₂ : unitInterval}
    {G₁ G₂ : Measure ℝ} [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hG₁ : G₁ (Iic 0) = 0) (hG₂ : G₂ (Iic 0) = 0)
    (hG₁_int : Integrable id G₁) (hG₂_int : Integrable id G₂)
    (hM₁_law : HasLaw (M x₁) (twoPartMeasure Δ₁ G₁) P)
    (hM₂_law : HasLaw (M x₂) (twoPartMeasure Δ₂ G₂) P)
    (hΔ : (Δ₁ : ℝ) = (Δ₂ : ℝ)) :
    naturalIndirectEffect P Y M x₁ x₂ = naturalIndirectEffectNum P Y M x₁ x₂ := by
  rw [nie_eq_add_of_residual hY
      (integrable_of_hasLaw_id hM₁_law (integrable_twoPartMeasure Δ₁ G₁ hG₁_int))
      (integrable_of_hasLaw_id hM₂_law (integrable_twoPartMeasure Δ₂ G₂ hG₂_int))
      hM₁_meas hM₂_meas hε₂₂_int hε₂₁₂_int hε₂₁₁_int,
    nieBin_eq_zero_of_delta_eq hY hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int hε₂₁₂_zero hε₂₁₁_zero
      hG₁ hG₂ hM₁_law hM₂_law hΔ, add_zero]

/-- When there is no zero inflation (`Δ₁ = 0` and `Δ₂ = 0`), `NIE₂ = 0`. -/
theorem nieBin_eq_zero_of_no_zeroInflation [IsProbabilityMeasure P]
    {G₁ G₂ : Measure ℝ} [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hG₁ : G₁ (Iic 0) = 0) (hG₂ : G₂ (Iic 0) = 0)
    (hM₁_law : HasLaw (M x₁) (twoPartMeasure 0 G₁) P)
    (hM₂_law : HasLaw (M x₂) (twoPartMeasure 0 G₂) P) :
    naturalIndirectEffectBin P Y M x₁ x₂ = 0 :=
  nieBin_eq_zero_of_delta_eq hY hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int hε₂₁₂_zero hε₂₁₁_zero
    hG₁ hG₂ hM₁_law hM₂_law rfl

/-- When there is no zero inflation (`Δ₁ = 0` and `Δ₂ = 0`), `NIE = NIE₁`. -/
theorem nie_eq_nieNum_of_no_zeroInflation [IsProbabilityMeasure P]
    {G₁ G₂ : Measure ℝ} [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hG₁ : G₁ (Iic 0) = 0) (hG₂ : G₂ (Iic 0) = 0)
    (hG₁_int : Integrable id G₁) (hG₂_int : Integrable id G₂)
    (hM₁_law : HasLaw (M x₁) (twoPartMeasure 0 G₁) P)
    (hM₂_law : HasLaw (M x₂) (twoPartMeasure 0 G₂) P) :
    naturalIndirectEffect P Y M x₁ x₂ = naturalIndirectEffectNum P Y M x₁ x₂ :=
  nie_eq_nieNum_of_delta_eq hY hM₁_meas hM₂_meas hε₂₂_int hε₂₁₂_int hε₂₁₁_int hε₂₁₂_zero
    hε₂₁₁_zero hG₁ hG₂ hG₁_int hG₂_int hM₁_law hM₂_law rfl

/-- When the exposure slope `γ₁ = 0` in the logistic link, `nieBinFormula` vanishes. -/
theorem nieBinFormula_eq_zero_of_gamma₁_eq_zero (β₂ β₄ γ₀ x₁ x₂ : ℝ) :
    nieBinFormula β₂ β₄ γ₀ 0 x₁ x₂ = 0 := by simp [nieBinFormula_apply, logisticProb_def]

end ZilonTheorems

end ZilonFormulas

/-! ### 4. Closed-Form Mediation Formulas for ZINB and ZIP Mediators (Sections 3.4-3.5) -/

section ZinbZipFormulas

/-- Closed-form numerical natural indirect effect `NIE₁` for a ZINB mediator. -/
def zinbNieNumFormula (β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) : ℝ :=
  (β₁ + β₅ * x₂) * ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp (α₀ + α₁ * x₂) -
    (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁))

theorem zinbNieNumFormula_def : zinbNieNumFormula = fun β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ ↦
    (β₁ + β₅ * x₂) * ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp (α₀ + α₁ * x₂) -
      (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

@[simp] theorem zinbNieNumFormula_apply (β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) :
    zinbNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ = (β₁ + β₅ * x₂) *
      ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp (α₀ + α₁ * x₂) -
       (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

/-- Closed-form binary natural indirect effect `NIE₂` for a ZINB mediator. -/
def zinbNieBinFormula (β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂ : ℝ) : ℝ :=
  (β₂ + β₄ * x₂) * ((zinbDelta (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁)) : ℝ) -
    (zinbDelta (logisticProb γ₀ γ₁ x₂) r (Real.exp (α₀ + α₁ * x₂)) : ℝ))

theorem zinbNieBinFormula_def : zinbNieBinFormula = fun β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂ ↦
    (β₂ + β₄ * x₂) * ((zinbDelta (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁)) : ℝ) -
      (zinbDelta (logisticProb γ₀ γ₁ x₂) r (Real.exp (α₀ + α₁ * x₂)) : ℝ)) := by rfl

@[simp] theorem zinbNieBinFormula_apply (β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂ : ℝ) :
    zinbNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂ = (β₂ + β₄ * x₂) *
      ((zinbDelta (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁)) : ℝ) -
       (zinbDelta (logisticProb γ₀ γ₁ x₂) r (Real.exp (α₀ + α₁ * x₂)) : ℝ)) := by rfl

/-- Closed-form total natural indirect effect `NIE = NIE₁ + NIE₂` for a ZINB mediator. -/
def zinbNieFormula (β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ : ℝ) : ℝ :=
  zinbNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ + zinbNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂

theorem zinbNieFormula_def : zinbNieFormula = fun β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ ↦
    zinbNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ +
      zinbNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂ := by rfl

@[simp] theorem zinbNieFormula_apply (β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ : ℝ) :
    zinbNieFormula β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ =
      zinbNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ +
        zinbNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂ := by rfl

/-- Closed-form natural direct effect `NDE` for a ZINB mediator. -/
def zinbNdeFormula (β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ : ℝ) : ℝ := (x₂ - x₁) *
  (β₃ + β₄ * (1 - (zinbDelta (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁)) : ℝ)) +
    β₅ * (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁))

theorem zinbNdeFormula_def : zinbNdeFormula = fun β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ ↦ (x₂ - x₁) *
    (β₃ + β₄ * (1 - (zinbDelta (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁)) : ℝ)) +
      β₅ * (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

@[simp] theorem zinbNdeFormula_apply (β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ : ℝ) :
    zinbNdeFormula β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ = (x₂ - x₁) *
      (β₃ + β₄ * (1 - (zinbDelta (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁)) : ℝ)) +
        β₅ * (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

/-- Closed-form numerical natural indirect effect `NIE₁` for a ZIP mediator. -/
def zipNieNumFormula (β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) : ℝ :=
  (β₁ + β₅ * x₂) * ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp (α₀ + α₁ * x₂) -
    (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁))

theorem zipNieNumFormula_def : zipNieNumFormula = fun β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ ↦
    (β₁ + β₅ * x₂) * ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp (α₀ + α₁ * x₂) -
      (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

@[simp] theorem zipNieNumFormula_apply (β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) :
    zipNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ = (β₁ + β₅ * x₂) *
      ((1 - (logisticProb γ₀ γ₁ x₂ : ℝ)) * Real.exp (α₀ + α₁ * x₂) -
       (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

/-- Closed-form binary natural indirect effect `NIE₂` for a ZIP mediator. -/
def zipNieBinFormula (β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) : ℝ := (β₂ + β₄ * x₂) *
  ((zipDelta (logisticProb γ₀ γ₁ x₁) ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩ : ℝ) -
   (zipDelta (logisticProb γ₀ γ₁ x₂) ⟨Real.exp (α₀ + α₁ * x₂), Real.exp_nonneg _⟩ : ℝ))

theorem zipNieBinFormula_def : zipNieBinFormula = fun β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂ ↦ (β₂ + β₄ * x₂) *
    ((zipDelta (logisticProb γ₀ γ₁ x₁) ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩ : ℝ) -
     (zipDelta (logisticProb γ₀ γ₁ x₂) ⟨Real.exp (α₀ + α₁ * x₂), Real.exp_nonneg _⟩ : ℝ)) := by rfl

@[simp] theorem zipNieBinFormula_apply (β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) :
    zipNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂ = (β₂ + β₄ * x₂) *
      ((zipDelta (logisticProb γ₀ γ₁ x₁) ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩ : ℝ) -
       (zipDelta (logisticProb γ₀ γ₁ x₂) ⟨Real.exp (α₀ + α₁ * x₂), Real.exp_nonneg _⟩ : ℝ)) := by
  rfl

/-- Closed-form total natural indirect effect `NIE = NIE₁ + NIE₂` for a ZIP mediator. -/
def zipNieFormula (β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) : ℝ :=
  zipNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ + zipNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂

theorem zipNieFormula_def : zipNieFormula = fun β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ ↦
    zipNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ + zipNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂ := by rfl

@[simp] theorem zipNieFormula_apply (β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) :
    zipNieFormula β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ =
      zipNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ + zipNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂ := by rfl

/-- Closed-form natural direct effect `NDE` for a ZIP mediator. -/
def zipNdeFormula (β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) : ℝ := (x₂ - x₁) *
  (β₃ + β₄ * (1 - (zipDelta (logisticProb γ₀ γ₁ x₁)
      ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩ : ℝ)) +
    β₅ * (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁))

theorem zipNdeFormula_def : zipNdeFormula = fun β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ ↦ (x₂ - x₁) *
    (β₃ + β₄ * (1 - (zipDelta (logisticProb γ₀ γ₁ x₁)
        ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩ : ℝ)) +
      β₅ * (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

@[simp] theorem zipNdeFormula_apply (β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) :
    zipNdeFormula β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ = (x₂ - x₁) *
      (β₃ + β₄ * (1 - (zipDelta (logisticProb γ₀ γ₁ x₁)
          ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩ : ℝ)) +
        β₅ * (1 - (logisticProb γ₀ γ₁ x₁ : ℝ)) * Real.exp (α₀ + α₁ * x₁)) := by rfl

section ZinbZipTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℝ → ℝ → ℝ → Ω → ℝ} {M : ℝ → Ω → ℝ} {ε : ℝ → ℝ → ℝ → Ω → ℝ}
  {β₀ β₁ β₂ β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ : ℝ}

/-- Closed-form `NIE₁` under a ZINB mediator model (Sections 3.4 & 3.7). -/
theorem nieNum_zinb_eq (hr : 0 < r)
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zinb : HasLaw (M x₁)
      (zinbTwoPartMeasure (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁))) P)
    (hM₂_zinb : HasLaw (M x₂)
      (zinbTwoPartMeasure (logisticProb γ₀ γ₁ x₂) r (Real.exp (α₀ + α₁ * x₂))) P)
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₂_zero : ∫ ω, ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0) :
    naturalIndirectEffectNum P Y M x₁ x₂ = zinbNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ := by
  rw [naturalIndirectEffectNum_outcomeLinearPredictor hY
      (integrable_of_hasLaw_zinb hr (Real.exp_pos _) hM₁_zinb)
      (integrable_of_hasLaw_zinb hr (Real.exp_pos _) hM₂_zinb)
      hε₂₂_int hε₂₁₂_int hε₂₂_zero hε₂₁₂_zero,
    integral_of_hasLaw_zinb hr (Real.exp_pos _) hM₂_zinb,
    integral_of_hasLaw_zinb hr (Real.exp_pos _) hM₁_zinb, zinbNieNumFormula_apply]

/-- Closed-form `NIE₂` under a ZINB mediator model (Sections 3.4 & 3.7). -/
theorem nieBin_zinb_eq [IsProbabilityMeasure P] (hr : 0 < r)
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zinb : HasLaw (M x₁)
      (zinbTwoPartMeasure (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁))) P)
    (hM₂_zinb : HasLaw (M x₂)
      (zinbTwoPartMeasure (logisticProb γ₀ γ₁ x₂) r (Real.exp (α₀ + α₁ * x₂))) P)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalIndirectEffectBin P Y M x₁ x₂ = zinbNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ r x₁ x₂ := by
  rw [naturalIndirectEffectBin_outcomeLinearPredictor hY hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int
      hε₂₁₂_zero hε₂₁₁_zero, integral_mediatorPos_of_hasLaw_zinb hr (Real.exp_pos _) hM₂_zinb,
    integral_mediatorPos_of_hasLaw_zinb hr (Real.exp_pos _) hM₁_zinb, zinbNieBinFormula_apply]; ring

/-- Closed-form total `NIE` under a ZINB mediator model (Sections 3.4 & 3.7). -/
theorem nie_zinb_eq [IsProbabilityMeasure P] (hr : 0 < r)
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zinb : HasLaw (M x₁)
      (zinbTwoPartMeasure (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁))) P)
    (hM₂_zinb : HasLaw (M x₂)
      (zinbTwoPartMeasure (logisticProb γ₀ γ₁ x₂) r (Real.exp (α₀ + α₁ * x₂))) P)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₂_zero : ∫ ω, ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalIndirectEffect P Y M x₁ x₂ = zinbNieFormula β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ := by
  rw [nie_eq_add_of_residual hY (integrable_of_hasLaw_zinb hr (Real.exp_pos _) hM₁_zinb)
      (integrable_of_hasLaw_zinb hr (Real.exp_pos _) hM₂_zinb)
      hM₁_meas hM₂_meas hε₂₂_int hε₂₁₂_int hε₂₁₁_int,
    nieNum_zinb_eq hr hY hM₁_zinb hM₂_zinb hε₂₂_int hε₂₁₂_int hε₂₂_zero hε₂₁₂_zero,
    nieBin_zinb_eq hr hY hM₁_zinb hM₂_zinb hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int
      hε₂₁₂_zero hε₂₁₁_zero, zinbNieFormula_apply]

/-- Closed-form `NDE` under a ZINB mediator model (Sections 3.4 & 3.7). -/
theorem nde_zinb_eq [IsProbabilityMeasure P] (hr : 0 < r)
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zinb : HasLaw (M x₁)
      (zinbTwoPartMeasure (logisticProb γ₀ γ₁ x₁) r (Real.exp (α₀ + α₁ * x₁))) P)
    (hM₁_meas : Measurable (M x₁))
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₁₁₁_int : Integrable (fun ω ↦ ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hε₁₁₁_zero : ∫ ω, ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalDirectEffect P Y M x₁ x₂ = zinbNdeFormula β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ r x₁ x₂ := by
  rw [naturalDirectEffect_outcomeLinearPredictor hY
      (integrable_of_hasLaw_zinb hr (Real.exp_pos _) hM₁_zinb)
      hM₁_meas hε₂₁₁_int hε₁₁₁_int hε₂₁₁_zero hε₁₁₁_zero,
    integral_mediatorPos_of_hasLaw_zinb hr (Real.exp_pos _) hM₁_zinb,
    integral_of_hasLaw_zinb hr (Real.exp_pos _) hM₁_zinb, zinbNdeFormula_apply]; ring

/-- Closed-form `NIE₁` under a ZIP mediator model (Sections 3.5 & 3.7). -/
theorem nieNum_zip_eq
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zip : HasLaw (M x₁)
      (zipTwoPartMeasure (logisticProb γ₀ γ₁ x₁) ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩) P)
    (hM₂_zip : HasLaw (M x₂)
      (zipTwoPartMeasure (logisticProb γ₀ γ₁ x₂) ⟨Real.exp (α₀ + α₁ * x₂), Real.exp_nonneg _⟩) P)
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₂_zero : ∫ ω, ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0) :
    naturalIndirectEffectNum P Y M x₁ x₂ = zipNieNumFormula β₁ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ := by
  rw [naturalIndirectEffectNum_outcomeLinearPredictor hY (integrable_of_hasLaw_zip hM₁_zip)
      (integrable_of_hasLaw_zip hM₂_zip) hε₂₂_int hε₂₁₂_int hε₂₂_zero hε₂₁₂_zero,
    integral_of_hasLaw_zip hM₂_zip, integral_of_hasLaw_zip hM₁_zip, zipNieNumFormula_apply]; rfl

/-- Closed-form `NIE₂` under a ZIP mediator model (Sections 3.5 & 3.7). -/
theorem nieBin_zip_eq [IsProbabilityMeasure P]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zip : HasLaw (M x₁)
      (zipTwoPartMeasure (logisticProb γ₀ γ₁ x₁) ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩) P)
    (hM₂_zip : HasLaw (M x₂)
      (zipTwoPartMeasure (logisticProb γ₀ γ₁ x₂) ⟨Real.exp (α₀ + α₁ * x₂), Real.exp_nonneg _⟩) P)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalIndirectEffectBin P Y M x₁ x₂ = zipNieBinFormula β₂ β₄ α₀ α₁ γ₀ γ₁ x₁ x₂ := by
  rw [naturalIndirectEffectBin_outcomeLinearPredictor hY hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int
      hε₂₁₂_zero hε₂₁₁_zero, integral_mediatorPos_of_hasLaw_zip hM₂_zip,
    integral_mediatorPos_of_hasLaw_zip hM₁_zip, zipNieBinFormula_apply]; ring

/-- Closed-form total `NIE` under a ZIP mediator model (Sections 3.5 & 3.7). -/
theorem nie_zip_eq [IsProbabilityMeasure P]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zip : HasLaw (M x₁)
      (zipTwoPartMeasure (logisticProb γ₀ γ₁ x₁) ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩) P)
    (hM₂_zip : HasLaw (M x₂)
      (zipTwoPartMeasure (logisticProb γ₀ γ₁ x₂) ⟨Real.exp (α₀ + α₁ * x₂), Real.exp_nonneg _⟩) P)
    (hM₁_meas : Measurable (M x₁)) (hM₂_meas : Measurable (M x₂))
    (hε₂₂_int : Integrable (fun ω ↦ ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₂_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω) P)
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₂_zero : ∫ ω, ε x₂ (M x₂ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₂_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₂ ω)) ω ∂P = 0)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalIndirectEffect P Y M x₁ x₂ = zipNieFormula β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ := by
  rw [nie_eq_add_of_residual hY (integrable_of_hasLaw_zip hM₁_zip)
      (integrable_of_hasLaw_zip hM₂_zip) hM₁_meas hM₂_meas hε₂₂_int hε₂₁₂_int hε₂₁₁_int,
    nieNum_zip_eq hY hM₁_zip hM₂_zip hε₂₂_int hε₂₁₂_int hε₂₂_zero hε₂₁₂_zero,
    nieBin_zip_eq hY hM₁_zip hM₂_zip hM₁_meas hM₂_meas hε₂₁₂_int hε₂₁₁_int
      hε₂₁₂_zero hε₂₁₁_zero, zipNieFormula_apply]

/-- Closed-form `NDE` under a ZIP mediator model (Sections 3.5 & 3.7). -/
theorem nde_zip_eq [IsProbabilityMeasure P]
    (hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω)
    (hM₁_zip : HasLaw (M x₁)
      (zipTwoPartMeasure (logisticProb γ₀ γ₁ x₁) ⟨Real.exp (α₀ + α₁ * x₁), Real.exp_nonneg _⟩) P)
    (hM₁_meas : Measurable (M x₁))
    (hε₂₁₁_int : Integrable (fun ω ↦ ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₁₁₁_int : Integrable (fun ω ↦ ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω) P)
    (hε₂₁₁_zero : ∫ ω, ε x₂ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0)
    (hε₁₁₁_zero : ∫ ω, ε x₁ (M x₁ ω) (mediatorPos (M x₁ ω)) ω ∂P = 0) :
    naturalDirectEffect P Y M x₁ x₂ = zipNdeFormula β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ := by
  rw [naturalDirectEffect_outcomeLinearPredictor hY (integrable_of_hasLaw_zip hM₁_zip)
      hM₁_meas hε₂₁₁_int hε₁₁₁_int hε₂₁₁_zero hε₁₁₁_zero,
    integral_mediatorPos_of_hasLaw_zip hM₁_zip,
    integral_of_hasLaw_zip hM₁_zip, zipNdeFormula_apply]
  change (x₂ - x₁) * (β₃ + β₄ * (1 - _) + β₅ * ((1 - _) * Real.exp (α₀ + α₁ * x₁))) = _; ring

end ZinbZipTheorems

end ZinbZipFormulas

/-! ### 5. Non-Vacuous Intended-Domain ZILoN Joint Witness -/

section ZilonWitness

private def unitUniformMeasure : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

private instance isProbabilityMeasure_unitUniformMeasure :
    IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    rw [unitUniformMeasure, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]

private lemma unitUniformMeasure_Iic (Δ : unitInterval) :
    unitUniformMeasure (Iic (Δ : ℝ)) = ENNReal.ofReal (Δ : ℝ) := by
  rw [unitUniformMeasure, Measure.restrict_apply measurableSet_Iic]
  have hinter : Iic (Δ : ℝ) ∩ Icc (0 : ℝ) 1 = Icc 0 (Δ : ℝ) := by
    ext u; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, h1.trans (unitInterval.le_one Δ)⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]

private lemma unitUniformMeasure_compl_Iic (Δ : unitInterval) :
    unitUniformMeasure (Iic (Δ : ℝ))ᶜ = ENNReal.ofReal (1 - (Δ : ℝ)) := by
  rw [measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    unitUniformMeasure_Iic, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (unitInterval.nonneg Δ)]

private lemma map_exp_affine_gaussian (μ : ℝ) :
    ((gaussianReal 0 1).map (fun z : ℝ ↦ μ + z)).map Real.exp =
      TauCeti.Probability.logNormalMeasure μ 1 := by
  have h1 : (gaussianReal 0 1).map (fun z : ℝ ↦ μ + z) = gaussianReal μ 1 := by
    simpa only [zero_add] using gaussianReal_map_const_add μ (μ := 0) (v := 1)
  rw [h1, TauCeti.Probability.logNormalMeasure_map_exp]

private lemma hasLaw_zilon_prod (Δ : unitInterval) (μ : ℝ) (deltaSq : ℝ≥0) :
    HasLaw (fun ω : (ℝ × ℝ) × ℝ ↦ if ω.1.1 ≤ (Δ : ℝ) then 0 else Real.exp (μ + ω.1.2))
      (zilonMeasure Δ μ 1)
      ((unitUniformMeasure.prod (gaussianReal 0 1)).prod (gaussianReal 0 deltaSq)) := by
  classical
  let g : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ (Δ : ℝ) then 0 else Real.exp (μ + p.2)
  have hg : Measurable g := Measurable.ite (measurableSet_Iic.preimage measurable_fst)
    measurable_const (Real.measurable_exp.comp (measurable_const.add measurable_snd))
  have hfst : Measure.map Prod.fst
      ((unitUniformMeasure.prod (gaussianReal 0 1)).prod (gaussianReal 0 deltaSq)) =
      unitUniformMeasure.prod (gaussianReal 0 1) := Measure.fst_prod
  refine ⟨(hg.comp measurable_fst).aemeasurable, ?_⟩
  change Measure.map (g ∘ Prod.fst) _ = _
  rw [← Measure.map_map hg measurable_fst, hfst]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hg hs, zilonMeasure_apply Δ μ 1 hs]
  have hpre : g ⁻¹' s = (Iic (Δ : ℝ) ×ˢ (if 0 ∈ s then univ else ∅)) ∪
      ((Iic (Δ : ℝ))ᶜ ×ˢ ((fun z ↦ Real.exp (μ + z)) ⁻¹' s)) := by
    ext ⟨u, z⟩
    by_cases hu : u ≤ (Δ : ℝ)
    · by_cases h0 : 0 ∈ s <;> simp [g, hu, h0, not_lt.mpr]
    · simp [g, hu, lt_of_not_ge hu]
  have hdisj : Disjoint (Iic (Δ : ℝ) ×ˢ (if 0 ∈ s then (univ : Set ℝ) else ∅))
      ((Iic (Δ : ℝ))ᶜ ×ˢ ((fun z ↦ Real.exp (μ + z)) ⁻¹' s)) :=
    disjoint_left.mpr fun ⟨u, _⟩ ⟨hu, _⟩ ⟨hnu, _⟩ ↦ hnu hu
  have haff : Measurable (fun z : ℝ ↦ μ + z) := measurable_const.add measurable_id
  rw [hpre, measure_union hdisj (measurableSet_Iic.compl.prod ((Real.measurable_exp.comp haff) hs)),
    Measure.prod_prod, Measure.prod_prod, unitUniformMeasure_Iic Δ, unitUniformMeasure_compl_Iic Δ]
  congr 1
  · by_cases h0 : 0 ∈ s <;> simp [h0, indicator_of_mem, indicator_of_notMem]
  · congr 1
    have hmap := map_exp_affine_gaussian μ
    rw [Measure.map_map Real.measurable_exp haff] at hmap
    rw [← hmap, Measure.map_apply (Real.measurable_exp.comp haff) hs]; rfl

/-- Intended-domain joint witness on `(ℝ × ℝ) × ℝ` realizing ZILoN mediators `M x₁`, `M x₂` with
nonzero log-variance `v = 1`, Gaussian residuals `ε x m d ~ N(0, 1)`, and simultaneous
closed-form identities `nie_zilon_eq`, `nde_zilon_eq`, and `totalEffect_eq_nie₁_add_nie₂_add_nde`
with strictly non-vanishing `NIE₁`, `NIE₂`, `NIE`, `NDE`, and `TE`. -/
theorem exists_nontrivial_zilon_mediation_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → ℝ → ℝ → Ω → ℝ) (M : ℝ → Ω → ℝ) (ε : ℝ → ℝ → ℝ → Ω → ℝ)
      (β₀ β₁ β₂ β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ x₁ x₂ : ℝ) (v deltaSq : ℝ≥0),
      v ≠ 0 ∧ 0 < deltaSq ∧
      (∀ x m d ω, Y x m d ω = outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d + ε x m d ω) ∧
      HasLaw (M x₁) (zilonMeasure (logisticProb γ₀ γ₁ x₁) (α₀ + α₁ * x₁) v) P ∧
      HasLaw (M x₂) (zilonMeasure (logisticProb γ₀ γ₁ x₂) (α₀ + α₁ * x₂) v) P ∧
      (∀ x m d, HasLaw (ε x m d) (gaussianReal 0 deltaSq) P) ∧
      naturalIndirectEffect P Y M x₁ x₂ = nieFormula β₁ β₂ β₄ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ ∧
      naturalDirectEffect P Y M x₁ x₂ = ndeFormula β₃ β₄ β₅ α₀ α₁ γ₀ γ₁ v x₁ x₂ ∧
      totalEffect P Y M x₁ x₂ = naturalIndirectEffectNum P Y M x₁ x₂ +
        naturalIndirectEffectBin P Y M x₁ x₂ + naturalDirectEffect P Y M x₁ x₂ ∧
      naturalIndirectEffectNum P Y M x₁ x₂ ≠ 0 ∧ naturalIndirectEffectBin P Y M x₁ x₂ ≠ 0 ∧
      naturalIndirectEffect P Y M x₁ x₂ ≠ 0 ∧ naturalDirectEffect P Y M x₁ x₂ ≠ 0 ∧
      totalEffect P Y M x₁ x₂ ≠ 0 := by
  let P : Measure ((ℝ × ℝ) × ℝ) :=
    (unitUniformMeasure.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)
  let M : ℝ → (ℝ × ℝ) × ℝ → ℝ := fun x ω ↦
    if ω.1.1 ≤ (logisticProb 0 (-1) x : ℝ) then 0 else Real.exp ((0 + 1 * x) + ω.1.2)
  let ε : ℝ → ℝ → ℝ → (ℝ × ℝ) × ℝ → ℝ := fun _ _ _ ω ↦ ω.2
  let Y : ℝ → ℝ → ℝ → (ℝ × ℝ) × ℝ → ℝ :=
    fun x m d ω ↦ outcomeLinearPredictor 0 1 1 1 0 0 x m d + ε x m d ω
  have hM_meas : ∀ x : ℝ, Measurable (M x) := fun x ↦ Measurable.ite
    ((measurableSet_Iic.preimage measurable_fst).preimage measurable_fst) measurable_const
    (Real.measurable_exp.comp (measurable_const.add (measurable_snd.comp measurable_fst)))
  have hM_law : ∀ x : ℝ, HasLaw (M x) (zilonMeasure (logisticProb 0 (-1) x) (0 + 1 * x) 1) P :=
    fun x ↦ hasLaw_zilon_prod (logisticProb 0 (-1) x) (0 + 1 * x) 1
  have hε_law : ∀ x m d, HasLaw (ε x m d) (gaussianReal 0 1) P :=
    fun _ _ _ ↦ ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hε_int : ∀ x m d, Integrable (ε x m d) P := fun x m d ↦
    integrable_of_hasLaw_id (hε_law x m d) (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))
  have hε_zero : ∀ x m d, ∫ ω, ε x m d ω ∂P = 0 := fun x m d ↦ by
    rw [integral_of_hasLaw_id (hε_law x m d)
      (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)), integral_id_gaussianReal]
  have hY : ∀ x m d ω, Y x m d ω = outcomeLinearPredictor 0 1 1 1 0 0 x m d + ε x m d ω :=
    fun _ _ _ _ ↦ rfl
  have hnie1 : naturalIndirectEffectNum P Y M 0 1 = nieNumFormula 1 0 0 1 0 (-1) 1 0 1 :=
    nieNum_zilon_eq hY (hM_law 0) (hM_law 1) (hε_int 0 0 0) (hε_int 0 0 0)
      (hε_zero 0 0 0) (hε_zero 0 0 0)
  have hnie2 : naturalIndirectEffectBin P Y M 0 1 = nieBinFormula 1 0 0 (-1) 0 1 :=
    nieBin_zilon_eq hY (hM_law 0) (hM_law 1) (hM_meas 0) (hM_meas 1)
      (hε_int 0 0 0) (hε_int 0 0 0) (hε_zero 0 0 0) (hε_zero 0 0 0)
  have hnie : naturalIndirectEffect P Y M 0 1 = nieFormula 1 1 0 0 0 1 0 (-1) 1 0 1 :=
    nie_zilon_eq hY (hM_law 0) (hM_law 1) (hM_meas 0) (hM_meas 1) (hε_int 0 0 0) (hε_int 0 0 0)
      (hε_int 0 0 0) (hε_zero 0 0 0) (hε_zero 0 0 0) (hε_zero 0 0 0)
  have hnde : naturalDirectEffect P Y M 0 1 = ndeFormula 1 0 0 0 1 0 (-1) 1 0 1 :=
    nde_zilon_eq hY (hM_law 0) (hM_meas 0) (hε_int 0 0 0) (hε_int 0 0 0)
      (hε_zero 0 0 0) (hε_zero 0 0 0)
  have hte : totalEffect P Y M 0 1 = naturalIndirectEffectNum P Y M 0 1 +
      naturalIndirectEffectBin P Y M 0 1 + naturalDirectEffect P Y M 0 1 :=
    totalEffect_eq_nie₁_add_nie₂_add_nde
      (integrable_outcome_of_residual hY (integrable_of_hasLaw_zilon (hM_law 1))
        (hM_meas 1) (hε_int 0 0 0))
      (integrable_outcome_of_residual hY (integrable_of_hasLaw_zilon (hM_law 0))
        (hM_meas 1) (hε_int 0 0 0))
      (integrable_outcome_of_residual hY (integrable_of_hasLaw_zilon (hM_law 0))
        (hM_meas 0) (hε_int 0 0 0))
      (integrable_outcome_of_residual hY (integrable_of_hasLaw_zilon (hM_law 0))
        (hM_meas 0) (hε_int 0 0 0))
  have hΔ_lt : (logisticProb 0 (-1) 1 : ℝ) < (logisticProb 0 (-1) 0 : ℝ) := by
    simp only [logisticProb_coe]; exact Real.sigmoid_strictMono (by norm_num)
  have h1 : 0 < 1 - (logisticProb 0 (-1) 0 : ℝ) := sub_pos.mpr (logisticProb_lt_one 0 (-1) 0)
  have hnie1_pos : 0 < naturalIndirectEffectNum P Y M 0 1 := by
    rw [hnie1, nieNumFormula_apply]
    have h2 : 1 - (logisticProb 0 (-1) 0 : ℝ) < 1 - (logisticProb 0 (-1) 1 : ℝ) := by linarith
    have hexp : Real.exp ((0 + 1 * 0) + (1 : ℝ≥0) / 2) <
        Real.exp ((0 + 1 * 1) + (1 : ℝ≥0) / 2) := Real.exp_lt_exp.mpr (by norm_num)
    have hmul : (1 - (logisticProb 0 (-1) 0 : ℝ)) * Real.exp ((0 + 1 * 0) + (1 : ℝ≥0) / 2) <
        (1 - (logisticProb 0 (-1) 1 : ℝ)) * Real.exp ((0 + 1 * 1) + (1 : ℝ≥0) / 2) :=
      mul_lt_mul'' h2 hexp h1.le (Real.exp_pos _).le
    linarith
  have hnie2_pos : 0 < naturalIndirectEffectBin P Y M 0 1 := by
    rw [hnie2, nieBinFormula_apply]; linarith
  have hnde_pos : 0 < naturalDirectEffect P Y M 0 1 := by rw [hnde, ndeFormula_apply]; linarith
  refine ⟨(ℝ × ℝ) × ℝ, inferInstance, P, inferInstance, Y, M, ε,
    0, 1, 1, 1, 0, 0, 0, 1, 0, (-1), 0, 1, 1, 1, one_ne_zero, zero_lt_one, hY,
    hM_law 0, hM_law 1, hε_law, hnie, hnde, hte, hnie1_pos.ne', hnie2_pos.ne',
    (by rw [hnie, nieFormula_apply, ← hnie1, ← hnie2]; linarith), hnde_pos.ne', (by linarith)⟩

end ZilonWitness

end Papers.arxiv_2301_10064
