module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaedon Park, Hong-Bae Jeon, Jungho Cho,
   Chan-Byoung Chae, "Measurement-based Close-in Path Loss Modeling with Diffraction for Rural
   Long-distance Communications", arXiv:2305.01152 (v1), https://arxiv.org/abs/2305.01152.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.CloseInLoss
public import PaperLib.Statistics.LinearModel.FixedInterceptOLS

/-!
# Shared Definitions for Close-In Path Loss Modeling with Diffraction

Shared definitions and unfolding lemmas for `arXiv:2305.01152v1` recalled from
`PaperLib.InformationTheory.RadioPropagation.CloseInLoss` and
`PaperLib.Statistics.LinearModel.FixedInterceptOLS`.
-/

@[expose] public section

namespace Papers.arxiv_2305_01152

open PaperLib
open scoped Matrix

/-- Free-space path loss (dB) at `f` (Hz), `d₀` (m), and speed `c` (m/s). -/
noncomputable abbrev fspl (f d₀ c : ℝ) : ℝ := RadioPropagation.fsplDB c d₀ f

lemma fspl_def : fspl = fun f d₀ c : ℝ ↦ RadioPropagation.fsplDB c d₀ f := rfl

lemma fspl_apply (f d₀ c : ℝ) :
    fspl f d₀ c = 20 * Real.logb 10 (4 * Real.pi * f * d₀ / c) := by
  rw [fspl, RadioPropagation.fsplDB_def, RadioPropagation.amplitudeToDecibel_def]
  ring_nf

/-- General close-in (CI) path loss (dB), recalled from `RadioPropagation.ciPathLossGeneralDB`. -/
noncomputable def ciPathLossGeneral (f d₀ d c nCI χ : ℝ) : ℝ :=
  RadioPropagation.ciPathLossGeneralDB f d₀ d c nCI χ

lemma ciPathLossGeneral_def : ciPathLossGeneral = fun f d₀ d c nCI χ : ℝ ↦
    fspl f d₀ c + nCI * RadioPropagation.toDecibel (d / d₀) + χ :=
  RadioPropagation.ciPathLossGeneralDB_def

@[simp, grind =]
lemma ciPathLossGeneral_apply (f d₀ d c nCI χ : ℝ) : ciPathLossGeneral f d₀ d c nCI χ =
    fspl f d₀ c + nCI * 10 * Real.logb 10 (d / d₀) + χ := by
  rw [ciPathLossGeneral, RadioPropagation.ciPathLossGeneralDB_apply, RadioPropagation.toDecibel_def,
    mul_assoc]

/-- General CI path loss with diffraction `φ` (dB) and weight `α`. -/
noncomputable def ciPathLossGeneralDiff (f d₀ d c nCI α φ χ : ℝ) : ℝ :=
  RadioPropagation.ciPathLossGeneralDiffDB f d₀ d c nCI α φ χ

lemma ciPathLossGeneralDiff_def : ciPathLossGeneralDiff = fun f d₀ d c nCI α φ χ : ℝ ↦
    fspl f d₀ c + nCI * RadioPropagation.toDecibel (d / d₀) + α * φ + χ :=
  RadioPropagation.ciPathLossGeneralDiffDB_def

@[simp, grind =]
lemma ciPathLossGeneralDiff_apply (f d₀ d c nCI α φ χ : ℝ) :
    ciPathLossGeneralDiff f d₀ d c nCI α φ χ =
      fspl f d₀ c + nCI * 10 * Real.logb 10 (d / d₀) + α * φ + χ := by
  rw [ciPathLossGeneralDiff, RadioPropagation.ciPathLossGeneralDiffDB_apply,
    RadioPropagation.toDecibel_def, mul_assoc]

/-- Standard `1` GHz close-in free-space reference path loss constant (`32.4` dB) at `1` m. -/
abbrev ciBaselineConst : ℝ := RadioPropagation.ciBaselineConstDB

lemma ciBaselineConst_def : ciBaselineConst = 32.4 :=
  RadioPropagation.ciBaselineConstDB_def

/-- Frequency-dependent `1` m close-in reference intercept (dB) for `fc` in GHz. -/
noncomputable def ciBaseIntercept (fc : ℝ) : ℝ := RadioPropagation.ciBaseInterceptDB fc

lemma ciBaseIntercept_def : ciBaseIntercept = fun fc : ℝ ↦
    ciBaselineConst + RadioPropagation.amplitudeToDecibel fc :=
  RadioPropagation.ciBaseInterceptDB_def

@[simp, grind =]
lemma ciBaseIntercept_apply (fc : ℝ) :
    ciBaseIntercept fc = ciBaselineConst + 20 * Real.logb 10 fc := by
  rw [ciBaseIntercept, RadioPropagation.ciBaseInterceptDB_apply,
    RadioPropagation.amplitudeToDecibel_def]

/-- Close-in path loss (dB) at `fc` (GHz), `d` (m), PLE `nCI`, and shadow fading `χ` (dB). -/
noncomputable def ciPathLoss (fc d nCI χ : ℝ) : ℝ := RadioPropagation.ciPathLossDB fc d nCI χ

lemma ciPathLoss_def : ciPathLoss = fun fc d nCI χ : ℝ ↦
    ciBaseIntercept fc + nCI * RadioPropagation.toDecibel d + χ :=
  RadioPropagation.ciPathLossDB_def

@[simp, grind =]
lemma ciPathLoss_apply (fc d nCI χ : ℝ) :
    ciPathLoss fc d nCI χ = ciBaseIntercept fc + nCI * 10 * Real.logb 10 d + χ := by
  rw [ciPathLoss, RadioPropagation.ciPathLossDB_apply, ← ciBaseIntercept,
    RadioPropagation.toDecibel_def, mul_assoc]

/-- Close-in path loss with diffraction (dB) at `fc` (GHz), `d` (m), `nCI`, `α`, `φ`, and `χ`. -/
noncomputable def ciPathLossDiff (fc d nCI α φ χ : ℝ) : ℝ :=
  RadioPropagation.ciPathLossDiffDB fc d nCI α φ χ

lemma ciPathLossDiff_def : ciPathLossDiff = fun fc d nCI α φ χ : ℝ ↦
    ciBaseIntercept fc + nCI * RadioPropagation.toDecibel d + α * φ + χ :=
  RadioPropagation.ciPathLossDiffDB_def

@[simp, grind =]
lemma ciPathLossDiff_apply (fc d nCI α φ χ : ℝ) : ciPathLossDiff fc d nCI α φ χ =
    ciBaseIntercept fc + nCI * 10 * Real.logb 10 d + α * φ + χ := by
  rw [ciPathLossDiff, RadioPropagation.ciPathLossDiffDB_apply, ← ciBaseIntercept,
    RadioPropagation.toDecibel_def, mul_assoc]

/-- Excess path loss beyond `1` m in the close-in diffraction model. -/
noncomputable def excessPathLossDiff (d nCI α φ χ : ℝ) : ℝ :=
  RadioPropagation.ciExcessPathLossDiffDB d nCI α φ χ

@[simp, grind =]
lemma excessPathLossDiff_apply (d nCI α φ χ : ℝ) :
    excessPathLossDiff d nCI α φ χ = nCI * 10 * Real.logb 10 d + α * φ + χ := by
  rw [excessPathLossDiff, RadioPropagation.ciExcessPathLossDiffDB_apply,
    RadioPropagation.toDecibel_def, mul_assoc]

/-- Gaussian probability law of `ciPathLossGeneral` under shadow fading `χ ~ N(0, σ ^ 2)`. -/
noncomputable abbrev ciPathLossGeneralLaw (f d₀ d c nCI : ℝ) (σ : NNReal) :
    MeasureTheory.Measure ℝ := RadioPropagation.ciPathLossGeneralLaw f d₀ d c nCI σ

lemma ciPathLossGeneralLaw_def (f d₀ d c nCI : ℝ) (σ : NNReal) :
    ciPathLossGeneralLaw f d₀ d c nCI σ =
      ProbabilityTheory.gaussianReal (ciPathLossGeneral f d₀ d c nCI 0) (σ ^ 2) :=
  RadioPropagation.ciPathLossGeneralLaw_apply f d₀ d c nCI σ

/-- Gaussian probability law of `ciPathLoss` under shadow fading `χ ~ N(0, σ ^ 2)`. -/
noncomputable abbrev ciPathLossLaw (fc d nCI : ℝ) (σ : NNReal) : MeasureTheory.Measure ℝ :=
  RadioPropagation.ciPathLossLaw fc d nCI σ

lemma ciPathLossLaw_def (fc d nCI : ℝ) (σ : NNReal) : ciPathLossLaw fc d nCI σ =
    ProbabilityTheory.gaussianReal (ciPathLoss fc d nCI 0) (σ ^ 2) :=
  RadioPropagation.ciPathLossLaw_apply fc d nCI σ

/-- Gaussian probability law of `ciPathLossDiff` under shadow fading `χ ~ N(0, σ ^ 2)`. -/
noncomputable abbrev ciPathLossDiffLaw (fc d nCI α φ : ℝ) (σ : NNReal) :
    MeasureTheory.Measure ℝ := RadioPropagation.ciPathLossDiffLaw fc d nCI α φ σ

lemma ciPathLossDiffLaw_def (fc d nCI α φ : ℝ) (σ : NNReal) :
    ciPathLossDiffLaw fc d nCI α φ σ =
      ProbabilityTheory.gaussianReal (ciPathLossDiff fc d nCI α φ 0) (σ ^ 2) :=
  RadioPropagation.ciPathLossDiffLaw_apply fc d nCI α φ σ

/-- Logarithmic distance predictor `x₁ i = 10 * log₁₀ (d i)` in dB. -/
noncomputable def ciDesignDist {ι : Type*} (d : ι → ℝ) (i : ι) : ℝ :=
  RadioPropagation.toDecibel (d i)

@[simp, grind =]
lemma ciDesignDist_apply {ι : Type*} (d : ι → ℝ) (i : ι) :
    ciDesignDist d i = 10 * Real.logb 10 (d i) := RadioPropagation.toDecibel_def (d i)

/-- Close-in path loss model predicted vector `y i = A + B * x₁ i + C * x₂ i`. -/
def ciEstimatedVec {ι : Type*} (A B C : ℝ) (x₁ x₂ : ι → ℝ) (i : ι) : ℝ :=
  A + B * x₁ i + C * x₂ i

@[simp, grind =]
lemma ciEstimatedVec_apply {ι : Type*} (A B C : ℝ) (x₁ x₂ : ι → ℝ) (i : ι) :
    ciEstimatedVec A B C x₁ x₂ i = A + B * x₁ i + C * x₂ i := rfl

/-- Sum of squared errors for the close-in regression model with fixed intercept `A`. -/
def ciSSE {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) : ℝ :=
  ProbabilityTheory.fixedInterceptOlsTwoObjective (fun _ ↦ A) x₁ x₂ yHat B C

@[simp, grind =]
lemma ciSSE_apply {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    ciSSE A x₁ x₂ yHat B C = ∑ i : ι, (yHat i - ciEstimatedVec A B C x₁ x₂ i) ^ 2 := by
  rw [ciSSE, ProbabilityTheory.fixedInterceptOlsTwoObjective_apply]; rfl

/-- Mean squared error `J(B, C)` for the close-in regression model with fixed intercept `A`. -/
noncomputable def ciMSE {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) : ℝ :=
  ProbabilityTheory.fixedInterceptOlsTwoMSE (fun _ ↦ A) x₁ x₂ yHat B C

@[simp, grind =]
lemma ciMSE_apply {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (B C : ℝ) :
    ciMSE A x₁ x₂ yHat B C = ciSSE A x₁ x₂ yHat B C / (Fintype.card ι : ℝ) := by
  rw [ciMSE, ProbabilityTheory.fixedInterceptOlsTwoMSE_apply, ciSSE]

/-- Two-by-two Gram matrix of the close-in regression predictors `x₁` and `x₂`. -/
def ciGramMatrix {ι : Type*} [Fintype ι] (x₁ x₂ : ι → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ProbabilityTheory.gramMatrix (ProbabilityTheory.designMatrixTwo x₁ x₂)

lemma ciGramMatrix_def {ι : Type*} [Fintype ι] (x₁ x₂ : ι → ℝ) : ciGramMatrix x₁ x₂ =
    ProbabilityTheory.gramMatrix (ProbabilityTheory.designMatrixTwo x₁ x₂) := rfl

/-- Right-hand side vector of the close-in normal equations after subtracting `A`. -/
def ciNormalRhs {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) : Fin 2 → ℝ :=
  ![∑ i : ι, x₁ i * yHat i - ∑ i : ι, A * x₁ i,
    ∑ i : ι, x₂ i * yHat i - ∑ i : ι, A * x₂ i]

/-- Closed-form two-parameter least-squares estimator `(B_hat, C_hat)^T`. -/
noncomputable def ciLeastSquaresVec {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) :
    Fin 2 → ℝ := (ciGramMatrix x₁ x₂)⁻¹ *ᵥ ciNormalRhs A x₁ x₂ yHat

@[simp, grind =]
lemma ciLeastSquaresVec_apply {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) (j : Fin 2) :
    ciLeastSquaresVec A x₁ x₂ yHat j =
      ((ciGramMatrix x₁ x₂)⁻¹ *ᵥ ciNormalRhs A x₁ x₂ yHat) j := rfl

/-- Least-squares path loss exponent (PLE) estimate `B_hat`. -/
noncomputable def ciPleEstimate {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) : ℝ :=
  ciLeastSquaresVec A x₁ x₂ yHat 0

/-- Least-squares diffraction weight estimate `C_hat`. -/
noncomputable def ciAlphaEstimate {ι : Type*} [Fintype ι] (A : ℝ) (x₁ x₂ yHat : ι → ℝ) : ℝ :=
  ciLeastSquaresVec A x₁ x₂ yHat 1

/-- Closed-form single-parameter least-squares PLE estimate for fixed diffraction weight `α`. -/
noncomputable def ciFixedAlphaPleEstimate {ι : Type*} [Fintype ι]
    (A α : ℝ) (x₁ x₂ yHat : ι → ℝ) : ℝ :=
  ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate (fun _ ↦ A) α x₁ x₂ yHat

@[simp, grind =]
lemma ciFixedAlphaPleEstimate_apply {ι : Type*} [Fintype ι]
    (A α : ℝ) (x₁ x₂ yHat : ι → ℝ) : ciFixedAlphaPleEstimate A α x₁ x₂ yHat =
      (∑ i : ι, x₁ i * (yHat i - A - α * x₂ i)) / (∑ i : ι, x₁ i ^ 2) :=
  ProbabilityTheory.fixedInterceptOlsTwoFixedSecondEstimate_def (fun _ ↦ A) α x₁ x₂ yHat

/-- Receiver power after LNA amplification in dBm, recalled from `RadioPropagation.rxAfterLnaDBm`.
-/
abbrev rxAfterLnaDbm (txPowerDbm lnaGainDb pathLossDb : ℝ) : ℝ :=
  RadioPropagation.rxAfterLnaDBm txPowerDbm lnaGainDb pathLossDb

lemma rxAfterLnaDbm_apply (txPowerDbm lnaGainDb pathLossDb : ℝ) :
    rxAfterLnaDbm txPowerDbm lnaGainDb pathLossDb = txPowerDbm + lnaGainDb - pathLossDb :=
  RadioPropagation.rxAfterLnaDBm_apply txPowerDbm lnaGainDb pathLossDb

/-- Maximum measurable path loss budget in dB, recalled from
`RadioPropagation.maxMeasurablePathLossDB`. -/
abbrev maxMeasurablePathLossDb (txPowerDbm lnaGainDb effectiveRxDbm : ℝ) : ℝ :=
  RadioPropagation.maxMeasurablePathLossDB txPowerDbm lnaGainDb effectiveRxDbm

lemma maxMeasurablePathLossDb_apply (txPowerDbm lnaGainDb effectiveRxDbm : ℝ) :
    maxMeasurablePathLossDb txPowerDbm lnaGainDb effectiveRxDbm =
      txPowerDbm + lnaGainDb - effectiveRxDbm :=
  RadioPropagation.maxMeasurablePathLossDB_apply txPowerDbm lnaGainDb effectiveRxDbm

end Papers.arxiv_2305_01152
