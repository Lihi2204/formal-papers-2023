module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Non-Degenerate Intended-Domain Model and Analytical Performative Risk Examples

This module constructs an explicit non-degenerate intended-domain Markovian performative prediction
model jointly witnessing all standing regularity, mixing, total-variation, and `1`-Wasserstein
sensitivity assumptions of Haitong Liu, Qiang Li, and Hoi-To Wai, *Two-timescale Derivative Free
Optimization for Performative Prediction with Markovian Data* (`arXiv:2310.05792v1`), and proves
the closed-form performative risk identities, stationarity sets, and global minimizers for the
three analytical problem families in Section 5 under standard Lean axioms.

## Main declarations

* **Intended-domain model and joint assumption inhabitation**:
  `Papers.arxiv_2310_05792.intendedLoss`,
  `Papers.arxiv_2310_05792.intendedDistMap`,
  `Papers.arxiv_2310_05792.intendedKernel`,
  `Papers.arxiv_2310_05792.isSmoothPerfRisk_intended`,
  `Papers.arxiv_2310_05792.hasBoundedLoss_intended`,
  `Papers.arxiv_2310_05792.hasLipschitzLoss_intended`,
  `Papers.arxiv_2310_05792.hasLipschitzDistMap_intended`,
  `Papers.arxiv_2310_05792.hasWassersteinSensitivity_intended`,
  `Papers.arxiv_2310_05792.hasGeometricMixing_intended`,
  `Papers.arxiv_2310_05792.hasSmoothKernel_intended`,
  `Papers.arxiv_2310_05792.intendedDomain_model_satisfies_assumptions`,
  `Papers.arxiv_2310_05792.intendedDomain_model_satisfies_wasserstein_assumptions`.
* **Section 5.1 One-dimensional quartic performative risk**:
  `Papers.arxiv_2310_05792.quarticScalarLoss`,
  `Papers.arxiv_2310_05792.quarticScalarRisk`,
  `Papers.arxiv_2310_05792.quarticLoss`,
  `Papers.arxiv_2310_05792.quarticGaussianDist`,
  `Papers.arxiv_2310_05792.perfRisk_quarticLoss_of_mean`,
  `Papers.arxiv_2310_05792.perfRisk_quarticLoss_gaussian_apply`,
  `Papers.arxiv_2310_05792.stationarySet_quarticScalarRisk`,
  `Papers.arxiv_2310_05792.not_convexOn_quarticScalarRisk`,
  `Papers.arxiv_2310_05792.isMinOn_quarticScalarRisk`,
  `Papers.arxiv_2310_05792.quarticScalarRisk_eq_min_iff`.
* **Section 5.2 Multi-dimensional Markovian pricing**:
  `Papers.arxiv_2310_05792.pricingLoss`,
  `Papers.arxiv_2310_05792.pricingGaussianDist`,
  `Papers.arxiv_2310_05792.perfRisk_pricingLoss_of_mean`,
  `Papers.arxiv_2310_05792.perfRisk_pricingLoss_gaussian_apply`,
  `Papers.arxiv_2310_05792.isMinOn_perfRisk_pricingLoss_gaussian`,
  `Papers.arxiv_2310_05792.perfRisk_pricingLoss_gaussian_eq_min_iff`.
* **Section 5.3 Markovian performative linear regression**:
  `Papers.arxiv_2310_05792.regressionLoss`,
  `Papers.arxiv_2310_05792.regressionCondKernel`,
  `Papers.arxiv_2310_05792.regressionGaussianDist`,
  `Papers.arxiv_2310_05792.perfRisk_regressionLoss_of_moments`,
  `Papers.arxiv_2310_05792.perfRisk_regressionLoss_gaussian_apply`,
  `Papers.arxiv_2310_05792.perfRisk_regressionLoss_gaussian_le_display`,
  `Papers.arxiv_2310_05792.perfRisk_regressionLoss_gaussian_fin1_eq_display`,
  `Papers.arxiv_2310_05792.perfRisk_regressionLoss_gaussian_strict_lt_display_witness`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `main_results.tex`, Assumptions 3.1–3.5 (`\label{assu:Lip}`–`\label{assu:smooth_kernel}`), and
  `appendix.tex`, Assumptions E.1 and F.6:
  `intendedDomain_model_satisfies_assumptions`,
  `intendedDomain_model_satisfies_wasserstein_assumptions`,
  `hasWassersteinSensitivity_intended`.
* `numerical_experiments.tex`, lines 13–17 (*1-Dimensional Case: Quartic Loss*):
  `quarticLoss`, `quarticGaussianDist`, `perfRisk_quarticLoss_gaussian_apply`,
  `stationarySet_quarticScalarRisk`, `not_convexOn_quarticScalarRisk`, `isMinOn_quarticScalarRisk`.
* `numerical_experiments.tex`, lines 25–32 (*Higher Dimension Case: Markovian Pricing*):
  `pricingLoss`, `pricingGaussianDist`, `perfRisk_pricingLoss_gaussian_apply`,
  `isMinOn_perfRisk_pricingLoss_gaussian`.
* `numerical_experiments.tex`, lines 38–45 (*Markovian Performative Regression*):
  `regressionLoss`, `regressionGaussianDist`, `perfRisk_regressionLoss_of_moments`,
  `perfRisk_regressionLoss_gaussian_apply`.

## Formalization Notes

* In `numerical_experiments.tex` line 15, taking the expectation of
  `ℓ(θ; z) = (1 / 12) * z * θ * (3 * θ ^ 2 - 8 * θ - 48)` (line 14) under `Z ~ N(θ, σ²)` yields
  `(θ ^ 2 / 12) * (3 * θ ^ 2 - 8 * θ - 48)`, whose derivative `θ * (θ + 2) * (θ - 4)` vanishes at
  `{-2, 0, 4}` with unique global minimizer `θ = 4` (matching line 16), whereas the display in
  line 15 omits the factor `3` and writes `(θ ^ 2 / 12) * (θ ^ 2 - 8 * θ - 48)` (for which `θ = 4`
  is not stationary; see `deriv_quarticDisplayTypo_four_ne_zero`).
* In `numerical_experiments.tex` line 43, for `(X, Y)` with `X ~ N(0, σ₁² I)` and
  `Y | X ~ N(⟪X + κ • θ, θ₀⟫, σ₂²)` in dimension `d`, the exact mean squared prediction error is
  `σ₁ ^ 2 * ‖θ‖ ^ 2 + κ ^ 2 * ⟪θ, θ₀⟫ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ + σ₁ ^ 2 * ‖θ₀‖ ^ 2 + σ₂ ^ 2`
  (`perfRisk_regressionLoss_gaussian_apply`). The display formula in line 43 replaces
  `κ ^ 2 * ⟪θ, θ₀⟫ ^ 2` by its Cauchy–Schwarz upper bound `κ ^ 2 * ‖θ₀‖ ^ 2 * ‖θ‖ ^ 2`, which
  agrees for `d = 1` or collinear `θ, θ₀` (`perfRisk_regressionLoss_gaussian_fin1_eq_display`)
  but is strictly larger when `d ≥ 2`, `κ ≠ 0`, and `θ, θ₀` are nonzero orthogonal vectors
  (`perfRisk_regressionLoss_gaussian_strict_lt_display_witness`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization Performative
  ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Non-Degenerate Intended-Domain Model (Assumptions 3.1–3.5, E.1, and F.6) -/

section IntendedDomainModel

/-- Explicit bounded smooth loss `ℓ(θ; z) = cos(θ₀) + sin(z)` on `EuclideanSpace ℝ (Fin d) × ℝ`. -/
def intendedLoss (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ) : ℝ :=
  Real.cos (θ.ofLp 0) + Real.sin z

/-- Definitional unfolding of `intendedLoss`. -/
theorem intendedLoss_def (d : ℕ) [NeZero d] :
    intendedLoss d = fun θ z ↦ Real.cos (θ.ofLp 0) + Real.sin z := by rfl

/-- Evaluation formula for `intendedLoss`. -/
@[simp, grind =]
theorem intendedLoss_apply (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    intendedLoss d θ z = Real.cos (θ.ofLp 0) + Real.sin z := by rfl

/-- Smooth decision-dependent Bernoulli mixture weight `1 / 2 + (1 / 4) * sin(θ₀)`. -/
def intendedDistWeight (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 2 + (1 / 4) * Real.sin (θ.ofLp 0)

/-- Definitional unfolding of `intendedDistWeight`. -/
theorem intendedDistWeight_def (d : ℕ) [NeZero d] :
    intendedDistWeight d = fun θ ↦ 1 / 2 + (1 / 4) * Real.sin (θ.ofLp 0) := by rfl

/-- Evaluation formula for `intendedDistWeight`. -/
@[simp, grind =]
theorem intendedDistWeight_apply (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    intendedDistWeight d θ = 1 / 2 + (1 / 4) * Real.sin (θ.ofLp 0) := by rfl

private lemma intendedDistWeight_bounds (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    1 / 4 ≤ intendedDistWeight d θ ∧ intendedDistWeight d θ ≤ 3 / 4 := by
  have hs := Real.sin_mem_Icc (θ.ofLp 0)
  rw [intendedDistWeight_apply]
  constructor <;> linarith [hs.1, hs.2]

private lemma abs_intendedDistWeight_sub_le (d : ℕ) [NeZero d]
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |intendedDistWeight d θ₁ - intendedDistWeight d θ₂| ≤ (1 / 4) * ‖θ₁ - θ₂‖ := by
  rw [intendedDistWeight_apply, intendedDistWeight_apply,
    show (1 / 2 + (1 / 4) * Real.sin (θ₁.ofLp 0)) - (1 / 2 + (1 / 4) * Real.sin (θ₂.ofLp 0)) =
      (1 / 4) * (Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  refine mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans ?_) (by norm_num)
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) 0

/-- Decision-dependent stationary distribution map
`D(θ) = p(θ) δ₁ + (1 - p(θ)) δ₀` on `ℝ`, with `p(θ) = 1 / 2 + (1 / 4) * sin(θ₀)`. -/
def intendedDistMap (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  ENNReal.ofReal (intendedDistWeight d θ) • Measure.dirac 1 +
    ENNReal.ofReal (1 - intendedDistWeight d θ) • Measure.dirac 0

/-- Definitional unfolding of `intendedDistMap`. -/
theorem intendedDistMap_def (d : ℕ) [NeZero d] :
    intendedDistMap d = fun θ ↦
      ENNReal.ofReal (intendedDistWeight d θ) • Measure.dirac 1 +
        ENNReal.ofReal (1 - intendedDistWeight d θ) • Measure.dirac 0 := by rfl

/-- Evaluation formula for `intendedDistMap`. -/
@[simp, grind =]
theorem intendedDistMap_apply (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    intendedDistMap d θ =
      ENNReal.ofReal (intendedDistWeight d θ) • Measure.dirac 1 +
        ENNReal.ofReal (1 - intendedDistWeight d θ) • Measure.dirac 0 := by rfl

/-- Every `intendedDistMap d θ` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_intendedDistMap (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (intendedDistMap d θ) := by
  have hb := intendedDistWeight_bounds d θ
  refine ⟨?_⟩
  rw [intendedDistMap_apply, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith : 0 ≤ intendedDistWeight d θ) (by linarith),
    add_sub_cancel, ENNReal.ofReal_one]

private lemma measureReal_le_one_of_prob {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (A : Set Z) : μ.real A ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

/-- Expectation of any measurable observable `f : ℝ → ℝ` against `intendedDistMap d θ`. -/
theorem integral_intendedDistMap (d : ℕ) [NeZero d]
    (θ : EuclideanSpace ℝ (Fin d)) (f : ℝ → ℝ) :
    ∫ z, f z ∂(intendedDistMap d θ) =
      intendedDistWeight d θ * f 1 + (1 - intendedDistWeight d θ) * f 0 := by
  have hb := intendedDistWeight_bounds d θ
  have hi1 : Integrable f (ENNReal.ofReal (intendedDistWeight d θ) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (a := (1 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi0 : Integrable f (ENNReal.ofReal (1 - intendedDistWeight d θ) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (a := (0 : ℝ)) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [intendedDistMap_apply, integral_add_measure hi1 hi0,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]

/-- Lazy reset-mixture controlled Markov kernel `T(θ)(z, ·) = (1 / 2) δ_z + (1 / 2) D(θ)` on `ℝ`.
-/
def intendedKernel (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) : Kernel ℝ ℝ :=
  resetMixtureKernel (1 / 2) (intendedDistMap d θ)

/-- Definitional unfolding of `intendedKernel` in terms of `resetMixtureKernel`. -/
theorem intendedKernel_def (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    intendedKernel d θ = resetMixtureKernel (1 / 2) (intendedDistMap d θ) := by rfl

/-- Pointwise measure evaluation of `intendedKernel`. -/
@[simp, grind =]
theorem intendedKernel_apply (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    intendedKernel d θ z =
      ENNReal.ofReal (1 / 2) • Measure.dirac z +
        ENNReal.ofReal (1 / 2) • intendedDistMap d θ := by
  rw [intendedKernel_def, resetMixtureKernel_apply]
  norm_num

/-- Every `intendedKernel d θ` is a Markov kernel. -/
instance isMarkovKernel_intendedKernel (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (intendedKernel d θ) := by
  rw [intendedKernel_def]
  exact isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _

/-- Closed-form expression for the decoupled performative risk of
`(intendedLoss d, intendedDistMap d)`. -/
theorem decoupledPerfRisk_intended_apply (d : ℕ) [NeZero d]
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    decoupledPerfRisk (intendedLoss d) (intendedDistMap d) θ₁ θ₂ =
      Real.cos (θ₁.ofLp 0) + (1 / 2 + (1 / 4) * Real.sin (θ₂.ofLp 0)) * Real.sin 1 := by
  rw [decoupledPerfRisk_def, integral_intendedDistMap d θ₂ (intendedLoss d θ₁)]
  simp only [intendedLoss_apply, Real.sin_zero, add_zero, intendedDistWeight_apply]
  ring

/-- Closed-form expression for the performative risk of `(intendedLoss d, intendedDistMap d)`. -/
theorem perfRisk_intended_apply (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    perfRisk (intendedLoss d) (intendedDistMap d) θ =
      Real.cos (θ.ofLp 0) + (1 / 2 + (1 / 4) * Real.sin (θ.ofLp 0)) * Real.sin 1 := by
  rw [← decoupledPerfRisk_self, decoupledPerfRisk_intended_apply]

/-- Exact Fréchet gradient of `perfRisk (intendedLoss d) (intendedDistMap d)`. -/
theorem hasGradientAt_perfRisk_intended (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (perfRisk (intendedLoss d) (intendedDistMap d))
      ((-Real.sin (θ.ofLp 0) + (1 / 4) * Real.sin 1 * Real.cos (θ.ofLp 0)) •
        EuclideanSpace.single (0 : Fin d) (1 : ℝ)) θ := by
  let L0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.cos (L0 x))
      ((-Real.sin (θ.ofLp 0)) • L0) θ :=
    (Real.hasDerivAt_cos (L0 θ)).comp_hasFDerivAt θ L0.hasFDerivAt
  have hsin1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 + (1 / 4) * Real.sin t) * Real.sin 1)
      ((1 / 4) * Real.sin 1 * Real.cos (θ.ofLp 0)) (L0 θ) := by
    refine ((((Real.hasDerivAt_sin (L0 θ)).const_mul (1 / 4 : ℝ)).const_add
      (1 / 2 : ℝ)).mul_const (Real.sin 1)).congr_deriv ?_
    dsimp [L0]
    ring
  have hsin : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 + (1 / 4) * Real.sin (L0 x)) * Real.sin 1)
      (((1 / 4) * Real.sin 1 * Real.cos (θ.ofLp 0)) • L0) θ :=
    hsin1.comp_hasFDerivAt θ L0.hasFDerivAt
  have hsum : HasFDerivAt (perfRisk (intendedLoss d) (intendedDistMap d))
      (((-Real.sin (θ.ofLp 0)) • L0) +
        (((1 / 4) * Real.sin 1 * Real.cos (θ.ofLp 0)) • L0)) θ := by
    refine (hcos.add hsin).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    exact perfRisk_intended_apply d x
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [L0, toDual_apply_apply, EuclideanSpace.inner_single_left]
  ring

/-- Exact value of `gradient (perfRisk (intendedLoss d) (intendedDistMap d)) θ`. -/
theorem gradient_perfRisk_intended_apply (d : ℕ) [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    gradient (perfRisk (intendedLoss d) (intendedDistMap d)) θ =
      (-Real.sin (θ.ofLp 0) + (1 / 4) * Real.sin 1 * Real.cos (θ.ofLp 0)) •
        EuclideanSpace.single (0 : Fin d) (1 : ℝ) :=
  (hasGradientAt_perfRisk_intended d θ).gradient

/-- Smoothness (`IsSmoothPerfRisk`) holds for `(intendedLoss d, intendedDistMap d)` with
`L = 5 / 4 > 0`. -/
theorem isSmoothPerfRisk_intended (d : ℕ) [NeZero d] :
    IsSmoothPerfRisk (intendedLoss d) (intendedDistMap d) (5 / 4) := by
  rw [isSmoothPerfRisk_iff]
  refine ⟨by norm_num, fun θ ↦ (hasGradientAt_perfRisk_intended d θ).differentiableAt,
    fun θ₁ θ₂ ↦ ?_⟩
  rw [gradient_perfRisk_intended_apply d θ₁, gradient_perfRisk_intended_apply d θ₂, ← sub_smul,
    norm_smul, Real.norm_eq_abs]
  have he1 : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by simp
  rw [he1, mul_one]
  have h1 : |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)| ≤ |θ₁.ofLp 0 - θ₂.ofLp 0| :=
    Real.abs_sin_sub_sin_le _ _
  have h2 : |Real.cos (θ₁.ofLp 0) - Real.cos (θ₂.ofLp 0)| ≤ |θ₁.ofLp 0 - θ₂.ofLp 0| :=
    Real.abs_cos_sub_cos_le _ _
  have h3 : |θ₁.ofLp 0 - θ₂.ofLp 0| ≤ ‖θ₁ - θ₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) 0
  have hsin1 : |Real.sin 1| ≤ 1 := Real.abs_sin_le_one 1
  calc
    |(-Real.sin (θ₁.ofLp 0) + (1 / 4) * Real.sin 1 * Real.cos (θ₁.ofLp 0)) -
        (-Real.sin (θ₂.ofLp 0) + (1 / 4) * Real.sin 1 * Real.cos (θ₂.ofLp 0))|
        = |-(Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)) +
            (1 / 4) * Real.sin 1 * (Real.cos (θ₁.ofLp 0) - Real.cos (θ₂.ofLp 0))| := by
          congr 1; ring
    _ ≤ |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)| +
          (1 / 4) * |Real.sin 1| * |Real.cos (θ₁.ofLp 0) - Real.cos (θ₂.ofLp 0)| := by
          have := abs_add_le (-(Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)))
            ((1 / 4) * Real.sin 1 * (Real.cos (θ₁.ofLp 0) - Real.cos (θ₂.ofLp 0)))
          rwa [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at this
    _ ≤ |θ₁.ofLp 0 - θ₂.ofLp 0| + (1 / 4) * 1 * |θ₁.ofLp 0 - θ₂.ofLp 0| := by gcongr
    _ = (5 / 4) * |θ₁.ofLp 0 - θ₂.ofLp 0| := by ring
    _ ≤ (5 / 4) * ‖θ₁ - θ₂‖ := by gcongr

/-- Bounded loss (`HasBoundedLoss`) holds for `intendedLoss d` with `G = 2 > 0`. -/
theorem hasBoundedLoss_intended (d : ℕ) [NeZero d] : HasBoundedLoss (intendedLoss d) 2 := by
  refine HasBoundedLoss.of_continuous (by norm_num) ?_ ?_ ?_
  · intro z
    rw [show (fun θ ↦ intendedLoss d θ z) =
      fun θ : EuclideanSpace ℝ (Fin d) ↦ Real.cos ((EuclideanSpace.proj (0 : Fin d)) θ) +
        Real.sin z from funext fun θ ↦ intendedLoss_apply d θ z]
    exact (Real.continuous_cos.comp (EuclideanSpace.proj (0 : Fin d)).continuous).add
      continuous_const
  · intro θ
    rw [show intendedLoss d θ = fun z ↦ Real.cos (θ.ofLp 0) + Real.sin z from
      funext (intendedLoss_apply d θ)]
    exact (continuous_const.add Real.continuous_sin).measurable
  · intro θ z
    calc
      |intendedLoss d θ z| = |Real.cos (θ.ofLp 0) + Real.sin z| := by rw [intendedLoss_apply]
      _ ≤ |Real.cos (θ.ofLp 0)| + |Real.sin z| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num

/-- Parameterwise Lipschitz loss (`HasLipschitzLoss`) holds for `intendedLoss d` with `L₀ = 1`. -/
theorem hasLipschitzLoss_intended (d : ℕ) [NeZero d] : HasLipschitzLoss (intendedLoss d) 1 := by
  rw [hasLipschitzLoss_iff]
  refine ⟨by norm_num, fun θ₁ θ₂ z ↦ ?_⟩
  rw [intendedLoss_apply, intendedLoss_apply, show Real.cos (θ₁.ofLp 0) + Real.sin z -
    (Real.cos (θ₂.ofLp 0) + Real.sin z) = Real.cos (θ₁.ofLp 0) - Real.cos (θ₂.ofLp 0) by ring,
    one_mul]
  exact (Real.abs_cos_sub_cos_le _ _).trans
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ₁ - θ₂) 0)

/-- Total-variation sensitivity (`HasLipschitzDistMap`) holds for `intendedDistMap d` with
`L₁ = 1 / 4 > 0`. -/
theorem hasLipschitzDistMap_intended (d : ℕ) [NeZero d] :
    HasLipschitzDistMap (intendedDistMap d) (1 / 4) := by
  rw [hasLipschitzDistMap_iff]
  refine ⟨by norm_num, fun θ₁ θ₂ ↦ ?_⟩
  refine (probTvDist_le_iff (intendedDistMap d θ₁) (intendedDistMap d θ₂)).mpr fun A _ ↦ ?_
  have hreal (θ : EuclideanSpace ℝ (Fin d)) :
      (intendedDistMap d θ).real A =
        intendedDistWeight d θ * (Measure.dirac (1 : ℝ)).real A +
          (1 - intendedDistWeight d θ) * (Measure.dirac (0 : ℝ)).real A := by
    have hb := intendedDistWeight_bounds d θ
    have h1top : ENNReal.ofReal (intendedDistWeight d θ) * (Measure.dirac (1 : ℝ)) A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
    have h0top : ENNReal.ofReal (1 - intendedDistWeight d θ) * (Measure.dirac (0 : ℝ)) A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
    rw [intendedDistMap_apply, measureReal_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_add h1top h0top,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith), ← measureReal_def, ← measureReal_def]
  rw [hreal θ₁, hreal θ₂,
    show (intendedDistWeight d θ₁ * (Measure.dirac (1 : ℝ)).real A +
        (1 - intendedDistWeight d θ₁) * (Measure.dirac (0 : ℝ)).real A) -
      (intendedDistWeight d θ₂ * (Measure.dirac (1 : ℝ)).real A +
        (1 - intendedDistWeight d θ₂) * (Measure.dirac (0 : ℝ)).real A) =
      (intendedDistWeight d θ₁ - intendedDistWeight d θ₂) *
        ((Measure.dirac (1 : ℝ)).real A - (Measure.dirac (0 : ℝ)).real A) by ring,
    abs_mul]
  have hind : |(Measure.dirac (1 : ℝ)).real A - (Measure.dirac (0 : ℝ)).real A| ≤ 1 := by
    have h1a : 0 ≤ (Measure.dirac (1 : ℝ)).real A := measureReal_nonneg
    have h1b : (Measure.dirac (1 : ℝ)).real A ≤ 1 := measureReal_le_one_of_prob _ A
    have h0a : 0 ≤ (Measure.dirac (0 : ℝ)).real A := measureReal_nonneg
    have h0b : (Measure.dirac (0 : ℝ)).real A ≤ 1 := measureReal_le_one_of_prob _ A
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_mul_of_nonneg_left hind (abs_nonneg _)).trans
    (by simpa using abs_intendedDistWeight_sub_le d θ₁ θ₂)

/-- `1`-Wasserstein sensitivity (`IsEpsilonSensitive`) holds for `intendedDistMap d` with
`ε = 1 / 4`. -/
theorem isEpsilonSensitive_intendedDistMap (d : ℕ) [NeZero d] :
    IsEpsilonSensitive (intendedDistMap d) (1 / 4) := by
  rw [isEpsilonSensitive_iff]
  refine ⟨by norm_num, fun θ₁ θ₂ ↦ ?_⟩
  have hfm (θ : EuclideanSpace ℝ (Fin d)) : HasFiniteMoment 1 (intendedDistMap d θ) := by
    let ν0 : Measure ℝ := ENNReal.ofReal (1 - intendedDistWeight d θ) • Measure.dirac 0
    have : IsFiniteMeasure ν0 := ⟨by
      dsimp [ν0]
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top⟩
    rw [intendedDistMap_apply]
    exact ((hasFiniteMoment_dirac 1 (1 : ℝ)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hasFiniteMoment_dirac 1 (0 : ℝ)).smul_measure ENNReal.ofReal_ne_top)
  rw [wassersteinEDist_one_eq_iSup (hfm θ₁) (hfm θ₂)]
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_intendedDistMap d θ₁ f, integral_intendedDistMap d θ₂ f,
    show (intendedDistWeight d θ₁ * f 1 + (1 - intendedDistWeight d θ₁) * f 0) -
      (intendedDistWeight d θ₂ * f 1 + (1 - intendedDistWeight d θ₂) * f 0) =
      (intendedDistWeight d θ₁ - intendedDistWeight d θ₂) * (f 1 - f 0) by ring]
  have hf10 : |f 1 - f 0| ≤ 1 := by
    have := hf.dist_le_mul (1 : ℝ) 0
    simpa [Real.dist_eq] using this
  calc
    (intendedDistWeight d θ₁ - intendedDistWeight d θ₂) * (f 1 - f 0)
        ≤ |(intendedDistWeight d θ₁ - intendedDistWeight d θ₂) * (f 1 - f 0)| := le_abs_self _
    _ = |intendedDistWeight d θ₁ - intendedDistWeight d θ₂| * |f 1 - f 0| := abs_mul _ _
    _ ≤ ((1 / 4) * ‖θ₁ - θ₂‖) * 1 :=
        mul_le_mul (abs_intendedDistWeight_sub_le d θ₁ θ₂) hf10 (abs_nonneg _)
          (mul_nonneg (by norm_num) (norm_nonneg _))
    _ = (1 / 4) * dist θ₁ θ₂ := by rw [dist_eq_norm]; ring

/-- Alternative `1`-Wasserstein sensitivity (`HasWassersteinSensitivity`) holds for
`(intendedLoss d, intendedDistMap d)` with `L₀ = 1` and `L₁ = 1 / 4`. -/
theorem hasWassersteinSensitivity_intended (d : ℕ) [NeZero d] :
    HasWassersteinSensitivity (intendedLoss d) (intendedDistMap d) 1 (1 / 4) := by
  rw [hasWassersteinSensitivity_iff]
  refine ⟨⟨by norm_num, fun θ z z' ↦ ?_⟩, isEpsilonSensitive_intendedDistMap d⟩
  rw [intendedLoss_apply, intendedLoss_apply,
    show (Real.cos (θ.ofLp 0) + Real.sin z) - (Real.cos (θ.ofLp 0) + Real.sin z') =
      Real.sin z - Real.sin z' by ring,
    one_mul, Real.dist_eq]
  exact Real.abs_sin_sub_sin_le z z'

/-- Geometric Markov mixing (`HasGeometricMixing`) holds for `(intendedKernel d, intendedDistMap d)`
with `ρ = 1 / 2 ∈ (0, 1)` and `M = 1 > 0`. -/
theorem hasGeometricMixing_intended (d : ℕ) [NeZero d] :
    HasGeometricMixing (intendedKernel d) (intendedDistMap d) (1 / 2) 1 := by
  rw [hasGeometricMixing_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, fun θ ↦ ?_, fun θ k z ↦ ?_⟩
  · rw [intendedKernel_def]
    exact invariant_resetMixtureKernel (ε := 1 / 2) (by norm_num) (by norm_num) _
  · have hinv : (intendedKernel d θ).Invariant (intendedDistMap d θ) := by
      rw [intendedKernel_def]
      exact invariant_resetMixtureKernel (ε := 1 / 2) (by norm_num) (by norm_num) _
    have hdoeb : IsDoeblinMinorized (intendedKernel d θ) (1 / 2) (intendedDistMap d θ) := by
      rw [intendedKernel_def]
      exact isDoeblinMinorized_resetMixtureKernel (ε := 1 / 2) (by norm_num) _
    have htv := hdoeb.tvDist_pow_comp_invariant_le (μ := Measure.dirac z) hinv k
    have hbind : ((intendedKernel d θ ^ k : Kernel ℝ ℝ) ∘ₘ Measure.dirac z) =
        (intendedKernel d θ ^ k) z :=
      Measure.dirac_bind (intendedKernel d θ ^ k).measurable z
    rw [hbind] at htv
    rw [probTvDist_eq_div_two]
    have htv_le : tvDist (Measure.dirac z) (intendedDistMap d θ) ≤ 2 := by
      have h1 : probTvDist (Measure.dirac z) (intendedDistMap d θ) ≤ 1 := probTvDist_le_one _ _
      rw [probTvDist_eq_div_two] at h1
      linarith
    calc
      tvDist ((intendedKernel d θ ^ k) z) (intendedDistMap d θ) / 2
          ≤ ((1 - 1 / 2) ^ k * tvDist (Measure.dirac z) (intendedDistMap d θ)) / 2 := by gcongr
      _ ≤ ((1 - 1 / 2) ^ k * 2) / 2 := by gcongr
      _ = 1 * (1 / 2) ^ k := by norm_num

/-- Smooth controlled Markov transition kernel (`HasSmoothKernel`) holds for `intendedKernel d`
with `L₂ = 1 / 8 > 0`. -/
theorem hasSmoothKernel_intended (d : ℕ) [NeZero d] :
    HasSmoothKernel (intendedKernel d) (1 / 8) := by
  have hDist := hasLipschitzDistMap_intended d
  rw [hasSmoothKernel_iff]
  refine ⟨by norm_num, fun θ₁ θ₂ z ↦ ?_⟩
  refine (probTvDist_le_iff (intendedKernel d θ₁ z) (intendedKernel d θ₂ z)).mpr fun A hA ↦ ?_
  have hreal (θ : EuclideanSpace ℝ (Fin d)) :
      (intendedKernel d θ z).real A =
        (1 / 2 : ℝ) * (Measure.dirac z).real A +
          (1 / 2 : ℝ) * (intendedDistMap d θ).real A := by
    have h1top : ENNReal.ofReal (1 / 2 : ℝ) * (Measure.dirac z) A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
    have h2top : ENNReal.ofReal (1 / 2 : ℝ) * (intendedDistMap d θ) A ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)
    rw [intendedKernel_apply, measureReal_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_add h1top h2top,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ← measureReal_def, ← measureReal_def]
  rw [hreal θ₁, hreal θ₂,
    show ((1 / 2 : ℝ) * (Measure.dirac z).real A + (1 / 2 : ℝ) * (intendedDistMap d θ₁).real A) -
      ((1 / 2 : ℝ) * (Measure.dirac z).real A + (1 / 2 : ℝ) * (intendedDistMap d θ₂).real A) =
      (1 / 2 : ℝ) * ((intendedDistMap d θ₁).real A - (intendedDistMap d θ₂).real A) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * |(intendedDistMap d θ₁).real A - (intendedDistMap d θ₂).real A|
        ≤ (1 / 2 : ℝ) * probTvDist (intendedDistMap d θ₁) (intendedDistMap d θ₂) := by
          gcongr; exact abs_measureReal_sub_le_probTvDist _ _ hA
    _ ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ‖θ₁ - θ₂‖) := by gcongr; exact hDist.probTvDist_le θ₁ θ₂
    _ = (1 / 8 : ℝ) * ‖θ₁ - θ₂‖ := by ring

/-- Non-stationarity at `θ = 0` for `perfRisk (intendedLoss d) (intendedDistMap d)`. -/
theorem gradient_perfRisk_intended_zero_ne_zero (d : ℕ) [NeZero d] :
    gradient (perfRisk (intendedLoss d) (intendedDistMap d)) 0 ≠ 0 := by
  intro hzero
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp 0) hzero
  rw [gradient_perfRisk_intended_apply] at h0
  simp only [PiLp.zero_apply, Real.sin_zero, neg_zero, Real.cos_zero, mul_one, zero_add,
    PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul] at h0
  have hsin1 : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  linarith

/-- Genuine non-convexity of `perfRisk (intendedLoss d) (intendedDistMap d)`. -/
theorem not_convexOn_perfRisk_intended (d : ℕ) [NeZero d] :
    ¬ ConvexOn ℝ univ (perfRisk (intendedLoss d) (intendedDistMap d)) := by
  intro hconv
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
  have hmid : (1 / 2 : ℝ) • ((-Real.pi) • e0) + (1 / 2 : ℝ) • (Real.pi • e0) = 0 := by
    rw [smul_smul, smul_smul, ← add_smul]
    norm_num
  have hjen := hconv.2 (mem_univ ((-Real.pi) • e0)) (mem_univ (Real.pi • e0))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid, perfRisk_intended_apply, perfRisk_intended_apply, perfRisk_intended_apply] at hjen
  simp only [e0, PiLp.zero_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.cos_pi, Real.sin_neg,
    Real.sin_pi, mul_zero, add_zero, neg_zero] at hjen
  linarith

/-- Genuine performativity: `intendedDistMap d` is non-constant in `θ`. -/
theorem intendedDistMap_ne_witness (d : ℕ) [NeZero d] :
    intendedDistMap d 0 ≠
      intendedDistMap d ((Real.pi / 2) • EuclideanSpace.single (0 : Fin d) (1 : ℝ)) := by
  intro heq
  have h1 := congrArg (fun μ : Measure ℝ ↦ ∫ z, z ∂μ) heq
  rw [integral_intendedDistMap d _ (fun z ↦ z),
    integral_intendedDistMap d _ (fun z ↦ z)] at h1
  simp only [mul_one, mul_zero, add_zero, intendedDistWeight_apply, PiLp.zero_apply,
    PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, Real.sin_zero,
    Real.sin_pi_div_two] at h1
  norm_num at h1

/-- **Joint intended-domain non-vacuity of total-variation Assumptions 3.1–3.5 and E.1**: for every
dimension `d ≥ 1`, `(intendedLoss d, intendedDistMap d, intendedKernel d)` jointly satisfies all
standing smoothness, boundedness, TV-sensitivity, geometric mixing, kernel-smoothness, and
loss-Lipschitzness assumptions with strictly positive constants, non-zero gradient, and non-convex
performative risk. -/
theorem intendedDomain_model_satisfies_assumptions (d : ℕ) [NeZero d] :
    ∃ (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin d) → Measure ℝ)
      (T : EuclideanSpace ℝ (Fin d) → Kernel ℝ ℝ)
      (L G L₁ ρ M L₂ L₀ : ℝ),
      (∀ θ, IsProbabilityMeasure (D θ)) ∧
      (∀ θ z, IsProbabilityMeasure (T θ z)) ∧
      0 < L ∧ IsSmoothPerfRisk ℓ D L ∧
      0 < G ∧ HasBoundedLoss ℓ G ∧
      0 < L₁ ∧ HasLipschitzDistMap D L₁ ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < M ∧ HasGeometricMixing T D ρ M ∧
      0 < L₂ ∧ HasSmoothKernel T L₂ ∧
      0 < L₀ ∧ HasLipschitzLoss ℓ L₀ ∧
      ¬ ConvexOn ℝ univ (perfRisk ℓ D) ∧
      (∃ θ, gradient (perfRisk ℓ D) θ ≠ 0) := by
  refine ⟨intendedLoss d, intendedDistMap d, intendedKernel d,
    5 / 4, 2, 1 / 4, 1 / 2, 1, 1 / 8, 1, ?_⟩
  refine ⟨isProbabilityMeasure_intendedDistMap d, fun θ z ↦ ?_,
    by norm_num, isSmoothPerfRisk_intended d,
    by norm_num, hasBoundedLoss_intended d,
    by norm_num, hasLipschitzDistMap_intended d,
    by norm_num, by norm_num, by norm_num, hasGeometricMixing_intended d,
    by norm_num, hasSmoothKernel_intended d,
    by norm_num, hasLipschitzLoss_intended d,
    not_convexOn_perfRisk_intended d,
    ⟨0, gradient_perfRisk_intended_zero_ne_zero d⟩⟩
  exact (isMarkovKernel_intendedKernel d θ).isProbabilityMeasure z

/-- **Joint intended-domain non-vacuity under `1`-Wasserstein sensitivity**: for every dimension
`d ≥ 1`, `(intendedLoss d, intendedDistMap d, intendedKernel d)` jointly satisfies
`IsSmoothPerfRisk`, `HasBoundedLoss`, `HasWassersteinSensitivity`, `HasGeometricMixing`, and
`HasSmoothKernel` with strictly positive constants, non-convex performative risk, and non-zero
gradient. -/
theorem intendedDomain_model_satisfies_wasserstein_assumptions (d : ℕ) [NeZero d] :
    ∃ (ℓ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
      (D : EuclideanSpace ℝ (Fin d) → Measure ℝ)
      (T : EuclideanSpace ℝ (Fin d) → Kernel ℝ ℝ)
      (L G L₀ L₁ ρ M L₂ : ℝ),
      (∀ θ, IsProbabilityMeasure (D θ)) ∧
      (∀ θ z, IsProbabilityMeasure (T θ z)) ∧
      0 < L ∧ IsSmoothPerfRisk ℓ D L ∧
      0 < G ∧ HasBoundedLoss ℓ G ∧
      0 < L₀ ∧ 0 < L₁ ∧ HasWassersteinSensitivity ℓ D L₀ L₁ ∧
      0 < ρ ∧ ρ < 1 ∧ 0 < M ∧ HasGeometricMixing T D ρ M ∧
      0 < L₂ ∧ HasSmoothKernel T L₂ ∧
      ¬ ConvexOn ℝ univ (perfRisk ℓ D) ∧
      (∃ θ, gradient (perfRisk ℓ D) θ ≠ 0) := by
  refine ⟨intendedLoss d, intendedDistMap d, intendedKernel d,
    5 / 4, 2, 1, 1 / 4, 1 / 2, 1, 1 / 8, ?_⟩
  refine ⟨isProbabilityMeasure_intendedDistMap d, fun θ z ↦ ?_,
    by norm_num, isSmoothPerfRisk_intended d,
    by norm_num, hasBoundedLoss_intended d,
    by norm_num, by norm_num, hasWassersteinSensitivity_intended d,
    by norm_num, by norm_num, by norm_num, hasGeometricMixing_intended d,
    by norm_num, hasSmoothKernel_intended d,
    not_convexOn_perfRisk_intended d,
    ⟨0, gradient_perfRisk_intended_zero_ne_zero d⟩⟩
  exact (isMarkovKernel_intendedKernel d θ).isProbabilityMeasure z

end IntendedDomainModel

/-! ### 2. Section 5.1 Analytical Example: 1D Quartic Performative Risk -/

section QuarticExample

/-- Scalar polynomial loss `ℓ(θ; z) = (1 / 12) * z * θ * (3 * θ ^ 2 - 8 * θ - 48)` on `ℝ × ℝ`. -/
def quarticScalarLoss (θ z : ℝ) : ℝ :=
  (1 / 12) * z * θ * (3 * θ ^ 2 - 8 * θ - 48)

/-- Definitional unfolding of `quarticScalarLoss`. -/
theorem quarticScalarLoss_def :
    quarticScalarLoss = fun θ z ↦ (1 / 12) * z * θ * (3 * θ ^ 2 - 8 * θ - 48) := by rfl

/-- Evaluation formula for `quarticScalarLoss`. -/
@[simp, grind =]
theorem quarticScalarLoss_apply (θ z : ℝ) :
    quarticScalarLoss θ z = (1 / 12) * z * θ * (3 * θ ^ 2 - 8 * θ - 48) := by rfl

/-- Exact scalar quartic performative risk polynomial
`𝓛(θ) = (θ ^ 2 / 12) * (3 * θ ^ 2 - 8 * θ - 48)`. -/
def quarticScalarRisk (θ : ℝ) : ℝ :=
  (θ ^ 2 / 12) * (3 * θ ^ 2 - 8 * θ - 48)

/-- Definitional unfolding of `quarticScalarRisk`. -/
theorem quarticScalarRisk_def :
    quarticScalarRisk = fun θ ↦ (θ ^ 2 / 12) * (3 * θ ^ 2 - 8 * θ - 48) := by rfl

/-- Evaluation formula for `quarticScalarRisk`. -/
@[simp, grind =]
theorem quarticScalarRisk_apply (θ : ℝ) :
    quarticScalarRisk θ = (θ ^ 2 / 12) * (3 * θ ^ 2 - 8 * θ - 48) := by rfl

/-- One-dimensional Euclidean quartic loss lifted to `EuclideanSpace ℝ (Fin 1) × ℝ`. -/
def quarticLoss (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  quarticScalarLoss (θ.ofLp 0) z

/-- Definitional unfolding of `quarticLoss`. -/
theorem quarticLoss_def :
    quarticLoss = fun θ z ↦ quarticScalarLoss (θ.ofLp 0) z := by rfl

/-- Evaluation formula for `quarticLoss`. -/
@[simp, grind =]
theorem quarticLoss_apply (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    quarticLoss θ z =
      (1 / 12) * z * (θ.ofLp 0) * (3 * (θ.ofLp 0) ^ 2 - 8 * (θ.ofLp 0) - 48) := by rfl

/-- Stationary Gaussian distribution map `Π_θ = N(θ₀, σ²)` on `ℝ` for the 1D quartic AR(1)
process. -/
def quarticGaussianDist (σ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin 1)) : Measure ℝ :=
  gaussianReal (θ.ofLp 0) (σ ^ 2)

/-- Definitional unfolding of `quarticGaussianDist`. -/
theorem quarticGaussianDist_def (σ : ℝ≥0) :
    quarticGaussianDist σ = fun θ ↦ gaussianReal (θ.ofLp 0) (σ ^ 2) := by rfl

/-- Evaluation formula for `quarticGaussianDist`. -/
@[simp, grind =]
theorem quarticGaussianDist_apply (σ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin 1)) :
    quarticGaussianDist σ θ = gaussianReal (θ.ofLp 0) (σ ^ 2) := by rfl

/-- Every `quarticGaussianDist σ θ` is a probability measure. -/
instance isProbabilityMeasure_quarticGaussianDist (σ : ℝ≥0)
    (θ : EuclideanSpace ℝ (Fin 1)) : IsProbabilityMeasure (quarticGaussianDist σ θ) := by
  rw [quarticGaussianDist_apply]
  infer_instance

/-- **Closed-form expectation of `quarticLoss` for any mean-`θ` distribution map**: whenever
`∫ z, z ∂(D θ) = θ.ofLp 0`, `perfRisk quarticLoss D θ = quarticScalarRisk (θ.ofLp 0)`. -/
theorem perfRisk_quarticLoss_of_mean {D : EuclideanSpace ℝ (Fin 1) → Measure ℝ}
    (θ : EuclideanSpace ℝ (Fin 1)) (hmean : ∫ z, z ∂(D θ) = θ.ofLp 0) :
    perfRisk quarticLoss D θ = quarticScalarRisk (θ.ofLp 0) := by
  set t := θ.ofLp 0
  have hfun : (fun z : ℝ ↦ quarticLoss θ z) =
      fun z : ℝ ↦ ((1 / 12) * t * (3 * t ^ 2 - 8 * t - 48)) * z := by
    ext z
    simp only [quarticLoss_apply, t]
    ring
  rw [perfRisk_def, hfun, integral_const_mul, hmean, quarticScalarRisk_apply]
  ring

/-- **Closed-form quartic performative risk under `Π_θ = N(θ, σ²)`**. -/
theorem perfRisk_quarticLoss_gaussian_apply (σ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin 1)) :
    perfRisk quarticLoss (quarticGaussianDist σ) θ =
      ((θ.ofLp 0) ^ 2 / 12) * (3 * (θ.ofLp 0) ^ 2 - 8 * (θ.ofLp 0) - 48) := by
  rw [perfRisk_quarticLoss_of_mean θ, quarticScalarRisk_apply]
  rw [quarticGaussianDist_apply]
  exact integral_id_gaussianReal

/-- Exact derivative `quarticScalarRisk'(θ) = θ * (θ + 2) * (θ - 4)`. -/
theorem hasDerivAt_quarticScalarRisk (θ : ℝ) :
    HasDerivAt quarticScalarRisk (θ * (θ + 2) * (θ - 4)) θ := by
  have hd4 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * t ^ 4)
      ((1 / 4 : ℝ) * ((4 : ℕ) * θ ^ (4 - 1))) θ :=
    (hasDerivAt_pow 4 θ).const_mul (1 / 4 : ℝ)
  have hd3 : HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * t ^ 3)
      ((2 / 3 : ℝ) * ((3 : ℕ) * θ ^ (3 - 1))) θ :=
    (hasDerivAt_pow 3 θ).const_mul (2 / 3 : ℝ)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (4 : ℝ) * t ^ 2)
      ((4 : ℝ) * ((2 : ℕ) * θ ^ (2 - 1))) θ :=
    (hasDerivAt_pow 2 θ).const_mul (4 : ℝ)
  refine (((hd4.sub hd3).sub hd2).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)
  · push_cast; ring
  · change quarticScalarRisk t = (1 / 4 : ℝ) * t ^ 4 - (2 / 3 : ℝ) * t ^ 3 - 4 * t ^ 2
    rw [quarticScalarRisk_apply]
    ring

/-- Pointwise formula for `deriv quarticScalarRisk`. -/
@[simp]
theorem deriv_quarticScalarRisk (θ : ℝ) :
    deriv quarticScalarRisk θ = θ * (θ + 2) * (θ - 4) :=
  (hasDerivAt_quarticScalarRisk θ).deriv

/-- **Stationary point set of the 1D quartic performative risk**:
`{θ : ℝ | deriv quarticScalarRisk θ = 0} = {-2, 0, 4}`. -/
theorem stationarySet_quarticScalarRisk :
    {θ : ℝ | deriv quarticScalarRisk θ = 0} = {-2, 0, 4} := by
  ext θ
  change deriv quarticScalarRisk θ = 0 ↔ θ ∈ ({-2, 0, 4} : Set ℝ)
  simp only [deriv_quarticScalarRisk, mul_eq_zero, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ((rfl | h2) | h4)
    · right; left; rfl
    · left; linarith
    · right; right; linarith
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Discrepancy witness for the display typo `(θ ^ 2 / 12) * (θ ^ 2 - 8 * θ - 48)`: at `θ = 4`,
its derivative is `-128 / 3 ≠ 0`, so `θ = 4` is not stationary for the unscaled polynomial. -/
theorem deriv_quarticDisplayTypo_four_ne_zero :
    deriv (fun θ : ℝ ↦ (θ ^ 2 / 12) * (θ ^ 2 - 8 * θ - 48)) 4 ≠ 0 := by
  have hd : HasDerivAt (fun θ : ℝ ↦ (θ ^ 2 / 12) * (θ ^ 2 - 8 * θ - 48))
      (-128 / 3 : ℝ) 4 := by
    refine (((((hasDerivAt_pow 4 (4 : ℝ)).const_mul (1 / 12 : ℝ)).sub
      ((hasDerivAt_pow 3 (4 : ℝ)).const_mul (2 / 3 : ℝ))).sub
      ((hasDerivAt_pow 2 (4 : ℝ)).const_mul (4 : ℝ))).congr_deriv (by norm_num)
      ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    change (t ^ 2 / 12) * (t ^ 2 - 8 * t - 48) =
      (1 / 12 : ℝ) * t ^ 4 - (2 / 3 : ℝ) * t ^ 3 - 4 * t ^ 2
    ring
  rw [hd.deriv]
  norm_num

/-- **Non-convexity of the 1D quartic performative risk**. -/
theorem not_convexOn_quarticScalarRisk : ¬ ConvexOn ℝ univ quarticScalarRisk := by
  intro hconv
  have hjen := hconv.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hmid] at hjen
  norm_num [quarticScalarRisk_apply] at hjen

/-- Exact sum-of-squares excess risk decomposition around `θ_PO = 4`:
`quarticScalarRisk θ - quarticScalarRisk 4 = (θ - 4) ^ 2 * ((θ + 8 / 3) ^ 2 / 4 + 8 / 9)`. -/
theorem quarticScalarRisk_sub_four (θ : ℝ) :
    quarticScalarRisk θ - quarticScalarRisk 4 =
      (θ - 4) ^ 2 * ((θ + 8 / 3) ^ 2 / 4 + 8 / 9) := by
  rw [quarticScalarRisk_apply, quarticScalarRisk_apply]
  ring

/-- **Global optimality of `θ_PO = 4` for `quarticScalarRisk`**. -/
theorem isMinOn_quarticScalarRisk : IsMinOn quarticScalarRisk univ 4 := by
  intro θ _
  change quarticScalarRisk 4 ≤ quarticScalarRisk θ
  have hdiff := quarticScalarRisk_sub_four θ
  have hpos : 0 ≤ (θ - 4) ^ 2 * ((θ + 8 / 3) ^ 2 / 4 + 8 / 9) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- **Uniqueness of the global minimizer `θ_PO = 4` for `quarticScalarRisk`**. -/
theorem quarticScalarRisk_eq_min_iff (θ : ℝ) :
    quarticScalarRisk θ = quarticScalarRisk 4 ↔ θ = 4 := by
  constructor
  · intro heq
    have hdiff := quarticScalarRisk_sub_four θ
    rw [heq, sub_self] at hdiff
    have hpos : 0 < (θ + 8 / 3) ^ 2 / 4 + 8 / 9 := by positivity
    have hsq : (θ - 4) ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_right hpos.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  · rintro rfl; rfl

/-- Global optimality of `EuclideanSpace.single 0 4` for
`perfRisk quarticLoss (quarticGaussianDist σ)`. -/
theorem isMinOn_perfRisk_quarticLoss_gaussian (σ : ℝ≥0) :
    IsMinOn (perfRisk quarticLoss (quarticGaussianDist σ)) univ
      (EuclideanSpace.single (0 : Fin 1) (4 : ℝ)) := by
  intro θ _
  change perfRisk quarticLoss (quarticGaussianDist σ)
    (EuclideanSpace.single (0 : Fin 1) (4 : ℝ)) ≤
    perfRisk quarticLoss (quarticGaussianDist σ) θ
  rw [perfRisk_quarticLoss_gaussian_apply, perfRisk_quarticLoss_gaussian_apply]
  have h4 : (EuclideanSpace.single (0 : Fin 1) (4 : ℝ)).ofLp 0 = 4 := by simp
  rw [h4, ← quarticScalarRisk_apply, ← quarticScalarRisk_apply]
  exact isMinOn_quarticScalarRisk (mem_univ (θ.ofLp 0))

end QuarticExample

/-! ### 3. Section 5.2 Analytical Example: Multi-Dimensional Markovian Pricing -/

section PricingExample

/-- Negative-revenue pricing loss `ℓ(θ; z) = -⟪θ, z⟫` on `EuclideanSpace ℝ (Fin d)`. -/
def pricingLoss {d : ℕ} (θ z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -⟪θ, z⟫

/-- Definitional unfolding of `pricingLoss`. -/
theorem pricingLoss_def {d : ℕ} :
    pricingLoss (d := d) = fun θ z ↦ -⟪θ, z⟫ := by rfl

/-- Evaluation formula for `pricingLoss`. -/
@[simp, grind =]
theorem pricingLoss_apply {d : ℕ} (θ z : EuclideanSpace ℝ (Fin d)) :
    pricingLoss θ z = -⟪θ, z⟫ := by rfl

/-- Stationary Gaussian demand distribution `Π_θ = N(μ₀ - κ • θ, σ² I)` on
`EuclideanSpace ℝ (Fin d)` for Markovian pricing. -/
def pricingGaussianDist {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d)) (κ σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (μ₀ - κ • θ) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `pricingGaussianDist`. -/
theorem pricingGaussianDist_def {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d)) (κ σ : ℝ) :
    pricingGaussianDist μ₀ κ σ =
      fun θ ↦
        multivariateGaussian (μ₀ - κ • θ) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Evaluation formula for `pricingGaussianDist`. -/
@[simp, grind =]
theorem pricingGaussianDist_apply {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d)) (κ σ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    pricingGaussianDist μ₀ κ σ θ =
      multivariateGaussian (μ₀ - κ • θ) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Every `pricingGaussianDist μ₀ κ σ θ` is a probability measure. -/
instance isProbabilityMeasure_pricingGaussianDist {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d))
    (κ σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (pricingGaussianDist μ₀ κ σ θ) := by
  rw [pricingGaussianDist_apply]
  infer_instance

/-- **Closed-form pricing performative risk for any demand law with mean `μ₀ - κ • θ`**:
`perfRisk pricingLoss D θ = κ * ‖θ‖ ^ 2 - ⟪θ, μ₀⟫`. -/
theorem perfRisk_pricingLoss_of_mean {d : ℕ}
    {D : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))}
    {μ₀ : EuclideanSpace ℝ (Fin d)} {κ : ℝ} (θ : EuclideanSpace ℝ (Fin d))
    (hint : Integrable id (D θ)) (hmean : ∫ z, z ∂(D θ) = μ₀ - κ • θ) :
    perfRisk pricingLoss D θ = κ * ‖θ‖ ^ 2 - ⟪θ, μ₀⟫ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := -(innerSL ℝ θ)
  have hfun : (fun z ↦ pricingLoss θ z) = fun z ↦ L (id z) := by
    ext z; simp [L, pricingLoss_apply]
  rw [perfRisk_def, hfun, L.integral_comp_comm hint]
  simp only [L, id_eq, hmean, neg_apply, innerSL_apply_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- **Closed-form Markovian pricing performative risk under `Π_θ = N(μ₀ - κ • θ, σ² I)`**. -/
theorem perfRisk_pricingLoss_gaussian_apply {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d))
    (κ σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    perfRisk pricingLoss (pricingGaussianDist μ₀ κ σ) θ = κ * ‖θ‖ ^ 2 - ⟪θ, μ₀⟫ := by
  refine perfRisk_pricingLoss_of_mean θ ?_ ?_
  · rw [pricingGaussianDist_apply]; exact IsGaussian.integrable_id
  · rw [pricingGaussianDist_apply]; exact integral_id_multivariateGaussian

/-- Completion-of-squares identity around the performative optimal price
`θ_PO = (1 / (2 * κ)) • μ₀`. -/
theorem pricingRisk_sub_opt {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ : κ ≠ 0)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (κ * ‖θ‖ ^ 2 - ⟪θ, μ₀⟫) -
        (κ * ‖(1 / (2 * κ)) • μ₀‖ ^ 2 - ⟪(1 / (2 * κ)) • μ₀, μ₀⟫) =
      κ * ‖θ - (1 / (2 * κ)) • μ₀‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hκ]
  ring

/-- **Global optimality of `θ_PO = (1 / (2 * κ)) • μ₀` for Markovian pricing** when `0 < κ`. -/
theorem isMinOn_perfRisk_pricingLoss_gaussian {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d))
    {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) :
    IsMinOn (perfRisk pricingLoss (pricingGaussianDist μ₀ κ σ)) univ ((1 / (2 * κ)) • μ₀) := by
  intro θ _
  change perfRisk pricingLoss (pricingGaussianDist μ₀ κ σ) ((1 / (2 * κ)) • μ₀) ≤
    perfRisk pricingLoss (pricingGaussianDist μ₀ κ σ) θ
  rw [perfRisk_pricingLoss_gaussian_apply, perfRisk_pricingLoss_gaussian_apply]
  have hdiff := pricingRisk_sub_opt μ₀ hκ.ne' θ
  have hpos : 0 ≤ κ * ‖θ - (1 / (2 * κ)) • μ₀‖ ^ 2 := mul_nonneg hκ.le (sq_nonneg _)
  linarith

/-- **Uniqueness of the performative optimal price `θ_PO = (1 / (2 * κ)) • μ₀`** when `0 < κ`. -/
theorem perfRisk_pricingLoss_gaussian_eq_min_iff {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d))
    {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    perfRisk pricingLoss (pricingGaussianDist μ₀ κ σ) θ =
        perfRisk pricingLoss (pricingGaussianDist μ₀ κ σ) ((1 / (2 * κ)) • μ₀) ↔
      θ = (1 / (2 * κ)) • μ₀ := by
  rw [perfRisk_pricingLoss_gaussian_apply, perfRisk_pricingLoss_gaussian_apply]
  constructor
  · intro heq
    have hdiff := pricingRisk_sub_opt μ₀ hκ.ne' θ
    rw [heq, sub_self] at hdiff
    have hsq : ‖θ - (1 / (2 * κ)) • μ₀‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left hκ.ne'
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl; rfl

end PricingExample

/-! ### 4. Section 5.3 Analytical Example: Markovian Performative Regression -/

section RegressionExample

/-- Quadratic prediction loss `ℓ(θ; x, y) = (⟪x, θ⟫ - y) ^ 2` on
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
def regressionLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (⟪p.1, θ⟫ - p.2) ^ 2

/-- Definitional unfolding of `regressionLoss`. -/
theorem regressionLoss_def {d : ℕ} :
    regressionLoss (d := d) = fun θ p ↦ (⟪p.1, θ⟫ - p.2) ^ 2 := by rfl

/-- Evaluation formula for `regressionLoss`. -/
@[simp, grind =]
theorem regressionLoss_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    regressionLoss θ p = (⟪p.1, θ⟫ - p.2) ^ 2 := by rfl

/-- Conditional response Gaussian kernel `Y | X = x ~ N(⟪x + κ • θ, θ₀⟫, σ₂²)` on
`EuclideanSpace ℝ (Fin d) → ℝ`. -/
def regressionCondKernel {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (κ : ℝ) (σ₂ : ℝ≥0)
    (θ : EuclideanSpace ℝ (Fin d)) : Kernel (EuclideanSpace ℝ (Fin d)) ℝ where
  toFun x := gaussianReal ⟪x + κ • θ, θ₀⟫ (σ₂ ^ 2)
  measurable' := measurable_gaussianReal.comp
    ((((continuous_id.add continuous_const).inner continuous_const).measurable).prodMk
      measurable_const)

/-- Evaluation formula for `regressionCondKernel`. -/
@[simp, grind =]
theorem regressionCondKernel_apply {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (κ : ℝ) (σ₂ : ℝ≥0)
    (θ x : EuclideanSpace ℝ (Fin d)) :
    regressionCondKernel θ₀ κ σ₂ θ x = gaussianReal ⟪x + κ • θ, θ₀⟫ (σ₂ ^ 2) := by rfl

/-- Every `regressionCondKernel θ₀ κ σ₂ θ` is a Markov kernel. -/
instance isMarkovKernel_regressionCondKernel {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (κ : ℝ)
    (σ₂ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (regressionCondKernel θ₀ κ σ₂ θ) :=
  ⟨fun x ↦ by rw [regressionCondKernel_apply]; infer_instance⟩

/-- Joint decision-dependent stationary distribution `(X, Y) ~ Π_θ` on
`EuclideanSpace ℝ (Fin d) × ℝ` with `X ~ N(0, σ₁² I)` and
`Y | X = x ~ N(⟪x + κ • θ, θ₀⟫, σ₂²)`. -/
def regressionGaussianDist {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (κ σ₁ : ℝ) (σ₂ : ℝ≥0)
    (θ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d) × ℝ) :=
  multivariateGaussian 0 ((σ₁ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ⊗ₘ
    regressionCondKernel θ₀ κ σ₂ θ

/-- Definitional unfolding of `regressionGaussianDist`. -/
theorem regressionGaussianDist_def {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (κ σ₁ : ℝ)
    (σ₂ : ℝ≥0) :
    regressionGaussianDist θ₀ κ σ₁ σ₂ = fun θ ↦
      multivariateGaussian 0 ((σ₁ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ⊗ₘ
        regressionCondKernel θ₀ κ σ₂ θ := by rfl

/-- Evaluation formula for `regressionGaussianDist`. -/
@[simp, grind =]
theorem regressionGaussianDist_apply {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) (κ σ₁ : ℝ)
    (σ₂ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin d)) :
    regressionGaussianDist θ₀ κ σ₁ σ₂ θ =
      multivariateGaussian 0 ((σ₁ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ⊗ₘ
        regressionCondKernel θ₀ κ σ₂ θ := by rfl

/-- Every `regressionGaussianDist θ₀ κ σ₁ σ₂ θ` is a probability measure. -/
instance isProbabilityMeasure_regressionGaussianDist {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d))
    (κ σ₁ : ℝ) (σ₂ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (regressionGaussianDist θ₀ κ σ₁ σ₂ θ) := by
  rw [regressionGaussianDist_apply]
  infer_instance

/-- **Moment-based closed-form mean squared prediction error**: for any joint probability law
`D θ` on `EuclideanSpace ℝ (Fin d) × ℝ` with square-integrable marginals, zero feature mean
`𝔼[X] = 0`, isotropic feature second moment `𝔼[⟪X, v⟫²] = σ₁² ‖v‖²`, and residual
`W = Y - ⟪X + κ • θ, θ₀⟫` satisfying `𝔼[W] = 0`, `𝔼[⟪X, v⟫ W] = 0`, and `𝔼[W²] = σ₂²`,
`perfRisk regressionLoss D θ = σ₁² ‖θ‖² + κ² ⟪θ, θ₀⟫² - 2 σ₁² ⟪θ, θ₀⟫ + σ₁² ‖θ₀‖² + σ₂²`. -/
theorem perfRisk_regressionLoss_of_moments {d : ℕ}
    {D : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {θ₀ : EuclideanSpace ℝ (Fin d)} {κ σ₁ σ₂ : ℝ} (θ : EuclideanSpace ℝ (Fin d))
    [IsProbabilityMeasure (D θ)]
    (hX_lp : MemLp Prod.fst 2 (D θ)) (hY_lp : MemLp Prod.snd 2 (D θ))
    (hX_mean : ∫ p, p.1 ∂(D θ) = 0)
    (hX_cov : ∀ v : EuclideanSpace ℝ (Fin d), ∫ p, ⟪p.1, v⟫ ^ 2 ∂(D θ) = σ₁ ^ 2 * ‖v‖ ^ 2)
    (hW_mean : ∫ p, (p.2 - ⟪p.1 + κ • θ, θ₀⟫) ∂(D θ) = 0)
    (hXW_uncorr : ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ p, ⟪p.1, v⟫ * (p.2 - ⟪p.1 + κ • θ, θ₀⟫) ∂(D θ) = 0)
    (hW_var : ∫ p, (p.2 - ⟪p.1 + κ • θ, θ₀⟫) ^ 2 ∂(D θ) = σ₂ ^ 2) :
    perfRisk regressionLoss D θ =
      σ₁ ^ 2 * ‖θ‖ ^ 2 + κ ^ 2 * ⟪θ, θ₀⟫ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ +
        σ₁ ^ 2 * ‖θ₀‖ ^ 2 + σ₂ ^ 2 := by
  let v := θ - θ₀
  let c := κ * ⟪θ, θ₀⟫
  let A : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ ⟪p.1, v⟫
  let W : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun p ↦ p.2 - ⟪p.1 + κ • θ, θ₀⟫
  have hA_lp : MemLp A 2 (D θ) := by
    have heq : A = fun p ↦ (innerSL ℝ v) (Prod.fst p) := by ext p; simp [A, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ v).comp_memLp' hX_lp
  have hX0_lp : MemLp (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, θ₀⟫) 2 (D θ) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪p.1, θ₀⟫) =
        fun p ↦ (innerSL ℝ θ₀) (Prod.fst p) := by ext p; simp [real_inner_comm]
    rw [heq]
    exact (innerSL ℝ θ₀).comp_memLp' hX_lp
  have hW_lp : MemLp W 2 (D θ) := by
    have heq : W = fun p ↦ (p.2 - ⟪p.1, θ₀⟫) - c := by
      ext p; simp [W, c, inner_add_left, real_inner_smul_left]; ring
    rw [heq]
    exact (hY_lp.sub hX0_lp).sub (memLp_const c)
  have hA_mean : ∫ p, A p ∂(D θ) = 0 := by
    have heq : A = fun p ↦ (innerSL ℝ v) (Prod.fst p) := by ext p; simp [A, real_inner_comm]
    rw [heq, (innerSL ℝ v).integral_comp_comm (hX_lp.integrable one_le_two), hX_mean, map_zero]
  have hiA2 : Integrable (fun p ↦ A p ^ 2) (D θ) := hA_lp.integrable_sq
  have hiW2 : Integrable (fun p ↦ W p ^ 2) (D θ) := hW_lp.integrable_sq
  have hiA1 : Integrable (fun p ↦ -2 * c * A p) (D θ) :=
    (hA_lp.integrable one_le_two).const_mul (-2 * c)
  have hiW1 : Integrable (fun p ↦ 2 * c * W p) (D θ) :=
    (hW_lp.integrable one_le_two).const_mul (2 * c)
  have hiAW : Integrable (fun p ↦ 2 * (A p * W p)) (D θ) :=
    ((hA_lp.integrable_mul hW_lp).const_mul 2).congr (Eventually.of_forall fun p ↦ rfl)
  have hloss_eq : (fun p ↦ regressionLoss θ p) =
      fun p ↦ (((A p ^ 2 + W p ^ 2) + c ^ 2) + (-2 * c * A p + 2 * c * W p)) -
        2 * (A p * W p) := by
    ext p
    have hlin : ⟪p.1, θ⟫ - p.2 = A p - c - W p := by
      simp only [A, W, v, c, inner_sub_right, inner_add_left, real_inner_smul_left]
      ring
    rw [regressionLoss_apply, hlin]
    ring
  rw [perfRisk_def, hloss_eq]
  have hs_const : Integrable (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ c ^ 2) (D θ) :=
    integrable_const _
  have hi12 : Integrable (fun p ↦ A p ^ 2 + W p ^ 2) (D θ) := hiA2.add hiW2
  have hi12c : Integrable (fun p ↦ (A p ^ 2 + W p ^ 2) + c ^ 2) (D θ) := hi12.add hs_const
  have hi34 : Integrable (fun p ↦ -2 * c * A p + 2 * c * W p) (D θ) := hiA1.add hiW1
  calc
    ∫ p, (((A p ^ 2 + W p ^ 2) + c ^ 2) + (-2 * c * A p + 2 * c * W p)) -
        2 * (A p * W p) ∂(D θ)
        = (∫ p, (((A p ^ 2 + W p ^ 2) + c ^ 2) + (-2 * c * A p + 2 * c * W p)) ∂(D θ)) -
            ∫ p, 2 * (A p * W p) ∂(D θ) :=
          integral_sub (hi12c.add hi34) hiAW
    _ = ((∫ p, ((A p ^ 2 + W p ^ 2) + c ^ 2) ∂(D θ)) +
          ∫ p, (-2 * c * A p + 2 * c * W p) ∂(D θ)) -
          2 * ∫ p, A p * W p ∂(D θ) := by
          rw [integral_add hi12c hi34, integral_const_mul]
    _ = (((∫ p, (A p ^ 2 + W p ^ 2) ∂(D θ)) + ∫ _, c ^ 2 ∂(D θ)) +
          ((∫ p, -2 * c * A p ∂(D θ)) + ∫ p, 2 * c * W p ∂(D θ))) -
          2 * ∫ p, A p * W p ∂(D θ) := by
          rw [integral_add hi12 hs_const, integral_add hiA1 hiW1]
    _ = (((∫ p, A p ^ 2 ∂(D θ)) + ∫ p, W p ^ 2 ∂(D θ)) + c ^ 2) +
          (-2 * c * (∫ p, A p ∂(D θ)) + 2 * c * (∫ p, W p ∂(D θ))) -
          2 * ∫ p, A p * W p ∂(D θ) := by
          rw [integral_add hiA2 hiW2, integral_const, probReal_univ, one_smul,
            integral_const_mul, integral_const_mul]
    _ = (σ₁ ^ 2 * ‖v‖ ^ 2 + σ₂ ^ 2 + c ^ 2) + (-2 * c * 0 + 2 * c * 0) - 2 * 0 := by
          rw [show (∫ p, A p ^ 2 ∂(D θ)) = σ₁ ^ 2 * ‖v‖ ^ 2 from hX_cov v,
            show (∫ p, W p ^ 2 ∂(D θ)) = σ₂ ^ 2 from hW_var,
            hA_mean,
            show (∫ p, W p ∂(D θ)) = 0 from hW_mean,
            show (∫ p, A p * W p ∂(D θ)) = 0 from hXW_uncorr v]
    _ = σ₁ ^ 2 * ‖θ‖ ^ 2 + κ ^ 2 * ⟪θ, θ₀⟫ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ +
          σ₁ ^ 2 * ‖θ₀‖ ^ 2 + σ₂ ^ 2 := by
          simp only [v, c, norm_sub_sq_real, mul_pow]
          ring

private lemma integral_sub_sq_gaussianReal (a m : ℝ) (v : ℝ≥0) :
    ∫ y, (a - y) ^ 2 ∂(gaussianReal m v) = (v : ℝ) + (a - m) ^ 2 := by
  have hlp : MemLp (fun y : ℝ ↦ y) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have h1 : Integrable (fun y : ℝ ↦ (y - m) ^ 2) (gaussianReal m v) :=
    (hlp.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun y : ℝ ↦ -2 * (a - m) * (y - m)) (gaussianReal m v) :=
    ((hlp.integrable one_le_two).sub (integrable_const m)).const_mul (-2 * (a - m))
  have h12 : Integrable (fun y : ℝ ↦ (y - m) ^ 2 + -2 * (a - m) * (y - m)) (gaussianReal m v) :=
    h1.add h2
  have h2_int : ∫ y, -2 * (a - m) * (y - m) ∂(gaussianReal m v) = 0 := by
    rw [integral_const_mul, integral_sub (hlp.integrable one_le_two) (integrable_const m),
      integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hfun : (fun y : ℝ ↦ (a - y) ^ 2) =
      fun y ↦ ((y - m) ^ 2 + -2 * (a - m) * (y - m)) + (a - m) ^ 2 := by
    ext y; ring
  have hvar : ∫ y, (y - m) ^ 2 ∂(gaussianReal m v) = (v : ℝ) := by
    have hv := variance_fun_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral hlp.aemeasurable] at hv
    change ∫ y, (y - ∫ x, x ∂(gaussianReal m v)) ^ 2 ∂(gaussianReal m v) = (v : ℝ) at hv
    rwa [integral_id_gaussianReal] at hv
  rw [hfun, integral_add h12 (integrable_const _), integral_add h1 h2,
    hvar, h2_int, integral_const, probReal_univ, one_smul, add_zero]

private lemma integral_inner_sq_multivariateGaussian_zero {d : ℕ} (σ₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪x, v⟫ ^ 2 ∂(multivariateGaussian 0 ((σ₁ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      σ₁ ^ 2 * ‖v‖ ^ 2 := by
  let S : Matrix (Fin d) (Fin d) ℝ := (σ₁ ^ 2) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ₁)
  have hlp : MemLp id 2 (multivariateGaussian 0 S) := IsGaussian.memLp_two_id
  have hcov1 := covarianceBilin_apply hlp v v
  rw [integral_id_multivariateGaussian'] at hcov1
  have hcov2 := covarianceBilin_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hS v v
  have hmul : S.mulVec v.ofLp = fun i ↦ σ₁ ^ 2 * v.ofLp i := by
    ext i
    simp [S, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hdot : v.ofLp ⬝ᵥ S.mulVec v.ofLp = σ₁ ^ 2 * ‖v‖ ^ 2 := by
    rw [hmul, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Finset.mul_sum, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hint_eq : (∫ z, ⟪v, z - 0⟫ * ⟪v, z - 0⟫ ∂(multivariateGaussian 0 S)) =
      ∫ x, ⟪x, v⟫ ^ 2 ∂(multivariateGaussian 0 S) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [sub_zero, real_inner_comm v x, sq]
  exact hint_eq.symm.trans (hcov1.symm.trans (hcov2.trans hdot))

/-- **Exact closed-form performative risk for Gaussian Markovian performative regression**:
for all dimensions `d`,
`perfRisk regressionLoss (regressionGaussianDist θ₀ κ σ₁ σ₂) θ =
  σ₁ ^ 2 * ‖θ‖ ^ 2 + κ ^ 2 * ⟪θ, θ₀⟫ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ + σ₁ ^ 2 * ‖θ₀‖ ^ 2 + σ₂ ^ 2`. -/
theorem perfRisk_regressionLoss_gaussian_apply {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d))
    (κ σ₁ : ℝ) (σ₂ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin d)) :
    perfRisk regressionLoss (regressionGaussianDist θ₀ κ σ₁ σ₂) θ =
      σ₁ ^ 2 * ‖θ‖ ^ 2 + κ ^ 2 * ⟪θ, θ₀⟫ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ +
        σ₁ ^ 2 * ‖θ₀‖ ^ 2 + (σ₂ : ℝ) ^ 2 := by
  let μX := multivariateGaussian 0 ((σ₁ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  let η := regressionCondKernel θ₀ κ σ₂ θ
  let v := θ - θ₀
  let c := κ * ⟪θ, θ₀⟫
  have hX_lp : MemLp id 2 μX := IsGaussian.memLp_two_id
  have hv_lp : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫) 2 μX := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫) = fun x ↦ (innerSL ℝ v) (id x) := by
      ext x; simp [real_inner_comm]
    rw [heq]
    exact (innerSL ℝ v).comp_memLp' hX_lp
  have hinner_val (x : EuclideanSpace ℝ (Fin d)) :
      ∫ y, regressionLoss θ (x, y) ∂(η x) =
        ((σ₂ : ℝ) ^ 2) + (⟪x, v⟫ - c) ^ 2 := by
    rw [regressionCondKernel_apply]
    simp only [regressionLoss_apply]
    have h1 := integral_sub_sq_gaussianReal ⟪x, θ⟫ ⟪x + κ • θ, θ₀⟫ (σ₂ ^ 2)
    have hsub : ⟪x, θ⟫ - ⟪x + κ • θ, θ₀⟫ = ⟪x, v⟫ - c := by
      simp only [v, c, inner_sub_right, inner_add_left, real_inner_smul_left]
      ring
    rw [hsub] at h1
    simpa [NNReal.coe_pow] using h1
  have hinner_int (x : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun y ↦ regressionLoss θ (x, y)) (η x) := by
    rw [regressionCondKernel_apply]
    have hlp : MemLp (fun y : ℝ ↦ y) 2 (gaussianReal ⟪x + κ • θ, θ₀⟫ (σ₂ ^ 2)) :=
      memLp_id_gaussianReal 2
    have heq : (fun y ↦ regressionLoss θ (x, y)) = fun y ↦ (y - ⟪x, θ⟫) ^ 2 := by
      ext y; simp [regressionLoss_apply]; ring
    rw [heq]
    exact (hlp.sub (memLp_const _)).integrable_sq
  have houter_int : Integrable (fun x ↦ ((σ₂ : ℝ) ^ 2) + (⟪x, v⟫ - c) ^ 2) μX :=
    (integrable_const _).add ((hv_lp.sub (memLp_const c)).integrable_sq)
  have hint_joint : Integrable (regressionLoss θ) (μX ⊗ₘ η) := by
    have hcont : Continuous (regressionLoss θ) := by
      change Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (⟪p.1, θ⟫ - p.2) ^ 2)
      exact ((continuous_fst.inner continuous_const).sub continuous_snd).pow 2
    rw [Measure.integrable_compProd_iff hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hinner_int, ?_⟩
    have hnorm_eq : (fun x ↦ ∫ y, ‖regressionLoss θ (x, y)‖ ∂(η x)) =
        fun x ↦ ((σ₂ : ℝ) ^ 2) + (⟪x, v⟫ - c) ^ 2 := by
      ext x
      have hnn : (fun y ↦ ‖regressionLoss θ (x, y)‖) = fun y ↦ regressionLoss θ (x, y) := by
        ext y; exact Real.norm_of_nonneg (sq_nonneg _)
      rw [hnn, hinner_val x]
    rwa [hnorm_eq]
  rw [perfRisk_def, regressionGaussianDist_apply, Measure.integral_compProd hint_joint]
  simp_rw [hinner_val]
  have hexpand : (fun x ↦ ((σ₂ : ℝ) ^ 2) + (⟪x, v⟫ - c) ^ 2) =
      fun x ↦ (((σ₂ : ℝ) ^ 2 + c ^ 2) + ⟪x, v⟫ ^ 2) + (-2 * c * ⟪x, v⟫) := by
    ext x; ring
  have hv1_int : Integrable (fun x ↦ -2 * c * ⟪x, v⟫) μX :=
    (hv_lp.integrable one_le_two).const_mul (-2 * c)
  have hc2_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((σ₂ : ℝ) ^ 2 + c ^ 2) + ⟪x, v⟫ ^ 2) μX :=
    (integrable_const _).add hv_lp.integrable_sq
  have hv_mean : ∫ x, ⟪x, v⟫ ∂μX = 0 := by
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫) = fun x ↦ (innerSL ℝ v) (id x) := by
      ext x; simp [real_inner_comm]
    rw [heq, (innerSL ℝ v).integral_comp_comm IsGaussian.integrable_id]
    dsimp [μX, id]
    rw [integral_id_multivariateGaussian, inner_zero_right]
  rw [hexpand, integral_add hc2_int hv1_int,
    integral_add (integrable_const _) hv_lp.integrable_sq,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_inner_sq_multivariateGaussian_zero σ₁ v, hv_mean]
  simp only [v, c, norm_sub_sq_real, mul_pow]
  ring

/-- **Cauchy–Schwarz upper bound recovering the Section 5.3 display formula** across all
dimensions `d`:
`perfRisk regressionLoss (regressionGaussianDist θ₀ κ σ₁ σ₂) θ ≤
  (σ₁ ^ 2 + κ ^ 2 * ‖θ₀‖ ^ 2) * ‖θ‖ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ + σ₁ ^ 2 * ‖θ₀‖ ^ 2 + σ₂ ^ 2`. -/
theorem perfRisk_regressionLoss_gaussian_le_display {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d))
    (κ σ₁ : ℝ) (σ₂ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin d)) :
    perfRisk regressionLoss (regressionGaussianDist θ₀ κ σ₁ σ₂) θ ≤
      (σ₁ ^ 2 + κ ^ 2 * ‖θ₀‖ ^ 2) * ‖θ‖ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ +
        σ₁ ^ 2 * ‖θ₀‖ ^ 2 + (σ₂ : ℝ) ^ 2 := by
  rw [perfRisk_regressionLoss_gaussian_apply]
  have hcs : ⟪θ, θ₀⟫ ^ 2 ≤ ‖θ‖ ^ 2 * ‖θ₀‖ ^ 2 := by
    rw [← sq_abs ⟪θ, θ₀⟫, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm θ θ₀) 2
  nlinarith [sq_nonneg κ]

/-- **Exact agreement with the Section 5.3 display formula in dimension `d = 1`**. -/
theorem perfRisk_regressionLoss_gaussian_fin1_eq_display
    (θ₀ : EuclideanSpace ℝ (Fin 1)) (κ σ₁ : ℝ) (σ₂ : ℝ≥0) (θ : EuclideanSpace ℝ (Fin 1)) :
    perfRisk regressionLoss (regressionGaussianDist θ₀ κ σ₁ σ₂) θ =
      (σ₁ ^ 2 + κ ^ 2 * ‖θ₀‖ ^ 2) * ‖θ‖ ^ 2 - 2 * σ₁ ^ 2 * ⟪θ, θ₀⟫ +
        σ₁ ^ 2 * ‖θ₀‖ ^ 2 + (σ₂ : ℝ) ^ 2 := by
  rw [perfRisk_regressionLoss_gaussian_apply]
  have h1d : ⟪θ, θ₀⟫ ^ 2 = ‖θ₀‖ ^ 2 * ‖θ‖ ^ 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq, dotProduct,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [h1d]
  ring

/-- **Strict gap counterexample in dimension `d = 2`**: when `θ₀ = e₀` and `θ = e₁` are orthogonal
unit vectors and `κ = σ₁ = σ₂ = 1`, the true performative regression risk equals `3`, strictly less
than the value `4` predicted by `(σ₁² + κ² ‖θ₀‖²) ‖θ‖² - 2 σ₁² ⟪θ, θ₀⟫ + σ₁² ‖θ₀‖² + σ₂²`. -/
theorem perfRisk_regressionLoss_gaussian_strict_lt_display_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    perfRisk regressionLoss (regressionGaussianDist θ₀ 1 1 1) θ = 3 ∧
      perfRisk regressionLoss (regressionGaussianDist θ₀ 1 1 1) θ <
        (1 ^ 2 + 1 ^ 2 * ‖θ₀‖ ^ 2) * ‖θ‖ ^ 2 - 2 * 1 ^ 2 * ⟪θ, θ₀⟫ +
          1 ^ 2 * ‖θ₀‖ ^ 2 + (1 : ℝ) ^ 2 := by
  dsimp only
  let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let θ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hn0 : ‖θ₀‖ = 1 := by simp [θ₀]
  have hn1 : ‖θ‖ = 1 := by simp [θ]
  have horth : ⟪θ, θ₀⟫ = 0 := by
    simpa [θ, θ₀] using
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).inner_eq_zero
        (by decide : (1 : Fin 2) ≠ 0)
  rw [perfRisk_regressionLoss_gaussian_apply, hn0, hn1, horth]
  norm_num

end RegressionExample

end Papers.arxiv_2310_05792
