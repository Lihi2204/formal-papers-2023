module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Burroni, Justin Domke, Daniel
   Sheldon, "Sample Average Approximation for Black-Box VI", arXiv:2304.06803 (v1),
   https://arxiv.org/abs/2304.06803v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Probability.MonteCarlo.ControlVariate
public import PaperLib.Probability.StochasticApproximation.RobbinsMonro
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2304_06803.Defs
public import Papers.arxiv_2304_06803.ELBOAndSAA
public import Papers.arxiv_2304_06803.GradientEstimators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Variance

/-!
# Gradient Estimator, Reparameterization, STL, and Control-Variate Witnesses

Unconditional intended-domain joint-hypothesis witnesses for `GradientEstimators.lean` on 1D
Gaussian location and location-scale variational inference, using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_06803.gradientEstimators_sgd_robbinsMonro_witness`: joint witness for
  Robbins–Monro polynomial schedules, SGD ascent step and trajectory unbiasedness, $O(1/n)$
  directional variance and $L^2$ MSE reduction, score-function unbiasedness, and strict
  control-variate variance reduction.
* `Papers.arxiv_2304_06803.reparam_stl_closedForm_gaussianLocation_witness`: joint witness at
  the non-exact point `θ₀ = 1` instantiating all hypotheses of `hasFDerivAt_elbo_reparam`,
  `hasGradientAt_elbo_reparam`, `gradient_elbo_reparam_eq`,
  `gradient_logWeight_eq_stlGradientEstimator_sub_scoreFunction`,
  `integral_stlGradientEstimator_eq_gradient_elbo`, and
  `integral_closedFormEntropyEstimator_eq_gradient_elbo`.
* `Papers.arxiv_2304_06803.stl_gaussianLocationScale_strict_witness`: strict STL zero-variance
  separation witness on 1D Gaussian location-scale VI against both the naïve reparameterization
  gradient estimator and the closed-form-entropy gradient estimator.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_06803

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace Topology

section Helpers
private lemma gaussianReal_one_map (μ : ℝ) :
    gaussianReal μ 1 = (gaussianReal 0 1).map (fun ε ↦ μ + ε) := by
  rw [gaussianReal_map_const_add, zero_add]
private lemma log_gaussianPDFReal_one (m z : ℝ) :
    Real.log (gaussianPDFReal m 1 z) = -Real.log √(2 * π) - (z - m) ^ 2 / 2 := by
  rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring
private lemma gl_log_p_reparam (x : ℝ) : Real.log (gaussianPDFReal 0 1 x) =
    -Real.log √(2 * π) - x ^ 2 / 2 := by simpa [sub_zero] using log_gaussianPDFReal_one 0 x
private lemma gaussianLocation_logDiff_eq (μ z : ℝ) :
    Real.log (gaussianPDFReal 0 1 z) - Real.log (gaussianPDFReal μ 1 z) =
      -z ^ 2 / 2 + (z - μ) ^ 2 / 2 := by
  rw [log_gaussianPDFReal_one 0 z, log_gaussianPDFReal_one μ z, sub_zero]; ring
private lemma gaussianLocation_logWeight_eq (μ ε : ℝ) :
    logWeight (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) (fun m x ↦ m + x) μ ε =
      -(μ + ε) ^ 2 / 2 + ε ^ 2 / 2 := by
  simp only [logWeight_apply]; rw [gaussianLocation_logDiff_eq μ (μ + ε), add_sub_cancel_left]
private lemma gaussianLocation_logWeight_lin (μ ε : ℝ) :
    logWeight (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) (fun m x ↦ m + x) μ ε =
      -μ ^ 2 / 2 + -μ * ε := by rw [gaussianLocation_logWeight_eq]; ring
private lemma gaussianLocation_memLp_id (μ : ℝ) : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal μ 1) := by
  rw [gaussianReal_one_map μ]
  exact (memLp_map_measure_iff (measurable_id (α := ℝ)).aestronglyMeasurable
    (measurable_const_add μ).aemeasurable).mpr ((memLp_const μ).add (memLp_id_gaussianReal 2))
private lemma gaussianLocation_memLp_sq (μ : ℝ) :
    MemLp (fun z : ℝ ↦ z ^ 2) 1 (gaussianReal μ 1) := by
  simpa [sq] using (gaussianLocation_memLp_id μ).fun_mul (gaussianLocation_memLp_id μ)
private lemma gaussianLocation_integrable_log_joint (μ : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (gaussianPDFReal 0 1 z)) (gaussianReal μ 1) := by
  simp_rw [gl_log_p_reparam]
  exact (integrable_const _).sub
    ((memLp_one_iff_integrable.mp (gaussianLocation_memLp_sq μ)).div_const 2)
private lemma gaussianLocation_integrable_log_approx (μ : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (gaussianPDFReal μ 1 z)) (gaussianReal μ 1) := by
  rw [show (fun z : ℝ ↦ Real.log (gaussianPDFReal μ 1 z)) = fun z ↦
    (-Real.log √(2 * π) - μ ^ 2 / 2) + μ * z - z ^ 2 / 2 from
      funext fun z ↦ by rw [log_gaussianPDFReal_one]; ring]
  exact ((integrable_const _).add (((gaussianLocation_memLp_id μ).integrable one_le_two).const_mul
    μ)).sub ((memLp_one_iff_integrable.mp (gaussianLocation_memLp_sq μ)).div_const 2)
private lemma gaussianLocation_integrable_logDiff (μ : ℝ) :
    Integrable (fun z ↦ Real.log (gaussianPDFReal 0 1 z) - Real.log (gaussianPDFReal μ 1 z))
      (gaussianReal μ 1) :=
  (gaussianLocation_integrable_log_joint μ).sub (gaussianLocation_integrable_log_approx μ)
private lemma gaussianLocation_elbo_eq (μ : ℝ) :
    elbo (fun m ↦ gaussianReal m 1) (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) μ =
      -μ ^ 2 / 2 := by
  have hint_ε : Integrable (fun ε : ℝ ↦ ε) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  rw [elbo_eq_integral_logWeight_reparam (q := fun m ↦ gaussianReal m 1) (qBase := gaussianReal 0 1)
    (p := gaussianPDFReal 0 1) (qDens := fun m z ↦ gaussianPDFReal m 1 z)
    (reparam := fun m x ↦ m + x) (θ := μ) (gaussianReal_one_map μ)
    (measurable_const_add μ).aemeasurable
    (gaussianLocation_integrable_logDiff μ).aestronglyMeasurable,
    show logWeight (gaussianPDFReal 0 1) (fun m z ↦ gaussianPDFReal m 1 z) (fun m x ↦ m + x) μ =
      fun ε ↦ -μ ^ 2 / 2 + -μ * ε from funext (gaussianLocation_logWeight_lin μ),
    integral_add (integrable_const _) (hint_ε.const_mul (-μ)), integral_const, integral_const_mul,
    integral_id_gaussianReal, mul_zero, add_zero, probReal_univ, smul_eq_mul, one_mul]
private lemma softplus_log_exp_one_sub_one : Real.softplus (Real.log (Real.exp 1 - 1)) = 1 := by
  rw [Real.softplus_def, Real.exp_log (sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)),
    add_sub_cancel, Real.log_exp]
private lemma gaussianZeroOne_int_sq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simp [TauCeti.Probability.integral_sq_gaussianReal]
private lemma gaussianZeroOne_int_pow_four : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
private lemma gaussianZeroOne_memLp_id : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) := by
  rw [← ENNReal.coe_ofNat 2]; exact memLp_id_gaussianReal 2
private lemma gaussianZeroOne_memLp_sq : MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp (fun x : ℝ ↦ x) (4 : ℝ≥0∞) (gaussianReal 0 1) := by
    rw [← ENNReal.coe_ofNat 4]; exact memLp_id_gaussianReal 4
  have hht : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by rw [← two_mul, show (4 : ℝ≥0∞) =
    2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  simpa [sq] using h4.fun_mul h4
private lemma gaussianZeroOne_integrable_pow_three :
    Integrable (fun x : ℝ ↦ x ^ 3) (gaussianReal 0 1) := by
  rw [show (fun x : ℝ ↦ x ^ 3) = fun x ↦ x ^ 2 * x from funext fun x ↦ by ring]
  exact gaussianZeroOne_memLp_sq.integrable_mul gaussianZeroOne_memLp_id
private lemma gaussianZeroOne_integral_pow_three : ∫ x : ℝ, x ^ 3 ∂(gaussianReal 0 1) = 0 := by
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1
private lemma integrable_one_add_sq_mul_gaussianPDFReal_zero_two :
    Integrable (fun z : ℝ ↦ (1 + z ^ 2) * gaussianPDFReal 0 2 z) volume := by
  have h2 : gaussianReal 0 2 =
      volume.withDensity fun z ↦ ENNReal.ofReal (gaussianPDFReal 0 2 z) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num)]; simp only [gaussianPDF_def]
  have hint := (integrable_const (1 : ℝ)).fun_add (by simpa [id_eq] using
    (memLp_id_gaussianReal (μ := 0) (v := 2) 2).integrable_sq : Integrable (fun z ↦ z ^ 2) _)
  rw [h2, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDFReal 0 2).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  exact hint.congr (ae_of_all _ fun z ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 2 z), smul_eq_mul, mul_comm])
private lemma hasDerivAt_gaussianPDFReal_mean_one (η z : ℝ) :
    HasDerivAt (fun ξ ↦ gaussianPDFReal ξ 1 z) ((z - η) * gaussianPDFReal η 1 z) η := by
  rw [show (fun ξ ↦ gaussianPDFReal ξ 1 z) = fun ξ ↦ (√(2 * π * 1))⁻¹ *
    Real.exp (-(z - ξ) ^ 2 / 2) from funext fun ξ ↦ by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]]
  have hq : HasDerivAt (fun ξ : ℝ ↦ -(z - ξ) ^ 2 / 2) (z - η) η :=
    (((hasDerivAt_id η).const_sub z).pow 2).neg.div_const 2 |>.congr_deriv (by simp [id_eq])
  simpa [mul_comm, mul_assoc] using (hq.exp.const_mul (√(2 * π * 1))⁻¹).congr_deriv
    (by rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]; ring)
private lemma gaussianPDFReal_ball_le (z : ℝ) {η : ℝ} (hη : η ∈ Metric.ball (1 : ℝ) 1) :
    gaussianPDFReal η 1 z ≤ (√(2 * π))⁻¹ * Real.exp 2 * √(4 * π) * gaussianPDFReal 0 2 z := by
  have hη_le : η ^ 2 ≤ 4 := by have := abs_lt.mp (by simpa [Real.dist_eq] using hη); nlinarith
  have hexp : Real.exp (-(z - η) ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-z ^ 2 / 4) := by
    simpa [Real.exp_add, add_comm] using Real.exp_le_exp.mpr
      (by nlinarith [sq_nonneg (z - 2 * η), hη_le] : -(z - η) ^ 2 / 2 ≤ -z ^ 2 / 4 + 2)
  rw [gaussianPDFReal_def, gaussianPDFReal_def]; simp only [NNReal.coe_one, NNReal.coe_ofNat,
    mul_one, sub_zero, show (2 : ℝ) * π * 2 = 4 * π by ring,
    show -(z ^ 2) / ((2 : ℝ) * 2) = -z ^ 2 / 4 by ring]
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq
    (by field_simp [(by positivity : 0 < √(4 * π)).ne'])
private lemma gaussianLocation_ball_abs_le {η : ℝ} (hη : η ∈ Metric.ball (1 : ℝ) 1) : |η| ≤ 2 :=
  abs_le.mpr (by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hη : |η - 1| < 1); constructor <;> linarith)
private lemma gaussianLocation_clm_norm (c : ℝ) :
    ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c‖ ≤ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun x ↦ by
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, mul_comm, le_refl]
private lemma gaussianLocation_dom_bound {u z η : ℝ} (hη : η ∈ Metric.ball (1 : ℝ) 1)
    (hu : |u| ≤ 13 * (1 + z ^ 2)) :
    ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (u * gaussianPDFReal η 1 z)‖ ≤
      13 * ((√(2 * π))⁻¹ * Real.exp 2 * √(4 * π)) * (1 + z ^ 2) * gaussianPDFReal 0 2 z :=
  ((gaussianLocation_clm_norm _).trans_eq (by
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg η 1 z)])).trans
    ((mul_le_mul hu (gaussianPDFReal_ball_le z hη) (gaussianPDFReal_nonneg η 1 z)
      (by positivity)).trans_eq (by ring))
private def glDomB (z : ℝ) : ℝ :=
  13 * ((√(2 * π))⁻¹ * Real.exp 2 * √(4 * π)) * (1 + z ^ 2) * gaussianPDFReal 0 2 z
private lemma glDomB_int : Integrable glDomB volume :=
  (integrable_one_add_sq_mul_gaussianPDFReal_zero_two.const_mul
    (13 * ((√(2 * π))⁻¹ * Real.exp 2 * √(4 * π)))).congr
    (ae_of_all _ fun z ↦ by dsimp [glDomB]; ring)
private lemma gl_hq_eq (η : ℝ) :
    gaussianReal η 1 = volume.withDensity fun z ↦ ENNReal.ofReal (gaussianPDFReal η 1 z) := by
  rw [gaussianReal_of_var_ne_zero η one_ne_zero]; simp only [gaussianPDF_def]
private lemma gl_qDens_bound : ∀ᵐ z ∂volume, ∀ η ∈ Metric.ball (1 : ℝ) 1,
    ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((z - η) * gaussianPDFReal η 1 z)‖ ≤
      glDomB z :=
  ae_of_all _ fun z η hη ↦ gaussianLocation_dom_bound hη ((abs_sub z η).trans (by
    have := gaussianLocation_ball_abs_le hη; nlinarith [sq_abs z, abs_nonneg z, sq_nonneg z]))
private lemma gl_qDens'_meas : AEStronglyMeasurable (fun z : ℝ ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((z - 1) * gaussianPDFReal 1 1 z)) volume :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.measurable.comp
    ((measurable_id.sub measurable_const).mul
      (measurable_gaussianPDFReal 1 1))).aestronglyMeasurable
private lemma gl_qDens_deriv : ∀ᵐ z ∂volume, ∀ η ∈ Metric.ball (1 : ℝ) 1,
    HasFDerivAt (fun ξ ↦ gaussianPDFReal ξ 1 z)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((z - η) * gaussianPDFReal η 1 z)) η :=
  ae_of_all _ fun z η _ ↦ (hasDerivAt_gaussianPDFReal_mean_one η z).hasFDerivAt
private lemma gaussianLocation_grad_elbo_one :
    gradient (elbo (fun μ ↦ gaussianReal μ 1) (gaussianPDFReal 0 1)
      (fun μ z ↦ gaussianPDFReal μ 1 z)) 1 = -1 := by
  have hd : HasDerivAt (elbo (fun μ ↦ gaussianReal μ 1) (gaussianPDFReal 0 1)
      (fun μ z ↦ gaussianPDFReal μ 1 z)) (-1) 1 := by
    rw [funext gaussianLocation_elbo_eq]
    simpa using ((hasDerivAt_pow 2 (1 : ℝ)).neg.div_const 2).congr_deriv (by ring)
  exact (InnerProductSpace.toDual ℝ ℝ).injective (by
    ext; simp [hd.hasFDerivAt.hasGradientAt.gradient])
end Helpers

/-- **Stochastic gradient, Robbins–Monro, score-function, and control-variate witness**. -/
theorem gradientEstimators_sgd_robbinsMonro_witness :
    let γ : ℕ → ℝ := polyStepSize 1 1 1
    let q : ℝ → Measure ℝ := fun μ ↦ gaussianReal μ 1
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let qDens : ℝ → ℝ → ℝ := fun μ z ↦ gaussianPDFReal μ 1 z
    let reparam : ℝ → ℝ → ℝ := fun μ ε ↦ μ + ε
    let qBase : Measure ℝ := gaussianReal 0 1
    let g : ℝ → ℝ → ℝ := scoreFunctionEstimator p qDens
    let h : ℝ → ℝ := scoreFunction qDens 1
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ qBase
    let Z_rv : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i η ↦ reparam 1 (η i)
    let αStar : ℝ :=
      optimalMixWeight (fun z ↦ ⟪(1 : ℝ), g 1 z - h z⟫_ℝ) (fun z ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ) (q 1)
    ((∀ t, 0 < γ t) ∧ IsRobbinsMonroStepSize γ ∧
      Tendsto (stepClock γ) atTop atTop ∧ Summable (fun t ↦ γ t ^ 2) ∧
      Tendsto γ atTop (𝓝 0)) ∧
    (∀ (z : ℕ → Fin 2 → ℝ) (T : ℕ), sgdAscentIter g γ z 1 T = 1 +
      ∑ t ∈ Finset.range T, γ t • batchGradientEstimate g (sgdAscentIter g γ z 1 t) (z t)) ∧
    (∫ z, scoreFunction qDens 1 z ∂(q 1) = 0) ∧
    (gradient (elbo q p qDens) 1 = -1 ∧
      ∫ z, scoreFunctionEstimator p qDens 1 z ∂(q 1) = -1 ∧
      ∫ z, scoreFunctionEstimator p qDens 1 z ∂(q 1) = gradient (elbo q p qDens) 1) ∧
    (∫ η, batchGradientEstimate g 1 (fun i ↦ Z_rv i η) ∂P = ∫ z, g 1 z ∂(q 1)) ∧
    (variance (fun η ↦ ⟪(1 : ℝ), batchGradientEstimate g 1 (fun i ↦ Z_rv i η)⟫_ℝ) P =
      (9 / 4 : ℝ) / 2) ∧
    (variance (fun z ↦ ⟪(1 : ℝ), controlVariateGradient (g 1) h αStar z⟫_ℝ) (q 1) <
      variance (fun z ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ) (q 1)) ∧
    (∫ η, sgdAscentStep g (γ 0) 1 (fun i ↦ Z_rv i η) ∂P =
        1 + (γ 0) • gradient (elbo q p qDens) 1 ∧
      ∫ η, sgdAscentStep g (γ 0) 1 (fun i ↦ Z_rv i η) ∂P = 0) ∧
    (∀ (z : ℕ → Fin 2 → ℝ) (T : ℕ), sgdAscentIter g γ z 1 T =
      robbinsMonroIter (fun θ ↦ -gradient (elbo q p qDens) θ) γ
        (fun k ↦ gradient (elbo q p qDens) (sgdAscentIter g γ z 1 k) -
          batchGradientEstimate g (sgdAscentIter g γ z 1 k) (z k)) 1 T) ∧
    (∫ η, ‖batchGradientEstimate (fun θ z ↦ EuclideanSpace.single (0 : Fin 1) (g θ z)) 1
      (fun i ↦ Z_rv i η) - EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)‖ ^ 2 ∂P = (9 / 4 : ℝ) / 2) ∧
    (∫ z, controlVariateGradient (g 1) h αStar z ∂(q 1) = ∫ z, g 1 z ∂(q 1) ∧
      ∫ z, controlVariateGradient (g 1) h αStar z ∂(q 1) = -1) := by
  intro γ q p qDens reparam qBase g h P Z_rv αStar
  let clm : ℝ → ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
  let F' : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun η z ↦
    clm (((z - η) * (Real.log (p z) - Real.log (qDens η z)) - (z - η)) * qDens η z)
  have hclm_meas : Continuous clm := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  have hm_q : ∀ η : ℝ, Measurable (qDens η) := fun η ↦ measurable_gaussianPDFReal η 1
  have hpos1 : ∀ z : ℝ, 0 < qDens 1 z := fun z ↦ gaussianPDFReal_pos 1 1 z one_ne_zero
  have hint1 : ∀ η ∈ Metric.ball (1 : ℝ) 1, ∫ z, qDens η z ∂volume = 1 :=
    fun η _ ↦ integral_gaussianPDFReal_eq_one η one_ne_zero
  have hscore_zero := integral_scoreFunction_eq_zero one_pos (fun η _ ↦ gl_hq_eq η)
    (fun η _ ↦ hm_q η) hpos1 hint1 (integrable_gaussianPDFReal 1 1) gl_qDens'_meas
    gl_qDens_bound glDomB_int gl_qDens_deriv
  have hF_int :
      Integrable (fun z ↦ qDens 1 z * (Real.log (p z) - Real.log (qDens 1 z))) volume := by
    have hint : Integrable (fun z ↦ Real.log (p z) - Real.log (qDens 1 z)) (q 1) :=
      gaussianLocation_integrable_logDiff 1
    dsimp [q] at hint
    rw [gl_hq_eq 1, integrable_withDensity_iff_integrable_smul'
      (hm_q 1).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
    exact hint.congr (ae_of_all _ fun z ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 1 1 z), smul_eq_mul])
  have hF_bound : ∀ᵐ z ∂volume, ∀ η ∈ Metric.ball (1 : ℝ) 1, ‖F' η z‖ ≤ glDomB z :=
    ae_of_all _ fun z η hη ↦ gaussianLocation_dom_bound hη (by
      have := gaussianLocation_ball_abs_le hη
      have hη2 : η ^ 2 ≤ 4 := by rw [← sq_abs η]; nlinarith [abs_nonneg η]
      have h1 : |η ^ 2 / 2 - 1| ≤ 2 := abs_le.mpr ⟨by linarith [sq_nonneg η], by linarith⟩
      rw [show Real.log (p z) - Real.log (qDens η z) = -η * z + η ^ 2 / 2 by
        rw [gaussianLocation_logDiff_eq η z]; ring, show (z - η) * (-η * z + η ^ 2 / 2) -
        (z - η) = (z - η) * (-η * z + (η ^ 2 / 2 - 1)) by ring, abs_mul]
      have hl : |-η * z + (η ^ 2 / 2 - 1)| ≤ 2 * |z| + 3 := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_neg]; nlinarith [abs_nonneg z])
      exact (mul_le_mul ((abs_sub z η).trans (by linarith : |z| + |η| ≤ |z| + 2)) hl
        (abs_nonneg _) (by positivity)).trans
        (by nlinarith [sq_abs z, abs_nonneg z, sq_nonneg (|z| - 1)]))
  have hF_diff : ∀ᵐ z ∂volume, ∀ η ∈ Metric.ball (1 : ℝ) 1,
      HasFDerivAt (fun ξ ↦ qDens ξ z * (Real.log (p z) - Real.log (qDens ξ z))) (F' η z) η :=
    ae_of_all _ fun z η _ ↦ by
      rw [show (fun ξ ↦ qDens ξ z * (Real.log (p z) - Real.log (qDens ξ z))) = fun ξ ↦
        qDens ξ z * (-ξ * z + ξ ^ 2 / 2) from funext fun ξ ↦ by
          rw [gaussianLocation_logDiff_eq ξ z]; ring]
      have hlog : HasDerivAt (fun ξ : ℝ ↦ -ξ * z + ξ ^ 2 / 2) (-z + η) η :=
        (((hasDerivAt_id η).neg.mul_const z).fun_add
          ((hasDerivAt_pow 2 η).div_const 2)).congr_deriv (by ring)
      exact (((hasDerivAt_gaussianPDFReal_mean_one η z).mul hlog).congr_deriv
        (by rw [gaussianLocation_logDiff_eq η z]; ring)).hasFDerivAt
  have hsf_eq_grad := integral_scoreFunctionEstimator_eq_gradient_elbo one_pos
    (fun η _ ↦ gl_hq_eq η) (fun η _ ↦ hm_q η) (fun η _ z ↦ gaussianPDFReal_nonneg η 1 z) hpos1
    hint1 (integrable_gaussianPDFReal 1 1) gl_qDens'_meas gl_qDens_bound glDomB_int gl_qDens_deriv
    (Filter.Eventually.of_forall fun η ↦ ((hm_q η).mul ((Real.measurable_log.comp (hm_q 0)).sub
      (Real.measurable_log.comp (hm_q η)))).aestronglyMeasurable) hF_int ((hclm_meas.measurable.comp
        ((((measurable_id.sub measurable_const).mul ((Real.measurable_log.comp (hm_q 0)).sub
          (Real.measurable_log.comp (hm_q 1)))).sub (measurable_id.sub measurable_const)).mul
          (hm_q 1))).aestronglyMeasurable) hF_bound glDomB_int hF_diff
  have hgrad_elbo : gradient (elbo q p qDens) 1 = -1 := gaussianLocation_grad_elbo_one
  have hscore_id (z : ℝ) : h z = z - 1 := by
    have hd : HasDerivAt (fun η : ℝ ↦ Real.log (qDens η z)) (z - 1) 1 := by
      rw [show (fun η : ℝ ↦ Real.log (qDens η z)) = fun η ↦ -Real.log √(2 * π) - (z - η) ^ 2 / 2
        from funext fun η ↦ log_gaussianPDFReal_one η z]
      exact (((((hasDerivAt_id (1 : ℝ)).const_sub z).pow 2).div_const 2).const_sub
        (-Real.log √(2 * π))).congr_deriv (by simp [id_eq]; ring)
    exact (InnerProductSpace.toDual ℝ ℝ).injective (by
      ext; simp [h, scoreFunction_apply, hd.hasFDerivAt.hasGradientAt.gradient])
  have hg_reparam (ε : ℝ) : g 1 (reparam 1 ε) = -ε ^ 2 - (1 / 2) * ε := by
    dsimp [g]; rw [scoreFunctionEstimator_apply, show scoreFunction qDens 1 (reparam 1 ε) =
      h (1 + ε) from rfl, hscore_id (1 + ε), add_sub_cancel_left]
    have hw := gaussianLocation_logWeight_eq 1 ε; simp only [logWeight_apply] at hw
    dsimp [p, qDens, reparam] at hw ⊢; rw [hw]; ring
  have hq1_map : q 1 = qBase.map (reparam 1) := gaussianReal_one_map 1
  have hg_L2_base : MemLp (fun ε : ℝ ↦ -ε ^ 2 - (1 / 2) * ε) 2 qBase :=
    gaussianZeroOne_memLp_sq.neg.sub (gaussianZeroOne_memLp_id.const_mul (1 / 2))
  have hg_L2 : MemLp (g 1) 2 (q 1) := by
    have hg_eq : g 1 = fun z ↦ -(z - 1) ^ 2 - (1 / 2) * (z - 1) := by
      ext z; simpa [reparam, add_sub_cancel] using hg_reparam (z - 1)
    rw [hq1_map]; refine (memLp_map_measure_iff (by rw [hg_eq]; fun_prop :
      Measurable (g 1)).aestronglyMeasurable (measurable_const_add 1).aemeasurable).mpr ?_
    rwa [show g 1 ∘ (fun x : ℝ ↦ 1 + x) = fun ε ↦ -ε ^ 2 - (1 / 2) * ε from funext hg_reparam]
  have hZ_meas (i : Fin 2) : AEMeasurable (Z_rv i) P :=
    ((measurable_const_add 1).comp (measurable_pi_apply i)).aemeasurable
  have hZ_law (i : Fin 2) : P.map (Z_rv i) = q 1 := by
    change P.map ((fun x : ℝ ↦ 1 + x) ∘ fun η : Fin 2 → ℝ ↦ η i) = q 1
    rw [← Measure.map_map (μ := P) (measurable_const_add 1) (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin 2 ↦ qBase) i).map_eq, ← hq1_map]
  have hiSq := gaussianZeroOne_memLp_sq.integrable one_le_two
  have hiId := gaussianZeroOne_memLp_id.integrable one_le_two
  have hvar_g : variance (fun z ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ) (q 1) = 9 / 4 := by
    have h2n : Integrable (fun ε : ℝ ↦ -ε ^ 2) qBase := hiSq.neg
    have h1m : Integrable (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε) qBase := hiId.const_mul _
    have h4 : Integrable (fun ε : ℝ ↦ ε ^ 4) qBase := by
      rw [show (fun ε : ℝ ↦ ε ^ 4) = fun ε ↦ (ε ^ 2) ^ 2 from funext fun ε ↦ by ring]
      exact gaussianZeroOne_memLp_sq.integrable_sq
    rw [show (fun z : ℝ ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ) = g 1 by ext z; simp, hq1_map,
      variance_map (by rw [← hq1_map]; exact hg_L2.aestronglyMeasurable.aemeasurable)
        (measurable_const_add 1).aemeasurable,
      show g 1 ∘ (fun x ↦ 1 + x) = fun ε : ℝ ↦ -ε ^ 2 - (1 / 2) * ε from funext hg_reparam,
      variance_eq_sub hg_L2_base]
    change (∫ ε : ℝ, (-ε ^ 2 - (1 / 2) * ε) ^ 2 ∂qBase) -
      (∫ ε : ℝ, -ε ^ 2 - (1 / 2) * ε ∂qBase) ^ 2 = 9 / 4
    rw [show (fun ε : ℝ ↦ (-ε ^ 2 - (1 / 2) * ε) ^ 2) = fun ε ↦ (ε ^ 4 + ε ^ 3) +
        (1 / 4 : ℝ) * ε ^ 2 from funext fun ε ↦ by ring,
      integral_add (h4.fun_add gaussianZeroOne_integrable_pow_three) (hiSq.const_mul _),
      integral_add h4 gaussianZeroOne_integrable_pow_three, integral_const_mul,
      gaussianZeroOne_int_pow_four, gaussianZeroOne_integral_pow_three, gaussianZeroOne_int_sq,
      integral_sub h2n h1m, integral_neg, integral_const_mul, integral_id_gaussianReal, mul_zero,
      sub_zero, gaussianZeroOne_int_sq]; norm_num
  have hmp (i : Fin 2) : MeasurePreserving (Z_rv i) P (q 1) :=
    ⟨(measurable_const_add 1).comp (measurable_pi_apply i), hZ_law i⟩
  have hbatch_var : variance (fun η ↦ ⟪(1 : ℝ),
      batchGradientEstimate g 1 (fun i ↦ Z_rv i η)⟫_ℝ) P = (9 / 4 : ℝ) / 2 := by
    have hm : Measurable (fun x : ℝ ↦ ⟪(1 : ℝ), g 1 (reparam 1 x)⟫_ℝ) := by
      rw [show (fun x ↦ ⟪(1 : ℝ), g 1 (reparam 1 x)⟫_ℝ) = fun x ↦ -x ^ 2 - (1 / 2) * x from
        funext fun x ↦ by simp [hg_reparam x]]; fun_prop
    have hae : AEMeasurable (fun z : ℝ ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ) (q 1) := by
      simpa using hg_L2.aestronglyMeasurable.aemeasurable
    simpa [Fintype.card_fin] using variance_batchGradientEstimate_directional_eq (fun i ↦ (by
      simpa using hg_L2 : MemLp (fun z ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ) 2 (q 1)).comp_measurePreserving
      (hmp i)) (fun i j hij ↦ ((iIndepFun_pi (X := fun _ (x : ℝ) ↦ x)
      (fun _ ↦ aemeasurable_id)).indepFun hij).comp hm hm)
      (fun i ↦ ((hmp i).variance_fun_comp hae).trans hvar_g)
  have hh_L2 : MemLp h 2 (q 1) := by
    rw [funext hscore_id]; exact (gaussianLocation_memLp_id 1).sub (memLp_const 1)
  have hcov : cov[fun z ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ, fun z ↦ ⟪(1 : ℝ), h z⟫_ℝ; q 1] ≠ 0 := by
    have hfun : (fun z : ℝ ↦ g 1 z * h z) = fun z ↦ -(z - 1) ^ 3 - (1 / 2) * (z - 1) ^ 2 := by
      ext z; rw [show g 1 z = -(z - 1) ^ 2 - (1 / 2) * (z - 1) by
        simpa [reparam, add_sub_cancel] using hg_reparam (z - 1), hscore_id z]; ring
    have h3i : Integrable (fun ε : ℝ ↦ -ε ^ 3) qBase := gaussianZeroOne_integrable_pow_three.neg
    have h2i : Integrable (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε ^ 2) qBase := hiSq.const_mul (1 / 2 : ℝ)
    rw [show (fun z : ℝ ↦ ⟪(1 : ℝ), g 1 z⟫_ℝ) = g 1 by ext z; simp,
      show (fun z : ℝ ↦ ⟪(1 : ℝ), h z⟫_ℝ) = h by ext z; simp, covariance_eq_sub hg_L2 hh_L2,
      show (q 1)[g 1 * h] = ∫ z, g 1 z * h z ∂(q 1) from rfl, hq1_map,
      integral_map (measurable_const_add 1).aemeasurable (by rw [hfun]; fun_prop),
      show (fun ε : ℝ ↦ g 1 (reparam 1 ε) * h (reparam 1 ε)) = fun ε ↦
        (-ε ^ 3) - (1 / 2 : ℝ) * ε ^ 2 from funext fun ε ↦ by
          rw [hg_reparam ε, hscore_id (1 + ε)]; ring,
      integral_sub h3i h2i, integral_neg, integral_const_mul, gaussianZeroOne_integral_pow_three,
      gaussianZeroOne_int_sq, ← hq1_map, show ∫ x, h x ∂(q 1) = 0 from hscore_zero, mul_zero,
      sub_zero]; norm_num
  have hsgd_step : ∫ η, sgdAscentStep g (γ 0) 1 (fun i ↦ Z_rv i η) ∂P =
      1 + (γ 0) • gradient (elbo q p qDens) 1 :=
    integral_sgdAscentStep_eq hZ_meas hZ_law (hg_L2.integrable one_le_two) hsf_eq_grad
  have hsgd_zero : ∫ η, sgdAscentStep g (γ 0) 1 (fun i ↦ Z_rv i η) ∂P = 0 := by
    rw [hsgd_step, hgrad_elbo]; dsimp [γ]; rw [polyStepSize_apply]; norm_num
  have hE_mse : ∫ η, ‖batchGradientEstimate (fun θ z ↦ EuclideanSpace.single (0 : Fin 1)
      (g θ z)) 1 (fun i ↦ Z_rv i η) - EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)‖ ^ 2 ∂P =
      (9 / 4 : ℝ) / 2 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0_eq (a : ℝ) : EuclideanSpace.single (0 : Fin 1) a = a • e0 := by
      ext k; fin_cases k; simp [e0]
    have hmE : Measurable (fun x : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (g 1 (reparam 1 x))) := by
      simp_rw [he0_eq, hg_reparam]; fun_prop
    have hE_L2 (i : Fin 2) :
        MemLp (fun η ↦ EuclideanSpace.single (0 : Fin 1) (g 1 (Z_rv i η))) 2 P := by
      simp_rw [he0_eq]
      exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e0).comp_memLp'
        (hg_L2.comp_measurePreserving (hmp i))
    have hE_mean (i : Fin 2) : ∫ η, EuclideanSpace.single (0 : Fin 1) (g 1 (Z_rv i η)) ∂P =
          EuclideanSpace.single 0 (-1 : ℝ) := by
      simp_rw [he0_eq]; rw [integral_smul_const, ← integral_map (hZ_meas i)
        (by rw [hZ_law i]; exact hg_L2.aestronglyMeasurable), hZ_law i,
        hsf_eq_grad.trans hgrad_elbo]
    have hE_var (i : Fin 2) : ∫ η, ‖EuclideanSpace.single (0 : Fin 1) (g 1 (Z_rv i η)) -
          EuclideanSpace.single 0 (-1 : ℝ)‖ ^ 2 ∂P = 9 / 4 := by
      have hnorm (η : Fin 2 → ℝ) : ‖EuclideanSpace.single (0 : Fin 1) (g 1 (Z_rv i η)) -
              EuclideanSpace.single 0 (-1 : ℝ)‖ ^ 2 = (g 1 (Z_rv i η) - (-1)) ^ 2 := by
        rw [he0_eq, he0_eq, ← sub_smul, norm_smul, Real.norm_eq_abs, show ‖e0‖ = 1 by simp [e0],
          mul_one, sq_abs]
      simp_rw [hnorm]
      have hsq_m : AEStronglyMeasurable (fun z : ℝ ↦ (g 1 z - (-1)) ^ 2) (P.map (Z_rv i)) := by
        rw [hZ_law i]; exact ((hg_L2.sub (memLp_const (-1))).integrable_sq).aestronglyMeasurable
      rw [← integral_map (hZ_meas i) hsq_m, hZ_law i, ← hgrad_elbo, ← hsf_eq_grad,
        ← variance_eq_integral hg_L2.aemeasurable]; simpa using hvar_g
    simpa [Fintype.card_fin] using integral_norm_sq_batchGradientEstimate_sub_eq hE_L2
      (fun i j hij ↦ ((iIndepFun_pi (X := fun _ (x : ℝ) ↦ x)
        (fun _ ↦ aemeasurable_id)).indepFun hij).comp hmE hmE) hE_mean hE_var
  have hcv_eq := integral_controlVariateGradient_eq αStar (hg_L2.integrable one_le_two)
    (hh_L2.integrable one_le_two) hscore_zero
  exact ⟨robbinsMonro_polySchedule one_pos one_pos (by norm_num) (le_refl 1),
    fun z T ↦ sgdAscentIter_eq_add_sum (ι := Fin 2) g γ z 1 T, hscore_zero,
    ⟨hgrad_elbo, hsf_eq_grad.trans hgrad_elbo, hsf_eq_grad⟩,
    integral_batchGradientEstimate_eq hZ_meas hZ_law (hg_L2.integrable one_le_two),
    hbatch_var, variance_controlVariateGradient_optimal_lt (P := q 1) (g := g 1) (h := h) (u := 1)
      (by simpa using hg_L2) (by simpa using hh_L2) hcov, ⟨hsgd_step, hsgd_zero⟩,
    fun z T ↦ sgdAscentIter_eq_robbinsMonroIter (elbo q p qDens) g γ z 1 T,
    hE_mse, ⟨hcv_eq, hcv_eq.trans (hsf_eq_grad.trans hgrad_elbo)⟩⟩

/-- **Joint reparameterization, STL, and closed-form-entropy gradient witness on 1D Gaussian
location VI** at the non-exact point `θ₀ = 1`. -/
theorem reparam_stl_closedForm_gaussianLocation_witness :
    let q : ℝ → Measure ℝ := fun μ ↦ gaussianReal μ 1
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let qDens : ℝ → ℝ → ℝ := fun μ z ↦ gaussianPDFReal μ 1 z
    let reparam : ℝ → ℝ → ℝ := fun μ ε ↦ μ + ε
    let qBase : Measure ℝ := gaussianReal 0 1
    let ent : ℝ → ℝ := fun μ ↦ -∫ z, Real.log (qDens μ z) ∂(q μ)
    (gradient (elbo q p qDens) 1 = -1 ∧ gradient (elbo q p qDens) 1 ≠ 0) ∧
    HasFDerivAt (elbo q p qDens)
      (∫ ε, fderiv ℝ (fun θ ↦ logWeight p qDens reparam θ ε) 1 ∂qBase) 1 ∧
    HasGradientAt (elbo q p qDens)
      (∫ ε, gradient (fun θ ↦ logWeight p qDens reparam θ ε) 1 ∂qBase) 1 ∧
    (gradient (elbo q p qDens) 1 =
        ∫ ε, gradient (fun θ ↦ logWeight p qDens reparam θ ε) 1 ∂qBase ∧
      ∫ ε, gradient (fun θ ↦ logWeight p qDens reparam θ ε) 1 ∂qBase = -1) ∧
    (∀ ε : ℝ, gradient (fun θ ↦ logWeight p qDens reparam θ ε) 1 =
      stlGradientEstimator p qDens reparam 1 ε - scoreFunction qDens 1 (reparam 1 ε)) ∧
    (∫ ε, stlGradientEstimator p qDens reparam 1 ε ∂qBase = gradient (elbo q p qDens) 1 ∧
      ∫ ε, stlGradientEstimator p qDens reparam 1 ε ∂qBase = -1) ∧
    (∀ μ : ℝ, ent μ = Real.log √(2 * π) + 1 / 2) ∧
    (∫ ε, closedFormEntropyEstimator p reparam ent 1 ε ∂qBase = gradient (elbo q p qDens) 1 ∧
      ∫ ε, closedFormEntropyEstimator p reparam ent 1 ε ∂qBase = -1) := by
  intro q p qDens reparam qBase ent
  let clm : ℝ → ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
  have hclm_meas : Continuous clm := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  have hgrad_elbo : gradient (elbo q p qDens) 1 = -1 := gaussianLocation_grad_elbo_one
  have hq_map : ∀ θ ∈ Metric.ball (1 : ℝ) 1, q θ = qBase.map (reparam θ) :=
    fun θ _ ↦ gaussianReal_one_map θ
  have hrep : ∀ θ ∈ Metric.ball (1 : ℝ) 1, AEMeasurable (reparam θ) qBase :=
    fun θ _ ↦ (measurable_const_add θ).aemeasurable
  have hsm : ∀ θ ∈ Metric.ball (1 : ℝ) 1,
      AEStronglyMeasurable (fun z ↦ Real.log (p z) - Real.log (qDens θ z)) (q θ) :=
    fun θ _ ↦ (gaussianLocation_integrable_logDiff θ).aestronglyMeasurable
  have hiId := gaussianZeroOne_memLp_id.integrable one_le_two
  have hiSq := gaussianZeroOne_memLp_sq.integrable one_le_two
  have hF_int : Integrable (fun ε ↦ logWeight p qDens reparam 1 ε) qBase := by
    rw [show logWeight p qDens reparam 1 = fun ε : ℝ ↦ -(1 : ℝ) ^ 2 / 2 + -(1 : ℝ) * ε from
      funext (gaussianLocation_logWeight_lin 1)]
    exact (integrable_const _).add (hiId.const_mul _)
  let F' : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun θ ε ↦ clm (-θ - ε)
  have hF'_meas : AEStronglyMeasurable (F' 1) qBase :=
    (hclm_meas.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball (1 : ℝ) 1, ‖F' θ ε‖ ≤ 2 + |ε| :=
    ae_of_all _ fun ε θ hθ ↦ (gaussianLocation_clm_norm _).trans (by
      have := gaussianLocation_ball_abs_le hθ; rw [sub_eq_add_neg]
      exact (abs_add_le (-θ) (-ε)).trans (by rw [abs_neg, abs_neg]; linarith))
  have h_bound_int : Integrable (fun ε : ℝ ↦ 2 + |ε|) qBase := (integrable_const 2).add hiId.abs
  have h_diff : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball (1 : ℝ) 1,
      HasFDerivAt (fun η ↦ logWeight p qDens reparam η ε) (F' θ ε) θ :=
    ae_of_all _ fun ε θ _ ↦ by
      rw [show (fun η ↦ logWeight p qDens reparam η ε) = fun η ↦ -η ^ 2 / 2 + -η * ε from
        funext fun η ↦ gaussianLocation_logWeight_lin η ε]
      exact ((((hasDerivAt_pow 2 θ).neg.div_const 2).add
        ((hasDerivAt_id θ).neg.mul_const ε)).congr_deriv (by ring)).hasFDerivAt
  have hfd_raw := hasFDerivAt_elbo_reparam one_pos hq_map hrep hsm hF_int hF'_meas h_bound
    h_bound_int h_diff
  have hfd : HasFDerivAt (elbo q p qDens)
      (∫ ε, fderiv ℝ (fun θ ↦ logWeight p qDens reparam θ ε) 1 ∂qBase) 1 :=
    hfd_raw.congr_fderiv (integral_congr_ae (by
      filter_upwards [h_diff] with ε hε; exact (hε 1 (Metric.mem_ball_self one_pos)).fderiv.symm))
  have hp_diff (ε : ℝ) : DifferentiableAt ℝ (fun φ ↦ Real.log (p (reparam φ ε))) 1 := by
    simp_rw [p, reparam, gl_log_p_reparam]; fun_prop
  have hq_joint_diff (ε : ℝ) :
      DifferentiableAt ℝ (fun u : ℝ × ℝ ↦ Real.log (qDens u.1 (reparam u.2 ε))) (1, 1) := by
    simp_rw [qDens, reparam, log_gaussianPDFReal_one]; fun_prop
  have hent_val (μ : ℝ) : ent μ = Real.log √(2 * π) + 1 / 2 := by
    have hlog_eq : (fun ε : ℝ ↦ Real.log (qDens μ (reparam μ ε))) =
        fun ε ↦ -Real.log √(2 * π) - ε ^ 2 / 2 := funext fun ε ↦ by
      simpa [qDens, reparam, add_sub_cancel_left] using log_gaussianPDFReal_one μ (μ + ε)
    have hlog_m : AEStronglyMeasurable (fun z ↦ Real.log (qDens μ z)) (qBase.map (reparam μ)) := by
      rw [← gaussianReal_one_map μ]
      exact (gaussianLocation_integrable_log_approx μ).aestronglyMeasurable
    dsimp [ent, q]; rw [gaussianReal_one_map μ,
      integral_map (measurable_const_add μ).aemeasurable hlog_m, hlog_eq,
      integral_sub (integrable_const _) (hiSq.div_const 2), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_div, gaussianZeroOne_int_sq]; ring
  let Fp' : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun θ ε ↦ clm (-(θ + ε))
  have hp_fderiv : ∀ᵐ ε ∂qBase, ∀ θ ∈ Metric.ball (1 : ℝ) 1,
      HasFDerivAt (fun η ↦ Real.log (p (reparam η ε))) (Fp' θ ε) θ :=
    ae_of_all _ fun ε θ _ ↦ by
      simp_rw [p, reparam, gl_log_p_reparam]
      exact ((((hasDerivAt_id θ).add_const ε).pow 2).div_const 2 |>.const_sub
        (-Real.log √(2 * π))).congr_deriv (by simp [id_eq]) |>.hasFDerivAt
  have hp_int (θ : ℝ) (_ : θ ∈ Metric.ball (1 : ℝ) 1) :
      Integrable (fun ε ↦ Real.log (p (reparam θ ε))) qBase := by
    rw [show (fun ε ↦ Real.log (p (reparam θ ε))) = fun ε ↦ -Real.log √(2 * π) -
      (θ ^ 2 + 2 * θ * ε + ε ^ 2) / 2 from funext fun ε ↦ by
        dsimp [p, reparam]; rw [gl_log_p_reparam]; ring]
    exact (integrable_const _).sub
      ((((integrable_const _).add (hiId.const_mul _)).add hiSq).div_const 2)
  have hq_int (θ : ℝ) (_ : θ ∈ Metric.ball (1 : ℝ) 1) :
      Integrable (fun ε ↦ Real.log (qDens θ (reparam θ ε))) qBase := by
    rw [show (fun ε ↦ Real.log (qDens θ (reparam θ ε))) = fun ε ↦
      -Real.log √(2 * π) - ε ^ 2 / 2 from funext fun ε ↦ by
        simpa [qDens, reparam, add_sub_cancel_left] using log_gaussianPDFReal_one θ (θ + ε)]
    exact (integrable_const _).sub (hiSq.div_const 2)
  have hgrad_reparam := gradient_elbo_reparam_eq one_pos hq_map hrep hsm hF_int hF'_meas h_bound
    h_bound_int h_diff
  have hstl := integral_stlGradientEstimator_eq_gradient_elbo one_pos hq_map hrep hsm hF_int
    hF'_meas h_bound h_bound_int h_diff (fun η _ ↦ gl_hq_eq η)
    (fun η _ ↦ measurable_gaussianPDFReal η 1) (fun z ↦ gaussianPDFReal_pos 1 1 z one_ne_zero)
    (fun η _ ↦ integral_gaussianPDFReal_eq_one η one_ne_zero) (integrable_gaussianPDFReal 1 1)
    gl_qDens'_meas gl_qDens_bound glDomB_int gl_qDens_deriv
    (ae_of_all _ hp_diff) (ae_of_all _ hq_joint_diff)
  have hcf := integral_closedFormEntropyEstimator_eq_gradient_elbo one_pos hq_map hrep hsm
    (fun θ _ ↦ (gaussianLocation_integrable_log_approx θ).aestronglyMeasurable) hp_int hq_int
    (fun _ _ ↦ rfl) ((differentiableAt_const _).congr_of_eventuallyEq (Eventually.of_forall
      hent_val))
    ((hclm_meas.measurable.comp (measurable_const.add measurable_id).neg).aestronglyMeasurable)
    (ae_of_all _ fun ε θ hθ ↦ (gaussianLocation_clm_norm _).trans (by
      have := gaussianLocation_ball_abs_le hθ; rw [abs_neg]
      exact (abs_add_le θ ε).trans (by linarith))) h_bound_int hp_fderiv
  exact ⟨⟨hgrad_elbo, by rw [hgrad_elbo]; norm_num⟩, hfd,
    hasGradientAt_elbo_reparam one_pos hq_map hrep hsm hF_int hF'_meas h_bound h_bound_int h_diff,
    ⟨hgrad_reparam, hgrad_reparam.symm.trans hgrad_elbo⟩,
    fun ε ↦ gradient_logWeight_eq_stlGradientEstimator_sub_scoreFunction (hp_diff ε)
      (hq_joint_diff ε), ⟨hstl, hstl.trans hgrad_elbo⟩, hent_val, ⟨hcf, hcf.trans hgrad_elbo⟩⟩

/-- **Strict Sticking-the-Landing (STL) variance separation witness on 1D Gaussian location-scale
VI** against both the naïve reparameterization and closed-form-entropy estimators. -/
theorem stl_gaussianLocationScale_strict_witness :
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let qBase : Measure ℝ := gaussianReal 0 1
    let reparam : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun θ ε ↦ θ 0 + Real.softplus (θ 1) * ε
    let qDens : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun θ z ↦ gaussianPDFReal (θ 0) ⟨Real.softplus (θ 1) ^ 2, sq_nonneg _⟩ z
    let θStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, Real.log (Real.exp 1 - 1)]
    let gNaive : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun ε ↦ gradient (fun φ ↦ logWeight p qDens reparam φ ε) θStar
    let ent : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun φ ↦ -∫ z, Real.log (qDens φ z) ∂(gaussianReal (φ 0) ⟨Real.softplus (φ 1) ^ 2,
        sq_nonneg _⟩)
    let gClosedForm : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun ε ↦ closedFormEntropyEstimator p reparam ent θStar ε
    (θStar 0 = 0 ∧ Real.softplus (θStar 1) = 1) ∧
    (∀ z : ℝ, Real.log (p z) - Real.log (qDens θStar z) = 0) ∧
    (∀ ε : ℝ, stlGradientEstimator p qDens reparam θStar ε = 0) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ),
      stlGradientEstimator p qDens reparam θStar ε⟫_ℝ) qBase = 0) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ),
      stlGradientEstimator p qDens reparam θStar ε⟫_ℝ) qBase = 0) ∧
    (∫ ε, gNaive ε ∂qBase = 0) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), gNaive ε⟫_ℝ) qBase = 1 ∧
      0 < variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), gNaive ε⟫_ℝ) qBase) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), gNaive ε⟫_ℝ) qBase =
        2 * (deriv Real.softplus (θStar 1)) ^ 2 ∧
      0 < variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), gNaive ε⟫_ℝ) qBase) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ),
        stlGradientEstimator p qDens reparam θStar ε⟫_ℝ) qBase <
      variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), gNaive ε⟫_ℝ) qBase) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ),
        stlGradientEstimator p qDens reparam θStar ε⟫_ℝ) qBase <
      variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), gNaive ε⟫_ℝ) qBase) ∧
    (∀ φ : EuclideanSpace ℝ (Fin 2),
      ent φ = Real.log √(2 * π) + Real.log (Real.softplus (φ 1)) + 1 / 2) ∧
    (∀ ε : ℝ, gClosedForm ε = gNaive ε) ∧
    (∫ ε, gClosedForm ε ∂qBase = 0) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), gClosedForm ε⟫_ℝ) qBase = 1 ∧
      variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), gClosedForm ε⟫_ℝ) qBase =
        2 * (deriv Real.softplus (θStar 1)) ^ 2) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ),
        stlGradientEstimator p qDens reparam θStar ε⟫_ℝ) qBase <
      variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), gClosedForm ε⟫_ℝ) qBase) ∧
    (variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ),
        stlGradientEstimator p qDens reparam θStar ε⟫_ℝ) qBase <
      variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), gClosedForm ε⟫_ℝ) qBase) := by
  intro p qBase reparam qDens θStar gNaive ent gClosedForm
  have hθ0 : θStar 0 = 0 := by simp [θStar]
  have hθ1 : Real.softplus (θStar 1) = 1 := by simpa [θStar] using softplus_log_exp_one_sub_one
  have hexact_z : ∀ z : ℝ, Real.log (p z) - Real.log (qDens θStar z) = 0 := fun z ↦ by
    let v : ℝ≥0 := ⟨Real.softplus (θStar 1) ^ 2, sq_nonneg _⟩
    have hv1 : v = 1 := NNReal.eq (by change Real.softplus (θStar 1) ^ 2 = 1; rw [hθ1]; norm_num)
    change Real.log (p z) - Real.log (gaussianPDFReal (θStar 0) v z) = 0
    rw [hθ0, hv1]; exact sub_self _
  have hexact : ∃ c : ℝ, ∀ z : ℝ, Real.log (p z) - Real.log (qDens θStar z) = c := ⟨0, hexact_z⟩
  have hstl_v (k : Fin 2) : variance (fun ε ↦ ⟪EuclideanSpace.single k (1 : ℝ),
      stlGradientEstimator p qDens reparam θStar ε⟫_ℝ) qBase = 0 :=
    (variance_stlGradientEstimator_eq_zero_of_exactPosterior (reparam := reparam) (qBase := qBase)
      (u := EuclideanSpace.single k (1 : ℝ)) hexact).2
  let dσ : ℝ := deriv Real.softplus (θStar 1)
  have hdσ_pos : 0 < dσ := by dsimp [dσ]; rw [Real.deriv_softplus]; positivity
  have hdual (k : Fin 2) : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
      (EuclideanSpace.proj k) = EuclideanSpace.single k (1 : ℝ) := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    ext v; simp [EuclideanSpace.inner_single_left]
  have hq_log (φ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : Real.log (qDens φ (reparam φ ε)) =
      -Real.log √(2 * π) - Real.log (Real.softplus (φ 1)) - ε ^ 2 / 2 := by
    have hσ := Real.softplus_pos (φ 1)
    let v : ℝ≥0 := ⟨Real.softplus (φ 1) ^ 2, sq_nonneg _⟩
    change Real.log (gaussianPDFReal (φ 0) v (φ 0 + Real.softplus (φ 1) * ε)) = _
    rw [gaussianPDFReal_def]; dsimp only
    rw [show (v : ℝ) = Real.softplus (φ 1) ^ 2 from rfl, add_sub_cancel_left,
      Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_mul (by positivity) (pow_ne_zero 2 hσ.ne'),
      Real.log_pow, Real.log_exp, Real.log_sqrt (by positivity),
      show -((Real.softplus (φ 1) * ε) ^ 2) / (2 * Real.softplus (φ 1) ^ 2) =
        -(ε ^ 2 / 2) by field_simp [hσ.ne']]; ring
  have hlogW_eq (ε : ℝ) : (fun φ : EuclideanSpace ℝ (Fin 2) ↦ logWeight p qDens reparam φ ε) =
      fun φ ↦ -(φ 0 + Real.softplus (φ 1) * ε) ^ 2 / 2 + Real.log (Real.softplus (φ 1)) +
        ε ^ 2 / 2 := funext fun φ ↦ by
    rw [logWeight_apply, show p (reparam φ ε) = gaussianPDFReal 0 1 (reparam φ ε) from rfl,
      gl_log_p_reparam, hq_log φ ε]; ring
  have htot (ε : ℝ) : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) ↦ logWeight p qDens reparam φ ε)
      ((-ε) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (dσ * (1 - ε ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θStar := by
    have hsp := (by simpa [dσ, Real.deriv_softplus] using Real.hasDerivAt_softplus (θStar 1) :
      HasDerivAt Real.softplus dσ (θStar 1)).comp_hasFDerivAt θStar
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hre : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) ↦ φ 0 + Real.softplus (φ 1) * ε)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (ε * dσ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θStar := by
      simpa [smul_smul] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fun_add
        (hsp.mul_const ε)
    have hquad : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) ↦
        -(φ 0 + Real.softplus (φ 1) * ε) ^ 2 / 2) ((-ε) • EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2) + (-ε ^ 2 * dσ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θStar := by
      simp_rw [div_eq_mul_inv]; convert ((hre.pow 2).neg).mul_const (2⁻¹ : ℝ) using 1; ext v
      simp [show θStar 0 + Real.softplus (θStar 1) * ε = ε by rw [hθ0, hθ1, zero_add, one_mul]]
      ring
    have hlog_sp : HasFDerivAt (fun φ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (Real.softplus (φ 1)))
        (dσ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θStar := by
      have hl : HasDerivAt Real.log (1 : ℝ) (Real.softplus (θStar 1)) := by
        rw [hθ1]; simpa using Real.hasDerivAt_log one_ne_zero
      have hc := hl.comp_hasFDerivAt θStar hsp; rwa [one_smul] at hc
    rw [hlogW_eq ε]; convert (hquad.add hlog_sp).add_const (ε ^ 2 / 2) using 1; ext v; simp; ring
  have hgNaive_eq (ε : ℝ) : gNaive ε = (-ε) • EuclideanSpace.single 0 (1 : ℝ) +
      (dσ * (1 - ε ^ 2)) • EuclideanSpace.single 1 (1 : ℝ) := by
    dsimp [gNaive]; rw [(hasFDerivAt_iff_hasGradientAt.mp (htot ε)).gradient]
    simp [map_add, map_smul, hdual]
  have hgNaive_mean : ∫ ε, gNaive ε ∂qBase = 0 := by
    have hi0 : Integrable (fun ε : ℝ ↦ (-ε) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) qBase :=
      (gaussianZeroOne_memLp_id.integrable one_le_two).neg.smul_const _
    have hi1 : Integrable (fun ε : ℝ ↦ (dσ * (1 - ε ^ 2)) • EuclideanSpace.single (1 : Fin 2)
        (1 : ℝ)) qBase := (((integrable_const 1).sub (gaussianZeroOne_memLp_sq.integrable
      one_le_two)).const_mul dσ).smul_const _
    rw [funext hgNaive_eq, integral_add hi0 hi1, integral_smul_const, integral_smul_const,
      integral_neg, integral_id_gaussianReal, neg_zero, zero_smul, zero_add, integral_const_mul,
      integral_sub (integrable_const 1) (gaussianZeroOne_memLp_sq.integrable one_le_two),
      integral_const, probReal_univ, smul_eq_mul, one_mul, gaussianZeroOne_int_sq]; simp
  have hproj (k : Fin 2) (ε : ℝ) : ⟪EuclideanSpace.single k (1 : ℝ), gNaive ε⟫_ℝ =
      if k = 0 then -ε else dσ * (1 - ε ^ 2) := by
    rw [hgNaive_eq ε, inner_add_right, inner_smul_right, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; fin_cases k <;> simp
  have hv0 : variance (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), gNaive ε⟫_ℝ) qBase = 1 := by
    rw [show (fun ε ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), gNaive ε⟫_ℝ) = fun ε ↦ -ε from
      funext fun ε ↦ by simpa using hproj 0 ε, variance_fun_neg, variance_fun_id_gaussianReal,
      NNReal.coe_one]
  have hv1 : variance (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), gNaive ε⟫_ℝ) qBase =
      2 * (deriv Real.softplus (θStar 1)) ^ 2 := by
    have h4 : qBase[(fun x : ℝ ↦ x ^ 2) ^ 2] = 3 := by
      simpa only [Pi.pow_apply, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
        gaussianZeroOne_int_pow_four
    rw [show (fun ε ↦ ⟪EuclideanSpace.single 1 (1 : ℝ), gNaive ε⟫_ℝ) = fun ε ↦ dσ * (1 - ε ^ 2)
        from funext fun ε ↦ by simpa using hproj 1 ε, variance_const_mul,
      show (fun ε : ℝ ↦ 1 - ε ^ 2) = fun ε ↦ 1 + (-ε ^ 2) by ext ε; ring,
      variance_const_add (by fun_prop), variance_fun_neg,
      variance_eq_sub gaussianZeroOne_memLp_sq, h4, gaussianZeroOne_int_sq]; dsimp [dσ]; ring
  have hent_eq (φ : EuclideanSpace ℝ (Fin 2)) :
      ent φ = Real.log √(2 * π) + Real.log (Real.softplus (φ 1)) + 1 / 2 := by
    have hmap : gaussianReal (φ 0) ⟨Real.softplus (φ 1) ^ 2, sq_nonneg _⟩ =
        qBase.map (reparam φ) := by
      rw [show reparam φ = (φ 0 + ·) ∘ (Real.softplus (φ 1) * ·) from rfl,
        ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
        gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one]; rfl
    have hm_q : AEStronglyMeasurable (fun z ↦ Real.log (qDens φ z)) (qBase.map (reparam φ)) := by
      rw [← hmap]
      exact (Real.measurable_log.comp (measurable_gaussianPDFReal _ _)).aestronglyMeasurable
    dsimp [ent]; rw [hmap, integral_map (by fun_prop : Measurable (reparam φ)).aemeasurable hm_q]
    simp_rw [hq_log φ]
    rw [integral_sub (integrable_const _) ((gaussianZeroOne_memLp_sq.integrable
      one_le_two).div_const 2), integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div,
      gaussianZeroOne_int_sq]; ring
  have hcf_eq (ε : ℝ) : gClosedForm ε = gNaive ε := by
    have hfn : (fun φ : EuclideanSpace ℝ (Fin 2) ↦ Real.log (p (reparam φ ε)) + ent φ) =
        fun φ ↦ logWeight p qDens reparam φ ε + (1 / 2 - ε ^ 2 / 2) := by
      ext φ; rw [hent_eq φ, congr_fun (hlogW_eq ε) φ,
        show p (reparam φ ε) = gaussianPDFReal 0 1 (reparam φ ε) from rfl, gl_log_p_reparam]; ring
    dsimp [gClosedForm, gNaive]; rw [closedFormEntropyEstimator_apply, hfn,
      (hasFDerivAt_iff_hasGradientAt.mp ((htot ε).add_const (1 / 2 - ε ^ 2 / 2))).gradient,
      (hasFDerivAt_iff_hasGradientAt.mp (htot ε)).gradient]
  have hpos_v1 : 0 < 2 * (deriv Real.softplus (θStar 1)) ^ 2 :=
    mul_pos zero_lt_two (sq_pos_of_pos hdσ_pos)
  exact ⟨⟨hθ0, hθ1⟩, hexact_z, stlGradientEstimator_eq_zero_of_exactPosterior (reparam := reparam)
    hexact, hstl_v 0, hstl_v 1, hgNaive_mean, ⟨hv0, by linarith⟩, ⟨hv1, by rw [hv1]; exact hpos_v1⟩,
    by rw [hstl_v 0, hv0]; exact one_pos, by rw [hstl_v 1, hv1]; exact hpos_v1,
    hent_eq, hcf_eq, by simp_rw [hcf_eq]; exact hgNaive_mean,
    ⟨by simp_rw [hcf_eq]; exact hv0, by simp_rw [hcf_eq]; exact hv1⟩,
    by simp_rw [hcf_eq]; rw [hstl_v 0, hv0]; exact one_pos,
    by simp_rw [hcf_eq]; rw [hstl_v 1, hv1]; exact hpos_v1⟩

end Papers.arxiv_2304_06803
