module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.HudsonIdentity.GaussianCovariance
public import Papers.arxiv_2308_02641.Basic
public import Papers.arxiv_2308_02641.Theorem21Counterexamples

import PaperLib.Statistics.Estimation.JamesStein.SteinRisk
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Independent Gaussian Shrinkage Estimation (Example 1 and Corollary 3.1 (a)–(c))

This module formalizes Example 1 (`main.tex:219–248`) and parts (a)–(c) of Corollary 3.1
(`main.tex:250–255`) of S. B. Kologrivova and E. A. Pchelintsev, *Improved parameter estimation
for a family of exponential distributions* (`arXiv:2308.02641`), together with the log-partition
sign counterexample (`\psi(\theta_i) = -\theta_i^2/2` vs. `+\theta_i^2/2`).

## Main declarations

- **Independent Gaussian estimators & Example 1 (`Papers.arxiv_2308_02641`)**:
  `gaussianShrinkageEstimator`, `gaussianShrinkageEstimator_def`,
  `gaussianShrinkageEstimator_apply`, `gaussianShrinkageEstimator_eq_shrinkageEstimator`,
  `example_1_log_partition_sign_counterexample`, `example_1_mle_risk`,
  `example_1_condition_c`, `example_1_uniformConditionC`.
- **Isotropic Gaussian risk & dominance (`Papers.arxiv_2308_02641`)**:
  `integral_pi_gaussianReal_eq_multivariateGaussian_one`, `corollary_3_1_a`, `corollary_3_1_b`,
  `corollary_3_1_c`, `corollary_3_1_minimax_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 219–256):
  - `Example 1` & `\eqref{delex1}`: `gaussianShrinkageEstimator`,
    `example_1_log_partition_sign_counterexample`, `example_1_mle_risk`,
    `example_1_condition_c`, `example_1_uniformConditionC`.
  - `Corollary 3.1 (a)–(c)`: `corollary_3_1_a`, `corollary_3_1_b`, `corollary_3_1_c`,
    `corollary_3_1_minimax_counterexample`.

## Formalization Notes

- In Example 1 (`main.tex:225`), the log-partition function is written as
  $\psi(\theta_i) = -\theta_i^2/2$ rather than $+\theta_i^2/2$; with $-\theta_i^2/2$ in
  `\eqref{den}`, the expression integrates to $e \neq 1$ at $\theta_i = 1$
  (`example_1_log_partition_sign_counterexample`).
- In Corollary 3.1(b) (`main.tex:253`), `\delta^*_1` is claimed to be minimax as well as
  dominating `\delta^0` for `0 < c < 2(d-1)a^*`. On a bounded parameter ball
  `Θ = {θ | ∑ i, θ i ^ 2 ≤ (1/3)^2}` (`Fin 2`), constant `0` has worst-case risk `≤ 1/9`
  while both `mleEstimator` (`2`) and `gaussianShrinkageEstimator c` (`> 1/5` at optimal `c` or
  `c = 1/2`) fail minimaxity (`corollary_3_1_minimax_counterexample`), and on all of `ℝ^d`
  `δ^*_1` also loses to `δ^0` (`d`) for large `‖θ‖` (`Theorem21Counterexamples`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_02641
/-! ### Section 1: Independent Gaussian Shrinkage Estimator and Example 1 -/

/-- Gaussian unit-vector shrinkage estimator
`δ*_1(x) = x - (c / √(∑ i, x i ^ 2)) • x` (`\eqref{delex1}`). -/
@[expose] def gaussianShrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) : ι → ℝ :=
  x - (c / Real.sqrt (canonNormSq id x)) • x

/-- Unfolding formula for `gaussianShrinkageEstimator`. -/
theorem gaussianShrinkageEstimator_def {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    gaussianShrinkageEstimator c x = x - (c / Real.sqrt (canonNormSq id x)) • x := rfl

/-- Coordinatewise evaluation of `gaussianShrinkageEstimator`. -/
@[simp, grind =] theorem gaussianShrinkageEstimator_apply {ι : Type*} [Fintype ι] (c : ℝ)
    (x : ι → ℝ) (i : ι) :
    gaussianShrinkageEstimator c x i = x i - (c / Real.sqrt (canonNormSq id x)) * x i := rfl

/-- Identification of `gaussianShrinkageEstimator c` with `shrinkageEstimator id c`. -/
theorem gaussianShrinkageEstimator_eq_shrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) :
    gaussianShrinkageEstimator (ι := ι) c = shrinkageEstimator id c := rfl

private lemma integral_gaussianPDFReal_one : ∫ x : ℝ, gaussianPDFReal 1 1 x = 1 := by
  have hprob : ∫ x : ℝ, (1 : ℝ) ∂(gaussianReal 1 1) = 1 := by simp
  rw [gaussianReal_of_var_ne_zero 1 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 1 1)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hprob
  simpa [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 1 1 _)] using hprob

private lemma integrable_sub_sq_gaussianReal (m : ℝ) :
    Integrable (fun u : ℝ ↦ (u - m) ^ 2) (gaussianReal m 1) := by
  by_contra hnot
  have h0 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m 1 1
  rw [integral_undef hnot] at h0; norm_num at h0

private lemma integral_sub_sq_gaussianReal (m : ℝ) :
    ∫ u : ℝ, (u - m) ^ 2 ∂(gaussianReal m 1) = 1 := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal m 1 1

/-- **Erratum counterexample for Example 1 (`main.tex:225`)**: with `b(x) = x`,
`k(x) = (2π)⁻¹/² exp(-x²/2)`, and the paper's stated `ψ(θ_i) = -θ_i²/2`, the expression
`exp(θ_i * x - ψ(θ_i)) * k(x)` at `θ_i = 1` integrates over `ℝ` to `Real.exp 1 ≠ 1`, whereas
the corrected log-partition `ψ(θ_i) = +θ_i²/2` normalizes to `1` and induces
`gaussianReal θ_i 1`. -/
theorem example_1_log_partition_sign_counterexample :
    (∫ x : ℝ, Real.exp ((1 : ℝ) * x - (-((1 : ℝ) ^ 2 / 2))) *
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))) = Real.exp 1 ∧
    (∫ x : ℝ, Real.exp ((1 : ℝ) * x - (-((1 : ℝ) ^ 2 / 2))) *
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))) ≠ 1 ∧
    (∫ x : ℝ, Real.exp ((1 : ℝ) * x - ((1 : ℝ) ^ 2 / 2)) *
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))) = 1 ∧
    ∀ θ : ℝ, gaussianHudsonFamily.measure θ = gaussianReal θ 1 := by
  have hpt_bad : (fun x : ℝ ↦ Real.exp ((1 : ℝ) * x - (-((1 : ℝ) ^ 2 / 2))) *
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))) =
      fun x : ℝ ↦ Real.exp 1 * gaussianPDFReal 1 1 x := by
    ext x
    rw [gaussianPDFReal_def, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simp only [NNReal.coe_one, mul_one]
    calc Real.exp ((1 : ℝ) * x - (-((1 : ℝ) ^ 2 / 2))) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp ((1 : ℝ) * x - (-((1 : ℝ) ^ 2 / 2))) *
            Real.exp (-x ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (1 + -(x - 1) ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp 1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - 1) ^ 2 / 2)) := by
          rw [Real.exp_add]; ring
  have hpt_good : (fun x : ℝ ↦ Real.exp ((1 : ℝ) * x - ((1 : ℝ) ^ 2 / 2)) *
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))) =
      fun x : ℝ ↦ gaussianPDFReal 1 1 x := by
    ext x
    rw [gaussianPDFReal_def, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    simp only [NNReal.coe_one, mul_one]
    calc Real.exp ((1 : ℝ) * x - ((1 : ℝ) ^ 2 / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp ((1 : ℝ) * x - ((1 : ℝ) ^ 2 / 2)) * Real.exp (-x ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - 1) ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hint_bad : (∫ x : ℝ, Real.exp ((1 : ℝ) * x - (-((1 : ℝ) ^ 2 / 2))) *
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-x ^ 2 / 2))) = Real.exp 1 := by
    rw [hpt_bad, integral_const_mul, integral_gaussianPDFReal_one, mul_one]
  refine ⟨hint_bad, ?_, ?_, gaussianHudsonFamily_measure⟩
  · rw [hint_bad, ne_eq, Real.exp_eq_one_iff]; exact one_ne_zero
  · rw [hpt_good, integral_gaussianPDFReal_one]

/-- **Example 1 (MLE quadratic risk)**: for `X ~ ∏ i, gaussianReal (θ i) 1`, the quadratic risk
of `mleEstimator` equals `Fintype.card ι`. -/
theorem example_1_mle_risk {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    quadRisk (Measure.pi fun i ↦ gaussianReal (θ i) 1) θ mleEstimator = Fintype.card ι := by
  let ν : ι → Measure ℝ := fun i ↦ gaussianReal (θ i) 1
  have hint_i (i : ι) : Integrable (fun x : ι → ℝ ↦ (x i - θ i) ^ 2) (Measure.pi ν) :=
    (measurePreserving_eval ν i).integrable_comp_of_integrable
      (integrable_sub_sq_gaussianReal (θ i))
  rw [quadRisk_def]
  simp only [mleEstimator_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hcoord (i : ι) : ∫ x : ι → ℝ, (x i - θ i) ^ 2 ∂(Measure.pi ν) = 1 := by
    have hmap : Measure.map (fun f : ι → ℝ ↦ f i) (Measure.pi ν) = gaussianReal (θ i) 1 :=
      (measurePreserving_eval ν i).map_eq
    rw [← integral_sub_sq_gaussianReal (θ i), ← hmap,
      integral_map (measurable_pi_apply i).aemeasurable
        (hmap ▸ (integrable_sub_sq_gaussianReal (θ i)).aestronglyMeasurable)]
  simp [hcoord]

/-- **Example 1 (Condition `C` lower bound)**: in dimension `2 ≤ Fintype.card ι`, for any `0 ≤ τ`
and `θ : ι → ℝ` with `∑ i, θ i ^ 2 ≤ τ ^ 2`,
`(τ + √(Fintype.card ι))⁻¹ ≤ E_θ[(∑ i, X i ^ 2)⁻¹/²]`. -/
theorem example_1_condition_c {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {τ : ℝ} (hτ : 0 ≤ τ) {θ : ι → ℝ} (hθ : ∑ i : ι, θ i ^ 2 ≤ τ ^ 2) :
    (τ + Real.sqrt (Fintype.card ι))⁻¹ ≤
      ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) := by
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  have hlow := (integral_rpow_neg_half_canonNormSq_pi_gaussianReal_bounds hcard θ hne).1
  let d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := by have : (2 : ℝ) ≤ d := Nat.cast_le.mpr hcard; linarith
  have hsum_pos : 0 < d + ∑ i : ι, θ i ^ 2 := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (θ i)]
  have hsq_le : Real.sqrt (d + ∑ i : ι, θ i ^ 2) ≤ τ + Real.sqrt d := by
    refine (Real.sqrt_le_sqrt (add_le_add_right hθ d)).trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hd_pos.le, Real.sqrt_nonneg d]
  have hinv_eq : (d + ∑ i : ι, θ i ^ 2) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (d + ∑ i : ι, θ i ^ 2))⁻¹ := by
    rw [Real.rpow_neg hsum_pos.le, Real.sqrt_eq_rpow, one_div]
  exact ((inv_anti₀ (Real.sqrt_pos.mpr hsum_pos) hsq_le).trans_eq hinv_eq.symm).trans hlow

/-- **Example 1 (`UniformConditionC`)**: on any `L²`-ball `{θ | ∑ i, θ i ^ 2 ≤ τ ^ 2}`
(`0 ≤ τ`, `2 ≤ Fintype.card ι`), `UniformConditionC` holds with
`a_* = (τ + √(Fintype.card ι))⁻¹`. -/
theorem example_1_uniformConditionC {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    UniformConditionC (fun θ ↦ Measure.pi fun i ↦ gaussianReal (θ i) 1) id
      {θ : ι → ℝ | ∑ i : ι, θ i ^ 2 ≤ τ ^ 2} := by
  rw [uniformConditionC_iff]
  have hd_pos : 0 < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (by have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith)
  exact ⟨(τ + Real.sqrt (Fintype.card ι))⁻¹, inv_pos.mpr (by linarith),
    fun _ hθ ↦ example_1_condition_c hcard hτ hθ⟩

/-! ### Section 2: Isotropic Gaussian Risk, Dominance, and Asymptotics (Corollary 3.1) -/

/-- Change of variables between `Measure.pi (fun i ↦ gaussianReal (θ i) 1)` and
`multivariateGaussian (WithLp.toLp 2 θ) 1` on `EuclideanSpace ℝ ι`. -/
theorem integral_pi_gaussianReal_eq_multivariateGaussian_one {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (θ : ι → ℝ) (f : EuclideanSpace ℝ ι → ℝ) (hf : AEStronglyMeasurable f
      (multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix ι ι ℝ))) :
    ∫ x : ι → ℝ, f (WithLp.toLp 2 x) ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) =
      ∫ y : EuclideanSpace ℝ ι, f y
        ∂(multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix ι ι ℝ)) := by
  rw [ProbabilityTheory.multivariateGaussian_one_eq_map_pi,
    integral_map (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable
      (by rwa [ProbabilityTheory.multivariateGaussian_one_eq_map_pi] at hf)]

private lemma integral_norm_add_radial_sub_sq_multivariateGaussian_one {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) (c : ℝ) :
    ∫ y : EuclideanSpace ℝ ι, ‖y + (-(c / ‖y‖) • y) - μ‖ ^ 2
        ∂(multivariateGaussian μ (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) + c ^ 2 - 2 * c * ((Fintype.card ι : ℝ) - 1) *
        ∫ y : EuclideanSpace ℝ ι, ‖y‖⁻¹ ∂(multivariateGaussian μ (1 : Matrix ι ι ℝ)) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let γ := multivariateGaussian μ (1 : Matrix ι ι ℝ)
  have hV1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have htr1 : (1 : Matrix ι ι ℝ).trace = (Fintype.card ι : ℝ) := by simp [Matrix.trace]
  have hinv_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖⁻¹) γ :=
    integrable_inv_norm_multivariateGaussian hcard μ hV1
  have hdiff_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖) γ :=
    (IsGaussian.memLp_two_id (μ := γ).sub (memLp_const μ)).norm.integrable one_le_two
  have hnorm2_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm
      (IsGaussian.memLp_two_id (μ := γ).sub (memLp_const μ)).aestronglyMeasurable).1
      (IsGaussian.memLp_two_id (μ := γ).sub (memLp_const μ))
  have hae_nz : ∀ᵐ y : EuclideanSpace ℝ ι ∂γ, y ≠ 0 := by
    dsimp only [γ]
    rw [ProbabilityTheory.multivariateGaussian_one_eq_map_pi]
    refine (ae_map_iff (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable
      (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).compl).mpr ?_
    inhabit ι
    have hsing : ∀ᵐ t ∂(gaussianReal (μ default) 1), t ≠ 0 := by
      rw [ae_iff, show {t : ℝ | ¬t ≠ 0} = {0} by ext t; simp]
      let _ : NullSingletonClass (gaussianReal (μ default) 1) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
    have hev : (Measure.pi fun i ↦ gaussianReal (μ i) 1).map (Function.eval default) =
        gaussianReal (μ default) 1 := by simp [Measure.pi_map_eval]
    rw [← hev] at hsing
    filter_upwards [ae_of_ae_map (measurable_pi_apply default).aemeasurable hsing] with x hx h0
    exact hx (congrFun (congrArg WithLp.ofLp h0) default)
  have heq_n (n : ℕ) :
      (∫ y : EuclideanSpace ℝ ι,
        ∑ i : ι, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ∂γ) =
      ∫ y : EuclideanSpace ℝ ι,
        (((Fintype.card ι : ℝ) - 1) * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
          ((n : ℝ) + 1)⁻¹ * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))) ∂γ := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let f_ε (i : ι) (z : EuclideanSpace ℝ ι) : ℝ := z i / Real.sqrt (‖z‖ ^ 2 + ε)
    have hsq_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + ε) :=
      fun z ↦ ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const ε).differentiableAt
    have hdenom_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (‖z‖ ^ 2 + ε)) :=
      hsq_diff.sqrt fun z ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
    have hdiff_f (i : ι) : Differentiable ℝ (f_ε i) := by
      rw [show f_ε i = fun z ↦
          EuclideanSpace.proj (𝕜 := ℝ) i z * (Real.sqrt (‖z‖ ^ 2 + ε))⁻¹ from
        funext fun z ↦ by simp [f_ε, div_eq_mul_inv]]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.mul
        (hdenom_diff.inv fun z ↦
          (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hε)).ne')
    have hpd (i : ι) (y : EuclideanSpace ℝ ι) :
        fderiv ℝ (f_ε i) y (EuclideanSpace.single i 1) =
          (‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) - y i ^ 2 * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ)) := by
      have hd_pos : 0 < ‖y‖ ^ 2 + ε := by positivity
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr hd_pos
      have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (‖z‖ ^ 2 + ε))
          ((2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • (2 • innerSL ℝ y)) y :=
        (by simpa [one_div] using Real.hasDerivAt_sqrt hd_pos.ne' :
          HasDerivAt Real.sqrt (2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ (‖y‖ ^ 2 + ε)).comp_hasFDerivAt y
            ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const ε)
      have hf : HasFDerivAt (f_ε i)
          (EuclideanSpace.proj (𝕜 := ℝ) i y • (-((Real.sqrt (‖y‖ ^ 2 + ε)) ^ 2)⁻¹ •
                ((2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • (2 • innerSL ℝ y))) +
            (Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
        rw [show f_ε i = fun z ↦ EuclideanSpace.proj (𝕜 := ℝ) i z * (Real.sqrt (‖z‖ ^ 2 + ε))⁻¹ from
          funext fun z ↦ by simp [f_ε, div_eq_mul_inv]]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul
          ((hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt y hsqrt)
      rw [hf.fderiv]; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
        ↓reduceIte, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      have h1 : (‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ := by
        rw [Real.rpow_neg hd_pos.le, Real.sqrt_eq_rpow, one_div]
      have h3 : (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ)) = ((Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3)⁻¹ := by
        rw [Real.rpow_neg hd_pos.le, inv_inj]
        calc (‖y‖ ^ 2 + ε) ^ (3 / 2 : ℝ) = ((‖y‖ ^ 2 + ε) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hd_pos.le]; norm_num
          _ = (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3 := by rw [← Real.sqrt_eq_rpow]
      rw [h1, h3]; field_simp [hs_pos.ne']; ring
    have hbound_f (i : ι) (y : EuclideanSpace ℝ ι) : |f_ε i y| ≤ 1 := by
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
      dsimp [f_ε]; rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
      exact (PiLp.norm_apply_le y i).trans
        ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
    have hbound_df (i : ι) (y : EuclideanSpace ℝ ι) :
        |fderiv ℝ (f_ε i) y (EuclideanSpace.single i 1)| ≤ 2 / Real.sqrt ε := by
      rw [hpd]
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
      have hs_ge : Real.sqrt ε ≤ Real.sqrt (‖y‖ ^ 2 + ε) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      have hd_pos : 0 < ‖y‖ ^ 2 + ε := by positivity
      have h1 : |(‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ))| ≤ (Real.sqrt ε)⁻¹ := by
        rw [abs_of_nonneg (Real.rpow_nonneg hd_pos.le _), Real.rpow_neg hd_pos.le,
          ← Real.sqrt_eq_rpow]
        exact inv_anti₀ (Real.sqrt_pos.mpr hε) hs_ge
      have h2 : |y i ^ 2 * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ))| ≤ (Real.sqrt ε)⁻¹ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Real.rpow_nonneg hd_pos.le _)]
        have hyi : y i ^ 2 ≤ (‖y‖ ^ 2 + ε) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          have h : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
          calc y i ^ 2 = |y i| ^ 2 := (sq_abs (y i)).symm
            _ ≤ ‖y‖ ^ 2 := by gcongr
            _ ≤ ‖y‖ ^ 2 + ε := le_add_of_nonneg_right hε.le
        calc y i ^ 2 * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ))
            ≤ (‖y‖ ^ 2 + ε) ^ (1 : ℝ) * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hyi (Real.rpow_nonneg hd_pos.le _)
          _ = (‖y‖ ^ 2 + ε) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hd_pos _ _).symm
          _ = (‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) := by norm_num
          _ ≤ (Real.sqrt ε)⁻¹ := by
              rw [Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
              exact inv_anti₀ (Real.sqrt_pos.mpr hε) hs_ge
      calc |(‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) - y i ^ 2 * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ))|
          ≤ (Real.sqrt ε)⁻¹ + (Real.sqrt ε)⁻¹ := (abs_sub _ _).trans (add_le_add h1 h2)
        _ = 2 / Real.sqrt ε := by ring
    have hint_l (i : ι) : Integrable (fun y : EuclideanSpace ℝ ι ↦ (y i - μ i) * f_ε i y) γ := by
      refine (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          IsGaussian.integrable_id).sub (integrable_const (μ i))).abs.mono'
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
          (hdiff_f i).continuous).aestronglyMeasurable ?_
      filter_upwards with y; rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hbound_f i y) (abs_nonneg _)).trans_eq (mul_one _)
    have hint_r (i : ι) : Integrable (fun y : EuclideanSpace ℝ ι ↦
        fderiv ℝ (f_ε i) y (EuclideanSpace.single i 1)) γ :=
      Integrable.of_bound
        ((measurable_fderiv_apply_const ℝ (f_ε i) (EuclideanSpace.single i 1)).aestronglyMeasurable)
        (2 / Real.sqrt ε) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hbound_df i y)
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_l i),
      Finset.sum_congr rfl fun i _ ↦
        integral_sub_mul_eq_integral_fderiv_multivariateGaussian_of_bound
        μ (f_ε i) i (hdiff_f i) (hbound_f i) (hbound_df i),
      ← integral_finsetSum Finset.univ (fun i _ ↦ hint_r i)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp_rw [hpd, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq y]
    have hd_pos : 0 < ‖y‖ ^ 2 + ε := by positivity
    have hmul : (‖y‖ ^ 2 + ε) * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ)) =
        (‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) := by
      calc (‖y‖ ^ 2 + ε) * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ))
          = (‖y‖ ^ 2 + ε) ^ (1 : ℝ) * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (‖y‖ ^ 2 + ε) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hd_pos _ _).symm
        _ = (‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) := by norm_num
    change (Fintype.card ι : ℝ) * (‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) -
      ‖y‖ ^ 2 * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ)) =
      ((Fintype.card ι : ℝ) - 1) * (‖y‖ ^ 2 + ε) ^ (-(1 / 2 : ℝ)) +
        ε * (‖y‖ ^ 2 + ε) ^ (-(3 / 2 : ℝ))
    linear_combination -hmul
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htendL : Tendsto (fun n : ℕ ↦
      ∫ y : EuclideanSpace ℝ ι,
        ∑ i : ι, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ∂γ) atTop
      (𝓝 (∫ y : EuclideanSpace ℝ ι, inner ℝ (y - μ) y / ‖y‖ ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖)
      (fun n ↦ (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
      hdiff_int (fun n ↦ ?_) ?_
    · filter_upwards with y
      have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
      have hsum : ∑ i : ι, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) =
          inner ℝ (y - μ) y / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
          Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum, Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
      exact (abs_real_inner_le_norm (y - μ) y).trans
        (mul_le_mul_of_nonneg_left
          ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le
            (Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])))
          (norm_nonneg _))
    · filter_upwards [hae_nz] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsum : ∀ n : ℕ, ∑ i : ι, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) =
          inner ℝ (y - μ) y / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := fun n ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
          Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [hsum]
      have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 ‖y‖) := by
        have h1 := ((tendsto_const_nhds (x := ‖y‖ ^ 2)).add heps).sqrt
        rwa [add_zero, Real.sqrt_sq (norm_nonneg y)] at h1
      exact tendsto_const_nhds.div hden hyn.ne'
  have htendR : Tendsto (fun n : ℕ ↦ ∫ y : EuclideanSpace ℝ ι,
      (((Fintype.card ι : ℝ) - 1) * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
        ((n : ℝ) + 1)⁻¹ * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))) ∂γ) atTop
      (𝓝 (((Fintype.card ι : ℝ) - 1) * ∫ y : EuclideanSpace ℝ ι, ‖y‖⁻¹ ∂γ)) := by
    rw [← integral_const_mul]
    have hd_n_pos (n : ℕ) (y : EuclideanSpace ℝ ι) : 0 < ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹ := by positivity
    have hcont_n (n : ℕ) : Continuous (fun y : EuclideanSpace ℝ ι ↦
        ((Fintype.card ι : ℝ) - 1) * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
          ((n : ℝ) + 1)⁻¹ * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))) := by
      have hbase : Continuous (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) :=
        (continuous_norm.pow 2).add continuous_const
      have hne : ∀ y : EuclideanSpace ℝ ι, ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹ ≠ 0 :=
        fun y ↦ (hd_n_pos n y).ne'
      exact (continuous_const.mul (hbase.rpow_const fun y ↦ Or.inl (hne y))).add
        (continuous_const.mul (hbase.rpow_const fun y ↦ Or.inl (hne y)))
    refine tendsto_integral_of_dominated_convergence
      (fun y : EuclideanSpace ℝ ι ↦ (Fintype.card ι : ℝ) * ‖y‖⁻¹)
      (fun n ↦ (hcont_n n).aestronglyMeasurable)
      (hinv_int.const_mul _) (fun n ↦ ?_) ?_
    · filter_upwards [hae_nz] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      have hd_pos : 0 < ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹ := by positivity
      have hd1 : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h2 : ((n : ℝ) + 1)⁻¹ * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ)) ≤
          (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) := by
        calc ((n : ℝ) + 1)⁻¹ * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))
            ≤ (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (1 : ℝ) *
                (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖y‖])
                (Real.rpow_nonneg hd_pos.le _)
          _ = (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) :=
              (Real.rpow_add hd_pos _ _).symm
          _ = (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) := by norm_num
      have h1 : (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) ≤ ‖y‖⁻¹ := by
        rw [Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
        exact inv_anti₀ hyn
          ((Real.sqrt_sq (norm_nonneg y)).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
      calc ((Fintype.card ι : ℝ) - 1) * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) +
            ((n : ℝ) + 1)⁻¹ * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(3 / 2 : ℝ))
          ≤ (Fintype.card ι : ℝ) * (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)) := by linarith
        _ ≤ (Fintype.card ι : ℝ) * ‖y‖⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
    · filter_upwards [hae_nz] with y hy
      have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hbase : Tendsto (fun n : ℕ ↦ ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖y‖ ^ 2)) := by
        simpa using (tendsto_const_nhds (x := ‖y‖ ^ 2)).add heps
      have hlim1 : Tendsto (fun n : ℕ ↦ (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ^ (-(1 / 2 : ℝ)))
          atTop (𝓝 ‖y‖⁻¹) := by
        convert hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (pow_ne_zero 2 hyn.ne')) using 1
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
          show (↑(2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      have h2 := heps.mul (hbase.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (pow_ne_zero 2 hyn.ne')))
      simpa using ((tendsto_const_nhds (x := (Fintype.card ι : ℝ) - 1)).mul hlim1).add h2
  have hcross := tendsto_nhds_unique htendL (htendR.congr fun n ↦ (heq_n n).symm)
  have hml : ∫ y : EuclideanSpace ℝ ι, ‖y - μ‖ ^ 2 ∂γ = (Fintype.card ι : ℝ) := by
    rw [integral_norm_sub_sq_multivariateGaussian μ hV1.posSemidef, htr1]
  have hinner_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ inner ℝ (y - μ) y / ‖y‖) γ := by
    refine hdiff_int.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards with y; by_cases hy : y = 0
    · simp [hy]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hyn, div_le_iff₀ hyn]
      exact abs_real_inner_le_norm (y - μ) y
  have hexp : ∀ᵐ y : EuclideanSpace ℝ ι ∂γ,
      ‖y + (-(c / ‖y‖) • y) - μ‖ ^ 2 =
        (‖y - μ‖ ^ 2 + c ^ 2) - 2 * c * (inner ℝ (y - μ) y / ‖y‖) := by
    filter_upwards [hae_nz] with y hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hterm (i : ι) : (y i + -(c / ‖y‖) * y i - μ i) ^ 2 =
        (y i - μ i) ^ 2 + c ^ 2 * (y i ^ 2 / ‖y‖ ^ 2) -
          2 * c * ((y i - μ i) * y i / ‖y‖) := by ring
    dsimp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    simp_rw [smul_eq_mul, hterm,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      ← EuclideanSpace.real_norm_sq_eq y, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply]
    have h1 : ∑ i : ι, (y i - μ i) * y i = ∑ i : ι, y i * (y i - μ i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1, div_self (pow_ne_zero 2 hyn.ne')]; ring
  rw [integral_congr_ae hexp,
    integral_sub (f := fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 2 + c ^ 2)
      (g := fun y : EuclideanSpace ℝ ι ↦ 2 * c * (inner ℝ (y - μ) y / ‖y‖))
      (hnorm2_int.add (integrable_const (c ^ 2))) (hinner_int.const_mul (2 * c)),
    integral_add (f := fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖ ^ 2)
      (g := fun _ : EuclideanSpace ℝ ι ↦ c ^ 2) hnorm2_int (integrable_const (c ^ 2)),
    integral_const, integral_const_mul, hml, hcross]
  simp only [γ, probReal_univ, one_smul]; ring

/-- **Corollary 3.1 (a)**: for `X ~ ∏ i, gaussianReal (θ i) 1` in dimension
`2 ≤ Fintype.card ι`,
`R(θ, δ*_1) = |ι| + c^2 - 2 c (|ι| - 1) E_θ[‖X‖⁻¹]`. -/
theorem corollary_3_1_a {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) (θ : ι → ℝ)
    (c : ℝ) :
    quadRisk (Measure.pi fun i ↦ gaussianReal (θ i) 1) θ (gaussianShrinkageEstimator c) =
      (Fintype.card ι : ℝ) + c ^ 2 - 2 * c * ((Fintype.card ι : ℝ) - 1) *
        ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
          ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) := by
  classical
  rw [quadRisk_def]
  have h1 : (∫ x : ι → ℝ, ∑ i : ι, (gaussianShrinkageEstimator c x i - θ i) ^ 2
      ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1)) =
      ∫ y : EuclideanSpace ℝ ι, ‖y + (-(c / ‖y‖) • y) - WithLp.toLp 2 θ‖ ^ 2
        ∂(multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix ι ι ℝ)) := by
    have hrew : (∫ x : ι → ℝ, ∑ i : ι, (gaussianShrinkageEstimator c x i - θ i) ^ 2
        ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1)) =
        ∫ x : ι → ℝ, ‖WithLp.toLp 2 x + (-(c / ‖WithLp.toLp 2 x‖) • WithLp.toLp 2 x) -
          WithLp.toLp 2 θ‖ ^ 2 ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnorm_eq : ‖WithLp.toLp 2 x‖ = Real.sqrt (∑ j : ι, x j ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x)), EuclideanSpace.real_norm_sq_eq]
      simp only [gaussianShrinkageEstimator_apply, canonNormSq_apply, id_eq, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hnorm_eq]
      ring
    rw [hrew]
    exact integral_pi_gaussianReal_eq_multivariateGaussian_one θ
      (fun y : EuclideanSpace ℝ ι ↦ ‖y + (-(c / ‖y‖) • y) - WithLp.toLp 2 θ‖ ^ 2)
      (by fun_prop : Measurable _).aestronglyMeasurable
  have h2 : (∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
      ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1)) =
      ∫ y : EuclideanSpace ℝ ι, ‖y‖⁻¹
        ∂(multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix ι ι ℝ)) := by
    have hrew : (∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1)) =
        ∫ x : ι → ℝ, ‖WithLp.toLp 2 x‖⁻¹ ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have hnn : 0 ≤ ∑ i : ι, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
      simp only [canonNormSq_apply, id_eq, Real.rpow_neg hnn, ← Real.sqrt_eq_rpow]
      congr 1
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x)), EuclideanSpace.real_norm_sq_eq]
    rw [hrew]
    exact integral_pi_gaussianReal_eq_multivariateGaussian_one θ
      (fun y : EuclideanSpace ℝ ι ↦ ‖y‖⁻¹)
      (by fun_prop : Measurable _).aestronglyMeasurable
  rw [h1, h2, integral_norm_add_radial_sub_sq_multivariateGaussian_one hcard]

/-- **Corollary 3.1 (b)**: for `2 ≤ Fintype.card ι`, `0 ≤ τ`, and
`0 < c < 2 * (|ι| - 1) * (τ + √|ι|)⁻¹`, `gaussianShrinkageEstimator c` strictly dominates
`mleEstimator` under quadratic risk on `{θ | ∑ i, θ i ^ 2 ≤ τ ^ 2}`. -/
theorem corollary_3_1_b {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {τ c : ℝ} (hτ : 0 ≤ τ) (hc_pos : 0 < c)
    (hc_hi : c < 2 * ((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) :
    DominatesUnderQuadRisk (fun θ ↦ Measure.pi fun i ↦ gaussianReal (θ i) 1)
      {θ : ι → ℝ | ∑ i : ι, θ i ^ 2 ≤ τ ^ 2} (gaussianShrinkageEstimator c) mleEstimator := by
  rw [dominatesUnderQuadRisk_iff]
  intro θ hθ
  rw [corollary_3_1_a hcard θ c, example_1_mle_risk θ]
  have hd1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  have ha := example_1_condition_c hcard hτ hθ
  have : c < 2 * ((Fintype.card ι : ℝ) - 1) *
      ∫ x : ι → ℝ, (canonNormSq id x) ^ (-(1 / 2 : ℝ))
        ∂(Measure.pi fun i ↦ gaussianReal (θ i) 1) := by nlinarith
  nlinarith

/-- **Corollary 3.1 (c)**: for `2 ≤ Fintype.card ι`, `0 ≤ τ`, and `a_* = (τ + √|ι|)⁻¹`,
`c_* = (|ι| - 1) a_*` uniquely minimizes the quadratic risk upper-bound polynomial and reduces
quadratic risk on `{θ | ∑ i, θ i ^ 2 ≤ τ ^ 2}` by at least `((|ι| - 1) a_*)^2`. -/
theorem corollary_3_1_c {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {τ : ℝ} (hτ : 0 ≤ τ) {θ : ι → ℝ} (hθ : ∑ i : ι, θ i ^ 2 ≤ τ ^ 2) :
    let a_star : ℝ := (τ + Real.sqrt (Fintype.card ι))⁻¹
    let c_opt : ℝ := ((Fintype.card ι : ℝ) - 1) * a_star
    (∀ c : ℝ, c ≠ c_opt → c_opt ^ 2 - 2 * c_opt * ((Fintype.card ι : ℝ) - 1) * a_star <
      c ^ 2 - 2 * c * ((Fintype.card ι : ℝ) - 1) * a_star) ∧
    quadRisk (Measure.pi fun i ↦ gaussianReal (θ i) 1) θ
      (gaussianShrinkageEstimator c_opt) ≤ (Fintype.card ι : ℝ) - c_opt ^ 2 := by
  dsimp only
  have hd_pos : 0 < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (by have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith)
  have hd1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  have ha_nonneg : 0 ≤ (τ + Real.sqrt (Fintype.card ι))⁻¹ := inv_nonneg.mpr (by linarith)
  have ha_le := example_1_condition_c hcard hτ hθ
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · have hne : c - ((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹ ≠ 0 :=
      sub_ne_zero.mpr hc
    have hsq : 0 < (c - ((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) ^ 2 :=
      sq_pos_of_ne_zero hne
    linarith [show c ^ 2 - 2 * c * ((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹ -
        ((((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) ^ 2 -
          2 * (((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) *
            ((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) =
        (c - ((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) ^ 2 by ring]
  · rw [corollary_3_1_a hcard θ]
    have hbound := mul_le_mul_of_nonneg_left ha_le
      (by positivity : 0 ≤ 2 * (((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) *
        ((Fintype.card ι : ℝ) - 1))
    linarith [show 2 * (((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) *
        ((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹ =
      2 * (((Fintype.card ι : ℝ) - 1) * (τ + Real.sqrt (Fintype.card ι))⁻¹) ^ 2 by ring]


/-- **Erratum counterexample for bounded-domain minimaxity in Corollary 3.1(b) (`main.tex:253`)**:
on `Θ = {θ : Fin 2 → ℝ | ∑ i, θ i ^ 2 ≤ (1 / 3) ^ 2}`, constant `0` has worst-case quadratic risk
`≤ 1 / 9`, whereas at `θ = 0 ∈ Θ` both `mleEstimator` (risk `2`) and `gaussianShrinkageEstimator c`
(risk `> 1 / 9` for all `c : ℝ`, in particular inside the dominance interval
`0 < c < 2 * (2 - 1) * (1 / 3 + √2)⁻¹`) fail `IsMinimaxEstimator`. -/
theorem corollary_3_1_minimax_counterexample :
    let Θ : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ∑ i : Fin 2, θ i ^ 2 ≤ (1 / 3 : ℝ) ^ 2}
    let P : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun θ ↦ Measure.pi fun i ↦ gaussianReal (θ i) 1
    let ℓ : Θ → (Fin 2 → ℝ) → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
    let PK : Kernel Θ (Fin 2 → ℝ) :=
      Kernel.comap
        (Kernel.map
          { toFun := fun θ ↦ multivariateGaussian (WithLp.toLp 2 θ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
            measurable' :=
              (measurable_multivariateGaussian.comp
                ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.prodMk measurable_const)) }
          WithLp.ofLp)
        Subtype.val measurable_subtype_coe
    (∀ θ ∈ Θ, quadRisk (P θ) θ (fun _ ↦ 0) ≤ 1 / 9) ∧
    (quadRisk (P 0) 0 mleEstimator = 2) ∧
    (∀ c : ℝ, 1 / 9 < quadRisk (P 0) 0 (gaussianShrinkageEstimator c)) ∧
    minimaxRisk ℓ PK ≤ ENNReal.ofReal (1 / 9) ∧
    (∀ h : Measurable (mleEstimator : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic mleEstimator h)) ∧
    (∀ c : ℝ, ∀ h : Measurable (gaussianShrinkageEstimator (ι := Fin 2) c),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic (gaussianShrinkageEstimator c) h)) := by
  simpa only [gaussianShrinkageEstimator_eq_shrinkageEstimator] using
    theorem_2_1_bounded_minimax_counterexample

end Papers.arxiv_2308_02641

